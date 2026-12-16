'use strict';

// Original implementation by maxilism, CC BY 4.0. The full-block convention
// and the pinned numerical and formal references are described in SOURCES.md.
const maxColumns = 3000;
const maxLayers = 256;
const maxCells = 250000;

function naturalWord(values) {
    if (values.length > maxColumns) throw new RangeError('word exceeds the column limit');
    return values.map(value => {
        if (typeof value === 'number' && !Number.isSafeInteger(value)) {
            throw new RangeError('use bigint for entries outside the safe integer range');
        }
        const digit = BigInt(value);
        if (digit < 1n) throw new RangeError('the entries of a word must be positive');
        return digit;
    });
}

// Columns are constructed from left to right. A column stores an arrow for
// each nonterminal row and a value for each row including its top.
function layerFromWord(word, predecessor, budget) {
    const maxHeight = heightLimit(word.length, budget);
    const columns = [];
    for (let c = 0; c < word.length; c++) {
        const values = [word[c]];
        const arrows = [];
        let candidate = predecessor[c];
        while (candidate >= 0) {
            const level = arrows.length;
            const entry = columns[candidate].values[level];
            if (entry !== undefined && entry < values[level]) {
                if (level >= maxHeight) throw new RangeError('difference mountain exceeds the cell budget');
                arrows.push(candidate);
                values.push(values[level] - entry);
            } else if (level === 0) {
                candidate = predecessor[candidate];
            } else {
                candidate = columns[candidate].arrows[level - 1] ?? -1;
            }
        }
        columns.push({values, arrows});
    }
    return columns;
}

function extraction(columns) {
    const word = [];
    const predecessor = [];
    for (const col of columns) {
        const upperRow = col.arrows.length;
        let link = col.arrows.at(-1) ?? -1;
        while (link >= 0 && columns[link].arrows.length > upperRow) {
            link = columns[link].arrows[upperRow - 1];
        }
        word.push(col.values[upperRow]);
        predecessor.push(link);
    }
    return {word, predecessor};
}

function dimensions(columns) {
    let rows = 0;
    for (const col of columns) rows = Math.max(rows, col.values.length);
    return rows;
}

function heightLimit(width, budget) {
    return Math.floor((maxCells - budget.cells) / width) - 1;
}

function retain(tower, columns, budget) {
    budget.cells += dimensions(columns) * columns.length;
    if (budget.cells > maxCells) throw new RangeError('mountain exceeds the finite cell budget');
    if (tower.length >= maxLayers) throw new RangeError('mountain exceeds the extraction limit');
    tower.push(columns);
}

// Stop after the last layer containing an edge. Adjacent layers can use
// different predecessor chains for exactly the same sequence of column tops.
function finishTower(tower, budget) {
    while (tower.length && tower.at(-1).length) {
        const {word, predecessor} = extraction(tower.at(-1));
        if (word.every(v => v === 1n)) break;
        const next = layerFromWord(word, predecessor, budget);
        if (next.every(col => col.arrows.length === 0)) break;
        retain(tower, next, budget);
    }
}

function makeTower(word, budget) {
    const tower = [];
    if (!word.length) return {tower, root: null};
    const adjacent = word.map((_, index) => index - 1);
    retain(tower, layerFromWord(word, adjacent, budget), budget);
    finishTower(tower, budget);

    for (let level = 0; level < tower.length; level++) {
        const last = tower[level].at(-1);
        for (let r = 0; r < last.arrows.length; r++) {
            if (last.values[r + 1] === 1n) {
                return {tower, root: {column: last.arrows[r], layer: level, row: r}};
            }
        }
    }
    if (tower[0].at(-1).arrows.length) throw new Error('no controlling unit difference');
    return {tower, root: null};
}

function rowView(columns) {
    const rows = [], parents = [];
    const height = dimensions(columns);
    for (let r = 0; r < height; r++) {
        rows.push(columns.map(col => col.values[r] ?? null));
        parents.push(columns.map(col => col.arrows[r] ?? -1));
    }
    return {rows, parents, heights: columns.map(col => col.arrows.length)};
}

function view(tower) {
    return tower.map(rowView);
}

function build(values) {
    const {tower, root} = makeTower(naturalWord(values), {cells: 0});
    return {layers: view(tower), root};
}

// The tops are fixed by the next layer. With every edge pointing to an
// earlier column, addition recovers each column in descending row order.
function withTop(columns, arrows, top, maxHeight) {
    if (arrows.length > maxHeight) throw new RangeError('expanded mountain exceeds the cell budget');
    const values = Array(arrows.length + 1);
    values[arrows.length] = top;
    for (let r = arrows.length - 1; r >= 0; r--) {
        const summand = columns[arrows[r]]?.values[r];
        if (summand === undefined) throw new Error('copied edge has no earlier endpoint');
        values[r] = values[r + 1] + summand;
    }
    return {arrows, values};
}

function cutAtUnit(columns, root, count, budget) {
    const tip = columns.length - 1;
    const base = root.column;
    const width = tip - base;
    const expanded = columns.slice(0, tip);
    const maxHeight = heightLimit(tip + width * count, budget);
    const translate = (p, displacement) => p < base ? p : p + displacement;

    for (let block = 0; block < count; block++) {
        for (let offset = 0; offset < width; offset++) {
            const original = columns[base + offset];
            let arrows;
            if (offset === 0) {
                // The first column in a block joins the preceding tip below
                // the control row and retains the root's higher arrows.
                const lower = columns[tip].arrows.slice(0, root.row);
                arrows = lower.map(p => translate(p, block * width));
                arrows.push(...original.arrows.slice(root.row));
            } else {
                arrows = original.arrows.map(p => translate(p, (block + 1) * width));
            }
            expanded.push(withTop(expanded, arrows, original.values.at(-1), maxHeight));
        }
    }
    return expanded;
}

const ordinary = 0, contour = 1, reference = 2;

// Within a column, rows accessible along legs from the root top and staying
// above its floor form an interval. Its upper endpoint is obtained in a
// single left-to-right pass. In each row, propagate the reference/contour
// marks along the corresponding chains of horizontal ancestors.
function contourMarks(columns, base) {
    const floor = columns[base].arrows.length;
    const reach = Array(columns.length).fill(-1);
    const marks = columns.map(col => Array(col.arrows.length).fill(ordinary));
    reach[base] = floor;
    for (let c = base + 1; c < columns.length; c++) {
        for (let r = 0; r < columns[c].arrows.length; r++) {
            const p = columns[c].arrows[r];
            if (p < base) continue;
            if (r >= floor && r <= reach[p]) reach[c] = Math.max(reach[c], r + 1);
            if (p === base && r === floor) {
                marks[c][r] = reference;
            } else if (r === columns[p].arrows.length && reach[p] === r) {
                marks[c][r] = contour;
            } else {
                marks[c][r] = marks[p][r] ?? ordinary;
            }
        }
    }
    return marks;
}

function cutBelowUnit(columns, upper, base, budget) {
    const maxHeight = heightLimit(upper.length, budget);
    const width = columns.length - 1 - base;
    const marks = contourMarks(columns, base);
    const expanded = [];
    for (let d = 0; d < upper.length; d++) {
        let arrows;
        if (d < columns.length) {
            arrows = columns[d].arrows;
        } else {
            // Each block is a copy of the open-left interval (base,tip].
            const copy = Math.floor((d - base - 1) / width);
            const offset = copy * width;
            const c = d - offset;
            const seam = base + offset;
            const rise = expanded[seam].arrows.length - columns[base].arrows.length;
            if (rise < 0) throw new Error('copied contour falls below its floor');
            arrows = [];
            for (let r = 0; r < columns[c].arrows.length; r++) {
                const p = columns[c].arrows[r];
                const mark = marks[c][r];
                const destination = p < base && mark === ordinary ? p : p + offset;
                const level = mark === ordinary ? r : r + rise;
                if (level >= maxHeight) throw new RangeError('lifted contour exceeds the cell budget');
                if (mark === reference) {
                    for (let j = 0; j < rise; j++) arrows[r + j] = destination;
                }
                arrows[level] = destination;
            }
        }
        expanded.push(withTop(expanded, arrows, upper[d].values[0], maxHeight));
    }
    return expanded;
}

function expand(values, count) {
    if (!Number.isSafeInteger(count) || count < 0) throw new RangeError('invalid copy count');
    const word = naturalWord(values);
    const budget = {cells: 0};
    const {tower, root} = makeTower(word, budget);
    const before = {layers: view(tower), root};
    const last = word.length - 1;
    if (!root) {
        const result = word.slice(0, last);
        return {result, before, after: build(result), root, originalLastIndex: last, badPartLength: 0};
    }

    const width = last - root.column;
    if (count > (maxColumns - last) / width) throw new RangeError('expansion exceeds the column limit');
    const expanded = [];
    retain(expanded, cutAtUnit(tower[root.layer], root, count, budget), budget);
    for (let depth = root.layer; depth > 0; depth--) {
        const lower = cutBelowUnit(tower[depth - 1], expanded.at(-1), root.column, budget);
        retain(expanded, lower, budget);
    }
    expanded.reverse();
    finishTower(expanded, budget);
    const result = expanded[0].map(col => col.values[0]);
    return {result, before, after: {layers: view(expanded)}, root, originalLastIndex: last, badPartLength: width};
}

module.exports = {build, expand};
