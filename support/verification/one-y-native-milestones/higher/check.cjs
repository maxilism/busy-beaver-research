'use strict';

const assert = require('node:assert/strict');
const {expand} = require('../one-y.cjs');
const cut = (word, k) => expand(word, k).result;
const copies = (data, count) => Array.from({length: count}, () => data).flat(1);
const header = [1n, 3n];

// A hereditary CNF is a weakly decreasing list of its exponents, themselves CNFs.
function compare(a, b) {
    for (let i = 0; i < Math.min(a.length, b.length); i++) {
        const order = compare(a[i], b[i]);
        if (order) return order;
    }
    return a.length - b.length;
}

const isSuccessor = a => a.length !== 0 && a.at(-1).length === 0;

function fundamental(a, k) {
    assert.ok(a.length && !isSuccessor(a));
    const exponent = a.at(-1);
    const prefix = a.slice(0, -1);
    if (isSuccessor(exponent)) {
        return prefix.concat(Array(k + 1).fill(exponent.slice(0, -1)));
    }
    return prefix.concat([fundamental(exponent, k)]);
}

function depths(a, level = 2n) {
    return a.flatMap(exponent => [level, ...depths(exponent, level + 1n)]);
}

const word = a => header.concat(depths(a));

function allThrough(nodes) {
    const bySize = [[[]]];
    for (let n = 1; n <= nodes; n++) {
        const list = [];
        for (let m = 0; m < n; m++) {
            for (const first of bySize[m]) {
                for (const tail of bySize[n-m-1]) {
                    if (!tail.length || compare(first, tail[0]) >= 0) list.push([first, ...tail]);
                }
            }
        }
        bySize.push(list);
    }
    return bySize.flat(1);
}

const forms = allThrough(9);
let successors = 0, limits = 0, prefixChecks = 0;
for (const a of forms) {
    if (!a.length) continue;
    for (let k = 0; k <= 4; k++) {
        const expected = isSuccessor(a) ? copies(word(a.slice(0, -1)), k + 1) : word(fundamental(a, k));
        assert.deepEqual(cut(word(a), k), expected);
        if (isSuccessor(a)) { successors++; continue; }
        limits++;
        assert.ok(compare(fundamental(a, k), a) < 0);
        if (k) {
            const previous = word(fundamental(a, k - 1));
            assert.deepEqual(expected.slice(0, previous.length), previous);
            prefixChecks++;
        }
    }
}

const tower = n => n === 0 ? [[]] : [tower(n-1)];  // T_0 = 1.
let selectors = 0, warmups = 0;
for (const [seed, shift] of [[[1n, 3n, 2n, 4n], 0], [[1n, 3n, 2n, 3n, 5n], 1]]) {
    for (let n = 0; n <= 24; n++) {
        const layer = tower(n + shift), chain = cut(seed, n);
        assert.deepEqual(chain, word(layer));
        selectors++;
        if (!n) continue;
        const target = word(fundamental(layer, n));
        const second = cut(chain, n+1);
        assert.deepEqual(second, target.concat([target.at(-1)]));
        const third = cut(second, n+2);
        assert.deepEqual(third.slice(0, target.length), target);
        assert.ok(third.length - target.length >= 2*(n+2));
        assert.ok(n+3 + third.length-target.length >= 2*n+6);
        warmups++;
    }
}

const base = r => header.concat(copies([2n, 4n], r));
const outer = [1n, 3n, 2n, 4n, 3n];
let rebases = 0, rebasedCuts = 0, outerStarts = 0, outerWarmups = 0, shiftedWarmups = 0;
for (let r = 0; r <= 4; r++) {
    for (const k of [0, 1, 2, 3, 7, 16]) {
        const got = expand(base(r+1), k);
        assert.deepEqual(got.root, {column:base(r).length, row:1, layer:0});
        assert.deepEqual(got.result, base(r).concat(depths(tower(k))));
        rebases++;
    }
    for (const a of allThrough(6)) {
        if (!a.length) continue;
        const w = tree => base(r).concat(depths(tree));
        for (let k = 0; k <= 3; k++) {
            assert.deepEqual(cut(w(a), k), isSuccessor(a) ? copies(w(a.slice(0, -1)), k+1)
                : w(fundamental(a, k)));
            rebasedCuts++;
        }
    }
}
for (let n = 0; n <= 24; n++) {
    const first = cut(outer, n);
    assert.deepEqual(first, base(n+1));
    const chain = cut(first, n+1);
    assert.deepEqual(chain, base(n).concat(depths(tower(n+1))));
    outerStarts++;
    if (!n) continue;
    for (const [prefix, actual, shifted] of [
        [base(n), chain, false],
        [header, cut([1n, 3n, 2n, 4n], n+1), true]
    ]) {
        const target = prefix.concat(depths(fundamental(tower(n+1), n)));
        const surplus = cut(actual, n+2);
        assert.deepEqual(surplus, target.concat([target.at(-1), target.at(-1)]));
        const after = cut(surplus, n+3);
        assert.deepEqual(after.slice(0, target.length), target);
        assert.ok(after.length-target.length >= 1+2*(n+3));
        assert.ok(n+4+after.length-target.length >= 2*n+6);
        if (shifted) shiftedWarmups++;
        else outerWarmups++;
    }
}

console.log(JSON.stringify({nonemptyCanonicalForms:forms.length-1,
    successors, limits, prefixChecks, selectors, warmups, rebases, rebasedCuts,
    outerStarts, outerWarmups, shiftedWarmups}, null, 2));
