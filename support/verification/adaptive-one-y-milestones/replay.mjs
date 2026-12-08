// Literal blank-tape replay. One transition is one iteration of the inner loop.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { gunzipSync } from 'node:zlib';

const args = process.argv.slice(2);
if (args.length > 1 || (args.length && args[0] !== '--long')) {
    throw Error('Usage: node replay.mjs [--long]');
}
const long = args.length > 0;
function load(name) {
    return gunzipSync(readFileSync(new URL(name, import.meta.url)));
}
function hash(bytes) {
    return createHash('sha256').update(bytes).digest('hex');
}

function binaryFields(height) {
    const stride = 2 * height + 8;
    const fields = [];
    for (let j = height; j >= 1; --j) {
        fields.push(...Array(stride - j).fill(3), ...Array(j).fill(stride + 4));
    }
    return fields.concat(Array(stride + 1).fill(3));
}
function binaryOracle(index) {
    if (index === 1) return '0' + '1'.repeat(412) + '00';
    const height = index === 0 ? 2 : 200;
    const width = 2 * height + 12;
    let fields = binaryFields(height);
    let gap = 2;
    if (index === 3) {
        // Erase the initial 208 nulls and perform the first positive cut.
        const nulls = 208;
        assert(fields.slice(0, nulls).every(v => v === 3));
        const span = fields[nulls] - 4;
        const tail = fields.slice(nulls + 1);
        const copy = tail.slice(1, span).map((v, i) =>
            v + (v >= width / 2 + span - 3 - i ? span : 0));
        fields = copy.concat(tail);
        gap += 4 * nulls;
    }
    return fields.map(v => '1'.repeat(v)).join('0') + '0'.repeat(gap) +
        '1'.repeat(width) + '00' + (height === 2 ? '1' : '');
}

function run(name, alphabet, arms, checkpoints) {
    const origin = long ? 9_000_000 : 8192;
    const tape = new Uint8Array(origin + 8192);
    const transitions = arms.map(([write, move, dest]) => ((dest + 1) << 3) | (write << 1) | (move === 1));
    const table = Uint16Array.from(transitions);
    let head = origin, state = 0, step = 0;
    for (const [index, [goal, expectedState, expectedHead, fingerprint]] of checkpoints.entries()) {
        if (index >= 2 && !long) break;
        for (; step < goal; ++step) {
            if (head < 0 || head >= tape.length || state < 0) throw Error('Tape bound or early halt');
            const arm = table[state * alphabet + tape[head]];
            tape[head] = (arm >> 1) & 3;
            head += (arm & 1) * 2 - 1;
            state = (arm >> 3) - 1;
        }
        assert.equal(head - origin, expectedHead);
        assert.equal(state, expectedState);
        if (alphabet === 2) {
            const expected = binaryOracle(index);
            for (let pos = 0; pos < tape.length; ++pos) {
                const symbol = pos >= head && pos < head + expected.length ?
                    expected.charCodeAt(pos - head) - 48 : 0;
                if (symbol !== tape[pos]) throw Error('Binary tape mismatch at ' + (pos - origin));
            }
        } else {
            const nonzero = [];
            for (let pos = 0; pos < tape.length; ++pos) {
                if (tape[pos]) nonzero.push([pos - origin, tape[pos]]);
            }
            assert.equal(hash(JSON.stringify(nonzero)), fingerprint);
        }
        console.log(name, goal, 'moves, state', state, 'head', expectedHead, 'whole tape verified');
    }
}

const binary = load('trimmed-binary.bin.gz');
assert.equal(hash(binary), 'a21073df30561057b3977fc9c866faa9cff774785111b18b86bb5552e66277cc');
const binaryArms = [];
for (let i = 0; i < binary.length; i += 4) {
    const arm = binary.readUInt32LE(i);
    binaryArms.push([(arm >> 1) & 1, (arm & 1) * 2 - 1, (arm >> 2) - 1]);
}
run('binary', 2, binaryArms, [
    [8496, 17, -206], [185683, 16, -415],
    [15050240919, 17, -8549351], [36390421382, 17, -8631548],
]);
const rows = JSON.parse(load('west4-sat.json.gz')).rows;
assert.equal(hash(JSON.stringify(rows)), '82429a55453240b424b0dff66e41e08da7f3be8abfc998bc4f11538c048aee08');
run('four', 4, rows.flat(), [
    [2439, 61, -77, '1fc71bac118ef423ef524977d1667e2720b13758d4cb79137fc09c1bcafc991f'],
    [25735, 62, -9, '1ece2dba68167818da59736c93a1c752e791eb2bd6da05e16971d0e06fc43b77'],
    [20136983869, 61, -205951, '213a94e2c4a901ecf375713572d93542d4272e949700281718159f1acc892cdb'],
    [20281186344, 61, -212156, '6bf9a14e13d4b9cb06bdab30fd7bf2094f173c23039be40c25a12e5635257b5d'],
]);
