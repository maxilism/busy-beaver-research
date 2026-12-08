'use strict';

const assert = require('node:assert/strict');
const {expand} = require('../one-y.cjs');

const pair = [2n, 4n];
const head = [1n, 3n];
const repeat = (word, k) => Array.from({length: k}, () => word).flat();
const block = r => head.concat(repeat(pair, r));
const inc = k => Array.from({length: k + 1}, (_, i) => BigInt(2 + i));
let ramps = 0, bridges = 0, isolated = 0, clocked = 0;

// Check the row and parent geometry itself, including an active guard with several 2s.
const guards = [head, [1n], [1n, 2n, 2n, 5n], [1n, 4n, 2n, 3n, 4n], block(4)];
for (const guard of guards) {
    for (let m = 2; m <= 7; m++) {
        const source = guard.concat(inc(m - 2), BigInt(m + 2));
        const c = source.length - 2;
        for (let k = 0; k <= 8; k++) {
            const d = expand(source, k);
            assert.deepEqual(d.root, {layer: 0, row: 1, column: c});
            assert.deepEqual(d.result, guard.concat(inc(m - 2 + k)));
            const layer = d.after.layers[0];
            for (let j = c + 1; j < d.result.length; j++) {
                assert.equal(layer.rows[1][j], 1n);
                assert.equal(layer.parents[0][j], j - 1);
            }
            ramps++;
        }
    }
}

// Both clones of the selector lemma use protected prefixes, even across repeated guards.
for (let r = 0; r <= 4; r++) {
    const guard = block(r);
    for (let x = 0; x <= 9; x++) {
        const t = 2*x + 6;
        const exact = guard.concat(inc(x + 1));
        const longer = expand(guard.concat(pair), t).result;
        assert.deepEqual(longer.slice(0, exact.length), exact);
        bridges++;
    }
    for (const suffix of [[2n], [2n, 3n, 3n], [2n, 3n, 4n, 3n], [2n, 4n, 3n]]) {
        const active = guard.concat(suffix), earlier = [1n, 6n, 2n, 5n];
        for (const k of [0, 1, 3]) {
            const expected = earlier.concat(expand(active, k).result);
            assert.deepEqual(expand(earlier.concat(active), k).result, expected);
            isolated++;
        }
    }
}

const Z = head.concat(pair, 3n);
for (let n = 0; n <= 16; n++) {
    const one = expand(Z, n).result;
    assert.deepEqual(one, block(n + 1));
    if (!n) continue;
    const target = block(n).concat(inc(n));
    const two = expand(one, n + 1).result;
    assert.deepEqual(two, target.concat(BigInt(n + 3)));
    const three = expand(two, n + 2).result;
    assert.deepEqual(three, target.concat(repeat([BigInt(n + 2)], n + 2)));
    const four = expand(three, n + 3).result;
    assert.deepEqual(four.slice(0, target.length), target);
    assert.ok(four.length - target.length >= (n + 1) + (n + 3));
    assert.ok(n + 4 + four.length - target.length >= 2*n + 6);
    const formalTarget = block(n).concat(inc(n - 1), repeat([BigInt(n + 2)], n + 1));
    assert.deepEqual(three, formalTarget.concat([BigInt(n + 2), BigInt(n + 2)]));
    assert.deepEqual(four.slice(0, formalTarget.length + 1), formalTarget.concat(BigInt(n + 2)));
    assert.ok(four.length - formalTarget.length >= 1 + 2*(n + 3));
    clocked++;
}
console.log({ramps, bridges, isolated, firstCutsOfZ: 17, sameInputBuffers: clocked});
