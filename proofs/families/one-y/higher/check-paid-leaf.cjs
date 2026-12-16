'use strict';

const assert = require('node:assert/strict');
const {expand} = require('../one-y.cjs');
const E = (word, k) => expand(word, k).result;
const h = word => word.flatMap(x => x === 1n ? [1n, 3n] : [x]);
const dyad = k => Array.from({length:k+1}, (_, i) => 1n << BigInt(i));
const candidate = [1n, 3n, 2n, 5n];
let opens = 0, nonleaf = 0, leaf = 0, prefixes = 0, completeLeafRuns = 0;
for (let k = 0; k <= 22; k++) {
    assert.deepEqual(E(candidate, k), h(dyad(k+1)));
    opens++;
}

const queue = [];
const seen = new Set();
function enqueue(w, depth) {
    if (!w.length || w.length > 22 || depth > 5 || seen.has(String(w))) return;
    seen.add(String(w));
    queue.push([w, depth]);
}
for (let k = 0; k <= 6; k++) enqueue(dyad(k), 0);
for (let i = 0; i < queue.length; i++) {
    const [w, depth] = queue[i];
    for (let k = 0; k <= 3; k++) {
        const next = E(w, k);
        const lifted = E(h(w), k);
        if (w.at(-1) === 1n) {
            assert.deepEqual(next, w.slice(0, -1));
            assert.deepEqual(lifted, h(next).concat(dyad(k)));
            leaf++;
        } else {
            assert.deepEqual(lifted, h(next));
            nonleaf++;
        }
        if (i % 9 === 0) {
            for (const p of [[1n], [1n, 2n, 1n], [1n, 2n, 4n]]) {
                assert.deepEqual(E(h(p.concat(w)), k), h(p).concat(lifted));
                prefixes++;
            }
        }
        enqueue(next, depth+1);
    }
}

for (const p of [[], [1n], [1n, 2n, 1n], [1n, 2n, 4n]]) {
    const target = h(p);
    for (const [start, expectedSteps] of [[0, 2], [1, 5]]) {
        let current = h(p.concat([1n]));
        for (let i = 0; i < expectedSteps; i++) {
            assert.notDeepEqual(current, target);
            current = E(current, start+i);
            assert.deepEqual(current.slice(0, target.length), target);
        }
        assert.deepEqual(current, target);
        completeLeafRuns++;
    }
}

// A legal 1-Y word outside the unit-top domain breaks unrestricted conjugacy.
assert.deepEqual(E(h([1n, 4n]), 2), [1n, 3n, 3n, 3n]);
assert.deepEqual(h(E([1n, 4n], 2)), [1n, 3n, 3n, 9n]);
console.log(JSON.stringify({opens, forestInputs:seen.size, nonleaf, leaf, prefixes, completeLeafRuns}, null, 2));
