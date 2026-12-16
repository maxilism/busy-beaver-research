'use strict';

// Independent tests of the two-copy prefix and the same-input radix runway.
const assert = require('node:assert/strict');
const {expand} = require('../one-y.cjs');
const repeat = (w, n) => Array.from({length: n}, () => w).flat();
const P = [1n,2n], M = [2n,5n], J = [3n,4n,7n];
const motif = n => M.concat(repeat(J, n));
const dyad = height => Array.from({length: height + 1}, (_, j) => 1n << BigInt(j));
const shift = w => w.map(n => n + 2n);

let copies = 0, commutations = 0, launches = 0, runways = 0;
const words = new Map();
function add(w) { if (w.length && w.length < 22) words.set(w.join(','), w); }
for (let k = 0; k <= 5; k++) add(dyad(k));
for (let level = 0; level < 4; level++) {
    for (const w of [...words.values()]) for (const k of [0,1,2]) add(expand(w,k).result);
}
for (const head of [P, [1n,7n,2n,6n], P.concat(motif(2), [3n,4n,6n])]) {
    for (const m of [M, motif(2), [2n,8n,3n,9n]]) {
        for (const w of words.values()) {
            for (const k of [0,1,3]) {
                const whole = head.concat(m, shift(w));
                const d = expand(whole, k);
                if (w.at(-1) === 1n) {
                    const c = m.concat(shift(w.slice(0,-1)));
                    assert.deepEqual(d.result, head.concat(repeat(c, k+1)));
                    if (k) {
                        const nextContext = head.concat(c, m);
                        assert.deepEqual(d.result.slice(0, nextContext.length), nextContext);
                    }
                    copies++;
                } else {
                    assert.deepEqual(d.result, head.concat(m, shift(expand(w, k).result)));
                    commutations++;
                }
            }
        }
        for (let k = 0; k <= 9; k++) {
            const d = expand(head.concat(m, J), k);
            assert.deepEqual(d.result, head.concat(m, shift(dyad(k+1))));
            launches++;
        }
    }
}
const opening = P.concat(M,J,[4n]);
for (let n = 0; n <= 16; n++) {
    const required = P.concat(motif(n));
    const one = expand(opening, n).result;
    assert.deepEqual(one, P.concat(motif(n+1)));
    const two = expand(one, n+1).result;
    assert.deepEqual(two, required.concat(shift(dyad(n+2))));
    const three = expand(two, n+2).result;
    assert.deepEqual(three.slice(0, required.length), required);
    assert.ok(three.length - required.length >= 2*n+4);
    assert.ok(n+3+three.length-required.length >= 2*n+6);
    runways++;
}
console.log({unitTopStates:words.size, copies, commutations, launches, runways});
