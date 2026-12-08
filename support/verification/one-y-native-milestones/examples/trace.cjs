'use strict';

// Show a bounded prefix of the fixed six-entry run using the local full-block evaluator.
const {expand} = require('../one-y.cjs');

function natural(input, label) {
    if (!/^\d+$/.test(input) || !Number.isSafeInteger(Number(input))) {
        throw new Error(label + ' must be a nonnegative safe integer');
    }
    return Number(input);
}

const clock = natural(process.argv[2] ?? '1', 'starting clock');
const moves = natural(process.argv[3] ?? '2', 'move count');
if (!Number.isSafeInteger(clock + moves)) throw new Error('ending clock is too large for the evaluator');
let word = [1n, 2n, 2n, 5n, 3n, 5n];
for (let i = 0; i <= moves; i++) {
    const k = clock + i;
    console.log(`clock ${k}   (${word.join(',')})`);
    if (i === moves || !word.length) break;
    word = expand(word, k).result;
}
