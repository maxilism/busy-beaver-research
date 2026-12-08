'use strict';
const assert = require('node:assert/strict');
const {expand, build} = require('../one-y.cjs');
const E = (w, k) => expand(w, k).result;
const h = (p, w) => w.flatMap(x => x === 1n ? p : [x]);
const triangle = n => Array.from({length:n+1}, (_, i) => 1n << BigInt(i));
const header = r => [1n, 3n, ...Array.from({length:r}, () => [2n, 5n]).flat()];
const D = p => p.concat([2n, 5n]);

const allHeaders = [[1n]];
for (let i=0; i<allHeaders.length; i++) {
    if (allHeaders[i].length >= 4) break;
    for (let d=2n; d<=5n; d++) allHeaders.push(allHeaders[i].concat(d));
}
allHeaders.push(header(2), header(3), [1n,3n,5n,12n,8n,21n]);
let openings=0, seamCells=0, positive=0, bare=0, layouts=0;
for (const p of allHeaders) {
    for (const k of [0,1,2,3,7,11]) {
        const cut = expand(D(p), k);
        assert.deepEqual(cut.root, {column:p.length, row:0, layer:1});
        assert.deepEqual(cut.result, h(p, triangle(k+1)));
        const {heights, rows, parents} = cut.after.layers[0];
        for (let b=0; b<=k; b++) {
            const c=p.length+b;
            assert.equal(heights[c], b+1);
            for (let r=0; r<=b+1; r++) {
                assert.equal(rows[r][c], 1n << BigInt(b+1-r));
                if (r<b+1) assert.equal(parents[r][c], b ? c-1 : 0);
                seamCells++;
            }
        }
        openings++;
    }
}

const samples = [header(0), header(1), header(2), [1n,2n], [1n,4n,3n,8n], [1n,4n,11n,21n]];
const seen = new Set();
const queue = [];
function enqueue(w, depth) {
    if (!w.length || w.length>20 || depth>4 || seen.has(String(w))) return;
    seen.add(String(w));
    queue.push([w, depth]);
}
for (let i=1; i<=6; i++) enqueue(triangle(i),0);
for (let i=0; i<queue.length; i++) {
    const [w, depth]=queue[i];
    const source=build(w).layers[0];
    for (const p of samples) {
        const target=build(h(p,w)).layers[0];
        const positions=[];
        let slot=0;
        for (const x of w) {positions.push(slot); slot+=x===1n ? p.length : 1;}
        for (const [c, d] of positions.entries()) {
            assert.equal(target.heights[d],source.heights[c]);
            for (let r=0; r<=source.heights[c]; r++) {
                assert.equal(target.rows[r][d],source.rows[r][c]);
                if (r<source.heights[c]) assert.equal(target.parents[r][d],positions[source.parents[r][c]]);
            }
            layouts++;
        }
        for (let k=0; k<=3; k++) {
            const next=E(w,k), actual=E(h(p,w),k);
            if(w.at(-1)===1n) {
                assert.deepEqual(actual,h(p,next).concat(E(p,k)));
                bare++;
            } else {
                assert.deepEqual(actual,h(p,next));
                positive++;
            }
            enqueue(next,depth+1);
        }
    }
}
let ordinaryStarts=0, prefixSelections=0;
const z=[1n,3n,2n,5n,3n];
for (let n=0; n<=30; n++) {
    assert.deepEqual(E(z,n),header(n+1));
    const tri=h(header(n),triangle(n+2));
    assert.deepEqual(E(header(n+1),n+1),tri);
    ordinaryStarts++;
    for (let r=0; r<=n+1; r++) {
        assert.deepEqual(header(n+1).slice(0,header(r).length),header(r));
        prefixSelections++;
    }
}
console.log(JSON.stringify({headers:allHeaders.length,openings,seamCells,sourceForests:seen.size,
    originalColumnLayouts:layouts,positiveCuts:positive,bareCuts:bare,ordinaryStarts,prefixSelections},null,2));
