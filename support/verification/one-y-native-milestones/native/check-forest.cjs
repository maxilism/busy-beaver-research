'use strict';
const assert = require('node:assert/strict');
const {build, expand} = require('../one-y.cjs');
const E = (w,k) => expand(w,k).result;
const shifted = w => w.map(x => x+2n);
const rep = (w,r) => Array.from({length:r}, () => w).flat();
const T = k => Array.from({length:k+1}, (_,i) => 1n << BigInt(i));
const P0 = [1n,2n], M0 = [2n,5n], part = [3n,4n,7n];
const native = P0.concat(M0,part,[4n]);
const contexts = [
    [P0,M0],
    [[1n,2n,2n,5n],M0.concat(part)],
    [[1n,7n,2n,3n],[2n,3n,3n,4n]],
    [[1n,4n,2n,5n,3n],[2n]],
    [[1n,3n,2n,5n,2n,5n],[2n,9n,6n,3n,8n]]
];
let ordinary=0, bare=0, originalColumns=0, splitPrefixes=0, openings=0;
const todo=[], seen=new Set();
function enqueue(w,depth) {
    if (!w.length || w.length>22 || depth>5 || seen.has(String(w))) return;
    seen.add(String(w)); todo.push([w,depth]);
}
for(let i=0;i<=6;i++) enqueue(T(i),0);
for(let ix=0;ix<todo.length;ix++) {
    const [w,depth]=todo[ix], original=build(w).layers[0];
    for(const [P,M] of contexts) {
        const lead=P.concat(M), start=lead.concat(shifted(w));
        const layer=build(start).layers[0], offset=lead.length;
        for(let i=0;i<w.length;i++){
            const d=offset+i;
            const height=original.heights[i];
            assert.equal(layer.heights[d], height || 1);
            if(!height) {
                assert.equal(layer.parents[0][d],P.length);
                assert.equal(layer.rows[1][d],1n);
            }
            assert.equal(layer.rows[0][d],2n+original.rows[0][i]);
            for(let r=0;r<height;r++) assert.equal(layer.parents[r][d],original.parents[r][i]+offset);
            for(let r=1;r<=height;r++) assert.equal(layer.rows[r][d],original.rows[r][i]);
            originalColumns++;
        }
        for(let k=0;k<=3;k++){
            const target=E(start,k);
            const next=E(w,k);
            if(w.at(-1)===1n){
                const C=M.concat(shifted(next));
                assert.deepEqual(target,P.concat(rep(C,k+1)));
                if(k>0){
                    const paid=P.concat(C,M);
                    assert.deepEqual(target.slice(0,paid.length),paid);
                    splitPrefixes++;
                }
                bare++;
            } else {
                assert.deepEqual(target,lead.concat(shifted(next)));
                ordinary++;
            }
            enqueue(next,depth+1);
        }
    }
}
for(const [P,M] of contexts) for(let k=0;k<=12;k++){
    const lead=P.concat(M), got=expand(lead.concat(part),k);
    const c=lead.length+1;
    assert.deepEqual(got.root,{column:c,row:0,layer:1});
    assert.deepEqual(got.result,lead.concat(shifted(T(k+1))));
    const layer=got.after.layers[0];
    for(let b=0;b<=k;b++){
        assert.equal(layer.heights[c+b],b+1);
        for(let r=0;r<b+1;r++) assert.equal(layer.parents[r][c+b],c+b-1);
        for(let r=1;r<=b+1;r++) assert.equal(layer.rows[r][c+b],1n << BigInt(b+1-r));
        assert.equal(layer.rows[0][c+b],(1n << BigInt(b+1))+2n);
    }
    openings++;
}
let topStarts=0, budgets=0;
for(let n=0;n<=23;n++){
    const paid=P0.concat(M0,rep(part,n));
    let w=E(native,n);
    assert.deepEqual(w,paid.concat(part));
    w=E(w,n+1);
    assert.deepEqual(w,paid.concat(shifted(T(n+2))));
    topStarts++;
    w=E(w,n+2);
    assert.deepEqual(w.slice(0,paid.length),paid);
    assert.ok(n+3+w.length-paid.length>=2*n+6);
    budgets++;
}
console.log(JSON.stringify({forests:seen.size,contexts:contexts.length,originalColumns,ordinary,bare,
    splitPrefixes,openings,topStarts,budgets},null,2));
