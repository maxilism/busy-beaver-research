'use strict';
const assert = require('node:assert/strict');
const {expand} = require('../one-y.cjs');
const E = (w,k) => expand(w,k).result;
const shift = w => w.map(v => v + 2n);
const triangle = j => Array.from({length:j+1}, (_,i)=>1n<<BigInt(i));
const repeat = (w,k) => Array.from({length:k},()=>w).flat();
const P = [1n,2n], M = [2n,5n], J = [3n,4n,7n];
const pairs = [[P,M],[[1n,2n,5n,3n,8n],M.concat(J)],
    [[1n,2n,2n,5n,3n,4n,7n], [2n]],
    [[1n,8n,3n,2n,6n,3n], [2n,17n,3n,3n,6n]],
    [[1n], [2n,3n,5n,3n]], [P,M.concat(J,J,J)]];
function assertPrefix(prefix, word) { assert.deepEqual(word.slice(0,prefix.length),prefix); }
const counts={unitWords:0,positive:0,bare:0,selector:0,root:0,seamRows:0,nativeOpenings:0,warmups:0};
let level=Array.from({length:6},(_,j)=>triangle(j+1));
const seen=new Set();
for(let depth=0;depth<5;depth++) {
    const next=[];
    for(const w of level) {
        if(!w.length || w.length>22 || seen.has(String(w))) continue;
        seen.add(String(w)); counts.unitWords++;
        for(let k=0;k<=3;k++){
            const v=E(w,k); next.push(v);
            for (const [p,m] of pairs) {
                const full=p.concat(m,shift(w)), actual=E(full,k);
                if(w.at(-1)===1n) {
                    const c=m.concat(shift(w.slice(0,-1)));
                    assert.deepEqual(actual,p.concat(repeat(c,k+1)));
                    if(k) assertPrefix(p.concat(c,m),actual);
                    counts.bare++;
                } else {
                    assert.deepEqual(actual,p.concat(m,shift(v)));
                    counts.positive++;
                }
            }
        }
    }
    level=next;
}
for (const [p,m] of pairs) for(let k=0;k<=15;k++) {
    const expansion=expand(p.concat(m,J),k);
    assert.deepEqual(expansion.result,p.concat(m,shift(triangle(k+1))));
    assert.deepEqual(expansion.root,{column:p.length+m.length+1,row:0,layer:1});
    counts.selector++; counts.root++;
    const layer=expansion.after.layers[0];
    // Initial translated bare root has its own external edge. In each
    // following seam all higher parents are the immediately previous column.
    for(let j=1;j<=k+1;j++) {
        const i=p.length+m.length+j;
        assert.equal(layer.heights[i],j);
        assert.equal(layer.rows[0][i],(1n<<BigInt(j))+2n);
        for(let r=1;r<=j;r++){
            assert.equal(layer.rows[r][i],1n<<BigInt(j-r));
            assert.equal(layer.parents[r-1][i],i-1);
            counts.seamRows++;
        }
    }
}
const V=P.concat(M,J,4n);
for(let n=0;n<=26;n++){
    const target=P.concat(M,repeat(J,n));
    const a=E(V,n);
    assert.deepEqual(a,target.concat(J)); counts.nativeOpenings++;
    if(n===0)continue;
    const b=E(a,n+1),c=E(b,n+2);
    assert.deepEqual(b,target.concat(shift(triangle(n+2))));
    assertPrefix(target,c);
    assert.ok(c.length-target.length>=2*n+4);
    assert.ok(n+3+c.length-target.length>=2*n+6); counts.warmups++;
}
console.log(JSON.stringify(counts,null,2));
