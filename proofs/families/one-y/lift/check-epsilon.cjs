'use strict';
const assert = require('node:assert/strict');
const {expand} = require('../one-y.cjs');
const E = (w,k) => expand(w,k).result;
const rep = (word,k) => Array.from({length:k},()=>word).flat();
const base = [1n,2n];
const z = [1n,2n,2n,5n,3n,5n];

// Each term is a descending list of the exponents in its Cantor normal form.
const cmp = (a,b) => {
    for(let i=0;i<Math.min(a.length,b.length);i++){
        const c = cmp(a[i],b[i]);
        if(c) return c;
    }
    return a.length-b.length;
};
const bySize = [[[]]];
for(let size=1;size<=7;size++){
    const xs=[];
    for(let m=0;m<size;m++) for(const head of bySize[m]) for(const tail of bySize[size-m-1]){
        if(!tail.length || cmp(head,tail[0])>=0) xs.push([head,...tail]);
    }
    bySize.push(xs);
}
const succ = a => a.length>0 && a.at(-1).length===0;
function fsTerm(a,k){
    assert.ok(a.length && !succ(a));
    const exponent=a.at(-1);
    const last=succ(exponent) ? Array(k+1).fill(exponent.slice(0,-1)) : [fsTerm(exponent,k)];
    return a.slice(0,-1).concat(last);
}
const code=(a,d=3n)=>a.flatMap(e=>[d,...code(e,d+1n)]);
const motif=a=>[2n,5n,...code(a)];
const T=n=>n ? [T(n-1)] : [[]];
let successors=0, limits=0, paidPrefix=0, selectors=0, warm=0, baseRuns=0;

for(const P of [base,base.concat(motif([])),[1n,3n,2n,5n,2n,4n]]){
    for(const a of bySize.flat()) {
        if(!a.length) continue;
        for(let k=0;k<=4;k++){
            const result=E(P.concat(motif(a)),k);
            if(succ(a)){
                const prior=motif(a.slice(0,-1));
                assert.deepEqual(result,P.concat(rep(prior,k+1)));
                const shorter=P.concat(rep(prior,Math.floor(k/2)+1));
                assert.deepEqual(result.slice(0,shorter.length),shorter);
                successors++;
            }else{
                assert.deepEqual(result,P.concat(motif(fsTerm(a,k))));
                const shorter=P.concat(motif(fsTerm(a,Math.floor(k/2))));
                assert.deepEqual(result.slice(0,shorter.length),shorter);
                limits++;
            }
            paidPrefix++;
        }
    }
}
for(let n=0;n<=30;n++){
    const first=E(z,n);
    assert.deepEqual(first,base.concat(motif(T(n))));
    selectors++;
    let w=base;
    let clock=n;
    while(w.length){w=E(w,clock++);}
    assert.equal(clock-n,n+2);
    baseRuns++;
    if(n===0) continue;
    const Q=base.concat(motif(fsTerm(T(n),n)));
    const second=E(first,n+1);
    assert.deepEqual(second,Q.concat(Q.at(-1)));
    const third=E(second,n+2);
    assert.deepEqual(third.slice(0,Q.length),Q);
    assert.ok(third.length-Q.length>=2*(n+2));
    assert.ok(n+3+third.length-Q.length>=2*n+6);
    warm++;
}
console.log(JSON.stringify({nonzeroCanonicalForms:bySize.flat().length-1,successors,limits,
    paidPrefix,selectors,warm,baseRuns},null,2));
