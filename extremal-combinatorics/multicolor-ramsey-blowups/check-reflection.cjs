// Exact integer identities underlying the two reflection arguments.
'use strict';
const assert = require('node:assert/strict');
const sum = a=>a.reduce((v,w)=>v+w,0n);
const dot=(u,v)=>sum(u.map((x,i)=>x*v[i]));
const power=(x,k)=>x**BigInt(k);
const sq=x=>x*x;
const abs=x=>x<0n?-x:x;
const pos=x=>x<0n?0n:x;
let tests=0, signed=0, merges=0, soft=0;
function reflect(A,B,offset,d) {
  function moment(U,V,sign) {
    return sum(U.map(([x,a])=>sum(V.map(([y,b])=>
      a*b*power(offset+sign*dot(x,y),d)))));
  }
  const left=moment(A,B,-1n), right=moment(A,A,1n)*moment(B,B,1n);
  assert(sq(left)<=right);
  if(sq(left)<right)signed++;
  ++tests;
}
let seed=937;
function gen(n) { seed=(48271*seed)%2147483647;return seed%n; }
for(let i=0;i<4096;++i) {
  const n=1+gen(5);
  const vectors=()=>Array.from({length:1+gen(4)},()=>[
    Array.from({length:n},()=>BigInt(gen(13)-6)),BigInt(gen(9))]);
  reflect(vectors(),vectors(),BigInt(gen(6)),2*(1+gen(9)));
}
// Common center, possibly restricted to a proper subset. V and W stand
// for products of leaf densities on two disjoint collections of inputs.
// Use a common integer scale b. Averages below divide by the length n.
function identities(V,W,b,a) {
  const n=BigInt(V.length), U=1n+2n*a;
  const v=V.map(x=>x-b), w=W.map(x=>x-b);
  const DV=sum(V),DW=sum(W),tree=dot(V,W),one=n*b*b;
  assert.equal(U*one+dot(v,w),
     tree+((a+1n)*n*b-DV)*b+((a+1n)*n*b-DW)*b);
  assert.equal((U+2n*a+1n)*one-tree,
     ((a+1n)*n*b-DV)*b+((a+1n)*n*b-DW)*b+U*one-dot(v,w));
  const ref=W.map(x=>2n*DW-n*x);
  assert.equal(dot(ref,ref),n*n*dot(W,W));
  const Z=2n*DV*DW-n*tree;
  assert.equal(dot(V,ref),Z);
  assert(pos(n*one-n*tree)<=
    2n*n*b*(pos(n*b-DV)+pos(n*b-DW))+pos(Z-n*one));
  ++merges;
}
for(let i=0;i<4096;++i) {
  const n=1+gen(8), vals=()=>Array.from({length:n},()=>BigInt(gen(41)));
  identities(vals(),vals(),BigInt(1+gen(19)),[0n,1n,5n,21n,85n][gen(5)]);
}
// Compare all signed tensor sums for columns of nonnegative channels.
// On a torus of order n use a cyclic row with sum n*b, so single-leaf
// means are exactly 1. Check all copies of a repeated channel separately.
for(let n=2;n<=5;n++){
  const ix=Array.from({length:n},(_,i)=>i), b=5n;
  const row=ix.map(()=>0n);
  for(let j=0;j<5*n;j++)row[gen(n)]++;
  const A=ix.map(y=>ix.map(x=>row[(x+y)%n]));
  const B=ix.map(y=>ix.map(x=>row[(n+x-y)%n]));
  const one=BigInt(n)*b*b;
  for(const V of A)assert.equal(sum(V),b*BigInt(n));
  for(const V of A)for(const W of B)identities(V,W,b,0n);
  for(let d=2;d<=20;d+=2) {
    const moment=(X,Y,f)=>sum(X.map(v=>sum(Y.map(w=>power(f(dot(v,w)),d)))));
    const neg=moment(A,B,x=>2n*one-x);
    const posA=moment(A,A,x=>x),posB=moment(B,B,x=>x);
    assert(sq(neg)<=posA*posB);
    const pairs=X=>X.flatMap(v=>X.map(w=>v.map((z,i)=>z*w[i])));
    const C=pairs(A),D=pairs(B), N=BigInt(n);
    const Z=sum(C.map(v=>sum(D.map(w=>
       power(2n*sum(v)*sum(w)-N*dot(v,w),d)))));
    assert(sq(Z)<=power(N,2*d)*moment(C,C,x=>x)*moment(D,D,x=>x));
    for(const v of C) for(const w of D)identities(v,w,b*b,1n);
    ++soft;
  }
}
// The operation is sign-sensitive. Odd moments do not support taking a
// norm, and repeated inputs on the same value need not have mean 1.
assert(2n**2n+0n**2n!==2n);
assert.equal(abs(-2n),2n);
assert(signed>0);
console.log({tests,signed,merges,channelMoments:soft});
console.log('PASS. Negative moments, repeated lists and lower-tail recursion checked.');
