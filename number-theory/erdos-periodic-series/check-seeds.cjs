'use strict';
// Finite initial cases for the counting theorem. Every multiset keeps repetitions.
const assert = require('node:assert/strict');
const c=1200n;
const first=[5,7,13,19,29,31,37,41,43,47,59].map(BigInt);
const second=[3,11,17,23,53,61,67,71,73,79].map(BigInt);
const expected=[
 [2047,47,12300,9074], [175099,22,12450,8876],
 [1023,36,12524,8982], [58025,22,13790,8972]
];
const product=a=>a.reduce((x,y)=>x*y,1n);
function weights(primes){
  const F=[],G=[];
  function extend(i,w,high){
    if(i===primes.length){
      if(high) G.push(w);
      else if(w!==1n) F.push(w);
      return;
    }
    const p=primes[i];
    extend(i+1,w,high);
    extend(i+1,w*(p-1n),high);
    extend(i+1,w*(p-1n)*p,true);
  }
  extend(0,1n,false);
  return [F,G];
}
function prove(a,total,row){
  a.sort((x,y)=>x<y?-1:x>y?1:0);
  assert(a.every(x=>x>0n && x%2n===0n));
  let P=1n,S=0n,j=0;
  const dp=[P],prefix=[S];
  while(S<12000n){
    const w=a[j++];
    P|=P<<w;
    S+=w;
    dp.push(P);prefix.push(S);
  }
  for(let i=c;i<=S-c;i+=2n) assert((P>>i)&1n);
  let slack=total;
  const start=S;
  for(let k=j;k<a.length;k++){
    const margin=S-2n*c+2n-a[k];
    assert(margin>=0n);
    if(margin<slack) slack=margin;
    S+=a[k];prefix.push(S);
  }
  assert.equal(S,total);
  const facts=[a.length,j,Number(start),Number(slack)];
  assert.deepEqual(facts,expected[row]);
  console.log(['F(A)','G(A)','F(B)','G(B)'][row],facts);
  // Recover a requested even subset sum by undoing the interval extensions.
  return target=>{
    assert(target%2n===0n && c<=target && target<=total-c);
    let sum=0n,t=target;
    for(let k=a.length;k>0;k--){
      const take=k>j?t>prefix[k-1]-c:!((dp[k-1]>>t)&1n);
      if(take){t-=a[k-1];sum+=a[k-1];}
      if(k>j) assert(t>=c && t<=prefix[k-1]-c);
      else assert(t>=0n && ((dp[k-1]>>t)&1n));
    }
    assert.equal(t,0n);
    assert.equal(sum,target);
    return sum;
  };
}
const A=product(first), B=product(second);
assert(A%4n===1n && B%4n===1n);
for(const [i,p,m,n] of [[0,first,A,B],[2,second,B,A]]){
  const [F,G]=weights(p);
  const f=prove(F,m-1n,i), g=prove(G,m*m-m,i+1);
  const h=f((m-1n)/2n);
  assert.equal(2n*h-(m-1n),0n);
  const W=m*m-m;
  assert(W>=n+2n*c+1n);
  const eps=(W-n-1n)%4n===0n?1n:-1n;
  const w=g((W-n-eps)/2n);
  assert.equal(2n*w-W+eps,-n);
  for(const t of [c,c+2n,W-c-2n,W-c]) g(t);
}
console.log('All four seed intervals and both signed totals passed.');
