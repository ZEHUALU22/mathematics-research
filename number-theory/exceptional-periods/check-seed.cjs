'use strict';
// An explicit, fixed starting point. Only integer arithmetic is used for the checks.
const assert=require('node:assert/strict');
const product=x=>x.reduce((a,b)=>a*b,1n);
const U=[3,11,17,23,53,61,67,71,73,79].map(BigInt);
const V=[5,7,13,19,29,31,37,41,43,47,59].map(BigInt);
const c=1200n;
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
function certificate(list,total,expected) {
 const a=list.slice().sort((x,y)=>x<y?-1:x>y?1:0);
 let S=0n,Z=1n,j=0;
 while(S<12000n){const w=a[j++]; S+=w; Z|=Z<<w;}
 const initial=S;
 for(let i=c;i<=S-c;i+=2n)assert((Z>>i)&1n);
 let slack=S;
 for(let i=j;i<a.length;i++){
   const r=S-2n*c+2n-a[i];assert(r>=0n); if(r<slack)slack=r;
   S+=a[i];
 }
 assert.equal(total,S);
 const result=[a.length,j,Number(initial),Number(slack)];
 assert.deepEqual(result,expected);
 console.log('interval',result);
}
for(const [pp,F,H] of [
 [U,[1023,36,12524,8982],[58025,22,13790,8972]],
 [V,[2047,47,12300,9074],[175099,22,12450,8876]]]){
 const [f,h]=weights(pp),M=product(pp);
 certificate(f,M-1n,F);certificate(h,M*M-M,H);
 if(pp===U) certificate(f.filter(x=>x!==2n),M-3n,[1022,35,12522,8980]);
}
function prime(p){
 if(p<2)return false;
 for(let a=2;a*a<=p;a++)if(p%a===0)return false;
 return true;
}
const groups=28, pairs=[],P=[];
for(let p=107;pairs.length<3*groups;p+=2){
  if(prime(p)&&prime(p+2)){
   pairs.push([p,p+2]); P.push(p,p+2);
  }
}
console.log('pairs',pairs.length,pairs[0],pairs.at(-1));
assert.equal(P.length,new Set(P).size);
const m=product(P.map(BigInt)),A=product(U)*m;
const left=A%4n===1n?A:A*83n;
if(A!==left) P.push(83);
let right=product(V),extra=[];
for(let p=107;right<left;p+=2)if(prime(p)&&!P.includes(p)){
  extra.push(p);right*=BigInt(p);
}
if(right%4n!==1n){extra.push(103);right*=103n}
assert(left%4n===1n&&right%4n===1n);
assert(left*left-left>=right+2401n&&right*right-right>=left+2401n);
const pool=[...P,...extra];
const hi=Math.max(...pool);
assert(BigInt(hi)*2400n<=product(U)&&BigInt(hi)*2400n<=product(V));
const support=[...U,...V,...pool.map(BigInt)];
assert(support.every(p=>prime(Number(p))));
assert.equal(new Set(support).size,support.length);
console.log('A,B digits',String(left).length,String(right).length,'supplementary primes',P.length,extra.length,'maximum',hi);
console.log('S and J step',8n,'radius per family',8n*(4n**BigInt(groups-1)-1n));
assert(A===left && String(left).length===534 && String(right).length===536);
assert.equal(hi,3469);
assert.deepEqual(pairs.at(-1),[3467,3469]);
// The squarefree root AB allows only the indices 3 and 9 at the anchor.
const D=(left*right)**2n;
assert(D%9n===0n&&D%27n!==0n);
for(const [j,indices,target] of [[0,[],[0,0]],[2,[1],[4,2]],[6,[2],[-12,-10]]]){
 let u=0,v=0;
 for(let k of indices){
   assert(D%(3n**BigInt(k))===0n);
   const twice=k===1?2:-2;
   u+=twice*2*3**(k-1);
   v+=twice*(k===1?1:(2*k+1)*3**(k-2));
 }
 assert.deepEqual([u,v],target);
 assert((v-j)%8===0 && (u-2*v)%8===0);
}
assert.equal((4-0)%8,4); // With all other moments zero, (2.5) forbids j=4 mod 8.
for(let k=1;k<=27;k++){
 const I=Array.from({length:6},(_,j)=>Array.from({length:k},(_,t)=>(j+t)%28).sort((a,b)=>a-b).join(','));
 assert(new Set(I).size===6);
}
console.log('PASS');
