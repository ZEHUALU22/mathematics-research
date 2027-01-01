'use strict';
// Section 7. Check finite resources and the algebra of the two final lifts.
// All prime tables and all integer comparisons are computed here.
const assert=require('node:assert/strict');
const limit=10**6, isPrime=new Uint8Array(limit+1).fill(1,2);
for(let i=2;i*i<=limit;i++) if(isPrime[i])
  for(let j=i*i;j<=limit;j+=i) isPrime[j]=0;
const twinPairs=[];
for(let i=107;i+2<=limit;i+=2) if(isPrime[i]&&isPrime[i+2])
  twinPairs.push([i,i+2]);
const prod=L=>L.reduce((v,p)=>v*BigInt(p),1n);
const A=[3,11,17,23,53,61,67,71,73,79,...twinPairs.slice(0,84).flat()];
const B=[5,7,13,19,29,31,37,41,43,47,59];
let a=prod(A),b=prod(B);
for(let p=107;b<a;p+=2) if(isPrime[p]&&!A.includes(p)){B.push(p);b*=BigInt(p)}
if(b%4n!==1n){B.push(103);b*=103n}
const old=A.concat(B),Q=old.filter(p=>p!==3);
assert(a%4n===1n&&b%4n===1n);
assert.equal(Q.length,365);
assert.equal(Math.max(...old),3469);
const pairs=twinPairs.filter(x=>x[0]>3469);
assert.equal(pairs.length,8076);
const used=pairs.slice(0,6570),P=used.flat(),all=old.concat(P);
assert.deepEqual(used.at(-1),[785501,785503]);
assert(all.every(x=>isPrime[x]&&x%2===1));
assert(!all.includes(83));
assert.equal(new Set(all).size,all.length);
assert.equal(all.filter(x=>x%4===3).length%2,0);
assert(P.every(p=>64n*BigInt(p)**2n<2n**53n));
assert(prod(P.slice(0,10).map(p=>p-1))>2n**100n);
const L=2n**52n,upper=L*(1n+Q.reduce((v,p)=>v+BigInt(p-1),0n));
assert(upper<2n**74n&&L+2n<=2n**53n);
assert(8n*(4n**27n-1n)>=L);
assert((1n<<53n)*(1n<<200n)>10n**12n*(L+upper));
console.log('old primes',old.length,'eligible pairs',pairs.length,'used',used.length,'last',used.at(-1));
// Expand F in each triple. In a term the selected variables determine
// the triple, so a product's support determines the entire set of triples.
const C=used.length/3;
assert.equal(C,6*Q.length);
for(let r=0;r<C;r++){
  const x=used.slice(3*r,3*r+3).flat().map(p=>BigInt(p-1));
  const monomials=new Set(),der=Array(6).fill(0n);
  let value=0n;
  for(const forms of [[0,1],[1,2],[0,2],[0,1,2]]){
    for(let z=0;z<(1<<forms.length);z++){
      const vars=forms.map((i,j)=>2*i+((z>>j)&1));
      const mult=prod(vars.map(i=>i%2?1:-1))*(forms.length===3?-1n:1n);
      const term=mult*prod(vars.map(i=>x[i]));
      value+=term;
      for(const i of vars)der[i]+=term/x[i];
      monomials.add(vars.join(','));
    }
  }
  assert.equal(monomials.size,20);assert.equal(value,4n);
  assert(der.every(t=>t===0n));
}
const supports=new Set();
for(let k=1;k<=27;k++)for(let j=0;j<Q.length;j++)for(let u=0;u<6;u++){
  const start=6*j+u;
  const key=Array.from({length:k},(_,r)=>(start+r)%C).sort((a,b)=>a-b).join(',');
  assert(!supports.has(key));supports.add(key);
}
assert.equal(supports.size,27*6*365);
for(const e of [-1,0,1])for(const j of [0,2,6]){
  const s=e+2*j;
  assert((2*e-s-e+2*j)%8===0);
  assert([0,2,6].includes((8-j)%8));
}
console.log('triples',C,'disjoint product supports',supports.size);
// A small algebra test only. The primes here do not use the large starting modulus.
// Check the congruences and substitutions, without asserting sign realizability.
const qs=[3n,5n,7n,11n,13n,19n,29n],d=prod(qs),l=17n;
assert(d%4n===1n&&!qs.includes(l));
function prime(p){for(let j=2n;j*j<=p;j++)if(p%j===0n)return false;return p>=2n}
const floorSqrt=n=>{let x=n,y=(x+1n)/2n;while(y<x){x=y;y=(y+n/y)/2n}return x};
const N=d*d,z=floorSqrt(l*(l-1n)*N);
let p=z-z%8n+1n;while(p<=z||!prime(p))p+=8n;
const modulus=8n*(p-1n);
function centered(t){const r=(t%modulus+modulus)%modulus;return r*2n>modulus?r-modulus:r}
const v=centered(-(2n*l-1n)*N),w=(p-1n)**2n-l*(l-1n)*N-(l-1n)*v;
const S=(p,a,b,c)=>p*(p-1n)*a+(p-1n)*b+c;
const J=(p,a,b)=>(2n*p-1n)*a+b;
assert((v+1n)%8n===0n&&w%8n===0n);
const s2=S(l,N,v,w);
assert(s2===(p-1n)**2n);
assert(S(p,1n,1n-2n*p,s2)===0n&&J(p,1n,1n-2n*p)===0n);
const moments=[J(l,N,v)];
for(const q of qs){
  const u=centered(-l*(l-1n)*2n*N/q);
  assert(u%8n===0n);
  moments.push(S(l,2n*N/q,0n,u));
}
for(const t of moments){
  assert(t%modulus===0n);
  assert(S(p,0n,-t/(p-1n),t)===0n);
}
console.log('nested arithmetic example',{d,l,p,v,w},'moments',moments.length);
console.log('PASS');
