'use strict';
// Exact rational tests for the moment inverse, the translated layers,
// and the embedding of the old support. No external dependencies.
const assert=require('node:assert/strict');
const abs=x=>x<0n?-x:x;
function gcd(a,b) {a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
class R {
  constructor(a,b=1n) {
    const n=BigInt(a), d=BigInt(b);assert.notEqual(d,0n);
    const g=gcd(n,d)*(d<0n?-1n:1n);this.n=n/g;this.d=d/g;
  }
  plus(b) {b=r(b);return new R(this.n*b.d+this.d*b.n,this.d*b.d);}
  neg() {return new R(-this.n,this.d);}
  sub(b) {return this.plus(r(b).neg());}
  mul(b) {b=r(b);return new R(this.n*b.n,this.d*b.d);}
  div(b) {b=r(b);return new R(this.n*b.d,this.d*b.n);}
  pow(k) {return new R(this.n**BigInt(k),this.d**BigInt(k));}
}
const r=x=>x instanceof R?x:new R(x);
const sum=xs=>xs.reduce((s,a)=>s.plus(a),r(0));
const product=xs=>xs.reduce((s,a)=>s.mul(a),r(1));
const eq=(x,y)=>assert.deepEqual(r(x),r(y));
const add=(x,y)=>x.map((v,i)=>v.plus(y[i]));
const scale=(c,x)=>x.map(v=>r(c).mul(v));
const zero=n=>Array.from({length:n},()=>r(0));
const factorial=n=>n?BigInt(n)*factorial(n-1):1n;
function* compositions(total,parts) {
  if(parts===1) {yield [total];return;}
  for(let i=0;i<=total;i++)
    for(const a of compositions(total-i,parts-1)) yield [i,...a];
}
let positions=0,instances=0,translations=0;
for(const d of [3,8,10,13]) for(const nJ of [3,4]) {
  const J=[53,59,61,67].slice(0,nJ).map(x=>new R(1,x));
  // In addition to the first axis include a weight much smaller than any in J.
  const I=[new R(1,7),new R(1,11),new R(1,10n**72n+7n)];
  const W=J.concat(I), s=sum(J),eta=I[0];
  const v=W.map((w,i)=>w.mul(new R((i%2?-1:1)*(i+1),23)));
  const mass=new R(2-d,17),vI=v.slice(nJ);
  const m2=mass.sub(sum(vI));
  const vJ=J.map((w,k)=>v[k].sub(sum(vI).mul(d).mul(w).div(s)));
  const D1=m2.mul(d*(d+1)).sub(sum(vJ).mul(d));
  const t=J.map(w=>D1.mul(w).div(s));
  const raw=zero(1+W.length), translated=zero(raw.length);
  const T=([m,...V])=>scale(eta.pow(2),[m,...V.map((x,i)=>i===nJ?x.plus(m.mul(2)):x)]);
  const sets=new Set();
  function accumulate(index,coef) {
    const weight=product(index.map((k,i)=>W[i].pow(k)));
    const inc=scale(weight.mul(coef),[1,...index]);
    for(let j=0;j<inc.length;j++) raw[j]=raw[j].plus(inc[j]);
    const shifted=index.slice();shifted[nJ]+=2;
    const trans=scale(product(shifted.map((k,i)=>W[i].pow(k))).mul(coef),[1,...shifted]);
    assert.deepEqual(T(inc),trans);
    for(let j=0;j<trans.length;j++) translated[j]=translated[j].plus(trans[j]);
    for(let a=0;a<3;a++) {
      const copy=index.slice();copy[nJ]+=2*a;
      const key=copy.join(',');assert(!sets.has(key));sets.add(key);translations++;
    }
    positions++;
  }
  for(let j=0;j<I.length;j++) for(const u of compositions(d,nJ)) {
    const coef=vI[j].div(I[j]).mul(factorial(d)).div(s.pow(d))
      .div(product(u.map(factorial)));
    accumulate([...u,...I.map((_,i)=>Number(i===j))],coef);
  }
  for(const n of [d,d+1]) {
    const want=n===d?t:vJ.map((v,i)=>v.sub(t[i]));
    const B=J.map((w,k)=>want[k].mul(factorial(n)).div(w.mul(n).mul(s.pow(n-1))));
    const avg=sum(B.map((a,i)=>a.mul(J[i]))).div(s);
    const a=B.map(x=>x.sub(avg.mul(new R(n-1,n))));
    for(const u of compositions(n,nJ)) {
      const coef=sum(a.map((x,i)=>x.mul(u[i]))).div(product(u.map(factorial)));
      accumulate([...u,0,0,0],coef);
    }
  }
  assert.deepEqual(raw,[mass,...v]);assert.deepEqual(translated,T(raw));instances++;
}
let layers=0,cancellations=0;
for(const q of [3,5,41,101]) for(const cutoff of [4,8,12,30]) {
  const a=r(q),h=new R(1,2*q*q);
  const orig=[new R(2,17),new R(-4,13),new R(10,19)];
  const base=scale(a.div(q+1),orig);
  const embed=[...base,orig[0].mul(-q).div((q+1)**2)];
  const layer=(old,j)=>scale(new R(1,BigInt(q)**BigInt(j)),[...old,old[0].mul(j)]);
  const transform=x=>scale(a.pow(cutoff),[...x.slice(0,3),x[3].sub(x[0].mul(cutoff))]);
  let head=zero(4);
  for(let j=0;j<cutoff;j++) head=add(head,scale(j%2?-1:1,layer(orig,j)));
  assert.deepEqual(transform(add(embed,scale(-1,head))),embed);
  for(let j=0;j<12;j++) {
    assert.deepEqual(transform(layer(orig,j+cutoff)),layer(orig,j));layers++;
  }
  for(let i=0;i<24;i++) {
    const p=scale(new R(1,7n**BigInt(i)+2n),[1,i,2*i+1]);
    const [x,y,z]=[0,1,2].map(j=>transform(layer(p,j)));
    const old=add(add(x,scale(-1,y)),z);
    const coeff=[r(1).sub(h),r(-1).plus(h.mul(2*q)),r(1).sub(h.mul(q*q))];
    for(const b of coeff) assert(abs(b.n)*h.d<=b.d*(h.d-h.n));
    assert.deepEqual(add(add(scale(coeff[0],x),scale(coeff[1],y)),scale(coeff[2],z)),old);
    eq(old[0],x[0].sub(y[0]).plus(z[0]));
    cancellations++;
  }
}
// Finite certificates of nonseparation. An alternating triple has a
// positive dependence after signing. If there is at most one switch,
// an affine functional separates the signs strictly on this grid.
let words=0,balanced=0,corners=0;
for(let n=1;n<=11;n++) for(let mask=0;mask<2**n;mask++) {
  const s=Array.from({length:n},(_,j)=>mask&(1<<j)?1:-1);
  const changes=[];
  for(let j=1;j<n;j++) if(s[j]!==s[j-1]) changes.push(j);
  if(changes.length>=2) {
    const [j,k]=changes;
    assert.equal(s[0]*(k-j)+s[j]*k+s[k]*j,0);
    assert.equal(s[j]*j*k+s[k]*k*j,0);
    balanced++;
  } else {
    const L=i=>s[0]*(changes.length?2*changes[0]-1-2*i:1);
    s.forEach((v,i)=>assert(v*L(i)>0));
  }
  words++;
}
// For k>=2 sign the origin and opposite corner positively, and each
// single-axis corner negatively. Use the actual reciprocal weights.
const primes=[3n,5n,7n,11n,13n,17n,19n,23n,29n];
for(let k=2;k<=8;k++) for(let h=1;h<=12;h++) {
  const top=Array.from({length:k},(_,i)=>1+(h+3*i)%6);
  const axes=top.map((t,i)=>top.map((v,j)=>i===j?t:0));
  const F=[top.map(()=>0),...axes,top];
  const inv=F.map(j=>j.reduce((s,t,i)=>s*primes[i]**BigInt(t),1n));
  const hgt=[BigInt(k-1),...axes.map(()=>1n),1n];
  const m=inv.reduce((a,v,i)=>a>v*hgt[i]?a:v*hgt[i],0n);
  const weights=inv.map((b,j)=>new R(b*hgt[j],2n*m));
  for(let i=0;i<k+1;i++) {
    const x=sum(F.map((v,j)=>weights[j].mul(i?v[i-1]:1)
      .mul(j===0||j===k+1?1:-1).div(inv[j])));
    eq(x,0);
  }
  assert(weights.every(v=>v.n>0n && 2n*v.n<=v.d));
  corners++;
}
console.log({words,balanced,corners});
console.log({instances,positions,translations,layers,cancellations});
console.log('PASS: finite identities only.');
