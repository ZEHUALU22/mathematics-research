'use strict';
// Independent divisor-lattice check. Reads its only sign data from the TeX manuscript.
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const tex = fs.readFileSync(path.join(__dirname,'erdos-periodic-series.tex'),'utf8');
const lists = {};
for(const [,name,body] of tex.matchAll(/\\gcdlist\{([hvkgu])\}\{([0-9\s,]+)\}/g)) {
  assert(!lists[name]);
  const ds=body.trim().split(/,\s*/).map(BigInt);
  lists[name]=new Set(ds);
  assert.equal(lists[name].size,ds.length);
}
assert.equal(Object.keys(lists).length,5);
const A=1405816367229365n, B=1144404362598981n;
function factor(m){
  const ps=[];
  for(let p=2n;p*p<=m;p++) if(m%p===0n){
    ps.push(p);
    m/=p;
    assert(m%p!==0n);
  }
  if(m>1n) ps.push(m);
  return ps;
}
function sign(name,d,m,atZero){
  return d===m ? atZero : lists[name].has(d) ? 1n : -1n;
}
// On a divisor d of A^2 (or B^2) the row is one factor in each of four products.
function left(d,r,m){
  const h=sign('h',r,m,0n);
  return [h,r===m?sign('h',d/m,m,0n):0n,
          h+BigInt(d===m*m),r===m?sign('v',d/m,m,-1n):0n];
}
function right(d,r,m){
  const k=sign('k',r,m,0n);
  return [r===m?sign('u',d/m,m,1n):0n,sign('g',r,m,0n)-BigInt(d===m*m),
          k,r===m?sign('k',d/m,m,0n):0n];
}
// Integer intervals for log p, scaled by S. For 0 <= a/b <= 1/3 use the
// first 40 terms of 2 atanh(a/b). Rounding costs at most 40 units and
// the tail costs less than 1. The two arguments give log 2 and log(p/2^k).
const S=10n**26n;
assert(3n*S<3n**81n);
function series(a,b){
  assert(0n<=a && 3n*a<=b);
  let result=0n;
  for(let j=1n;j<=79n;j+=2n) result+=2n*S*a**j/(j*b**j);
  return [result,result+41n];
}
function logp(p){
  let k=0n,w=1n;
  while(2n*w<=p){k++;w*=2n;}
  const y=series(p-w,p+w);
  return series(1n,3n).map((x,j)=>k*x+y[j]);
}
const zero=()=>[0n,0n,0n,0n];
const dot=(u,v)=>u.reduce((z,x,i)=>z+x*v[i],0n);
function lattice(m,f,names){
  const ps=factor(m),logs=ps.map(logp),size=3**ps.length;
  for(const key of names) for(const d of lists[key]) assert(d<m && d>0n && m%d===0n);
  const c=[],weights=[],states=new Map();
  // Coordinates of i in base 3 are the exponents of d. Weight counts gcd=d.
  for(let i=0;i<size;i++){
    let d=1n,r=1n,w=1n,t=i;
    for(const p of ps){
      const j=t%3;
      t=(t-j)/3;
      if(j>0){r*=p;d*=p;}
      if(j>1) d*=p;
      w*=j===0?p*(p-1n):j===1?p-1n:1n;
    }
    const u=f(d,r,m),key=u.join(',');
    const record=states.get(key)||{u:u.slice(),n:0n,count:0n};
    record.n+=w;record.count++;
    states.set(key,record);
    c.push(u);weights.push(m*m/d);
  }
  // Mobius inversion by backwards first differences along each coordinate.
  for(let step=1;step<size;step*=3) for(let i=size-1;i>=step;i--){
    if(Math.floor(i/step)%3!==0) for(let j=0;j<4;j++) c[i][j]-=c[i-step][j];
  }
  const sum=zero(),mom=ps.map(zero);
  const d1=[zero(),zero()],d2=[zero(),zero()];
  let used=0;
  for(let i=0;i<size;i++) {
    if(c[i].every(x=>x===0n)) continue;
    used++;
    const v=c[i].map(x=>x*weights[i]);
    let t=i;
    const log=[0n,0n];
    for(let b=0;b<ps.length;b++){
      const j=t%3;
      t=(t-j)/3;
      if(j===0) continue;
      for(let e=0;e<2;e++) log[e]+=BigInt(j)*logs[b][e];
      for(let k=0;k<4;k++) mom[b][k]+=BigInt(j)*v[k];
    }
    for(let j=0;j<4;j++){
      sum[j]+=v[j];
      for(let e=0;e<2;e++){
        const x=log[v[j]<0n?1-e:e];
        d1[e][j]+=v[j]*x;
        d2[e][j]+=v[j]*x*x;
      }
    }
  }
  const types=[...states.values()];
  for(let j=0;j<4;j++) assert.equal(sum[j],types.reduce((s,t)=>s+t.n*t.u[j],0n));
  console.log('period parameter',m*m,'gcd classes',size,'different rows',types.length,'nonzero coefficient rows',used);
  return {sum,mom,types,ps,d1,d2};
}
const l=lattice(A,left,'hv'), r=lattice(B,right,'kgu');
assert.equal(new Set([...l.ps,...r.ps]).size,21);
let pos=0n,neg=0n,zeros=0n,pairs=0n;
for(const a of l.types) for(const b of r.types){
  const value=dot(a.u,b.u),w=a.n*b.n;
  if(value===1n) pos+=w;
  else if(value===-1n) neg+=w;
  else {assert.equal(value,0n);zeros+=w;}
  pairs+=a.count*b.count;
}
assert.equal(pairs,3n**21n);
assert.equal(pos,neg);
assert.equal(zeros,1n);
assert.equal(pos+neg+zeros,(A*B)**2n);
assert.equal(dot(l.sum,r.sum),0n);
for(const [x,y] of [[l,r],[r,l]]) for(let i=0;i<x.ps.length;i++){
  assert.equal(dot(x.mom[i],y.sum),0n,'log '+x.ps[i]);
}
console.log('gcd classes covered',pairs,'positive',pos,'negative',neg,'zero',zeros);
console.log('constant and all 21 first moments vanish exactly.');
// Optional check of the order: D''(1)/2 = L'(1,f), using interval arithmetic.
function product(x,y){
  const z=x.flatMap(u=>y.map(v=>u*v));
  return [z.reduce((u,v)=>u<v?u:v),z.reduce((u,v)=>u>v?u:v)];
}
const dd=[0n,0n];
for(let j=0;j<4;j++){
  const first=product(l.d2.map(x=>x[j]),[r.sum[j]]);
  const mixed=product(l.d1.map(x=>x[j]),r.d1.map(x=>x[j]));
  const last=product([l.sum[j]],r.d2.map(x=>x[j]));
  for(let i=0;i<2;i++) dd[i]+=first[i]+2n*mixed[i]+last[i];
}
const den=2n*(A*B*S)**2n;
assert(2594918n*den<1000000n*dd[0] && 1000000n*dd[1]<2594919n*den);
console.log("L'(1,f) lies in [",String(dd[0]),",",String(dd[1]),"] /",String(den));
