// Exact changes of measure. The tests use rational powers after raising
// both sides to d or p, so no floating point or approximate roots occur.
'use strict';
const assert=require('node:assert/strict');
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
class F {
  constructor(n,d=1n) {
    n=BigInt(n); d=BigInt(d); assert(d>0n);
    const a=gcd(n,d); this.n=n/a;this.d=d/a;
  }
  mul(v){return new F(this.n*v.n,this.d*v.d);}
  add(v){return new F(this.n*v.d+v.n*this.d,this.d*v.d);}
  div(v){return new F(this.n*v.d,this.d*v.n);}
  pow(e){return new F(this.n**BigInt(e),this.d**BigInt(e));}
  eq(v){assert(this.n===v.n && this.d===v.d);}
}
const one=new F(1),zero=new F(0);
const sum=a=>a.reduce((s,x)=>s.add(x),zero);
const prod=a=>a.reduce((s,x)=>s.mul(x),one);
const norm=u=>{const a=sum(u);return u.map(v=>v.div(a));};
function tuples(ns){
  return ns.reduce((a,n)=>a.flatMap(t=>Array.from({length:n},(_,j)=>[...t,j])),[[]]);
}
let state=799,checked=0,tuplesChecked=0,zeroSites=0,centers=0,variableZ=0;
function gen(m){state=state*48271%2147483647;return state%m;}
const randomLaw=n=>norm(Array.from({length:n},()=>new F(1+gen(5))));
function run(d,s,test){
  const sizes=Array.from({length:s},()=>2+gen(2)), all=tuples(sizes);
  const pi=sizes.map(randomLaw), mu=randomLaw(4);
  const r=sizes.map(n=>Array.from({length:n},(_,j)=>new F(j===0?1:gen(4))));
  // f_j = r_j^(d-1) / A_j^((d-1)/d) on each original support.
  const A=pi.map((row,j)=>sum(row.map((u,k)=>u.mul(r[j][k].pow(d)))));
  const AA=prod(A).pow(d-1);
  const m=pi.map((row,j)=>sum(row.filter((u,k)=>r[j][k].n!==0n)));
  const mm=prod(m);
  const newPi=pi.map((row,j)=>row.map((v,k)=>r[j][k].n?v.div(m[j]):zero));
  for(let j=0;j<s;j++){
    sum(newPi[j]).eq(one);
    sum(newPi[j].map((v,k)=>v.mul(m[j]).mul(r[j][k].pow(d)).div(A[j]))).eq(one);
    zeroSites+=r[j].filter(v=>v.n===0n).length;
  }
  const Fxy=mu.map((_,x)=>all.map(y=>
    y.every((u,j)=>u===0 || (u+j+x+test)%4!==0) &&
    y.every((u,j)=>y.slice(0,j).every((v,k)=>u===0 || v===0 ||
                        (u+v+j+k+test)%5!==0))));
  const raw=all.map(y=>prod(y.map((u,j)=>pi[j][u].mul(r[j][u].pow(d-1)))));
  const Z=Fxy.map(row=>sum(raw.filter((v,i)=>row[i])));
  const Zd=Z.map(z=>z.pow(d).div(AA));
  const G=mu.map((_,i)=>i===0 || gen(3)>0);
  const g=sum(mu.filter((_,i)=>G[i]));
  const T=sum(mu.map((u,i)=>G[i]?u.div(Zd[i]):zero));
  const new0=mu.map((u,i)=>G[i]?u.div(T).div(Zd[i]):zero);
  const ad=one.div(T).div(mm);
  const v0p=Zd.map(z=>T.div(g).mul(z));
  sum(new0).eq(one);
  sum(new0.map((w,i)=>w.mul(v0p[i]))).eq(one);
  const P=mu.map((u,x)=>raw.map((b,i)=>Fxy[x][i]?u.mul(b).div(Z[x]):zero));
  sum(P.flat()).eq(one);
  if(new Set(Z.map(z=>z.n+'/'+z.d)).size>1)++variableZ;
  for(let x=0;x<mu.length;x++){
    sum(P[x]).eq(mu[x]);
    if(G[x])++centers;
    for(let i=0;i<all.length;i++){
      const y=all[i];
      const prior=new0[x].mul(prod(y.map((u,j)=>newPi[j][u])));
      const old=G[x]?P[x][i]:zero;
      const base=Fxy[x][i]?prior:zero;
      // The stored tests to the power d are (v^p)^(d-1).
      const vp=v0p[x].mul(prod(y.map((u,j)=>m[j].mul(r[j][u].pow(d)).div(A[j]))));
      base.pow(d).mul(vp.pow(d-1)).eq(ad.div(g.pow(d-1)).mul(old.pow(d)));
      if(base.n){
        // Generic product tests cancel. Check the pre-Holder measure
        // identity on every atom, including a nonconstant Z.
        const mult=prod(y.map((u,j)=>r[j][u].pow(d-1)));
        old.mul(AA).div(Z[x].pow(d-1)).div(mult).div(T).div(mm).eq(base);
      }else old.eq(zero);
      ++tuplesChecked;
    }
  }
  ++checked;
}
for(const d of [2,4,6,12])for(let s=0;s<=3;s++)for(let i=0;i<12;i++)run(d,s,i);
assert(zeroSites>0 && variableZ>0);
console.log({checked,tuplesChecked,centers,variableZ,zeroSites});
console.log('PASS. Changes of measure for arbitrary tests. Optimality is used only in the analytic proof.');
