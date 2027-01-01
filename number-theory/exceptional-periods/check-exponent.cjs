'use strict';
// Fixed-point closed intervals. The analytic strip and the discarded tails
// are bounded in the paper, Appendix A. No binary approximations enter the certificate.
const ok=require('node:assert/strict'),S=10n**108n;
const floor=(x,y)=>x>=0n?x/y:-((-x+y-1n)/y),ceil=(x,y)=>-floor(-x,y);
const pair=n=>[n,n],unit=pair(S),zero=pair(0n);
const add=([a,b],[c,d])=>[a+c,b+d],sub=([a,b],[c,d])=>[a-d,b-c];
const div=([a,b],n)=>[floor(a,n),ceil(b,n)];
const ratio=(a,b)=>div(pair(S*a),b);
const mul=([a,b],[c,d])=>{
 let z=[a*c,a*d,b*c,b*d],l=z[0],u=l;
 for(let t of z){if(t<l)l=t;if(t>u)u=t}
 return [floor(l,S),ceil(u,S)];
};
const widen=([a,b])=>[a-1n,b+1n];
function exp(x) {
  let y=div(x,128n);ok(y[0]>=-S&&y[1]<=S);
  let s=unit;
  for(let i=100n;i>0n;i--)s=add(unit,div(mul(y,s),i));
  s=widen(s); // e/101! < 10^-108
  for(let i=0;i<7;i++)s=mul(s,s);
  return s;
}
function oneMinus(x){
  let v=exp(x);ok(v[0]>=0n&&v[1]<=150n*S);
  let term=unit,E=zero;
  for(let j=1n;j<=1024n;j++){
    term=div(mul(term,v),j);
    E=(j%2n?add:sub)(E,div(term,j));
  }
  E=widen(E);
  return sub(unit,exp(sub(E,div(v,2n))));
}
let f=1n;
for(let j=1n;j<=1025n;j++){f*=j;if(j===101n)ok(f>3n*S)}
ok(f>S*(150n**1025n));
const data=[];for(let i=-900n;i<=50n;i++)data.push([i,oneMinus(ratio(i,10n))]);
function g(a,b){
  ok(5n*a>=2n*b&&20n*a<=9n*b);
  let X=zero;
  // Advance in both directions by a fixed factor, to avoid repeated calls to exp.
  const plus=exp(ratio(a,b*10n)),minus=exp(ratio(-a,b*10n));
  let v=unit;
  for(let j=900;j>=0;j--){X=add(X,mul(v,data[j][1]));v=mul(v,plus)}
  v=minus;
  for(let j=901;j<=950;j++){X=add(X,mul(v,data[j][1]));v=mul(v,minus)}
  let [l,u]=sub(unit,minus);ok(l>0n);
  X=add(X,[floor(v[0]*S,u),ceil(v[1]*S,l)]);
  const Y=div(X,10n),err=S/(10n**19n);
  return [Y[0]-err,Y[1]+err];
}
const b=10n**17n;let l=4n*b/10n,r=45n*b/100n;
while(l+1n<r){
  let a=(l+r)/2n,[x,y]=g(a,b);
  if(x>0n)l=a;else if(y<0n)r=a;else throw Error('Indeterminate sign at '+a);
}
ok(g(l,b)[0]>0n&&g(r,b)[1]<0n);
console.log('lambda in ('+l+'/'+b+', '+r+'/'+b+')');
ok.equal(l,41919273540039810n);ok.equal(r,41919273540039811n);
for(const a of [l,r]){
 const [v,w]=g(a,b);
 const [lo,hi]=a===l?[4785n,4806n]:[-1101n,-1080n];
 ok(v*10n**20n>=lo*S&&w*10n**20n<=hi*S);
 console.log(a,'g*10^20 between',floor(v*10n**20n,S),ceil(w*10n**20n,S));
}
