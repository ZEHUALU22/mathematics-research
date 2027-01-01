'use strict';
// Independent numerical checks of Sections 8 and 9, using Euler--Maclaurin
// on each side of the functional equation. No libraries, no interval claims.
// All Taylor coefficients here are divided by the factorial of their order.
const assert=require('node:assert/strict');
const S=10n**96n, D=8, R=D+1, range=n=>Array.from({length:n},(_,i)=>i);
const abs=x=>x<0n?-x:x, mul=(a,b)=>a*b/S, div=(a,b)=>a*S/b;
function power(x,n){
  if(n<0)return div(S,power(x,-n));
  let z=S;while(n--)z=mul(z,x);return z;
}
function atanh(x){
  let a=0n,b=mul(x,x);
  for(let j=1n;x;j+=2n,x=mul(x,b))a+=x/j;
  return a;
}
const L2=2n*atanh(S/3n);
function log(x){
  assert.ok(x>0n);
  let y=0n;
  while(x<S){x*=2n;y-=L2}
  while(x>=2n*S){x/=2n;y+=L2}
  return y+2n*atanh(div(x-S,x+S));
}
function arctan(q){
  let a=0n,x=S/q;
  for(let j=1n;x;j+=2n,x=-x/(q*q))a+=x/j;
  return a;
}
const pi=16n*arctan(5n)-4n*arctan(239n);
const series=c=>[c,...Array(R).fill(0n)];
function exp(c){
  let a=series(S);for(let i=1;i<=R;i++)a[i]=mul(a[i-1],c)/BigInt(i);return a;
}
const scale=(a,s)=>a.map(x=>mul(x,s));
function add(a,b){return a.map((x,i)=>x+b[i])}
function prod(a,b){return a.map((_,i)=>range(i+1).reduce((y,k)=>y+a[k]*b[i-k],0n)/S)}
function lin(a,b){return a.map((x,i)=>b*x+(a[i-1]||0n))}
const bern=[[1,6],[-1,30],[1,42],[-1,30],[5,66],[-691,2730],[7,6],
 [-3617,510],[43867,798],[-174611,330],[854513,138],[-236364091,2730],
 [8553103,6],[-23749461029,870],[8615841276005,14322],[-7709321041217,510]]
 .map(row=>row.map(BigInt));
let cache=new Map();
function hz(a,q,k,M){
  // The residue at k=1 is one and is stored separately when needed.
  const key=[a,q,k,M].join('/');
  if(cache.has(key))return cache.get(key);
  let z=series(0n),x=S*BigInt(a)/BigInt(q);
  for(let j=0;j<M;j++,x+=S)z=add(z,scale(exp(-log(x)),power(x,-k)));
  const e=scale(exp(-log(x)),power(x,-k));
  let t=scale(e,x);
  if(k===1){
    t=exp(-log(x));t.shift();t.push(mul(t[R-1],-log(x))/BigInt(R+1));
  }else{
    for(let j=0;j<=R;j++)t[j]=(t[j]-(t[j-1]||0n))/BigInt(k-1);
  }
  z=add(add(z,t),scale(e,S/2n));
  // Correction B_{2l}(s)_{2l-1} x^{-s-2l+1}/(2l)!.
  let rising=e,ord=0,fact=1n;
  for(const [A,B] of bern){
    const m=ord?2:1;
    for(let j=0;j<m;j++){
      rising=lin(rising,BigInt(k+ord)).map(v=>div(v,x));
      ord++;fact*=BigInt(ord);
    }
    z=add(z,rising.map(v=>v*A/(B*fact*BigInt(ord+1))));
  }
  cache.set(key,z);return z;
}
// Gaussian integer operations on the fixed-point scale.
const minus=([a,b],[c,d])=>[a-c,b-d];
const times=([a,b],[c,d])=>[(a*c-b*d)/S,(a*d+b*c)/S];
const quotient=([a,b],[c,d])=>[(a*c+b*d)*S/(c*c+d*d),(b*c-a*d)*S/(c*c+d*d)];
const norm=([a,b])=>abs(a)+abs(b);
const real=x=>[x,0n], unit=[real(S),[0n,S],real(-S),[0n,-S],real(0n)];
let worst=0n,cases=0;
function check(r,where){
  let err=norm(r);worst=worst>err?worst:err;cases++;
  assert.ok(err<S/10n**30n,where+' residual '+Number(err)/Number(S));
}
function jets(ch,k,M,flip=false){
  let f=ch.length,odd=f>1&&ch[f-2]===2;
  const coeffs=range(R+1).map(()=>[0n,0n]);
  ch.forEach((code,i)=>{
    if(code===4)return;
    const w=unit[flip?(4-code)%4:code];
    hz(i+1,f,k,M).forEach((x,j)=>{
      let [a,b]=times(w,real(x));coeffs[j][0]+=a;coeffs[j][1]+=b;
    });
  });
  if(f===1&&k===1)coeffs.unshift(real(S));
  if(k<=0&&((k+Number(odd))%2===0)&&!(k===0&&f===1))
    check(coeffs.shift(),'trivial zero');
  assert.ok(norm(coeffs[0])>S/10n**8n);
  const l=[real(0n)];
  for(let d=1;d<=D;d++){
    let r=coeffs[d].map(x=>BigInt(d)*x);
    for(let i=1;i<d;i++)r=minus(r,times(l[i],coeffs[d-i]).map(x=>x*BigInt(i)));
    l[d]=quotient(r,coeffs[0]).map(x=>x/BigInt(d));
  }
  l[1][0]-=log(S*BigInt(f));return l;
}
const chars=[[0],[0,2,4],[0,4,2,4],[0,2,2,0,4],[0,1,3,2,4],[0,3,1,2,4]];
for(let M of [112,147]){
  const gamma=hz(1,1,1,M)[0],X=log(2n*pi);
  for(let ch of chars)for(let n=0;n<=5;n++){
    let f=ch.length,odd=f>1&&ch[f-2]===2;
    let u=jets(ch,-n,M),v=jets(ch,n+1,M,true);
    for(let d=1;d<=D;d++){
      let H=range(n).reduce((s,i)=>s+S/(BigInt(i+1)**BigInt(d)),0n);
      let expected;
      if(d===1)expected=X+gamma-log(S*BigInt(f))-H;
      else{
        let z=hz(1,1,d,M)[0];
        if(d%2===0)z=(z-z/(2n**BigInt(d-1)))*((n+Number(odd))%2?-1n:1n);
        expected=(z-H)/BigInt(d);
      }
      check(minus(minus(u[d],v[d].map(x=>d%2?-x:x)),real(expected)),[f,n,d].join(','));
    }
    if(f===1&&n===0){
      let h=minus(u[2],v[2])[0];
      check(real(h-mul(pi,pi)/24n),'circle period');
      check(real(minus(u[4],v[4])[0]-7n*mul(h,h)/5n),'quartic');
    }
  }
  // Direct check on the entire series, including mixed lower orders.
  for(let p of [2,3,5])for(let q=1;q<=5;q++)for(let a=1;a<=q;a++)for(let n=0;n<=4;n++){
    let s=series(0n);
    for(let i=0;i<p;i++)s=add(s,hz(a+i*q,p*q,-n,M));
    const rhs=prod(exp(log(BigInt(p)*S)),hz(a,q,-n,M));
    for(let j=0;j<=D;j++)check(real(s[j]*BigInt(p)**BigInt(n)-rhs[j]),[p,q,a,n,j].join(','));
  }
  cache.clear();
}
console.log({cases,order:D,worstResidual:Number(worst)/Number(S),intervalProof:false});
