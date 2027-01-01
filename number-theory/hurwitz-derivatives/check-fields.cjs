'use strict';
// Formal differential ranks for Sections 9 and 10. At a nonzero
// specialization modulo a prime, a rank witnesses a lower bound.
// This does not test the field intersections or arithmetic inputs.
const assert=require('node:assert/strict');
const mod=1000003;
function pow(a,b){let x=1;for(;b;b>>=1,a=a*a%mod)if(b&1)x=x*a%mod;return x}
const inv=x=>pow(x,mod-2);
const gcd=(a,b)=>b?gcd(b,a%b):a;
const range=n=>Array.from({length:n},(_,i)=>i);
const phi=q=>range(q).filter(x=>gcd(q,x)===1).length;
const primes=q=>range(q+1).filter(p=>p>=2&&q%p===0&&range(p-2).every(i=>p%(i+2)));
const count=q=>q<=2?[1,0]:[phi(q)/2,phi(q)/2];
const prim={};
function labels(N,q){
 const a=[];
 for(let f=1;f<=q;f++)if(q%f===0){
  if(!prim[f]){
   prim[f]=count(f);
   for(let d=1;d<f;d++)if(f%d===0)for(const t of [0,1])prim[f][t]-=prim[d][t];
  }
  for(let n=0;n<=N;n++)for(const t of [0,1])for(const j of range(prim[f][t])){
   const name=[n,f,t,j].join('-'),o=n===0&&f===1;
   a.push({name,n,f,t,o,e:+(!o&&n%2===t)});
  }
 }
 assert.equal(a.length,(N+1)*phi(q));
 return a;
}
function rank(rows) {
 const piv=new Map;
 for(const row of rows){
  const v=new Map;
  function add(key,x){let t=(((v.get(key)||0)+x)%mod+mod)%mod;
    if(t)v.set(key,t);else v.delete(key)}
  for(const [key,x] of row)add(key,x);
  while(v.size){
   const first=[...v.keys()].sort()[0],c=v.get(first);
   if(!piv.has(first)){
    const f=inv(c);
    piv.set(first,[...v].map(([key,x])=>[key,x*f%mod]));break
   }
   for(const [key,x] of piv.get(first))add(key,-x*c);
  }
 }
 return piv.size;
}
function test(N,R,q,H,S,d,adjoin){
 const L=labels(N,q),B=labels(H,d),p=primes(q),pb=primes(d);
 const pi=adjoin||d>2||H>0;
 const po=43; // P=pi^2. Leading values and the even-degree rows are rescaled by nonzero constants.
 const A=p.map(x=>[['l'+x,1]]),Z=pb.map(x=>[['l'+x,1]]);
 if(pi)Z.push([['P',1]]);
 for(const {name,e} of L){
  if(e)A.push([['T'+name,1]]);
  for(let j=1;j<=R-e;j++)A.push([['U'+name+'/'+j,1]]);
 }
 for(const {name,n,f,e,t,o} of B){
  if(e)Z.push([['T'+name,1]]);
  for(let j=1;j<=S+(+o);j++){
   if(j===1)Z.push([['G',1],['U0-1-0-0/1',1],['U'+name+'/1',-1],...primes(f).map(x=>{let a=f,h=0;while(a%x===0){a/=x;h++}return ['l'+x,-h]})]);
   else if(j%2===0)Z.push([['U'+name+'/'+j,1],['P',(-1)**(n+t)*(j/2)*pow(po,j/2-1)]]);
   else {
    const m=(j-1)/2;
    Z.push([['U'+name+'/'+j,-1],['T'+(j-1)+'-1-0-0',pow(po,m)],['P',m*pow(po,m-1)*17]]);
   }
  }
 }
 const M=Math.min(R,S+1),X=labels(Math.min(N,H),gcd(q,d));
 const C=X.reduce((v,x)=>v+Math.min(R-x.e,S+(+x.o)),0);
 const W=primes(gcd(q,d)).length, z=X.filter(x=>x.e).length;
 const J=range(M+1).filter(j=>j>=3&&j%2&&j>H+1),h=J.length,c=J.filter(j=>j<=N+1).length;
 const K=pi?W+z+C-1-h:W;
 const loss=pi?c:Math.max(0,Math.floor(M/2)+c-1);
 assert.equal(rank(A),R*L.length+p.length);
 assert.equal(rank(Z),S*B.length+1+pb.length+B.filter(x=>x.e).length+(+pi));
 assert.equal(rank(A.concat(Z)),A.length+Z.length-K-loss,JSON.stringify({N,R,q,H,S,d,adjoin}));
 return {K,loss};
}
let tests=0,coupled=0,bare=0;
const denominators=[1,2,3,4,6,9,12,15,21];
for(const q of denominators)for(let N=0;N<=4;N++)for(let R=1;R<=7;R++){
 const res=test(N,R,q,N,R,q,true);assert.equal(res.loss,0);tests++;
}
for(let i=0;i<900;i++){
 const q=denominators[(i*7+3)%9],d=denominators[Math.floor(i/9)%9];
 const N=(i+3)%6,R=i%8+1,H=Math.floor(i/17)%5,S=Math.floor(i/13)%8;
 const res=test(N,R,q,H,S,d,false);
 if(res.loss)coupled++;
 if(H===0&&d<=2)bare++;
 tests++;
}
for(let N=0;N<=5;N++)for(let R=1;R<=9;R++)for(let S=0;S<=7;S++){
 const res=test(N,R,1,0,S,2,false);
 if(res.loss)coupled++;
 bare++;tests++;
}
// The first mixed relation has coefficient 7/5.
assert.equal(7*24**2*5,7*8*90*4);
assert.deepEqual(test(2,3,1,0,2,1,false),{K:0,loss:1});
console.log({tests,coupled,bare});
