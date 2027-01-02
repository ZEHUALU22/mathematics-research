'use strict';
// Lower bound for squarefree roots. The small coordinates are capped at 2.
// The other ten geometric variables are deliberately NOT capped after thinning.
const a=require('node:assert/strict');
const P=[3,5,7,11,13,17,19,23,29,31,37,41,43,47].map(BigInt);
const prod=x=>x.reduce((m,z)=>m*z,1n);
const sum=x=>x.reduce((m,z)=>m+z,0n);
for(let j=3;j<48;j+=2){
 let prime=true;
 for(let u=3;u*u<=j;u+=2)if(j%u===0)prime=false;
 a.equal(prime,P.includes(BigInt(j)));
}
const n=prod(P);
a.equal(n,307444891294245705n);
const A=2n**9n*3n**3n*13n*prod(P.map(p=>p**4n*(p-1n)**4n));
const div=(x,y)=>{a.equal(x%y,0n);return x/y};
const r=(x,y=1n)=>div(A*x,y);
const mul=(x,y)=>div(x*y,A);
function data(Q){
 const L=div(A*prod(Q),2n*prod(Q.map(p=>p-1n)));
 const V=Q.map(p=>div(L,p-1n));
 return [L,V];
}
function fmt(g){return String(div0(g*10n**13n,A))+'e-13'}
const div0=(x,y)=>x/y;
{
 const Q=P.filter(p=>p!==7n),[L,V]=data(Q);
 const B=div(sum(V)+sum(Q.map(p=>r(1n,p))),2n)-L;
 a(10000n*B< -589n*A);console.log('missing 3, 5 or 7',fmt(B));
}
const Q=P.slice(0,13),[L,V]=data(Q);
function test(row,t,fixed){
 t=t.slice(0,3).concat(Array(10).fill(t[3]));
 let U=sum(V.map((v,i)=>mul(t[i],v)))-L;
 let count=0,assigned=0,outerSquares=0n;
 function visit(i,x,w,b){
    if(b>4)return;
    if(i===Q.length){
       if(x===1n)return;
       const z=mul(w,cost);
       if(fixed.has(x)){ U+=fixed.get(x)*z;assigned++ }
       else if(z>0n){U+=z;count++;if(Q.slice(3).some(p=>p*p===x))outerSquares+=z}
       return;
    }
    const p=Q[i];
    const old=cost;
    for(let k=0;k<=(i<3?2:4-b);k++){
       const top=i<3&&k===2;
       const y=p**BigInt(k);
       const v=top?div(w,p*(p-1n)):div(w,y);
       cost=old-BigInt(k)*t[i]-(top?div(t[i],p-1n):0n);
       visit(i+1,x*y,v,b+k);
    }
    cost=old;
 }
 let cost=A;
 a(t.every(y=>4n*y>=A));
 visit(0,1n,A,0);
 a.equal(assigned,fixed.size);
 a.equal(count,[46,36,35,78][row-1]);
 a(1000000n*U<[-24150n,-6190n,-989n,-958n][row-1]*A);
 if(row===4)a.equal(outerSquares,sum(Q.slice(3).map(p=>r(1n,13n*p*p))));
 console.log('case',row,fmt(U),'free positive',count,'pure outer squares',fmt(outerSquares));
 return U;
}
const h=r(1n,2n),q=r(1n,4n),s=r(6n,13n),v=r(7n,13n);
const prices=[[q,r(4n,9n),s,h],[h,q,s,h],[h,q,s,h],[v,v,s,s]];
const gaps=prices.map((t,i)=>{
 const fixed=new Map();
 [9n,25n,15n].forEach((x,j)=>{if(j<=i)fixed.set(x,j===i?0n:1n)});
 return test(i+1,t,fixed);
});
a(gaps.every(x=>x<0n));
console.log('necessary squarefree root',String(n),'period',String(n*n));
