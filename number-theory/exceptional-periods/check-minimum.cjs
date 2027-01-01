'use strict';
const assert=require('node:assert/strict');
const N=11025,P=[3,5,7],R=[1,3,5,7,15,21,35,105];
const masks=[1,1,1,6,6,2,6,6,3,8,3,6,250,102,1,15,102,3,1,12,14,102,102,12,102,153];
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
function leg(u,p){
 if(u%p===0)return 0;
 for(let i=1;i<p;i++)if(i*i%p===u%p)return 1;
 return -1;
}
function chi(u,r){return P.reduce((s,p)=>r%p===0?s*leg(u,p):s,1)}
function f(d,u) {
 const x=leg(u,3),y=leg(u,5),z=leg(u,7);
 switch(d){
 case 1:return 0;
 case 3:case 9:return 1;
 case 5:return y;
 case 25:return -y;
 case 7:case 49:return z;
 case 15:return -x*y;
 case 21:return (-1-x-z+x*z)/2;
 case 45:return (1-x-y-x*y)/2;
 case 63:return (-1+x+z+x*z)/2;
 case 75:return (-1+x+y+x*y)/2;
 case 105:return (1-x-z-x*z)/2;
 case 147:case 525:return x;
 case 225:case 441:return -x;
 case 35:case 175:case 245:case 315:case 735:case 1225:case 1575:case 2205:case 3675:return -y*z;
 case 11025:return y*z;
 default:throw new Error('unexpected divisor '+d);
 }
}
function v(d,p){return +(d%p===0)+ +(d%(p*p)===0)}
// Read the actual formulas from Table 1 and evaluate their signed monomials.
// No TeX or JavaScript expression from the file is executed.
const source=require('node:fs').readFileSync(require('node:path').join(__dirname,'exceptional-periods.tex'),'utf8');
const section=source.split('\\label{tab:min}')[1].split('\\end{tabular}')[0].split('\\midrule').slice(1).join('\n');
const fields=Array.from(section.matchAll(/\$([^$]+)\$/g),m=>m[1].trim());
assert.equal(fields.length,30);
const formula=new Map();
for(let i=0;i<fields.length;i+=2)for(let n of fields[i].split(',')){
 const d=Number(n);assert(d>0&&N%d===0&&!formula.has(d));
 formula.set(d,fields[i+1]);
}
assert.equal(formula.size,27);
function table(d,u){
 let t=formula.get(d),den=1;
 if(t.startsWith('(')){assert(t.endsWith(')/2'));t=t.slice(1,-3);den=2}
 assert(/^[+-]?(?:[XYZ]+|0|1)(?:[+-](?:[XYZ]+|1))*$/.test(t));
 const v={X:leg(u,3),Y:leg(u,5),Z:leg(u,7),'1':1,'0':0};
 let total=0;
 for(let term of t.match(/[+-]?[^+-]+/g)){
   let a=term.startsWith('-')?-1:1;
   for(const symbol of term.replace(/^[+-]/,''))a*=v[symbol];
   total+=a;
 }
 return total/den;
}
const sign=[0],freq=[0,0,0];
for(let n=1;n<=N;n++){
 const h=gcd(n,N),d=N/h,u=n/h,e=f(d,u);
 assert(e===0?n===N:Math.abs(e)===1);
 let k=0,j=0;
 for(const p of P){
   if(d%p===0)k=2*k+ +(leg(u,p)<0);
   j=3*j+v(d,p);
 }
 if(d>1)assert.equal(e,2*((masks[j-1]>>k)&1)-1);
 assert.equal(e,f(d,u+d));assert.equal(e,table(d,u));
 sign[n]=e;freq[e+1]++;
}
assert.deepEqual(freq,[5512,1,5512]);
console.log('frequencies',freq);
const sum=Array(11).fill(0),divs=[];
for(let d=2;d<=N;d++)if(N%d===0){
 const h=N/d,phi=[],row=[];
 for(let u=1;u<=d;u++)if(gcd(u,d)===1)phi.push(u);
 // Twice each Walsh coefficient, recovered from the entire actual residue class.
 for(const r of R){
  if(d%r){row.push(0);continue}
  const c2=2*phi.reduce((a,u)=>a+sign[u*h]*chi(u,r),0)/phi.length;
  assert(Number.isInteger(c2));
  let w=d;
  for(const p of P)if(d%p===0&&r%p!==0)w=w/p*(p-chi(p,r));
  row.push(c2*w||0);
 }
 for(const p of P)row.push(d%p?0:row[0]*(v(d,p)*(p-1)+1)/(p-1));
 assert(row.every(Number.isSafeInteger));
 row.forEach((x,i)=>sum[i]+=x);
 console.log('d',d,'coeff',row.map(x=>x/2).join(' '));
 divs.push(d);
}
assert.equal(divs.length,26);
assert(sum.every(x=>x===0));console.log('zero coefficient vector',sum);
// Check the unit equation by exact geometric summation. All measures use a
// common denominator. For the u-loop we keep a pair small enough for integer
// conversion only at array indices. Signed sums are BigInt throughout.
const parts=P.map(p=>{
 const m=N/p**2;
 let h=1,a=p%m;while(a!==1){a=a*p%m;h++}
 const q=BigInt(p),den=q*q*(q**BigInt(h)-1n);
 let b=1;
 return Array.from({length:h+2},(_,j)=>{
  const weight=j<2?den/(q**BigInt(j)):q**BigInt(h+2-j);
  const w=[b,weight];b=b*p%N;return w;
 });
});
const mass=new Map();
for(const [x,i] of parts[0])for(const [y,j] of parts[1])for(const [z,k] of parts[2]){
 const a=x*y*z%N;
 if(a)mass.set(a,(mass.get(a)||0n)+i*j*k);
}
let units=0;
for(let u=1;u<N;u++)if(gcd(u,N)===1){
 let s=0n;
 for(const [a,t] of mass)s+=sign[u*a%N]===1?t:-t;
 assert.equal(s,0n);units++;
}
assert.equal(units,6*20*42);
console.log('PASS geometric tail check',units,'units',mass.size,'nonzero residues',parts.map(x=>x.length-2));
// Necessary inequality for a symmetric witness on at most ten odd primes.
const ps=[3n,5n,7n,11n,13n,17n,19n,23n,29n,31n],prod=a=>a.reduce((x,y)=>x*y,1n);
const A=prod(ps),B=prod(ps.map(q=>q-1n)),U=ps.reduce((s,q)=>s+A/q,0n),V=ps.reduce((s,q)=>s+B/(q-1n),0n);
assert(1000n*U<1066n*A);
assert(1000n*(A*A*V+2n*B*B*U)<993n*2n*B*A*A);
console.log('Ten-prime obstruction passed.');
