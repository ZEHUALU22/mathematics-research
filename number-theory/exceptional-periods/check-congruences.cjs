'use strict';
// Exhaust all congruence types at the prime insertion. R=4r(N) modulo 8.
// A joint state stores the sum of the moments at primes 3 mod 4, and
// a flag if at least one such moment is 2 mod 4.
const assert=require('node:assert/strict');
const mod=x=>(x%8+8)%8, even=[0,2,4,6], odd=[1,3,5,7];
const admissible=(R,T,free)=>free||mod(T-R)===0;
let cases=0,branches=0;
function choices(x,R){
 const out=[];
 for(const e of [-1,1])for(const j of even){
  if(!mod(x-e-R-2*j)&&admissible(R,j,j%4))out.push([e,j]);
 }
 assert(out.length>0);assert.equal(new Set(out.map(a=>a[1]%4)).size,1);
 return out;
}
for(let R of [0,4])for(let T of even)for(let free of [false,true]){
 if(!free&&T%4)continue;
 for(let p of odd)for(let jp of even)for(let e of [-1,0,1]){
  const chi=Number(p%4===3),R1=mod(R+4*chi),T1=mod(T+chi*jp);
  if(!admissible(R1,T1,free||chi*(jp%4)))continue;
  const s=mod(e+R1+2*T1);cases++;
  const legal=[];
  for(let t of odd){
   const u=mod(jp-(2*p-1)*t),s2=mod(s-(p-1)*jp+(p-1)**2*t);
   for(const [e0,i] of choices(t,R))for(const [e1,j] of choices(u,R)){
    const T2=mod(T-(p-1)*(p*i+j));
    assert.equal(T2%4,T%4);
    assert.equal(mod(e+R+2*T2),s2);
    if(admissible(R,T2,free))legal.push(t);
    branches++;
   }
  }
  assert([1,3].some(t=>legal.includes(t)&&legal.includes(t+4)));
  if(!chi||jp%4===0||free)assert.equal(new Set(legal).size,4);
 }
}
console.log('modulo 8, joint target types',cases,'branches',branches);
for(const p of [3,5,7,11,13,17,19,23,29,31,37]){
 for(const k of [1,2]){
   const local=k===1?1:2*p-1;
   assert.equal(local%4,1);
   for(const q of [3,5,7,11,13,17,19,23,29,31,37])if(p!==q)
    for(const i of [1,2]){
     const aq=i===1?1:2*q-1,phi=(r,j)=>(r-1)*r**(j-1);
     assert.equal(mod(2*((p%4===3)*local*phi(q,i)+(q%4===3)*aq*phi(p,k))),0);
    }
 }
}
console.log('PASS');
