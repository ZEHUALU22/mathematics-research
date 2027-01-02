'use strict';
// Exact lower bound for symmetric roots. Use integer weights throughout.
// Normalization: divide masses by the probability of the all-zero valuation vector.
const assert=require('node:assert/strict');
const prod=x=>x.reduce((a,b)=>a*b,1n),sum=x=>x.reduce((a,b)=>a+b,0n);
const primes=[3,5,7,11,13,17,19,23,29,31,37,41,43,47].map(BigInt);
const x=primes.slice(0,11),N=prod(x),base=129n*N;
for(let i=3;i<=47;i+=2){
 let ok=true;for(let j=3;j*j<=i;j+=2)if(i%j===0)ok=false;
 assert(ok===primes.includes(BigInt(i)));
}
function divide(a,b){assert.equal(a%b,0n);return a/b}
const unit=2n**12n*3n**8n*13n*prod(primes.map(p=>p**5n*(p-1n)**2n));
const R=q=>divide(unit,q);
const one=unit;
function data(P){
 const H=divide(unit*prod(P),prod(P.map(q=>q-1n))*2n);
 const V=P.map(p=>divide(H,p-1n));
 const B=divide(sum(V)+sum(P.map(R)),2n)-H;
 const C=P[0]===3n?V[0]-R(3n)-sum(P.map(p=>R(3n*p)))-R(9n):0n;
 return {H,V,B,C};
}
// First-price tests on ordinary geometric variables.
assert(data(primes.slice(0,10)).B*10000n< -129n*one);
for(const P of [primes.slice(0,9).concat([37n,41n]),primes.slice(0,10).concat(47n)]){
 const {B,C}=data(P);
 const upper=P.at(-1)===41n?-24n:-8n;
 assert((6n*B-C)*10000n<6n*upper*one);
}
for(const p of [41n,43n]){
 const {B,C}=data(primes.slice(0,10).concat(p));
 const upper=p===41n?-10n:-18n;
 assert(B>=0n&&54n*B<one&&(4n*B-C)*10000n<4n*upper*one);
}
// At twelve primes the first seven odd primes must occur.
// Keeping the 3-coordinate fixed leaves its pure powers integral.
{
 const P=primes.slice(0,12),A=primes.slice(0,13).filter(p=>p!==19n);
 const {B,C}=data(P);
 assert(1000n*(6n*data(A).B-data(A).C)< -6n*one);
 assert(27n*(6n*B-C)<6n*one&&24n*B<one);
 assert(3n*prod(P)%4n===3n&&3n*N*43n===base);
 assert(9n*prod(P)>base&&prod(primes.slice(0,13))>base);
}
// The remaining eleven-prime case. A pure 3-cube has sign +.
// All degree-one and degree-two monomials containing 3 have sign -.
const {H,V,B,C}=data(x),D=B-divide(C,4n),q=x.slice(1);
assert(54n*B<one&&2n*37n*B<one);
assert(0n<D&&12n*37n*D<one&&C<4n*R(81n)&&972n*D<one);
assert(C<2n*R(45n));
assert(D<divide(R(125n),2n));
assert(V[1]-R(5n)-sum(x.filter(p=>p!==5n).map(p=>R(5n*p)))>8n*D);

// A row specifies the signs of the pairs of primes other than 3.
// Include only the pure square on every diagonal. Release all truncations.
const nn=q.length,F=1<<nn;
let nodes=0,boards=0,admitted=0,minGap=one,subsets=0;
const bits=(m,i)=>(m>>i)&1;
const prices=[
 [5,1,1,1,1,2,1,2,2,2,2,2],
 [30,5,6,8,9,10,11,12,11,13,12,13],
 [18,3,4,4,5,6,7,6,7,7,8,8],
 [78,13,18,18,18,24,18,24,30,30,24,30],
 [17,3,4,5,5,5,6,5,7,6,6,7],
 [18,3,4,4,6,6,5,6,7,8,7,7]
].map(row=>row.map(BigInt));
const tests=prices.map(([den,...t])=>{
 assert.equal(t.length,11);
 assert(t.every(z=>6n*z>=den)); // Only degrees 3, 4 and 5 can have a positive part.
 const terms=[],k=x.map(()=>0n);
 function visit(i,len,d,rem){
    if(rem<=0n)return;
    if(len>=3&&!(len===3&&k[0]>=2n)&&k[0]!==BigInt(len)){
       const w=R(d);
       const hit=[];
       for(let j=0;j<x.length;j++)if(k[j])hit.push([j,k[j]*w]);
       terms.push({w,hit,charge:BigInt(len-3)*w,bonus:rem*w});
    }
    if(len===5)return;
    for(let j=i;j<x.length;j++){
       k[j]++;visit(j,len+1,d*x[j],rem-t[j]);k[j]--;
    }
 }
 visit(0,0,1n,den);
 return {t,den,terms,count:0};
});
function exclude(y,m,g){
 assert(y.every(z=>z>=0n)&&m>=0n&&g>=0n);
 let best=0n,which=null;
 for(const test of tests){
    const {t,den,terms}=test;
    let gap=m*den-sum(y.map((v,i)=>v*t[i]));
    if(gap<=0n)continue;
    for(const {w,hit,charge,bonus} of terms){
        if(w>m||charge>g||hit.some(([i,h])=>h>y[i]))continue;
        gap-=bonus;
        if(gap<=0n)break;
    }
    if(gap>0n&&gap/den>best){best=gap/den;which=test}
 }
 if(which)which.count++;
 else admitted++;
 if(best<minGap)minGap=best;
}
function prepare(i,mark){
 const p=q[i],start=V[i+1]-R(p)-R(3n*p)-(mark?R(9n*p):0n);
 const table=Array.from({length:i+1},(_,j)=>Array.from({length:1<<j},()=>({lo:one,list:[]})));
 for(let m=0;m<F;m++){
   let e=start;
   for(let j=0;j<nn;j++)if(bits(m,j))e-=i===j?2n*R(p*p):R(p*q[j]);
   if(e<0n||e>8n*D)continue;
   for(let h=0;h<=i;h++){
     const u=table[h][m%2**h];
     if(u.lo>e)u.lo=e;
     u.list.push({e,m});
   }
 }
 return table;
}
const T=q.map((_,i)=>[prepare(i,0),prepare(i,1)]);
for(let mask=0;mask<F;mask++){
 const delta=C-2n*sum(q.map((p,j)=>bits(mask,j)?R(9n*p):0n));
 if(delta<0n||delta>12n*D)continue;
 subsets++;
 const rows=T.map((t,j)=>t[bits(mask,j)]);
 const deficits=[];
 function search(i,spent,d,need){
    nodes++;
    if(d<0n||delta>12n*d||spent*2n>12n*d+delta||spent*2n>20n*d-delta)return;
    if(i===nn){
       boards++;
       const mass=divide(delta+2n*spent,4n)-d;
       const excess=delta+spent-3n*mass;
       assert(excess>=0n);
       exclude([delta,...deficits],mass,excess);
       return;
    }
    let lower=spent;
    for(let j=i;j<nn;j++)lower+=rows[j][i][need[j]].lo;
    if(2n*lower>12n*d+delta||2n*lower>20n*d-delta)return;
    for(const {e,m} of rows[i][i][need[i]].list){
       const ne=need.slice();
       for(let j=i+1;j<nn;j++)ne[j]|=bits(m,j)<<i;
       deficits[i]=e;
       search(i+1,spent+e,d,ne);
    }
 }
 search(0,0n,D,Array(nn).fill(0));
}
assert.equal(subsets,32);assert.equal(boards,2987);
console.log({subsets,nodes,boards,admitted,pricetests:tests.map(z=>[z.count,z.terms.length]),
 strictGapTimesTrillion:String(minGap*10n**12n/one)});
assert.equal(admitted,0);
assert(minGap*10n**12n>1185156n*one);
assert.deepEqual(tests.map(z=>[z.count,z.terms.length]),
                 [[84,183],[1748,167],[848,175],[10,357],[96,183],[201,202]]);
assert.equal(H*1911029760n,3212440751n*one);
assert.equal(C*945416761119253463040n,30077673812098331501n*one);
assert.equal(D*226900022668620831129600n,174807145358020855079n*one);
console.log('Minimum number of prime factors at least 12.');
console.log('Necessary root',base.toString(),'necessary period',(base*base).toString());
