'use strict'
const assert=require('node:assert/strict')
const gcd=(a,b)=>b?gcd(b,a%b):a
const units=q=>Array.from({length:q},(_,i)=>i+1).filter(a=>gcd(q,a)==1)
function factors(q){let p=[];for(let k=2;k<=q;k++){if(q%k)continue;let r=1;while(q%k===0){q/=k;r*=k}p.push([k,r])}return p}
// Finite tests of the shifted Barnes formula and reflection coefficients.
// Difference of the odd part after integer shifts. D_a=q(x_a-x_{-a}).
let shifts=0
for(let q=3;q<=512;q++){
 const F=factors(q),ell=F.at(-1)[0],U=units(q)
 const G=ell===2?[]:F.map(([p,r])=>U.find(a=>a%r===r-1 && (a-p)%(q/r)===0))
 assert(G.every(Boolean))
 for(let trial=0;trial<4;trial++){
  const b=a=>a+q*((trial*(a*a+7*q+13))%101)
  let D=[]
  for(const a of U)D[a]=b(a)-b(q-a)
  for(const g of G)D=D.map((x,a)=>x-D[a*g%q])
  let want=2*G.reduce((x,g)=>x*(1-g)%q,1)
  assert((D[1]-want)%q===0)
  if(ell>2)assert(D[1]%ell!==0);else assert(D[1]%q!==0)
  shifts++
 }
}
for(let m=0;m<=128;m++)assert(1-12*m*(m-1)!==0)
console.log('shifted residues',shifts,'half shifts',129)
// Compare the Bernoulli formula with the logarithms of sine and Gamma.
const p=1000003n,mod=x=>(x%p+p)%p
function pow(x,k){let z=1n;for(;k;k>>=1n,x=x*x%p)if(k&1n)z=z*x%p;return mod(z)}
const inv=x=>{assert(mod(x)!==0n);return pow(mod(x),p-2n)}
const div=(x,y)=>mod(x*inv(y))
let fact=[1n],B=[1n]
for(let j=1;j<=34;j++)fact[j]=mod(fact.at(-1)*BigInt(j))
for(let j=1;j<=32;j++){
 let v=0n
 for(let t=0;t<j;t++)v+=div(fact[j+1],fact[t]*fact[j+1-t])*B[t]
 B.push(div(-v,BigInt(j+1)))
}
let a=[1n],L=[0n],b=[0n]
for(let m=1;m<=16;m++){
 let d=BigInt(2*m),s=m%2?-1n:1n
 a.push(div(s,2n**d*fact[2*m+1]))
 let v=BigInt(m)*a[m]
 for(let j=1;j<m;j++)v-=BigInt(j)*L[j]*a[m-j]
 L.push(div(v,BigInt(m)))
 let ze=div(-s*B[2*m]*2n**(d-1n),fact[2*m])
 b.push(div((1n-inv(2n**(d-1n)))*ze,d))
 assert(mod(L[m]+div(ze,d))===b[m])
}
assert(b[1]===inv(24n));assert(mod(b[2]*576n)===div(7n,5n))
console.log('even reflection degrees 2...32 mod',p)
function rank(rows){
 let pivots=new Map()
 for(const source of rows){
  let r=source.slice()
  for(let i=0;i<r.length;i++){
   if(!r[i])continue
   const u=pivots.get(i)
   if(u){let t=r[i];r=r.map((x,j)=>mod(x-t*u[j]))}
   else {pivots.set(i,r.map(x=>div(x,r[i])));break}
  }
 }
 return pivots.size
}
// Jacobian at u1,v1,...,v(R+1),P,Z3,Z5,... with P specialized to 7.
for(let R=1;R<=32;R++){
 let n=R+3+Math.floor((R-1)/2)
 let basis=i=>Array.from({length:n},(_,j)=>j===i?1n:0n)
 let V=Array.from({length:R+1},(_,j)=>basis(j+1)),U=[basis(0)]
 for(let d=2;d<=R;d++){
  let r=basis(d)
  if(d%2){r[d]=p-1n;r[R+3+(d-3)/2]=inv(BigInt(d))}
  else{let m=d/2;r[R+2]=mod(BigInt(m)*b[m]*pow(7n,BigInt(m-1)))}
  U.push(r)
 }
 let t=rank(U.concat(V))
 assert(t===2*R+1-Math.max(0,Math.floor(R/2)-1))
 assert(rank(U.concat([basis(R+2)]))===R+1)
 let m=Math.floor(R/2)
 assert(rank(Array.from({length:m},(_,k)=>Array.from({length:m},(_,j)=>mod(BigInt(j+1)*b[j+1]*pow(BigInt(k+1),BigInt(j))))))===m)
 if(R<=4)console.log({R,joint:t,evenPartialRank:m})
}
console.log('all finite checks passed')
