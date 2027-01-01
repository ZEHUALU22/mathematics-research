'use strict'
// Numerical cross-check of the integrals in Section 5, followed by exact
// integer tests of the Euler--Maclaurin correction. No interval claims.
const assert=require('node:assert/strict')
const fact=n=>{let y=1;while(n>0)y*=n--;return y}
const H=n=>{let t=0;for(let j=1;j<=n;j++)t+=1/j;return t}
const choose=(n,j)=>fact(n)/fact(n-j)/fact(j)
const B=[1,-.5,1/6,0,-1/30,0,1/42,0,-1/30,0,5/66,0,-691/2730,0,7/6,0,-3617/510,0,43867/798,0,-174611/330,0,854513/138,0,-236364091/2730,0,8553103/6,0,-23749461029/870,0,8615841276005/14322,0,-7709321041217/510]
const b=l=>B[l+1]*(-1)**(l+1)/fact(l+1)
const r=n=>Array.from({length:n+1},(_,i)=>(-1)**i*b(n-1-i)*H(i+1)/fact(i+1)).reduce((s,x)=>s+x,0)
const gamma=.57721566490153286061
// Expand the subtracted series directly near zero to avoid cancellation.
function kernel(t,n){
 if(t<=1.5){let y=0;for(let j=B.length-2;j>=n+1;j--)y=y*t+b(j);return y*Math.exp(-t)}
 let y=1/(-Math.expm1(-t))
 for(let j=-1;j<=n;j++)y-=b(j)*t**j
 return y*Math.exp(-t)*t**(-n-1)
}
function integral(n,N){
 const h=60/N
 let s=kernel(0,n)+kernel(60,n),c=0
 for(let i=1;i<N;i++){
  let q=(i%2?4:2)*kernel(i*h,n)-c,t=s+q;c=(t-s)-q;s=t
 }
 return (s-c)*h/3
}
function zetaEvenOdd(k){
 let y=0,N=80
 for(let j=1;j<N;j++)y+=j**(-k)
 y+=N**(1-k)/(k-1)+N**(-k)/2
 let f=k
 for(let j=1;j<=7;j++){
  y+=B[2*j]/fact(2*j)*f*N**(1-k-2*j)
  f*=(k+2*j-1)*(k+2*j)
 }
 return y
}
function oddS(n){
 // Evaluate the logarithmic derivative at positive weight by Euler--Maclaurin.
 let k=n+1,N=1024,s=0,L=Math.log(N)
 for(let j=1;j<N;j++)s-=Math.log(j)*j**(-k)
 s-=N**(1-k)*(L/(k-1)+1/(k-1)**2)+L*N**(-k)/2
 let f=k,d=1
 for(let j=1;j<=5;j++){
  s+=B[2*j]/fact(2*j)*(d-L*f)*N**(1-k-2*j)
  for(let u of [k+2*j-1,k+2*j]){d=d*u+f;f*=u}
 }
 return B[k]/k*(Math.log(2*Math.PI)+gamma-s/zetaEvenOdd(k))
}
for(let n=-1;n<=8;n++){
 const u=integral(n,120000)
 const S=n===-1?u:(-1)**(n+1)*fact(n)*(u-r(n))
 let expected=n===-1?gamma:n===0?.5*Math.log(2*Math.PI):n%2===1?oddS(n):
  (-1)**(n/2+1)*fact(n)*zetaEvenOdd(n+1)/(2**(n+1)*Math.PI**n)
 let diff=Math.abs(S-expected)
 console.log({n,S,expected,u,diff})
 assert.ok(diff<1e-9)
 if(n===1){assert.ok(Math.abs(Math.exp(S)-1.2824271291006226)<1e-12);assert.equal(r(1),-1/4)}
}
// Compare the product derivative with n! H_n in integer arithmetic.
for(let n=1n;n<=121n;n+=2n){
 let f=1n,d=0n,h=0n,m=1n
 for(let j=1n;j<=n;j++){
  d=-j*d+f;f=-j*f
  h=h*j+m;m*=j
 }
 assert.equal(d,h);assert.equal(-f,m)
}
console.log('61 exact odd-index checks passed.')
