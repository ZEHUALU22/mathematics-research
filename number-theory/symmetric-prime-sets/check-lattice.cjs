'use strict';
// Test integer identities only. The small sets below need not be admissible.
// Some q are formal odd integers to include all boundary residues.
const assert=require('node:assert/strict');
const gcd=(a,b)=>b?gcd(b,a%b):a;
const divisible=(x,m)=>x%m===0n;

const prod=z=>z.reduce((x,y)=>x*y,1n);
const dot=(x,y)=>x.reduce((z,t,i)=>z+t*y[i],0n);
function column(P,x) {
  const w=prod(P.map((p,i)=>x[i]?(p-1n)*p**(x[i]-1n):1n));
  const j=P.map((p,i)=>{
    if(!x[i])return 0n;
    const num=w*(x[i]*(p-1n)+1n),den=p*(p-1n);
    assert(divisible(num,den));
    return num/den;
  });
  return [w,...j];
}
function* box(side,pre=[]) {
  if(side.length===pre.length){yield pre;return;}
  for(let t=0n;t<=side[pre.length];t++)yield* box(side,pre.concat(t));
}
let boxes=0,columns=0,totalChecks=0;
for(const numbers of [[3,5,7],[5,13,17],[7,13,19],[17,97,113],[31,61,151]]) {
  const P=numbers.map(BigInt), f=P.map(p=>p-1n),g=f.reduce(gcd);
  for(const e of box([5n,6n,4n])) {
    if(e.some(a=>a===0n))continue;
    const A=prod(P.map((p,i)=>p**e[i]));
    const v=Array(P.length).fill(0n);
    let u=0n;
    for(const x of box(e)) {
      if(x.every(a=>a===0n))continue;
      const [w,...j]=column(P,x); ++columns;
      assert(divisible(w-dot(f,j),g*g));
      u+=w;
      P.forEach((p,i)=>v[i]+=j[i]);
      // The scalar multiplying the shear matrix is a pure prime.
      P.forEach((p,i)=>{
        if(x[i]===0n)return;
        const y=x.slice();++y[i];
        assert.deepEqual(column(P,y),[p*w,...j.map((z,k)=>p*z+(i===k?w:0n))]);
      });
    }
    ++boxes; assert.equal(u,A-1n);
    assert.deepEqual(v,P.map((p,i)=>A/p*e[i]));
    const ok=v.every(z=>divisible(z,2n)) && divisible(u-dot(f,v),2n*g*g);
    const root=prod(P.map((p,i)=>p**(e[i]/2n)));
    assert.equal(ok,root*root===A && divisible(root-1n,2n*g));
    totalChecks+=+ok;
  }
}
console.log({boxes,columns,totalChecks});

// Eliminate the three layers a second way by enumerating the two signs.
let checks=0,accepted=0,edge=0;
for(const P of [[3n,5n],[5n,13n],[7n,13n],[13n,37n],[17n,41n],[31n,61n],[41n,61n]]){
 const g=gcd(P[0]-1n,P[1]-1n),u=P.map(p=>(p-1n)/g),T=v=>u[0]*v[0]+u[1]*v[1],g2=g*g;
 const solve=r=>{for(let a=0n;a<g;a++)for(let b=0n;b<g;b++)if(divisible(T([a,b])-r,g))return [a,b];throw Error('Bezout')};
 for(let i=1n;i<=4n;i++)for(let j=1n;j<=4n;j++){
  const a=[i,j],n=P[0]**i*P[1]**j,A=n*n,R=P.map((p,l)=>A/p*a[l]),D=A-1n-2n*g*T(R);
  assert(divisible(D-g2*T(a),2n*g2));
  for(let q=3n;q<4n*g2+6n;q+=2n){
   if(gcd(q,n)!==1n)continue;
   const k=q-1n; checks++;
   let passes=false;
   for(const e1 of [-1n,1n])for(const e2 of [-1n,1n]){
    const first=e1+(2n*q-1n)*e2;
    const second=k*e1+q*k*e2+q*q*D;
    if(divisible(first,2n*g)&&divisible(second,2n*g2))passes=true;
   }
   assert.equal(passes,divisible(n*q-1n,2n*g));
   assert.equal(passes,divisible(n-q,2n*g));
  }
  // Test the six closest permitted classes below n, including n-2g.
  for(let r=1n;r<=6n;r++){
   const q=n-2n*r*g,k=q-1n;
   if(q<3n||gcd(q,n)!==1n)continue;
   edge+=+(r===1n); accepted++;
   const m=(A-1n-k*k)/2n,H=k*g;
   assert.equal(m,(2n*g*r+1n)*k+((2n*g*r+1n)**2n-1n)/2n);
   assert(2n*H<m);
   const C0=solve(-k/g),J=R.map((v,l)=>v+k*C0[l]+H*BigInt(3*l-1));
   assert(divisible(m-g*T(J),g2));
   const C=J.map((v,l)=>(v-R[l])/k),B2=solve(-D/(2n*g)),B1=C.map((v,l)=>v-q*B2[l]);
   const V=[C.map(x=>-2n*k*x),B1.map(x=>2n*x),B2.map(x=>2n*x)];
   const U=[k*k,1n-2n*q,1n],E=[0n,-1n,1n];
   const sum=X=>X[0]+k*X[1]+q*k*X[2];
   assert.equal(sum(U),0n);assert.equal(U[1]+(2n*q-1n)*U[2],0n);
   for(let l=0;l<2;l++)assert.equal(sum(V.map(row=>row[l])),0n);
   for(let l=0;l<3;l++)assert(divisible(U[l]-E[l]-g*T(V[l])-D,2n*g2));
  }
 }
}
console.log({checks,accepted,edge});
assert.deepEqual([checks,accepted,edge],[47232,607,112]);
