'use strict';
// Finite linear algebra for Sections 4, 6 and 7. Node.js >=18, no packages.
// Modular ranks witness lower bounds on rational ranks. This is not a
// verification of any transcendence or comparison theorem.
const assert = require('node:assert/strict');
const prime = 1000003;
const mod = a => (a % prime + prime) % prime;
for (let d=2; d*d<=prime; ++d) assert.notEqual(prime%d,0);
const gcd = (a,b) => b ? gcd(b,a%b) : a;
const vec = (n,f) => Array.from({length:n},(_,i)=>f(i));
function pow(x,n) {
  let z=1;
  for (;n;n=Math.floor(n/2),x=mod(x*x)) if(n%2) z=mod(z*x);
  return z;
}
function inv(a) { assert.ok(mod(a)); return pow(mod(a),prime-2); }
function basis(rows) {
  const piv=[];
  for(const row of rows) {
    const a=row.map(mod);
    for(let i=0;i<a.length;i++) if(a[i]) {
      if(!piv[i]) { const c=inv(a[i]); piv[i]=a.map(x=>mod(c*x)); break; }
      const v=a[i],b=piv[i];
      for(let j=i;j<a.length;j++) a[j]=mod(a[j]-v*b[j]);
    }
  }
  return piv.filter(Boolean);
}
function binom(n,i) { let z=1; for(let j=1;j<=i;j++)z=z*(n+1-j)/j; return z; }
const B=[1];
for(let n=1;n<10;n++) {
  let s=0; for(let i=0;i<n;i++)s=mod(s+binom(n+1,i)*B[i]);
  B.push(mod(-s*inv(n+1)));
}
function zeta(n,x) { // zeta(-n,x)
  let z=0;
  for(let i=0;i<=n+1;i++) z=mod(z*x+binom(n+1,i)*B[i]);
  return mod(-z*inv(n+1));
}
const counts={grids:0,relations:0,quotients:0,barnes:0,weights:0,betaSteps:0};
let primeLoss=null;
for(let q=1;q<=90;q++){
  const all=vec(q,i=>i+1),units=all.filter(a=>gcd(a,q)===1);
  const primes=all.filter(p=>p>1&&q%p===0&&all.every(d=>d===1||d>=p||p%d));
  const phi=units.length,omega=primes.length,odd=q>2?phi/2:0;
  const maxN=6,dim=(maxN+1)*q+omega;
  const blank=()=>new Array(dim).fill(0);
  const idx=(n,a)=>omega+n*q+a-1; // a=q stands for x=1
  const coord=(n,a)=>{const z=blank(); z[idx(n,a)]=1; return z;};
  let dist=[],hom=[];
  for(let n=0;n<=maxN;n++){
    for(const [j,p] of primes.entries())for(let a=1;a<=q/p;a++) {
      // x=pa/q. The p preimages have numerators a+u*q/p.
      const z=blank();
      z[idx(n,p*a)]--;
      for(let u=0;u<p;u++)z[idx(n,a+u*q/p)]+=pow(p,n);
      hom.push(z.slice(omega));
      z[j]=-zeta(n,mod(p*a*inv(q)));
      dist.push(z); counts.relations++;
    }
    dist=basis(dist);
    assert.equal((n+1)*q+omega-dist.length,(n+1)*phi+omega);
    counts.grids++;
    if(!n)for(let a=1;a<q;a++){
      const z=blank();z[idx(0,a)]++;z[idx(0,q-a)]++;
      hom.push(z.slice(omega));
    }
    hom=basis(hom);
    assert.equal((n+1)*q-hom.length,n*phi+1+odd);
    counts.quotients++;
    if(q===21&&n===0)primeLoss=phi-(basis([...dist,...units.map(a=>coord(0,a))]).length-dist.length);
    if(q>1&&n===1){
      const g=units.map(a=>{
        const z=blank(); // q log G(a/q), in terms of D_0,D_1
        z[idx(0,a)]+=a-q; z[idx(0,q)]-=a-q;
        z[idx(1,q)]+=q; z[idx(1,a)]-=q;
        return z;
      });
      g.push(coord(1,q)); // affine part of -log A
      assert.equal(basis([...dist,...g]).length-dist.length,phi+1);
      assert.equal(basis([...hom,...g.map(z=>z.slice(omega))]).length-hom.length,phi+1);
      // Test the extra log pi coordinate, including the denominator 2.
      // At odd q the new log 2 coordinate is independent of this grid.
      const logpi=coord(0,q);logpi[idx(0,q)]=-2;
      if(q%2===0)logpi[primes.indexOf(2)]=-1;
      else logpi.push(-1);
      assert.equal(basis([...dist,...g,logpi]).length-dist.length,phi+2);
      // After removing prime logarithms and constants the q=2 case
      // loses precisely one dimension. Its constant 1/8 still matters.
      assert.equal(basis([...hom,...g.map(z=>z.slice(omega)),logpi.slice(omega,dim)]).length
                   -hom.length,phi+2-Number(q===2));
      counts.barnes++;
    }
  }
  const label=(a,v)=>{const x=(a*v)%q;return x?q-x:0;};
  const w=all.slice(0,-1).map(a=>units.map(v=>label(a,v)));
  w.push(units.map(()=>q));
  assert.equal(basis(w).length,1+odd);counts.weights++;
  // Verify the telescope in Section 7 with exact integer weights.
  for(let a=1;a<q;a++) for(const v of units) {
    const d=q/gcd(a,q),x=a*v%q; let t=0;
    for(let j=1;j<d;j++){
      const y=(j*a*v)%q;
      const z=(x+y<=q)?q:0;
      assert.equal(z,label(a,v)+label(j*a,v)-label((j+1)*a,v));
      t+=z;counts.betaSteps++;
    }
    assert.equal(t,d*label(a,v));
  }
}
assert.ok(primeLoss>0);
console.log({prime,maxDenominator:90,maxOrder:6,...counts,degreeZeroLossAt21:primeLoss});
