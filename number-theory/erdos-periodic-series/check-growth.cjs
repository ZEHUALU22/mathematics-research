'use strict';
// Polynomial and integer checks for the proof counting exceptional periods.
const assert=require('node:assert/strict');
// Polynomials in y, coefficients in ascending order. Here a = 1+y.
function sum(...v){
  return Array.from({length:Math.max(...v.map(w=>w.length))},
      (_,i)=>v.reduce((r,w)=>r+(w[i]||0n),0n));
}
function mul(...v){
  return v.reduce((u,w)=>{
    const z=Array(u.length+w.length-1).fill(0n);
    for(let i=0;i<u.length;i++) for(let j=0;j<w.length;j++) z[i+j]+=u[i]*w[j];
    return z;
  },[1n]);
}
function pow(u,n){return mul(...Array(n).fill(u));}
const a=[1n,1n],ap=[2n,1n],am=[0n,1n],b=[1n,2n],c=[3n,2n];
// At d=1 write the lower bound as 1+a[(ka-1/2)(a-1)-(a+1)R].
// ka-1/2=(2a+5)/(10(2a-1)). This produces the numerator below.
const cubic=sum(mul([10n],b,sum(mul(a,ap),[-1n])),mul([-1n],a,am,[7n,2n]));
assert.deepEqual(cubic,sum(mul([18n],pow(a,3)),mul([7n],pow(a,2)),mul([-25n],a),[10n]));
const P=sum(mul(pow(mul([10n],a,ap),5),pow(b,8)),mul([-1n],pow(c,3),pow(cubic,5)));
assert.equal(P.length,19);
assert.deepEqual(P.flatMap((x,i)=>x<0n?[i]:[]),[9,10]);
assert.deepEqual([P[0],P[8],P[9],P[10],P[12]],
                 [500000n,8699929616n,-2052428025n,-4987049057n,14406021424n]);
for(const j of [8,12]) assert(P[j]+P[9]+P[10]>0n);
console.log('Coefficients of P(1+y):',P.map(String).join(' '));
// Algebra in the jump estimate, multiplied by 2*a*h. Both expressions
// have degree at most 4 in each variable, so the 5-point grids suffice.
// "k" is the independent variable kappa, "r" stands for R.
let checks=0;
for(let a=1n;a<=5n;a++) for(let b=1n;b<=5n;b++) for(let h=1n;h<=5n;h++)
  for(let k=0n;k<5n;k++) for(let r=0n;r<5n;r++){
    const time=2n*a*h*(2n-a-b)+a*h*(2n*k*a-1n)*(a-1n)*(b-1n);
    const jump=2n*(b-1n)*((1n-r)*(a+h)*(a+h-1n)-a*(a-1n));
    const formula=2n*a*h*(b-a)+2n*h*(h-1n)*(b-1n)
      +a*h*(2n*k*a-1n)*(a-1n)*(b-1n)-2n*r*(b-1n)*(a+h)*(a+h-1n);
    assert.equal(time+jump,formula);
    assert.equal((a+h)*(a+h-1n),2n*a*h+a*(a-1n)+h*(h-1n));
    checks++;
  }
assert.equal(9n*6n+17n*5n,139n); // (cutoff 9 + (17/2)*(5/3)) times 6
assert.equal((2n*7n+5n)*(7n-1n)*16n,12n*(7n+1n)*19n);
assert(19n*10n>11n*16n);
assert(2n*139n+6n<50n*6n);
// Exponents in the final extension, measured in powers of Y.
assert.equal(1000n*4n/5n,800n);
assert.equal(50n+1000n*9n/10n,950n);
assert.equal((800n-2n)/2n,399n);
assert(1000n-800n<201n && 201n<399n);
assert(1000n-201n>2n*399n && 1001n+201n<2n*602n);
assert(1253n*4n>1001n*5n && 399n*2n>602n);
for(const p of [83n,103n]){
  for(let i=2n;i*i<=p;i++) assert(p%i!==0n);
  assert.equal(p%4n,3n);
}
console.log('Polynomial identities at',checks,'grid points, cutoff and extension bounds passed.');
// The variant beta=65/128 changes only the coefficient multiplying (a-1).
// Evaluate the homogenized polynomial at two pairs of linear polynomials.
function variant(l,r){
  const b=sum(mul([2n],l),mul([-1n],r));
  const c=sum(mul([2n],l),r);
  const w=mul(l,sum(l,r));
  const base=sum(mul([18n],pow(l,3)),mul([7n],pow(l,2),r),
    mul([-25n],l,pow(r,2)),mul([10n],pow(r,3)));
  const q=sum(mul([128n],base),mul([10n],l,sum(l,mul([-1n],r)),b));
  const exact=sum(mul([2324n],pow(l,3)),mul([866n],pow(l,2),r),
    mul([-3190n],l,pow(r,2)),mul([1280n],pow(r,3)));
  assert.deepEqual(q,exact);
  return sum(mul(pow(mul([1280n],w),5),pow(b,8)),
             mul([-1n],pow(c,3),pow(q,5)));
}
for(const [l,r,m] of [[[1n,2n],[1n,1n],17179869184000000n],
                        [[2n,1n],[1n],337270589956907008n]]){
  const w=variant(l,r);
  assert.equal(w.length,19);
  assert.equal(w.reduce((x,y)=>x<y?x:y),m);
  assert(w.every(x=>x>0n));
}
assert((19n*64n-65n)*10n>11n*1024n);
assert.equal(4n*128n-65n,447n);
console.log('All 38 coefficients in the refined bound are positive.');
