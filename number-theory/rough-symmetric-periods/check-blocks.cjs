'use strict';
// No external dependencies. Arithmetic tests use BigInt or exact small integers.
const assert=require('node:assert/strict');

// Inequalities for the limiting constants of the proof.
const D=1000n, qmax=2n*D;
assert(10n**9n > 16n*qmax*(8n*qmax+1n));
// The reserved degree ratio is 12*10^-12/log(2), and log(2)>1/2.
assert(24n<1000n);
assert(300n*4n<9n*D);
// Radial one-layer bound: 2*(3/2)^2 + D*(3*zeta+zeta^2) < 25.
const E=100n*D;
assert(18n*E*E+4n*D*(3n*E+1n)<100n*E*E);

// Construct finitely supported correlated row laws with given means.
// For each row the target sum is first rounded to within two.
// Resample a uniformly chosen coordinate and check the mean, range,
// and characteristic-function bound on a finite frequency grid.
let random=97;
function draw(n) {
  random=(Math.imul(random,1103515245)+12345)>>>0;
  return (random>>>8)%n;
}
let laws=0,samples=0,phases=0;
for(let q=1;q<=7;q++) for(let test=0;test<30;test++) {
  const sign=Array.from({length:q},()=>draw(2)?1:-1);
  // Original and signed means in units of 1/8. A lattice ticket has
  // probability 1/16, with exactly 8+mean tickets for the plus sign.
  const h=Array.from({length:q},()=>draw(5)-2), a=h.map((v,j)=>v*sign[j]);
  const Y=[];
  for(let offset=0;offset<16;offset++) {
    let pos=offset;
    const x=a.map((value,j)=>{
      pos+=8+value;
      const hit=pos>=16;
      if(hit) pos-=16;
      return (hit?1:-1)*sign[j];
    });
    const error=row=>row.reduce((s,v,j)=>s+(8*v-h[j])*sign[j],0);
    assert(Math.abs(error(x))<=16);
    for(let j=0;j<q;j++) for(let ticket=0;ticket<16;ticket++) {
      const y=x.slice(); y[j]=ticket<8+h[j]?1:-1;
      assert(Math.abs(error(y))<=32);
      Y.push(y);
    }
  }
  for(let j=0;j<q;j++) assert.equal(Y.reduce((s,y)=>s+8*y[j],0),h[j]*Y.length);
  // t_j in {0,pi/2}. The modulus is the absolute mean of a sign product.
  for(let mask=0;mask<(1<<q);mask++) {
    const J=a.map((_,j)=>j).filter(j=>mask&(1<<j));
    const m=Y.reduce((s,y)=>s+J.reduce((v,j)=>v*y[j],1),0);
    assert(32*q*Math.abs(m)<=Y.length*(32*q-15*J.length)); phases++;
  }
  laws++; samples+=Y.length;
}

// Check all used pairs are distinct, and that the triangle prescription
// has the desired sum at each vertex, including when 2 is not invertible.
let pairs=0;
for(const B of [80,81,193,256]) {
  const seen=new Set(),degree=Array(3*B).fill(0);
  const target=Array.from({length:3*B},()=>draw(201)-100);
  const sum=Array(3*B).fill(0);
  const rounds=Math.floor((B-1)/2);
  for(let j=0;j<rounds;j++) for(let i=0;i<B;i++) {
    const t=[i,B+(i+j)%B,2*B+(i+2*j)%B];
    for(let k=0;k<3;k++) {
      const [g,h,l]=[t[k],t[(k+1)%3],t[(k+2)%3]];
      const key=Math.min(g,h)+':'+Math.max(g,h);
      assert(!seen.has(key)); seen.add(key);
      degree[g]++; degree[h]++;
      const twice=target[g]+target[h]-target[l];
      sum[g]+=twice; sum[h]+=twice; pairs++;
    }
  }
  for(let i=0;i<3*B;i++) {
    assert.equal(degree[i],2*rounds);
    assert.equal(sum[i],2*rounds*target[i]);
  }
}

// One binary triangular block at a time on actual reciprocal primes.
// Integer units use the product of all 48 primes as common denominator.
const prime=x=>{for(let k=2;k*k<=x;k++) if(x%k===0) return false;return true;};
const z=997;
const P=Array.from({length:498},(_,i)=>z-i).filter(prime).slice(0,48).map(BigInt);
assert.equal(P.length,48);
const denom=P.reduce((a,b)=>a*b,1n),w=P.map(p=>BigInt(z)*denom/p);
const blocks=Array.from({length:3},(_,g)=>w.filter((x,i)=>i%3===g));
const vectors=blocks.map(u=>{
  const out=[];
  for(let mask=0;mask<65536;mask++) {
    const x=u.map((_,i)=>mask&(1<<i)?1n:-1n);
    const A=x.reduce((s,v,i)=>s+v*u[i],0n);
    if(A*32n>denom && A*16n<denom) out.push({x,A});
  }
  assert(out.length>3); return out;
});
let moves=0;
for(let round=0;round<64;round++) {
  const before=Array.from({length:48},()=>Array(48).fill(0n));
  const expected=Array(48).fill(0n),radial=Array(3).fill(0n);
  for(let g=0;g<3;g++) {
    const h=(g+1)%3;
    const {x,A}=vectors[g][draw(vectors[g].length)];
    const {x:y,A:B}=vectors[h][draw(vectors[h].length)];
    const sigma=draw(2)?1n:-1n;
    for(let i=0;i<16;i++) for(let j=0;j<16;j++) {
      const a=16*g+i,b=16*h+j,twiceEdge=1n+sigma*x[i]*y[j];
      assert(twiceEdge===0n||twiceEdge===2n);
      assert.equal(before[a][b],0n);
      before[a][b]=before[b][a]=twiceEdge-1n;
    }
    for(let i=0;i<16;i++) {
      expected[16*g+i]+=sigma*x[i]*B;
      expected[16*h+i]+=sigma*y[i]*A;
    }
    radial[g]+=sigma*A*B; radial[h]+=sigma*A*B; moves++;
  }
  const u=blocks.flat();
  const rows=before.map(row=>row.reduce((s,e,j)=>s+e*u[j],0n));
  assert.deepEqual(rows,expected);
  for(let g=0;g<3;g++)
    assert.equal(rows.slice(16*g,16*g+16).reduce((s,a,i)=>s+a*blocks[g][i],0n),radial[g]);
}
console.log({laws,samples,phases,pairs,moves,words:vectors.map(a=>a.length)});
console.log('PASS: finite checks only.');
