'use strict';
// All comparisons use integers, including the brackets for the real constants.
const assert = require('node:assert/strict');
function sieve(n) {
  const composite=new Uint8Array(n+1), primes=[];
  for(let p=2;p<=n;p++) if(!composite[p]) {
    primes.push(p);
    for(let j=p*p;j<=n;j+=p) composite[j]=1;
  }
  return primes;
}
const primes=sieve(44000);
const nil={P:1n,D:1n,N:0n,B:0n};
// lambda=N/P, S=B/D, L=P/(2D). Append the real weight a/b.
function add({P,D,N,B},b,a=1n) {
  assert(0n<=a && a<b);
  return {P:P*b,D:D*(b-a),N:N*b+P*a,B:B*(b-a)+D*a};
}
function value({P,D,N,B}) {
  return 2n*N*D*D + P*P*(B-2n*D); // numerator of W
}
const table=[];
for(const [y,count,stop] of [[3,11,37],[5,70,359],[7,276,1801],[11,874,6827],[13,1957,17021]]) {
  const candidates=primes.filter(x=>x>=y);
  let prev=nil, now=nil;
  for(let i=0;i<count;i++) {
    prev=now;
    assert(value(prev)<0n);
    now=add(prev,BigInt(candidates[i]));
  }
  assert(value(now)>0n);
  assert.equal(candidates[count-1],stop);
  // Independent exact check of the two terms with p=stop in the denominator.
  const p=BigInt(stop);
  assert.equal(now.N%p,prev.P%p);
  assert.notEqual(value(now)%p,0n);
  // Bisect the fractional atom x, recording a certified bracket for z*x.
  const scale=1n<<72n;
  let lo=0n,hi=scale;
  while(hi-lo>1n) {
    const mid=(hi+lo)>>1n;
    if(value(add(prev,p*scale,mid))>0n) hi=mid;
    else lo=mid;
  }
  assert(value(add(prev,p*scale,lo))<=0n && value(add(prev,p*scale,hi))>0n);
  table.push({y,count,stop,scaled_lower_zx:lo.toString(),scaled_upper_zx:hi.toString()});
}
console.log('Certified brackets for z*x in units of 2^-72',table);

// The small-prime gap. Omit prescribed primes and truncate at exact mass.
const cap=(skip,t)=>{
  const unit=1000000n;
  let row=nil;
  for(const j of primes) if(j>=3 && !skip.includes(j)) {
    const a=t*row.P-unit*row.N, b=unit*row.P;
    if(a*BigInt(j)<=b) {
      assert(a>0n);
      const out=add(row,b,a);
      assert.equal(unit*out.N,t*out.P);return out;
    }
    row=add(row,BigInt(j));
  }
  throw new Error('prime table too short');
};
const wden=({P,D})=>2n*P*D*D;
const set=list=>list.reduce((row,j)=>{
  assert(primes.includes(j));return add(row,BigInt(j));
},nil);
const P10=primes.slice(1,11), core=set(P10),p9=set(P10.slice(0,9));
const relaxed=set([...P10,61,42829]),actual=set([...P10,37,43]);
assert(4n*p9.B>5n*p9.D);
assert(1000000n*relaxed.N<1082114n*relaxed.P);
assert(1000000000n*value(relaxed)>2n*wden(relaxed));
assert(1000n*actual.N<1116n*actual.P);
const tm=1082113n,tp=1091740n;
assert(tp-1082114n===9626n);
assert(value(cap([],tm))<0n && value(cap([3],tp))<0n);
assert(1000n*value(cap([],tp))<16n*wden(cap([],tp)));
assert(1000000n*core.N<tm*core.P);
for (const extra of [[37],[41,43]]) {
  const r=set([...P10,...extra]);assert(1000000n*r.N>tp*r.P);
}
// Common denominator for W,D,J. C = P/(4D_den) - 4/9 - N/(3P).
function costs(row) {
  const {P,D,N}=row;
  const cnum=9n*P*P-16n*D*P-12n*D*N;
  const cden=36n*D*P;
  const unit=2n*cden*wden(row), w=2n*cden*value(row);
  const d=w-cnum*wden(row), j=4n*d-w;
  return {unit,w,d,j};
}
for(const [skip,num] of [[[31],180n],[[37,41,43],38n]]) {
  const {d,unit}=costs(cap(skip,tp));assert(1000000n*d < -num*unit);
}
for(const q of [41,43]) {
  const skip=[37,41,43].filter(p=>p!==q);
  const L=cap(skip,tm);assert(3n*L.B>4n*L.D);
  const {unit,w,d,j}=costs(cap(skip,tp));
  const {P,N}=set([...P10,q]);
  assert(tp*P>1000000n*N && d*486n<unit);
  assert(-9000000n*j*P > unit*((136800n+tp)*P-1000000n*N));
  assert(90000n*w<1414n*unit);
  const list=[0n];
  for(const p of [...P10.slice(1),q]) {
    const shift=P/BigInt(p);
    for(const x of list.slice())list.push(x+shift);
  }
  assert.equal(list.length,1024);
  const top=list.reduce((v,x)=> x>v && 10000n*x<1414n*P ? x:v,0n);
  assert(top*11339n===1551n*P && 10000n*top<1368n*P);
}
console.log('Strict gap at y=3: all rational bounds and 2048 subset sums hold.');
// Bound exp(t) by 48 Taylor terms past the constant and a geometric tail.
// t in (1,2), so the sum of all omitted terms is < 1/20 of term 48.
const den=10n**13n;
function expBounds(t) {
  assert(t>den && t<2n*den);
  let s=1n,d=1n,p=1n;
  for(let i=1n;i<=48n;i++) {
    p*=t; s=s*den*i+p; d*=den*i;
  }
  return [20n*s,20n*s+p,20n*d];
}
const lo=12897636566670n,hi=12897636566680n;
const [el,elu,ed]=expBounds(lo),[ehl,eh,ed2]=expBounds(hi);
assert.equal(ed,ed2);
assert(2n*ed*lo+el*(lo-2n*den)<0n && 2n*ed*hi+eh*(hi-2n*den)>0n);
assert(el*1000000n>3631928n*ed && eh*1000000n<3631929n*ed);
const bounds=[[(el-2n*ed)*den,2n*ed*hi],[(eh-2n*ed)*den,2n*ed*lo]];
for(const [n,d] of bounds) {
  assert(2n*n>d && n<d);
  assert(632646n*d<1000000n*n && 1000000n*n<632647n*d);
  const val=3000000n*n*(d-n);
  assert(697214n*d*d<val && val<697215n*d*d);
}
console.log('Taylor bounds verified for lambda_*, a, b, beta.');

// Check the integer rows, the common-column divisors, and the congruence
// on every other column away from the three chosen rows.
let seed=17021;
function bit() {
  seed=(Math.imul(seed,1664525)+1013904223)>>>0;
  return seed>>>31;
}
let triples=0,zero=0,common=0,other=0;
for(const list of [[3,5,7,11,13],[5,7,13,17,19,23,29],[3,5,7,11,13,17,19,23,29,31,37]]) {
  const p=list.map(BigInt),n=p.length,Q=p.reduce((a,b)=>a*b,1n);
  for(let trial=0;trial<52;trial++) {
    const A=Array.from({length:n},()=>Array(n).fill(0n));
    for(let i=0;i<n;i++) for(let j=0;j<=i;j++)
      A[i][j]=A[j][i]=trial===0 ? 0n : BigInt(bit());
    const F=A.map((row,i)=>(p[i]-1n)*row.reduce(
      (sum,x,j)=>sum+x*(Q/p[j])*(i===j ? 2n:1n),Q));
    for(let i=0;i<n;i++) for(let l=0;l<n;l++) {
      const rhs=(Q/p[l])*A[i][l]*(i===l ? -2n : p[i]-1n);
      assert.equal((F[i]-rhs)%p[l],0n);
    }
    for(let i=0;i<n;i++) for(let j=0;j<i;j++) for(let k=0;k<j;k++) {
      const det=(p[j]-p[i])*(F[k]-F[i])-(p[k]-p[i])*(F[j]-F[i]);
      triples++;
      if(det===0n) zero++;
      if(trial===0) assert.equal(det,0n);
      for(let l=0;l<n;l++) if(i!==l && j!==l && k!==l) {
        let [a,b,c]=[i,j,k];
        if(A[a][l]===A[b][l] && A[a][l]===A[c][l]) {
          common++; assert.equal(det%p[l],0n);
        } else {
          if(A[a][l]!==A[b][l]) [a,b,c]=A[a][l]===A[c][l]?[c,a,b]:[b,c,a];
          assert(A[a][l]===A[b][l] && A[b][l]!==A[c][l]);
          const res=(p[b]-p[a])*(p[c]-1n)*(Q/p[l])*(A[c][l]-A[a][l]);
          assert.equal((det-res)%p[l],0n); other++;
        }
      }
    }
  }
}
assert(zero>0 && zero<triples && common>0 && other>0);
console.log({triples,zero,common,other});
console.log('PASS: finite arithmetic checks only.');
