// node check-deletion.cjs  -- exact transcript enumeration, no dependencies.
'use strict';
const assert = require('node:assert/strict');
const bi = BigInt;
const gcd = (a,b)=> b ? gcd(b,a%b) : a;
const lcm = (a,b)=> a/gcd(a,b)*b;
const sum = a=>a.reduce((v,w)=>v+w,0n);
let graphs=0, paths=0, crossings=0, comparisons=0, groups=0, positive=0, strict=0;
function audit(n,q,code) {
  const V=Array.from({length:n},(_,i)=>i), A=V.map(()=>V.map(()=>0));
  for (let x of V) for(let y=0;y<x;y++){
    A[x][y]=A[y][x]=1+(code%q);
    code=Math.floor(code/q);
  }
  const D=V.reduce((s,j)=>lcm(s,bi(j+1)),1n), m=q+1;
  const act=(S,y,c)=>S.filter(x=>A[x][y]===c);
  const names=(S,y)=>new Set(S.map(x=>A[x][y]));
  const pairs=(S,c)=>bi(S.reduce((v,x)=>v+S.filter(z=>A[x][z]===c).length,0));
  const totals=Array(m+1).fill(0n), ledgers=new Map();
  function shortened(z,i) {
    const w=z.filter((row,j)=>i!==j);
    let T=V,b=1n;
    for (let [y,c] of w) {
      assert(T.includes(y));
      b*=D/bi(T.length);
      T=act(T,y,c);
    }
    return {T, weight:b*bi(T.length)};
  }
  // A transcript of length t has probability weight/(n D^t).
  function visit(S,z,base,peak) {
    const t=z.length, weight=base*bi(S.length);
    assert(S.length>0);
    totals[t]+=weight; ++paths;
    assert.deepEqual(S,V.filter(x=>z.every(([y,c])=>A[x][y]===c)));
    const erasures=[];
    for(let i=0;i<t;++i){
      const {T,weight:w}=shortened(z,i);
      assert(S.every(x=>T.includes(x)));
      peak=Math.max(peak,Math.ceil(T.length/S.length));
      erasures.push([T,w]);
      if(t<m) for(const y of S){
        // Conditional expectation of the next ratio, times |S|.
        let mass=0;
        for(let c of names(S,y))mass+=act(T,y,c).length;
        assert(mass<=T.length);
        ++crossings;
      }
    }
    for(let a=Math.max(1,peak);a<=n && t<m;++a) {
      for(let i=0;i<t;++i){
        const [T,w]=erasures[i], [y,c]=z[i];
        assert(weight*bi(n)<=bi(a)**bi(t-1)*w*D);
        ++comparisons;
        if(!c)continue;
        const U=z.map(([v,b],j)=>[i===j?-1:v,b]);
        const key=JSON.stringify([a,i,U]);
        if(!ledgers.has(key))ledgers.set(key,{T,c,a,w,rows:[]});
        const L=ledgers.get(key);
        assert.deepEqual(T,L.T);
        assert.equal(w,L.w);
        const r=bi(S.length), R=bi(T.length);
        const relaxed=sum(T.map(x=>bi(T.filter(v=>
           A[y][x]===c && A[y][v]===c && A[x][v]===c).length)));
        assert.equal(relaxed,pairs(S,c));
        const hit=pairs(S,c)*(D/r)**2n, tri=relaxed*(D/R)**2n;
        L.rows.push({y,weight,hit,tri});
      }
    }
    if(t===m)return;
    // Each new answer initially gives mean ratio equal to
    // the number of nonempty answer classes.
    for(let y of S) {
      let check=0n;
      for(let c of names(S,y)) {
        const next=act(S,y,c);
        check+=bi(next.length)*bi(S.length)*(D/bi(next.length));
        visit(next,z.concat([[y,c]]),base*(D/bi(S.length)),peak);
      }
      assert.equal(check,D*bi(S.length)*bi(names(S,y).size));
      assert(names(S,y).size<=m);
    }
  }
  visit(V,[],1n,1);
  for(let j=0;j<=m;++j)assert.equal(totals[j],bi(n)*D**bi(j));
  for(const {a,rows} of ledgers.values()){
    assert.equal(new Set(rows.map(r=>r.y)).size,rows.length);
    const mass=sum(rows.map(r=>r.weight));
    const hit=sum(rows.map(r=>r.weight*r.hit));
    const tri=sum(rows.map(r=>r.weight*r.tri));
    assert(tri<=hit && hit<=D*D*mass);
    assert(tri*bi(a)**2n>=hit);
    if(tri>0n)++positive;
    if(tri>0n && tri<hit)++strict;
    ++groups;
  }
  ++graphs;
}
for(const [n,q,count] of [[3,2,8],[4,2,64],[4,3,729],[5,2,1024],[6,3,19]]) {
  for(let i=0;i<count;i++)audit(n,q,n===6?(i*314159)%3**15:i);
}
assert(strict>0 && crossings>0);
console.log({graphs,paths,crossings,comparisons,groups,positive,strict});
console.log('PASS. Tiny graphs test the path identities and independent sampling, not the size hypothesis.');
