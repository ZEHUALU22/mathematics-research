'use strict';
// Compare direct signed sums with the finite integer-state recurrence.
// Nonzero target tests prevent agreement on empty zero fibers alone.
const assert=require('node:assert/strict');
const plus=(x,y,s=1n)=>x.map((a,i)=>a+s*y[i]);
const zero=[0n,0n,0n];
function put(H,x,n) {
  const k=x.join(',');
  if(H.has(k))H.get(k).n+=n;
  else H.set(k,{x,n});
}
function law(cols) {
  let H=new Map(); put(H,zero,1n);
  for(const a of cols){
    const K=new Map();
    for(const {x,n} of H.values()){
      put(K,plus(x,a),n); put(K,plus(x,a,-1n),n);
    }
    H=K;
  }
  return H;
}
function verify(p,q,height,width) {
  const phi=(p,a)=>!a?1n:(p-1n)*p**(a-1n);
  // Local moment from consecutive differences of the total.
  const moment=(p,a)=>!a?0n:a*p**(a-1n)-(a>1n?(a-1n)*p**(a-2n):0n);
  const F=(i,j)=>[phi(p,i)*phi(q,j),moment(p,i)*phi(q,j),phi(p,i)*moment(q,j)];
  const A=x=>[p*x[0],x[0]+p*x[1],p*x[2]];
  function inverse(y){
    const x=[y[0]/p,(p*y[1]-y[0])/(p*p),y[2]/p];
    return A(x).every((v,i)=>v===y[i])?x:null;
  }
  const cols=[],s0=[],s1=[];
  for(let i=0n;i<=height;i++)for(let j=0n;j<=width;j++){
    if(!i&&!j)continue;
    const col=F(i,j); cols.push(col);
    if(i===0n)s0.push(col);
    if(i===1n)s1.push(col);
    if(i>0n)assert.deepEqual(A(col),F(i+1n,j));
  }
  const direct=law(cols),base=law(s0),steps=law(s1);
  const mass=[...direct.values()].reduce((s,b)=>s+b.n,0n);
  assert.equal(mass,1n<<BigInt(cols.length));
  const stride=Math.max(1,Math.floor(direct.size/100));
  const targets=[...direct.values()].filter((_,i)=>i%stride===0).map(b=>b.x);
  targets.push(zero,[1n,1n,-1n],[0n,0n,1n]);
  let hits=0;
  for(const target of targets) {
    let H=new Map();
    for(const {x,n} of base.values())put(H,plus(x,target,-1n),n);
    for(let j=1n;j<=height;j++){
      const K=new Map();
      for(const {x,n} of H.values())for(const {x:y,n:m} of steps.values()){
        const z=inverse(plus(x,y)); if(z)put(K,z,n*m);
      }
      H=K;
    }
    const value=H.get('0,0,0')?.n??0n;
    assert.equal(value,direct.get(target.join(','))?.n??0n);
    if(value)hits++;
  }
  assert(hits>=100);
  console.log({p,q,height,width,choices:mass,tests:targets.length,hits});
}
for(const [p,q] of [[3n,5n],[5n,7n],[7n,3n]]) {
  verify(p,q,6n,1n);
  verify(p,q,4n,2n);
}
