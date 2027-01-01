'use strict';
const assert=require('node:assert/strict');
const P=[3,5,7];
const add=a=>a.reduce((x,y)=>x+y,0);
function weights(X){
 const W=[];
 for(let i=0;i<3**X.length;i++){
  let d=1,w=1;
  for(let j=0;j<X.length;j++){
   const e=Math.floor(i/3**j)%3,p=P[j];
   d*=p**e;
   if(e)w*=p**(e-1)*(p-X[j]);
  }
  W.push([d,w]);
 }
 return W;
}
const sort=a=>a.sort((x,y)=>x-y);
function all(ar,h,g){
 const H=add(ar);
 assert(ar.every(x=>x%g===0));
 const bits=new Uint8Array(H/g+1); bits[0]=1;
 let top=0;
 for(const w of ar){
   for(let j=top;j>=0;j--)if(bits[j])bits[j+w/g]=1;
   top+=w/g;
 }
 assert.equal(top,H/g);
 for(let j=h/g;j<=top-h/g;j++)assert(bits[j]);
 let last=0,gap=0;
 for(let j=0;j<=top;j++)if(bits[j]){gap=Math.max(gap,(j-last)*g);last=j}
 return gap;
}
const patt=X=>X.map(x=>x===1?'+':'-').join('');
const specs=[
 [2,4,3,0],[2,6,4,0],[4,0,1,0],[2,0,1,0],
 [6,0,1,0],[6,0,1,0],[2,4,4,0],[2,0,1,0]
];
for(let i=0;i<8;i++){
 const X=P.slice(0,3).map((_,j)=>i>>j&1?1:-1),[g,h,m]=specs[i];
 const W=weights(X);
 const H=sort(W.filter(([d])=>d!==1&&(g!==6||d!==3)).map(x=>x[1]));
 const gap=all(H,h,g);
 assert(gap===Math.max(g,4*(h>0)));
 let a=add(H.slice(0,m)),s=Infinity;
 assert(all(H.slice(0,m),h,g)<=gap);
 for(const w of H.slice(m)){s=Math.min(s,a-2*h+g-w);a+=w}
 assert(s>=0&&a===add(H)&&a*5>=gap*11025+100);
 assert.equal(a,[40884,21644,27624,14624,30816,16314,20824,11024][i]);
 assert.equal(s,[0,0,4,0,6,6,4,0][i]);
 assert.deepEqual(H.slice(0,m),[[4,6,8],[2,6,6,8],[4],[2],[6],[6],[4,4,6,12],[2]][i]);
 assert(a*1000>999*add(W.map(v=>v[1])));
 console.log(patt(X),g,h,a,gap,H.slice(0,m),s);
}
function modset(M,L){
 let S=new Set([0]);
 for(const n of L)for(const j of [...S])S.add((j+n)%M);
 return S;
}
for(const b of [2,4]){
 for(const residue of [2,4])assert(modset(6,[1,b,residue]).size===6);
 for(const t of [-3,3])for(const y of [1+b,1+b+6]){
  const K=((y+t)/2+6)%6;
  assert(modset(6,[1,b]).has(K));
 }
}
assert(modset(4,[1,2]).size===4);
// Independently enumerate the two target sums for all NEW primes at the
// smallest seed. Keep the full set of available sums for each triple.
const choices=new Map();
function can(X,t){
 const s=patt(X);
 if(!choices.has(s)){
  const W=weights(X).map(r=>r[1]),H=add(W);
  const table=new Uint8Array(H+1);table[0]=1;
  let a=0;
  for(const x of W){
   for(let j=a;j>=0;j--)if(table[j])table[j+x]=1;
   a+=x;
  }
  choices.set(s,[H,table]);
 }
 const [H,table]=choices.get(s);
 return Boolean(table[(H+t)/2]);
}
let yes=0,no=0,alt=0;
for(let p=11;p<=2205;p+=2){
 let prime=true;
 for(let q=3;q*q<=p;q+=2)if(p%q===0)prime=false;
 if(!prime)continue;
 const squares=new Set(Array.from({length:p-1},(_,k)=>(k+1)**2%p));
 const X=P.slice(0,3).map(r=>squares.has(r)?1:-1);
 const ok=[1,7].includes(p%8)||patt(X)!=='-+-';
 const t=(X[1]<0&&X[2]>0)?3:1;
 assert.equal(can(X,t)&&can(X,-t*p),ok);
 if(!ok){
  assert(!can(X,0));
  for(let j=1;j*p<=choices.get(patt(X))[0];j+=2)
     assert(!(can(X,j)&&can(X,-j*p)));
  no++;
 }else {yes++;if(!can(X,1)||!can(X,-p))alt++}
 if(p===101)assert(!ok);
 if(p===103)assert(ok&&!can(X,1));
}
assert.deepEqual([yes,no,alt],[303,21,81]);
console.log('PASS including every prime at the first step',yes,no,alt);
