'use strict';
// Finite freedom of gcd signs at both minima. Run with Node.js >=18.
// The entries of the two binary tables and of reservoirs.json are the only inputs.
const fs=require('node:fs'),path=require('node:path'),a=require('node:assert/strict');
const read=name=>fs.readFileSync(path.join(__dirname,name));
const sum=v=>v.reduce((s,b)=>s+b,0n), abs=x=>x<0n?-x:x;
const dot=(v,w)=>sum(v.map((x,i)=>x*w[i]));
function exact(x,y){a.equal(x%y,0n);return x/y}
function integer(x){a(Number.isSafeInteger(x));return BigInt(x)}
const two=2n;
function range(row,n,step){
   // Subset sums cover [-lo,hi]. The first n shifts use an exact bit set.
   a(Number.isSafeInteger(n)&&n>0&&n<=row.length);
   const f=row.map(z=>exact(z,step));
   let bits=1n,base=0n;
   for(const z of f.slice(0,n)){
       a(abs(z)<=1000000n);
       bits|=bits<<abs(z);
       if(z<0n)base-=z;
   }
   a.equal((bits>>base)&1n,1n);
   let lo=0n,hi=0n;
   while(lo<base&&((bits>>(base-lo-1n))&1n))lo++;
   while((bits>>(base+hi+1n))&1n)hi++;
   for(const z of f.slice(n)){
      a(abs(z)<=lo+hi+1n);
      if(z<0n)lo-=z;else hi+=z;
   }
   return [lo*step,hi*step];
}
function check(data,sf){
 const p=(sf?[3,5,7,11,13,17,19,23,29,31,37,41,43,47]:
             [3,5,7,11,13,17,19,23,29,31,37,43]).map(BigInt);
 const e=p.map(q=>q===3n&&!sf?4:2),r=e.length;
 const stride=[],blank=()=>Array(r+1).fill(0n);
 let size=1;for(const n of e){stride.push(size);size*=n+1}
 const bytes=read(sf?'squarefree.bin':'signs.bin');
 a.equal(bytes.length,Math.ceil((size-1)/8));
 if((size-1)%8)a.equal(bytes.at(-1)>>((size-1)%8),0);
 const sign=i=>i===0?0n:1n-two*BigInt((bytes[(i-1)>>3]>>((i-1)&7))&1);
 const R=data.R.map(v=>v.map(integer)),c=data.c.map(integer);
 a.equal(R.length,r);a.equal(c.length,r);a(R.every(v=>v.length===r));
 const digits=i=>e.map((v,j)=>Math.floor(i/stride[j])%(1+v));
 function index(d){
    let x=abs(integer(d)),j=0;a(x>0n);
    for(let i=0;i<r;i++){
       let b=0;while(x%p[i]===0n){x/=p[i];b++}
       a(b<=e[i]);j+=b*stride[i];
    }
    a.equal(x,1n);return j;
 }
 function jet(i){
    const k=digits(i).map(BigInt);
    let w=1n;
    for(let j=0;j<r;j++)if(k[j])w*=(p[j]-1n)*p[j]**(k[j]-1n);
    return [w,...p.map((q,j)=>k[j]?exact(w*k[j]+exact(w,q-1n),q):0n)];
 }
 // Column l is the signed jet of a small list of divisors with equal total mass.
 const used=new Uint8Array(size);
 function mark(i){
    a(Number.isSafeInteger(i)&&i>0&&i<size&&!used[i]);used[i]=1;
 }
 const cap=[],one=10000n;
 a.equal(data.vector.length,r);
 for(let l=0;l<r;l++){
    const {t,idx,n0,step}=data.vector[l],h=integer(step);
    a(h>0n&&8n%h===0n);a(t.length&&t[0]>0);
    const offset=t.map(index),sg=t.map(x=>x>0?1n:-1n);
    const b=blank();
    for(let j=0;j<t.length;j++){
       const v=jet(offset[j]);
       for(let i=0;i<=r;i++)b[i]+=sg[j]*v[i];
    }
    a.equal(b[0],0n);
    const z=b.slice(1);
    for(let j=0;j<r;j++)a.equal(dot(R[j],z),j===l?2n:0n);
    const vals=idx.map(i=>{
       a(Number.isSafeInteger(i)&&i>=0&&i<size);
       const s=sign(i+offset[0]),g=digits(i),v=jet(i)[0],total=blank();
       for(let j=0;j<t.length;j++){
          const at=i+offset[j];
          a(digits(offset[j]).every((u,k)=>!u||!g[k]));
          mark(at);a.equal(sign(at),s*sg[j]);
          const w=jet(at);
          for(let k=0;k<=r;k++)total[k]+=sign(at)*w[k];
       }
       a.deepEqual(total,b.map(q=>q*s*v));
       return s*v;
    });
    cap.push(range(vals,n0,h).map(q=>q*one));
 }
 // Scale every sheared coordinate by 10000. The mass keeps its own units.
 function shear(v,subtract){
    const z=v.slice(1);
    return [v[0],...R.map((row,i)=>5000n*dot(row,z)-(subtract?c[i]*v[0]:0n))];
 }
 const pos=blank(),neg=blank();
 const moves=data.mass.map(i=>{
    mark(i);const v=jet(i),s=sign(i);
    a.equal(v[0]%256n,0n);a(v.slice(1).every(q=>q%16n===0n));
    const z=shear(v,true);
    for(let j=1;j<=r;j++){
       if(s*z[j]<0n)neg[j]-=s*z[j];else pos[j]+=s*z[j];
    }
    return s*v[0];
 });
 cap.unshift(range(moves,data.n0,256n));
 const B=BigInt(data.B),W=BigInt(data.W);
 a(B>0n&&B<W);
 // The pure pairs and the mixed positions reserved to solve the congruences.
const pivots = [
 {A:[15,21,33,39,51,57,63,69,77,87,93,111,129],
  B:[65,85,145,285],
  C:[[75,55],[115,95],[117,91],[155,135],[215,175],[247,143],[363,99]],
  D:[7161,195,2145,255]},
 {A:[15,21,33,39,51,57,63,69,77,87,93,111,123,129,141],
  B:[65,145,165,185,221,1025],
  C:[[45,35],[75,55],[115,95],[117,91],[175,155],[225,215],[245,235],[247,143],[363,99]],
  D:[5313,455,1845,255]}
];
function congruences(){
 const mod=[64n,...data.vector.map(v=>exact(integer(v.step),2n))];
 a(mod.slice(1).every(x=>x===2n||x===4n));a(p.every(q=>(q-1n)%32n!==0n));
 for(let i=0;i<r;i++)for(let j=0;j<r;j++)
   a.equal(abs(R[i][j])%2n,i===1&&p[j]%4n===3n?1n:0n);
 const seen=new Set();
 function move(d){
   const i=index(d),w=jet(i);
   a(i>0&&!used[i]&&!seen.has(i)&&w[0]<=B);
   seen.add(i);return w.map(q=>q*sign(i));
 }
 const add=(x,y,s=1n)=>x.map((v,i)=>v+s*y[i]);
 let pairs=0;
 for(let i=0;i<r;i++){
   a(e[i]%2===0);
   for(let j=1;j<=e[i]/2;j++){
     const d=Number(p[i])**j, f=Number(p[i])**(j+e[i]/2);
     a.equal(sign(index(d)),-sign(index(f)));
     const z=add(move(d),move(f));
     a(z.every(x=>x%4n===0n));pairs++;
   }
 }
 const {A:a0,B:b1,C:c1,D:h}=pivots[Number(sf)];
 const cols=new Map();
 for(const d of a0.concat(b1,c1.flat(),h)){
   const [w,...u]=move(d);a(digits(index(d)).filter(x=>x>0).length>=2);
   cols.set(d,[w,...R.map(row=>dot(row,u))].map(v=>exact(v,4n)));
 }
 function layer(col,j){
   const scale=1n<<BigInt(j);
   return col.reduce((z,t,i)=>{
     const v=(t%mod[i]+mod[i])%mod[i];
     a(v%scale===0n);
     return z|Number((v/scale)%2n)<<i;
   },0);
 }
 function full(cols,j){
    const b=Array(r+1).fill(0);
    a.equal(cols.length,mod.filter(x=>x>(1n<<BigInt(j))).length);
    for(let c of cols){
      while(c){
        const i=31-Math.clz32(c);
        if(!b[i]){b[i]=c;break}
        c^=b[i];
      }
      if(!c)return false;
    }
    return true;
 }
 a(full(a0.map(d=>layer(cols.get(d),0)),0));
 a.equal(h.length,4);h.forEach((d,j)=>a(full([layer(cols.get(d),j+2)],j+2)));
 const base=b1.map(d=>layer(cols.get(d),1));
 let count=0;
 for(let m=0;m<(1<<c1.length);m++){
    const bits=c1.map(([d,f],j)=>layer(add(cols.get(d),cols.get(f),(m>>j)&1?-1n:1n),1));
    if(full(base.concat(bits),1))count++;
 }
 a.equal(count,sf?128:32);
 const held=seen.size-pairs;
 a.equal(held,sf?57:48);
 console.log({pairs,held,count,ranks:Array.from({length:6},(_,j)=>mod.filter(x=>x>(1n<<BigInt(j))).length)});
 return {held,bonus:sf?7:5};
}
const {held,bonus}=congruences();
 const base=stride[Math.floor(r/2)];
 const left=Array.from({length:base},(_,i)=>shear(jet(i),true));
 const right=Array.from({length:size/base},(_,j)=>shear(jet(j*base),false));
 // Cumulants use the product rule for the first moments. A shift occurs once.
 let low=0,mid=0,reserved=0;
 const all=blank(),mean2=blank(),radius2=blank(),var4=blank();
 for(let b=0;b<right.length;b++){
    const y=right[b];
    for(let u=0;u<left.length;u++){
       const i=b*base+u,x=left[u],sg=sign(i),w=x[0]*y[0];
       const small=i>0&&!used[i]&&(w<=B||(100n*w<=101n*B&&w%256n===0n));
       const middle=i>0&&!used[i]&&100n*w>101n*B&&100n*w<=(sf?104n:105n)*W&&w%256n===0n;
       if(small)low++;if(middle)mid++;if(used[i])reserved++;
       for(let j=0;j<=r;j++){
          const z=j===0?w:x[j]*y[0]+y[j]*x[0];
          const v=sg===0n?0n:sg===1n?z:-z;
          all[j]+=v;
          if(small||middle)mean2[j]+=v;
          if(small)radius2[j]+=abs(z);
          if(middle)var4[j]+=z*z;
       }
    }
 }
 a.deepEqual(all,blank()); // R is invertible, hence the original jets vanish.
 const den=10n**10n;
 let failure=0n;
 const terms=[];
 for(let j=0;j<=r;j++){
    // A positive net move needs a negative correction, and conversely.
    const high=2n*cap[j][0]-mean2[j]-radius2[j]-2n*pos[j];
    const lowgap=2n*cap[j][1]+mean2[j]-radius2[j]-2n*neg[j];
    const gap=high<lowgap?high:lowgap;
    a(gap>0n);
    const q=(3n*var4[j]**2n*den+gap**4n-1n)/(gap**4n);
    terms.push(String(q));failure+=q;
 }
 a(2n*failure<den);
 a.equal(failure,sf?4842102612n:4884874072n);
 a.equal(low,sf?4162675:669534);a.equal(mid,sf?449777:142495);
 a.equal(reserved,sf?3995:2887);
 const free=low-held,extensions=mid-1+bonus;
 a.equal(free,sf?4162618:669486);a.equal(extensions,sf?449783:142499);
 console.log({sf,size,reserved,low,mid,held,bonus,free,extensions,
              bits:free+extensions,tailNumerators:terms,denominator:String(den),
              failureUpperNumerator:String(failure)});
}
const rows=JSON.parse(read('reservoirs.json'));
a.equal(rows.length,2);
check(rows[0],false);check(rows[1],true);
console.log('PASS');
