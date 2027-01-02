'use strict';
// Independent verification by gcd index d. The least significant digit
// is v_3(d). Each bit encodes -1 (set) or +1 (clear), starting at d=3.
const fs=require('node:fs'),path=require('node:path'),a=require('node:assert/strict');
const bytes=fs.readFileSync(path.join(__dirname,'squarefree.bin'));
const sha=require('node:crypto').createHash('sha256').update(bytes).digest('hex');
a.equal(sha,'82d0b37e223d3c692143c2d02570b0809955c1f7e2007c52d5bec85cf2efd01e');
const primes=[3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n,47n];
const exponents=primes.map(()=>2);
const classes=exponents.reduce((c,k)=>c*(1+k),1);
const N=primes.reduce((n,p,i)=>n*p**BigInt(exponents[i]),1n);
a.equal(classes,4782969);
a.equal(N,307444891294245705n**2n);
a.equal(bytes.length,Math.ceil((classes-1)/8));
a.equal(bytes.length*8,classes-1);
let index=0,total=0n,plus=0n,minus=0n,neg=0;
const pos=primes.map(()=>0n),J=primes.map(()=>0n),V=primes.map(()=>0n);
function visit(i,size){
 if(i<0){
    if(index===0){a.equal(size,1n);index++;return}
    const b=index-1;
    const negative=bytes[b>>3]>>(b&7)&1;
    const W=negative?-size:size;
    index++;neg+=negative;total+=W;
    if(negative)minus+=size;else plus+=size;
    for(let k=0;k<primes.length;k++)if(V[k]){
       // The unscaled log coefficient is p J_p. Divide by p at the end.
       const p=primes[k];
       const c=W*V[k]+W/(p-1n);
       J[k]+=c;
       pos[k]+=negative?-c:c;
    }
    return;
 }
 const p=primes[i];
 let phi=1n;
 for(let v=0;v<=exponents[i];v++){
    V[i]=BigInt(v);
    visit(i-1,phi*size);
    phi=v===0?p-1n:p*phi;
 }
}
visit(primes.length-1,1n);
a.equal(index,classes);
a.equal(total,0n);
a.equal(neg,2384698);
a.equal(plus,minus);a.equal(plus+minus,N-1n);
for(let k=0;k<primes.length;k++){
 a.equal(pos[k],BigInt(exponents[k])*N);
 a.equal(J[k],0n);
}
console.log('sha256',sha);
console.log('N',String(N),'classes',index,'negative',neg,'positive',classes-1-neg);
console.log('positive and negative residues',plus,minus);
console.log('total and all prime-log coefficients',[total,...J].map(String).join(' '));
console.log('PASS');
