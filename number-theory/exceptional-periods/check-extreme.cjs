'use strict';
const assert=require('node:assert/strict');
const primes=[3,5,7,11,13,17];
const asc=(a,b)=>a<b?-1:a>b?1:0;
let a=[1n];
for(let q of primes.map(BigInt)){
 a=a.flatMap(w=>[w,w*(q+1n),w*(q+1n)*q]);
}
a.sort(asc);
assert.deepEqual(a.slice(0,4),[1n,4n,6n,8n]);
let S=18n,margin=18n;
for(let w of a.slice(4)){
 assert(w%2n===0n&&w<=S-6n);
 margin=w<S-6n-margin?margin:S-6n-w;
 S+=w;
}
console.log('core',a.length,'sum with 1',S+1n,'least slack',margin);
for(let q of primes){
 let A=[1n];
 for(let r of primes)if(q!==r)A.push(...A.map(x=>x*BigInt(r)));
 let g=0n,z=0n;
 for(let w of A.sort(asc)){if(w-z>g)g=w-z; z+=w;}
 assert(10n*BigInt(q+1)*g<=7n*z);
 assert.equal(g,[25018n,5334n,354n,2n,2n,2n][primes.indexOf(q)]);
 assert.equal(z,[145152n,96768n,72576n,48384n,41472n,32256n][primes.indexOf(q)]);
 console.log(q,g,z);
}
function power(a,b,m){
 let x=1n;
 while(b>0){if(b&1n)x=x*a%m;a=a*a%m;b>>=1n;}
 return x;
}
const p=193n*2n**100n+1n;
assert.equal(p,244656565844048274488863718637569n);
assert.equal(power(3n,(p-1n)/2n,p),p-1n);
assert((2n**100n+1n)**2n>p);
let m=1n;
for(let i=3;i<=79;i+=2){
 let prime=true;for(let j=2;j*j<=i;j++)if(i%j===0)prime=false;
 if(!prime)continue;
 const q=BigInt(i);
 if(q>7n) assert(5n*q<=m*m);
 m*=q;
}
assert(m===1608822383670336453949542277065n&&p>m&&5n*p<=m*m);
assert.equal(p%8n,1n);assert.equal(83n*m%4n,3n);
console.log('prime',p,'root',m);
console.log('exceptional period with no gcd witness',m*m*p*p);
console.log('PASS');
