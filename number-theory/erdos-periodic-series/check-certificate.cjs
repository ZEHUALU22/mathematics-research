'use strict';
// Standalone arithmetic certificate. With the TeX file present, also compare its lists.
// All numbers used in the proof are integers. No libraries beyond Node.js are needed.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const a = [5,7,13,19,29,31,37,41,43,47,59].map(BigInt);
const b = [3,11,17,23,53,61,67,71,73,79].map(BigInt);
const product = xs => xs.reduce((r,x) => r*x,1n);
const A = product(a), B = product(b), Q = (A*B)**2n;
const X = 92418685429745n, Z = -113529539786004n;
const oddPrimes = [];
for (let p=3n;p<=79n;p+=2n) if (oddPrimes.every(t => p%t!==0n)) oddPrimes.push(p);
assert.deepEqual([...a,...b].sort((x,y) => x<y?-1:x>y?1:0),oddPrimes);
assert.equal(A,1405816367229365n);
assert.equal(B,1144404362598981n);
assert.equal(A*X+B*Z,1n);
assert.equal(Q,2588309462198703271959095697387565905654221236823785225014225n);
const list = {
  h: "1 3835 689533 435975995 52367903417 5982197307359 73990335117335 108139720556105 281163273445873",
  v: "7 59 533 42253 10278905 1585903657 109803668455 14798067023467 73990335117335 108139720556105 200830909604195 281163273445873",
  k: "1 561 1207 42559 2773331 63548763 14151335649 1962957740307 15676772090397 67317903682293 381468120866327",
  g: "3 11 17 23 33 51 53 61 67 69 71 73 79 3621 63971 5816533 133780259 21271061181 742637483841 18760727255721 67317903682293",
  u: "1 17 53 561 3869 282003 18954231 1181480399 256996263777 4523337401577 16585570472449 67317903682293 381468120866327"
};
const source = path.join(__dirname,'erdos-periodic-series.tex');
const tex = fs.existsSync(source) ? fs.readFileSync(source,'utf8') : null;
const rows = [
  ['h',a, 0n,702908183614682n, 0n],
  ['v',a,-1n,130706002315192n,-B],
  ['k',b, 0n,572202181299490n, 0n],
  ['g',b, 0n,515437411406488n, Z],
  ['u',b, 1n,618411524014362n, X]
];
let count = 0;
for (const [name,primes,atZero,weight,total] of rows) {
  const m = product(primes);
  const ds = list[name].split(' ').map(BigInt);
  assert.equal(new Set(ds).size,ds.length);
  if (tex) {
    const prefix = '\\gcdlist{'+name+'}{';
    const parts = tex.split(prefix);
    assert.equal(parts.length,2);
    const printed = parts[1].split('}')[0].trim().split(/,\s*/).map(BigInt);
    assert.deepEqual(printed,ds);
  }
  let W=0n;
  for (const d of ds) {
    assert(d>0n && d<m && m%d===0n);
    W+=product(primes.filter(p => d%p!==0n).map(p => p-1n));
  }
  const sum=2n*W-(m-1n)+atZero;
  assert.equal(W,weight);
  assert.equal(sum,total);
  count+=ds.length;
  console.log(name, 'entries',ds.length,'positive weight',W,'sum',sum);
}
assert.equal(count,66);
// Check all abstract support patterns and both signs of every active entry.
const table=[[3,1,1],[2,4,2],[3,4,0]];
let trials=0;
for(let i=0;i<3;i++) for(let j=0;j<3;j++) for(let r=0;r<128;r++) {
  const s = e => (r>>e)&1 ? 1 : -1;
  const h=i===0?s(0):0, Tah=i===1?s(1):0, Tav=i===0?0:i===2?-1:s(2);
  const g=j===0?s(3):0, k=j===0?s(4):0, Tbu=j===0?0:j===2?1:s(5);
  const Tbk=j===1?s(6):0;
  const terms=[h*Tbu,Tah*(g-Number(j===2)),k*(h+Number(i===2)),Tbk*Tav];
  const nz=terms.flatMap((v,t)=>v===0?[]:[t+1]);
  assert.deepEqual(nz,table[i][j]?[table[i][j]]:[]);
  assert.equal(Math.abs(terms.reduce((x,y)=>x+y,0)),Number(i!==2||j!==2));
  trials++;
}
// Clear denominators AB^2 and A^2 B in the two brackets.
assert.equal(A*rows[4][4]+B*rows[3][4]-1n,0n);
assert.equal(A*B*rows[0][4]+B+rows[1][4],0n);
// Optimality within the two-block construction.
const phi = ps => product(ps.map(p=>p-1n));
const first20=oddPrimes.slice(0,-1);
assert.equal(4n*phi(first20)-product(first20),170580337011092323588538265n);
assert(2n*phi(a)<A && 2n*phi(b)<B);
console.log('Q =',String(Q),'\nverified',count,'entries,',trials,'support tests, both cancellations');
if (tex) console.log('The five lists in the TeX file match.');
