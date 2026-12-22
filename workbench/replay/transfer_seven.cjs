// Exact finite part of the seven-bit upper bound. No solver or external library.
// A unit-square law, followed by ONE primitive residual block and a restricted
// shift. The dimension-free reduction is proved in notes/TransferSeven.md.
'use strict';
const fs = require('node:fs'), path = require('node:path');
const seq = (n,f) => Array.from({length:n},(_,i)=>f(i));
const all = seq(64,i=>i), units = [1,3,5,7], mass = 64**3;

// E(k) on a 32 x 32 grid. For each u,v exactly a cyclic half-interval wins.
function shifts(A,B) {
  const diff = new Int32Array(128);
  let previous = 0;
  for (let u=B&1;u<64;u+=2) for (let v=A&1;v<64;v+=2) {
    const lo = ((u*v&64)-A*u-B*v)&127, hi = (lo+64)&127;
    diff[lo]++; diff[hi]--;
    if (hi<lo) previous++;
  }
  return seq(128,k=>previous+=diff[k]);
}

// When one slope is odd, normalize it to 1 and average over the 32
// rescalings of the other input. Even its free K,L,H may not vary with j.
function orbit() {
  const counts = all.map(b=>shifts(1,b));
  return all.map(b=>{
    const grid=[],carry=[];
    for (let j=0;j<32;j++) {
      const product=b*(1+4*j)**2;
      grid.push(counts[product&63]); carry.push(product&64);
    }
    let best=-1;
    for (let H=0;H<8;H++) for (let L=0;L<32;L++) for (let K=0;K<128;K++) {
      let s=0;
      for (let j=0;j<32;j++) s+=grid[j][(K+4*L*j+16*H*j*j+carry[j])&127];
      best=Math.max(best,s);
    }
    if (best%32) throw Error('nonintegral orbit bound');
    return best/32;
  });
}
function solve() {
  const caps=orbit();
  const W=all.map(A=>all.map(B=> (A|B)&1 ? caps[(A*B)&63] : Math.max(...shifts(A,B))));
  // Collapse EQUAL ROWS, not merely equal histograms of scores.
  const codes=[...new Set(W.map(r=>r.join(',')))];
  const category=W.map(r=>codes.indexOf(r.join(',')));
  const rep=codes.map((_,i)=>category.indexOf(i));
  const dim=rep.length;
  const R=rep.map(i=>rep.map(j=>2*(W[i][j]-528)));
  const dot=(x,y)=>x.reduce((s,z,i)=>s+z*y[i],0);
  const project=h=>R.map(r=>dot(r,h));
  const zeros=()=>Array(dim).fill(0);

  // D = 2048 * success - 1056 is the unit used throughout.
  // If one side is constantly compatible, the other can be held fixed.
  let againstOne=-Infinity;
  const free=[];
  for (const p of units) for (const c of all) {
    const h=zeros();
    for (const x of all) h[category[(p*x*x+c)&63]]++;
    free.push(h); againstOne=Math.max(againstOne,...project(h));
  }
  const arbitrary=Math.max(...free.map(h=>{
    const row=project(h);
    return Math.max(...free.map(g=>dot(row,g)));
  }))/64**2;
  const entries=[], bags=seq(5,()=>new Map());
  for (let v=0;v<=4;v++) {
    const blocks=v===4?['0']:['1','3','5','7','H','A'];
    for (const code of blocks) {
      const block=Array(64).fill(0);
      for (const y of all) for (const z of all) {
        const q=code==='H'?y*z:code==='A'?y*y+y*z+z*z:Number(code)*y*y;
        block[(q<<v)&63]++;
      }
      for (const p of units) {
        const law=Array(64).fill(0);
        for (const x of all) for (const t of all) law[(p*x*x+t)&63]+=block[t];
        for (let c=0;c<64;c+=1<<v) {
          const h=zeros();
          for (const t of all) h[category[(t+c)&63]]+=law[t];
          entries.push([v,p,code,c,h]);
          bags[v].set(h.join(','),h);
        }
      }
    }
  }
  const classes=bags.map(g=>[...g.values()]);
  // At every step |D|<=32, and all products/sums are exact below 2^42.
  const matrix=classes.map(u=>{
    const scoreRows=u.map(project);
    return classes.map(v=>{
      let best=-Infinity;
      for (const row of scoreRows) for (const h of v) best=Math.max(best,dot(row,h));
      if (!Number.isSafeInteger(best) || best*16%(mass*mass)) throw Error('scale');
      return best*16/(mass*mass);
    });
  });
  return {schema:'transfer-envelope/v1',caps,W,category,mass,entries,
          classCounts:classes.map(c=>c.length),maxD16:matrix,arbitrary,againstOne:againstOne/64};
}

if (require.main===module) {
  fs.writeFileSync(path.join(process.argv[2],'seven.json'),JSON.stringify(solve())+'\n',{flag:'wx'});
}
