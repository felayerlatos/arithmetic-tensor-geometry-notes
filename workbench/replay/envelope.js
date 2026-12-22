// Two-moment envelope on a finite rectangle. No LP dependency or floating comparisons.
// Columns are (1, x, y); return an attaining law AND a global affine majorant.
// Both browser and Lab use this file. Python independently checks each cell.
(function (root, make) {
  const api = make();
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  else root.momentLab = api;
})(globalThis, () => {
  'use strict';
  const abs = x => x < 0n ? -x : x;
  function gcd(a,b) {
    a=abs(a); b=abs(b);
    while (b) [a,b]=[b,a%b];
    return a;
  }
  function frac(n,d) {
    if (d===0n) throw Error('singular');
    if (d<0n) { n=-n; d=-d; }
    const g=gcd(n,d);
    return d===g ? String(n/g) : String(n/g)+'/'+String(d/g);
  }
  function mean(s) {
    if(typeof s!=='string'||!/^-?(?:0|[1-9]\d{0,17})(?:\/[1-9]\d{0,17})?$/.test(s)) throw Error('mean');
    const [a,b=1n]=s.split('/').map(BigInt);
    return [a,b];
  }
  const int=n=>Number.isSafeInteger(n)&&Math.abs(n)<=1_000_000_000;
  function axis(a) {
    if(!Array.isArray(a)||!a.length||a.length>64||
       !a.every((x,i)=>int(x)&&(!i||a[i-1]<x))) throw Error('axis');
    return a;
  }
  function grid(input) {
    if(!input||typeof input!=='object') throw Error('grid');
    if(input.mode==='split'){
      const {odd:a,even:b}=input;
      if(!int(a)||a<1||a%2!==1||a>127||!int(b)||b<0||b%2!==0||b>126) throw Error('split');
      const u=Array.from({length:(a+1)/2},(_,i)=>2*i+1);
      const v=Array.from({length:b/2+1},(_,i)=>2*i);
      return {mode:'split',odd:a,even:b,x:u.map(i=>i*i),y:v.map(i=>i*i),mx:String(a),my:String(b),
              scores:u.map(i=>v.map(j=>Math.max(i,j)))};
    }
    if(input.mode!=='grid') throw Error('grid');
    const x=axis(input.x),y=axis(input.y),scores=input.scores;
    if(!Array.isArray(scores)||scores.length!==x.length||
       !scores.every(row=>Array.isArray(row)&&row.length===y.length&&row.every(int))) throw Error('scores');
    return {mode:'grid',x:[...x],y:[...y],mx:frac(...mean(input.mx)),my:frac(...mean(input.my)),
            scores:scores.map(row=>[...row])};
  }

  const det=m=>m.length===1 ? m[0][0] :
    m.length===2 ? m[0][0]*m[1][1]-m[0][1]*m[1][0] :
    m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1]) -
    m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0]) +
    m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]);
  const replace=(a,i,v)=>a.map((x,j)=>i===j?v:x);
  const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n);

  function solve(input) {
    const g=grid(input), nx=g.x.length,ny=g.y.length;
    const [p,q]=mean(g.mx),[r,s]=mean(g.my),den=q*s;
    const target=[den,p*s,r*q];
    for(const [idx,t] of [[1,g.x],[2,g.y]]) {
      if(target[idx]<den*BigInt(t[0])||target[idx]>den*BigInt(t.at(-1))) throw Error('outside');
    }
    // Drop constant coordinates; a point and a line are valid inputs too.
    const active=[0]; if(nx>1) active.push(1); if(ny>1) active.push(2);
    const project=t=>active.map(k=>t[k]), rhs=project(target);
    const points=g.scores.flatMap((row,i)=>row.map((z,j)=>({
      i,j,z:BigInt(z),a:project([1n,BigInt(g.x[i]),BigInt(g.y[j])])
    })));
    // Either triangle of the corner rectangle contains the target.
    const end=points.length-1;
    const base=active.length===3 ? [0,end,ny-1] : active.length===2 ? [0,end] : [0];
    let first=true;
    for (;;) {
      const mat=base.map(k=>points[k].a);
      const d=det(mat), sign=d<0n?-1n:1n, D=abs(d);
      if (!D) throw Error('singular');
      const bary=a=>base.map((_,i)=>sign*det(replace(mat,i,a)));
      const mass=bary(rhs);
      if (mass.some(x=>x<0n)) {
        if(first&&active.length===3){base[2]=end-ny+1;first=false;continue}
        throw Error('feasibility');
      }
      first=false;
      const z=base.map(k=>points[k].z);
      const dual=active.map((_,i)=>sign*det(mat.map((row,j)=>replace(row,i,z[j]))));
      const slack=pt=>dot(dual,pt.a)-pt.z*D;
      // Bland's rule, including equal ratios, avoids cycling on flat faces.
      const incoming=points.findIndex(pt=>slack(pt)<0n);
      if(incoming<0) {
        const plane=['0','0','0'];
        active.forEach((k,i)=>{plane[k]=frac(dual[i],D)});
        const cells=points.map(({i,j,z},k)=>{
          const b=base.indexOf(k);
          return {i,j,score:Number(z),gap:frac(slack(points[k]),D),
                  mass:b<0?'0':frac(mass[b],D*den)};
        });
        return {format:'moment-grid/v1',grid:g,plane,value:frac(dot(dual,rhs),D*den),cells};
      }
      const dir=bary(points[incoming].a);
      let out=-1;
      for(let i=0;i<base.length;i++) if(dir[i]>0n) {
        if(out===-1){out=i;continue}
        const cmp=mass[i]*dir[out]-mass[out]*dir[i];
        if(cmp<0n||(cmp===0n&&base[i]<base[out])) out=i;
      }
      if(out<0) throw Error('unbounded');
      base[out]=incoming;
    }
  }
  return {solve,grid};
});
