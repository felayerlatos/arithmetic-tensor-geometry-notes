'use strict';
// One BigInt holds the values of one cell for all 1024 rules at once.
// The plane is infinite: a width-(4H+1) cone suffices for horizon H.
const OrbitGrid=(()=>{
  const all=(1n<<1024n)-1n, target=673;
  const bits=Array.from({length:1024},(_,i)=>1n<<BigInt(i));
  const family=bits[673]|bits[681]|bits[689]|bits[697];
  const rule=Array(10).fill(0n);
  for(let i=0;i<1024;i++)for(let j=0;j<10;j++)if(i&(1<<j))rule[j]|=bits[i];
  const filter=(a,b,c,d,e)=>{
    const lo=b^c^d^e,hi=b&c&d&e,mid=(b&c)^(d&e)^((b^c)&(d^e));
    const count=[~(lo|mid|hi),lo&~mid,mid&~lo,lo&mid,hi];
    let z=0n;
    for(let k=0;k<5;k++)z|=count[k]&((a&rule[2*k+1])|(~a&rule[2*k]));
    return z;
  };
  function grid(H=5){
    const B=2*H;
    let g=Array.from({length:2*B+1},()=>Array(2*B+1).fill(0n));g[B][B]=all;
    const sites=[];
    for(let t=1;t<=H;t++){
      const h=g.length-2,o=B-t;
      g=Array.from({length:h},(_,i)=>Array.from({length:h},(_,j)=>
        filter(g[i+1][j+1],g[i][j+1],g[i+2][j+1],g[i+1][j],g[i+1][j+2])));
      for(let y=t;y>=0;y--)for(let x=0;x<=y;x++){
        const signature=g[o+x][o+y],v=(signature&bits[target])?1:0;
        sites.push({t,x,y,key:[t,x,y].join(','),signature,v,hit:v?(all^signature):signature});
      }
    }
    return sites;
  }
  const sites=grid(), diag=sites.filter(p=>p.x===p.y);
  const preset=[
    [[2,2,2],[4,0,0],[4,1,1],[5,0,0],[5,1,1]],
    [[5,0,0],[2,1,1],[2,0,1],[4,0,3]]
  ].map(a=>a.map(q=>sites.find(p=>p.key===q.join(','))));
  const choices=[
    {sites:diag,test:preset[0],rivals:[645,929,773,553,505],weights:[1,1,1,1,1],cap:1},
    {sites,test:preset[1],rivals:[1,276,641,645,675,505],weights:[1,1,2,2,3,1],cap:3}
  ];
  const remain=selected=>Array.from(selected).reduce((z,p)=>z&~p.hit,all);
  const list=mask=>bits.flatMap((v,i)=>(v&mask)?[i]:[]);
  const hit=(q,r)=>!!(q.hit&bits[r]);
  function finish(choice,mask){
    // Exact residual set cover. Branch only on probes that remove one
    // required survivor. On equal coverage a single representative suffices.
    const bad=mask & ~family;
    if(!bad)return [];
    const start=choice.test.filter(p=>p.hit&bad);
    if(mask===all)return start;
    const options=[...new Map([...choice.sites,...start].map(p=>[p.hit&bad,p])).values()];
    const rows=options.filter(p=>p.hit&bad);
    const constraints=list(bad).map(r=>[bits[r],rows.filter(p=>hit(p,r))]).sort((a,b)=>a[1].length-b[1].length);
    const cache=new Map();
    function go(z,limit){
      if(!z)return [];
      if(!limit||(cache.get(z)||0)>=limit)return null;
      const [,usable]=constraints.find(([v])=>v&z);
      for(const p of usable){
        const tail=go(z&~p.hit,limit-1);
        if(tail)return [p,...tail];
      }
      cache.set(z,limit);return null;
    }
    for(let k=1;k<start.length;k++){const s=go(bad,k);if(s)return s}
    return start;
  }
  function read(m,t,x,y){
    const v=[t,x,y].map(x=>BigInt(x)).map(x=>(x<0n?-x:x).toString(2));
    if(BigInt(t)<0n)throw Error('Negative time');
    const length=Math.max(...v.map(s=>s.length));
    const [a,b,c]=v.map(s=>s.padStart(length,'0'));
    let state=0;
    for(let i=0;i<length;i++)state=m[0][state][4*Number(a[i])+2*Number(b[i])+Number(c[i])];
    return m[1][state];
  }
  return {all,grid,choices,remain,list,hit,read,finish,family,target};
})();
if(typeof module!=='undefined')module.exports=OrbitGrid;
