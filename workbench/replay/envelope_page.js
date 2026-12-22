'use strict';
(() => {
  const $ = id => document.getElementById(id);
  const put = (id, zh, en=zh) => deskLang.set($(id), zh, en);
  const table = $('tableText');
  let current = null;
  const presets=[];
  deskLang.start({'模型':'Model'});
  function number(text) {
    if (!/^-?\d{1,11}$/.test(text.trim())) throw Error('number');
    return Number(text);
  }
  const vector = text => text.trim().split(/[\s,，]+/).map(number);
  function input() {
    if ($('type').value==='split')
      return {mode:'split',odd:number($('odd').value),even:number($('even').value)};
    return {mode:'grid',x:vector($('x').value),y:vector($('y').value),
      mx:$('mx').value.trim(),my:$('my').value.trim(),
      scores:table.value.trim().split(/[\n;；]+/).map(vector)};
  }
  function plane([c,a,b]) {
    return 'Z ≤ '+c+[[a,'X'],[b,'Y']].map(([q,s])=>
      q==='0'?'':(q.startsWith('-')?' − ':' + ')+q.replace(/^-/,'')+'·'+s).join('');
  }
  function cell(tr,tag,text) {
    const el=document.createElement(tag);
    el.textContent=text;
    tr.append(el);
    return el;
  }
  function render(doc) {
    const {grid:g,plane:p,value,cells}=doc, split=g.mode==='split';
    const u=split?g.x.map(Math.sqrt):g.x, v=split?g.y.map(Math.sqrt):g.y;
    const positive=cells.filter(t=>t.mass!=='0');
    put('value',value);
    put('dual',plane(p)+'\nE[X] = '+g.mx+'     E[Y] = '+g.my);
    put('count',cells.length+' 格 · '+positive.length+' 个正权格',cells.length+' cells · '+positive.length+' active');
    put('bound',split?'X = A²，Y = B²，Z = max(|A|, |B|)。':'X、Y 是表中坐标，Z 是原始分数。',
      split?'X = A², Y = B², Z = max(|A|, |B|).':'X and Y are grid coordinates, Z is the input score.');
    $('notice').dataset.alert='no';
    const capTest=!split&&g.x.join(',')==='0,1,2,3,4'&&g.y.join(',')==='0'&&
      g.scores.flat().join(',')==='0,10,20,28,35'&&g.mx==='7/3'&&g.my==='0';
    if(capTest){
      put('notice','五格辨认：横轴是查询上限，得分为检出率 × 35。按 2:1 混合两格和三格的最优方案，得到 (68/3)/35 = 68/105。联合设计能到 70/105。证明还要用到共同对手 1。',
        'Five probes: X is the query cap. Scores are 35 times the detection rates. A 2:1 mix of optimal two- and three-probe tests gives (68/3)/35 = 68/105. Joint design reaches 70/105. The proof also needs the common rival 1.');
    }else if(split&&[9,11].includes(g.odd+g.even)&&g.even>0) {
      const cap=(g.odd+g.even+8)+'/6';
      if(g.odd===7&&g.even===4) {
        $('notice').dataset.alert='yes';
        put('notice','超过 19/6，差 1/12。这是放松约束后才出现的分布，并不是协议反例。真实平移中，不同切分必须共享同一个输入。',
          'This exceeds 19/6 by 1/12. It is a witness for the relaxation, not a protocol. All cuts of genuine translates must use the same input.');
      } else {
        put('notice','未超过 '+cap+'。单用这两个二阶矩就足以排除这一切分。',
          'At most '+cap+'. These two second moments suffice to rule out an improvement for this cut.');
      }
    } else put('notice','只保证给定均值和分数表下可达。若原问题限制了格子间的依赖，还要另证。',
      'Attainment holds for this table and its two means. Extra dependencies from the original problem need a separate argument.');
    $('head').replaceChildren();$('cells').replaceChildren();$('support').replaceChildren();
    const header=$('head').insertRow();
    cell(header,'th',split?'|A| ∖ |B|':'X ∖ Y');
    for(const y of v) cell(header,'th',String(y));
    for(const x of u) cell($('cells').insertRow(),'th',String(x));
    for(const {i,j,score,mass,gap} of cells) {
      const td=cell($('cells').rows[i],'td',String(score)), mark=document.createElement('span');
      if(mass!=='0'){
        mark.textContent='p = '+mass;td.className='hit';
        const span=document.createElement('code');
        span.textContent='p('+u[i]+', '+v[j]+') = '+mass;
        $('support').append(span);
      } else {
        mark.textContent='Δ = '+gap;
        if(gap==='0')td.className='tight';
      }
      td.append(mark);
    }
    for(const t of presets) t.b.setAttribute('aria-pressed',String(split&&t.a===g.odd&&t.e===g.even));
    $('result').hidden=false;
    $('save').disabled=false;
  }
  function invalidate() {
    current=null;
    $('err').hidden=true;$('save').disabled=true;$('result').hidden=true;
    for(const t of presets)t.b.setAttribute('aria-pressed','false');
    put('value','—');put('dual','');put('bound','');
    put('notice','输入已改。请重新求解。','Input changed. Solve again.');
  }
  function solve() {
    invalidate();
    try {current=momentLab.solve(input());render(current)}
    catch (e) {
      const err={
        axis:['坐标必须严格递增，最多 64 项。','Each axis must be strictly increasing, with at most 64 entries.'],
        outside:['均值超出坐标的范围，没有可行分布。','A mean is outside its axis. No feasible distribution.'],
        split:['a 用 1–127 的奇数，b 用 0–126 的偶数。','Use odd a in 1–127 and even b in 0–126.'],
        scores:['表格要有 X 行、Y 列，元素是整数。','Use one row per X and one column per Y, with integer scores.'],
        mean:['均值用整数或分数，分母为正整数。','Use integer means or fractions with positive denominators.'],
        number:['除均值外请填整数。','Use integers except for means.']
      }[e.message]||['计算失败，请检查输入。','Calculation failed. Check the input.'];
      put('err',...err);$('err').hidden=false;
    }
  }
  function pick(a,b) {$('odd').value=String(a);$('even').value=String(b);solve()}
  for(const r of [9,11]) for(let a=1;a<r;a+=2) {
    const e=r-a,b=document.createElement('button');
    b.textContent=a+' + '+e;b.onclick=()=>pick(a,e);$('demo').append(b);
    presets.push({a,e,b});
  }
  for(const field of document.querySelectorAll('input,textarea'))field.addEventListener('input',invalidate);
  $('type').onchange=()=>{
    const split=$('type').value==='split';
    $('split').hidden=!split;$('grid').hidden=split;solve();
  };
  $('reset').onclick=()=>{
    if($('type').value==='split')pick(7,4);
    else {for(const el of $('grid').querySelectorAll('input,textarea'))el.value=el.defaultValue;solve()}
  };
  $('solve').onclick=solve;
  $('save').onclick=()=>{
    if(!current)return;
    const href=URL.createObjectURL(new Blob([JSON.stringify(current,null,2)+'\n'],{type:'application/json'}));
    const a=document.createElement('a');a.download='moment-grid.json';a.href=href;
    document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(href),2000);
  };
  if(location.hash==='#probe-budget'){
    $('type').value='grid';
    for(const [id,v] of Object.entries({x:'0 1 2 3 4',y:'0',mx:'7/3',my:'0',tableText:'0\n10\n20\n28\n35'}))$(id).value=v;
  }
  $('type').onchange();
})();
