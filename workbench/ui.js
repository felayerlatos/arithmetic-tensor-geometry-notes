// Local UI only. Never persist form contents, edit a proof, or reload a calculation.
const deskLang=(()=>{
  const key='MathWorkbench.ui.language',root=document.documentElement;
  const valid=x=>x==='zh'||x==='en';
  const system=()=>/^zh(?:[-_]|$)/i.test(navigator.language||navigator.languages?.[0]||'')?'zh':'en';
  let stored=true;
  function saved(){
    try{return localStorage.getItem(key)}catch{stored=false;return null}
  }
  let manual=saved();
  if(!stored)manual=new URLSearchParams(location.search).get('lang');
  let lang=valid(manual)?manual:system();
  const pick=(zh,en)=>lang==='en'?en:zh;
  const dictionary=new Map(Object.entries({
    '数学工作台':'Math Workbench','研究台':'Research','棋局实验':'Chess lab',
    '历史记录 →':'History →','历史记录':'History','返回计算':'Calculator',
    '下载复核证书':'Download certificate','无':'None','手算导读':'Proof guide',
    '计算证据':'Computational evidence','正式证明':'Formal proofs','开放问题':'Open questions',
    '抽卡台':'Idea lab','王后与王车':'Queen and rook','研究接棒':'Handoff'
  }));
  const rules=[],pairs=new WeakMap(),attributes=new WeakMap();
  const button=document.getElementById('languageToggle');
  function lookup(s){
    if(dictionary.has(s))return dictionary.get(s);
    if(/[\u3400-\u9fff]/.test(s))for(const [pattern,replace] of rules){
      if(pattern.test(s))return s.replace(pattern,replace);
    }
    return s;
  }
  function add(dict,patterns=[]){
    for(const [k,v] of Object.entries(dict))dictionary.set(k,v);
    rules.push(...patterns);
  }
  function bind(n,zh,en){
    if(zh===en)return;
    pairs.set(n,[zh,en]);
    n.data=pick(zh,en);
  }
  function set(el,value,translation){
    const zh=String(value),en=translation??lookup(zh);
    el.textContent=zh;
    if(en!==zh){
      if(!el.firstChild)el.append(document.createTextNode(''));
      bind(el.firstChild,zh,en);
    }
    return el;
  }
  function attr(el,name,zh,en=lookup(zh)){
    if(en!==zh){
      if(!attributes.has(el))attributes.set(el,{});
      attributes.get(el)[name]=[zh,en];
      el.setAttribute('data-ui-attr','');
    }
    el.setAttribute(name,pick(zh,en));
  }
  function scanText(n){
    const el=n.parentElement;
    if(!el||el===button||pairs.has(n)||/^(SCRIPT|STYLE|TEXTAREA|NOSCRIPT)$/.test(el.tagName))return;
    const zh=n.data,key=zh.trim();
    if(!key)return;
    const en=el.getAttribute('data-en')??lookup(key);
    if(en!==key)bind(n,zh,zh.replace(key,()=>en));
  }
  function scanAttrs(el){
    for(const a of ['title','aria-label','placeholder','alt']){
      const s=el.getAttribute(a);
      if(s)attr(el,a,s);
    }
    if(el.dataset.enHref)attr(el,'href',el.getAttribute('href'),el.dataset.enHref);
  }
  function walk(node,fn){
    if(node.nodeType===3){fn(node);return}
    const walker=document.createTreeWalker(node,NodeFilter.SHOW_TEXT);
    while(walker.nextNode())fn(walker.currentNode);
  }
  function scan(node){
    walk(node,scanText);
    if(node.nodeType!==1)return;
    scanAttrs(node);
    for(const el of node.querySelectorAll('[title],[placeholder],[aria-label],[alt],[data-en-href]'))scanAttrs(el);
  }
  function label(){
    root.lang=pick('zh-CN','en');
    button.textContent=pick('English','中文');
    button.lang=pick('en','zh-CN');
    button.title=pick('切换到英文','Switch to Chinese');
    button.hidden=false;
  }
  function apply(next){
    if(lang===next)return;
    lang=next;label();
    walk(root,n=>{const pair=pairs.get(n);if(pair)n.data=pick(...pair)});
    for(const el of root.querySelectorAll('[data-ui-attr]')){
      for(const [a,pair] of Object.entries(attributes.get(el)))el.setAttribute(a,pick(...pair));
    }
  }
  function start(words={},patterns=[]){
    add(words,patterns);label();scan(root);
    button.onclick=()=>{
      manual=pick('en','zh');
      try{localStorage.setItem(key,manual)}catch{stored=false}
      apply(manual);
    };
    window.addEventListener('languagechange',()=>{if(!valid(manual))apply(system())});
    function sync(){
      if(!stored)return;
      manual=saved();
      apply(valid(manual)?manual:system());
    }
    window.addEventListener('pageshow',e=>{if(e.persisted)sync()});
    window.addEventListener('storage',e=>{if(e.key===key||e.key===null)sync()});
    // If storage is blocked, carry only the language to other local pages.
    document.addEventListener('click',e=>{
      if(stored||!valid(manual))return;
      const a=e.target.closest('a[href]');
      if(!a||a.download||a.getAttribute('href').startsWith('#'))return;
      const url=new URL(a.href);
      if(url.protocol===location.protocol&&url.host===location.host&&
        /\/(?:工作台|历史记录|棋局实验|研究台|二矩表|五格辨认|文献库|引用规则|Guide|history\/[\w-]+)\.html$/.test(decodeURI(url.pathname))){
        url.searchParams.set('lang',manual);a.href=url.href;
      }
    },true);
  }
  return {start,set,attr,add,pick,scan,lookup,get english(){return lang==='en'}};
})();
