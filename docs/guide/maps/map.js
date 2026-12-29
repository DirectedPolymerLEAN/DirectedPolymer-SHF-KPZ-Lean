function dpReference(input){
 const s=input.trim().replace(/\.$/,'').replace(/^\[|\]$/g,'').trim();
 const m=s.match(/^(?:(DP|Directed\s+Polymer,\s+SHF\s+and\s+KPZ|Directed\s+Polymers,\s+SHF\s+and\s+KPZ|Directed\s+Polymer\s+—\s+a\s+Lean\s+library|Directed\s+Polymer)[,\s]+)?(?:(theorem|thm|definition|def|abbreviation|abbrev)\.?\s+)?([1-9]\d*\.[1-9]\d*)$/i);
 if(!m)return null;
 const key=(m[2]||'').toLowerCase();
 return {number:m[3],kind:({thm:'theorem',def:'definition',abbrev:'abbreviation'})[key]||key,explicit:!!m[1]};
}
function dpWords(value){
 return value.replace(/\ban inverse\s+(?=moments?\b)/gi,'a negative ').replace(/\binverse\s+(?=moments?\b)/gi,'negative ');
}
(()=>{
"use strict";
const one=(s,el=document)=>el.querySelector(s), all=(s,el=document)=>Array.from(el.querySelectorAll(s));
const board=one('.board'), modal=one('#detail'), content=one('#content'), nodes=all('.node');
const normalize=s=>s.normalize('NFD').toLowerCase().replace(/\p{M}/gu,'').replace(/[^\p{L}\p{N}]+/gu,' ').trim();
for(const container of all('.filterset')){
 const input=one('input',container);if(!input)continue;
 const groups=all('.group',container).map(group=>{
  const tag=one(':scope > summary, :scope > h3',group);

  const entries=all('.entry',group).map(row=>[row,normalize(one('strong',row).textContent+' '+(row.dataset.old||'')+' '+row.dataset.key+" "+(row.dataset.alias||""))]);
  return {group,tag,entries,initial:group.open};
 });
 function filter(){
  const ref=dpReference(input.value);const term=normalize(dpWords(input.value)),tokens=term.split(' ');let count=0;
  for(const {group,tag,entries,initial}of groups){
   let hits=0;
   for(const [row,hay] of entries){row.hidden=ref?(row.dataset.number!==ref.number||!!ref.kind&&row.dataset.kind!==ref.kind):!tokens.every(w=>hay.includes(w));if(!row.hidden)hits++}
   one('.number',tag).textContent=hits;group.hidden=hits===0;
   if(group.tagName==='DETAILS')group.open=hits>0&&(term.length>0||initial);
   count+=hits;
  }
  one('.found',container).textContent=count+(count===1?' result':' results');
 }
 input.addEventListener('input',filter);one('.clear',container).addEventListener('click',()=>{input.value='';filter();input.focus()});
 window.addEventListener('pageshow',()=>{if(input.value)filter()});
}
document.documentElement.classList.add('enabled');
if(!board)return;
const edges=JSON.parse(board.dataset.edges);
const ns='http://www.w3.org/2000/svg',svg=document.createElementNS(ns,'svg');
svg.setAttribute('aria-hidden','true');svg.setAttribute('class','wires');board.prepend(svg);
let marked=null;
function render(){
 if (!board.clientWidth) return;
 const br=board.getBoundingClientRect(), w=board.clientWidth,h=board.clientHeight;
 svg.setAttribute('width',w);svg.setAttribute('height',h);svg.replaceChildren();
 const pos=nodes.map(node=>{
   const r=node.getBoundingClientRect();
   const l=r.left-br.left-board.clientLeft,y=r.top-br.top-board.clientTop;
   return {x:l+r.width/2,y,b:y+r.height,cy:y+r.height/2,l};
 });
 function stroke(d,i,j,x,y) {
   const g=document.createElementNS(ns,'g'),p=document.createElementNS(ns,'path'),end=document.createElementNS(ns,'circle');
   const active=marked!==null && (i===marked||j===marked);
   const color=active?'#135ea3':nodes[j].classList.contains('series')?'#a27343':nodes[j].classList.contains('green')?'#46867f':'#708eb1';
   p.setAttribute('d',d); p.setAttribute('fill','none');p.setAttribute('stroke',color);
   p.setAttribute('stroke-linecap','round');p.setAttribute('stroke-width',active?2.6:1.7);
   end.setAttribute('cx',x);end.setAttribute('cy',y);end.setAttribute('r',active?4.3:3.1);
   end.setAttribute('fill',color);g.append(p,end);svg.append(g);
 }
 if(pos.length===1)return;
 if (matchMedia('(max-width:699px)').matches) {
   const x=pos[0].l+8;
   for(let j=1;j<pos.length;j++){
    const t=pos[j],y=t.cy;
    stroke('M'+x+' '+pos[0].b+' V'+(y-7)+' Q'+x+' '+y+' '+(x+7)+' '+y+' H'+t.l,0,j,t.l,y);
   }
 } else {
   const incoming=t=>edges.filter(pair=>pair[1]===t).map(pair=>pair[0]).sort((i,j)=>i-j);
   edges.sort(([a,b],[c,d])=>Number([a,b].includes(marked))-Number([c,d].includes(marked)));
   for(const [i,j] of edges) {
    const a=pos[i],b=pos[j],mid=(a.b+b.y)/2,parents=incoming(j),x=b.x+(parents.indexOf(i)-(parents.length-1)/2)*38;
    const bend=Math.sign(x-a.x)*Math.min(10,Math.abs(x-a.x)/2);
    if(Math.abs(x-a.x)<2){stroke('M'+a.x+' '+a.b+' L'+x+' '+b.y,i,j,x,b.y);continue}
    stroke('M'+a.x+' '+a.b+' V'+(mid-9)+' Q'+a.x+' '+mid+' '+(a.x+bend)+' '+mid+' H'+(x-bend)+' Q'+x+' '+mid+' '+x+' '+(mid+9)+' V'+b.y,i,j,x,b.y);
   }
 }
}
const plain=e=>e.button===0&&!e.ctrlKey&&!e.metaKey&&!e.altKey&&!e.shiftKey;

let from;
nodes.forEach((node,i)=>{

 for (const evt of ['focus','mouseenter','blur','mouseleave'])node.addEventListener(evt,()=>{marked=evt==='focus'||evt==='mouseenter'?i:null;render()});
 if(!modal.showModal)return;
 node.setAttribute('aria-haspopup','dialog');
 node.addEventListener('click',e=>{
  if(!plain(e))return;
  e.preventDefault();from=node;content.replaceChildren(one('#info-'+node.dataset.node).content.cloneNode(true));
  modal.showModal();modal.scrollTop=0;
 });
});
one('.exit').addEventListener('click',()=>modal.close());
modal.addEventListener('close',()=>{if(from)from.focus({preventScroll:true});content.replaceChildren()});
modal.addEventListener('click',e=>{
 if(e.target===modal){const r=modal.getBoundingClientRect();if(e.clientX<r.left||e.clientX>r.right||e.clientY<r.top||e.clientY>r.bottom)modal.close()}
});
function navigate(key,move){
 const selected=key==='all'?'proof':key;
 if(!one('#'+selected)?.matches('.pane'))return;
 for(const s of all('.pane'))s.hidden=s.id!==selected;
 for(const t of all('.tab')){if(t.dataset.view===selected)t.setAttribute('aria-current','page');else t.removeAttribute('aria-current')}
 render();
 if(key==='all'){one('#all').open=true;one('#all summary').focus({preventScroll:true});one('#all').scrollIntoView()}
 else if(move){one('.tab[aria-current]').focus({preventScroll:true});window.scrollTo(0,0)}
}
const valid=['proof','definitions','uses','apply','all'];
for(const a of all('a[href^="#"]')){
 const key=a.hash.slice(1);if(!valid.includes(key))continue;
 a.addEventListener('click',e=>{if(!plain(e))return;e.preventDefault();
 if(location.hash===a.hash)navigate(key,true);else location.hash=a.hash;});
}
window.addEventListener('hashchange',()=>{const k=location.hash.slice(1);if(!k||valid.includes(k))navigate(k||'proof',true)});
const names=one('#names');
function toggle(){document.body.classList.toggle('showNames',names.checked);render()}
names.addEventListener('change',toggle);
if(window.ResizeObserver){const ro=new ResizeObserver(render);[board,...nodes].forEach(el=>ro.observe(el))}
window.addEventListener('resize',render);
document.addEventListener('click',async e=>{
 const b=e.target.closest('button.copy');if(!b)return;
 const code=one('code',b.parentElement),original=b.innerHTML;
 let ok=false;
 try{await navigator.clipboard.writeText(code.textContent);ok=true}
 catch{
  const selection=getSelection(),range=document.createRange();range.selectNodeContents(code);
  selection.removeAllRanges();selection.addRange(range);
  try{ok=document.execCommand('copy')}catch{}
  if(ok)selection.removeAllRanges();
 }
 b.disabled=true;b.textContent=ok?'Copied':'Selected';
 one('#notice').textContent=ok?'Lean code copied.':'Code selected. Use your keyboard to copy.';
 setTimeout(()=>{b.innerHTML=original;b.disabled=false;one('#notice').textContent=''},1800);
});
document.documentElement.classList.add('enabled');
const k=location.hash.slice(1);navigate(valid.includes(k)?k:'proof',false);toggle();
all('.notation input').forEach(el=>el.addEventListener('change',render));
if(document.fonts)document.fonts.ready.then(render);
window.addEventListener('pageshow',()=>{toggle()});
})();