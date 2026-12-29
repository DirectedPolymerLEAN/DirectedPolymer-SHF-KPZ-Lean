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
// Each pair is an ingredient and the declaration or proof step that uses it.
// The card number identifies its detail panel. The DOM follows the proof order.
const edges=JSON.parse(board.dataset.edges);
const ns='http://www.w3.org/2000/svg',svg=document.createElementNS(ns,'svg');
svg.setAttribute('aria-hidden','true');svg.setAttribute('class','wires');board.prepend(svg);
let marked=null;
function render(){
 if (!board.clientWidth) return;
 svg.replaceChildren();
 if (!edges.length || matchMedia('(max-width:699px)').matches) return;
 const br=board.getBoundingClientRect();
 svg.setAttribute('width',board.clientWidth);
 svg.setAttribute('height',board.clientHeight);
 const pos=nodes.map(node=>{
   const r=node.getBoundingClientRect();
   const l=r.left-br.left-board.clientLeft,y=r.top-br.top-board.clientTop;
   return {x:l+r.width/2,top:y,bottom:y+r.height,width:r.width};
 });
 // Distribute arrowheads along the card in the order the branches appear.
 function port(i,j,source){
   const others=edges.filter(pair=>pair[source?0:1]===i)
     .map(pair=>pair[source?1:0]).sort((a,b)=>pos[a].x-pos[b].x);
   const spread=Math.min(others.length===2 ? 144 : 102,pos[i].width/others.length);
   return pos[i].x+(others.indexOf(j)-(others.length-1)/2)*spread;
 }
 for(const [i,j] of edges){
   const x=port(i,j,true),y=pos[i].bottom,tx=port(j,i,false),ty=pos[j].top-2;
   const g=document.createElementNS(ns,'g'),p=document.createElementNS(ns,'path'),
         tip=document.createElementNS(ns,'path');
   g.dataset.from=i;g.dataset.to=j;
   if(i===marked||j===marked)g.classList.add('emphasis');
   const end=ty-9,mid=(y+end)/2;
   const dx=Math.sign(tx-x)*Math.min(12,Math.abs(tx-x)/2);
   // Individual rounded bends keep each branch separate right up to the tip.
   const line=Math.abs(x-tx)<1 ? 'M'+x+' '+y+' L'+tx+' '+(end+1)
      : 'M'+x+' '+y+' V'+(mid-10)+' Q'+x+' '+mid+' '+(x+dx)+' '+mid+
        ' H'+(tx-dx)+' Q'+tx+' '+mid+' '+tx+' '+(mid+10)+' V'+(end+1);
   p.setAttribute('d',line);
   p.setAttribute('class','shaft');
   tip.setAttribute('d','M'+(tx-5.5)+' '+(ty-10)+' L'+tx+' '+ty+' L'+(tx+5.5)+' '+(ty-10)+' Z');
   tip.setAttribute('class','tip');
   g.append(p,tip);svg.append(g);
 }
 board.classList.add('drawn');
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