"use strict";
// Run with Node.js. No packages needed. Finite tests of the high-fibre merger,
// local reconstruction and cross-threshold charging. Not a proof of asymptotics.
const assert=require("node:assert/strict");
const seq=n=>Array.from({length:n},(_,i)=>i);
const perms=a=>a.length?a.flatMap(v=>perms(a.filter(w=>w!==v)).map(b=>[v,...b])):[[]];
const prod=(a,b)=>b.map(i=>a[i]);
const inv=a=>a.map((_,i)=>a.indexOf(i));
const diff=(a,b)=>prod(inv(a),b);
const str=a=>a.join(".");
function* partitions(n,a=[],k=0){
 if(a.length===n){yield a;return}
 for(let j=0;j<=k;j++)yield* partitions(n,[...a,j],Math.max(k,j+1));
}
let seed=12172026;
function rnd(n){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return Math.floor(seed*n/4294967296)}
function shuffled(a){let b=[...a];for(let i=b.length-1;i>0;i--){let j=rnd(i+1);[b[i],b[j]]=[b[j],b[i]]}return b}
const stats={S3:0,S4:0,S5:0,cutTests:0,majorityTests:0,replacedWitnesses:0,phases:0,highCopies:0,lowCopies:0,directSmall:0,rankCount:0};
function components(s,edges){
 let cc=seq(s);
 for(const [i,j] of edges){let old=cc[j],now=cc[i];cc=cc.map(v=>v===old?now:v)}
 return cc;
}
function check(A,block,omitOne){
 const n=A[0].length,m=A.length,s=1+Math.max(...block);
 stats["S"+n]++;
 const anchors=seq(s).map(i=>A[block.indexOf(i)]),X=anchors.map(inv);
 const desc=A.map((b,i)=>({l:block[i],d:prod(b,X[block[i]])}));
 const vals=new Map();
 for(const b of A)for(const c of A){const g=diff(b,c);vals.set(str(g),g)}
 const L=shuffled([...vals.values()]);if(omitOne)L.pop();
 const rank=new Map(L.map((g,r)=>[str(g),r])),d=L.length;
 const pairs=L.map(()=>new Map());
 for(let b=0;b<m;b++)for(let c=0;c<m;c++){
   const r=rank.get(str(diff(A[b],A[c])));
   if(r!==undefined)pairs[r].set(block[b]+"."+block[c],[b,c]);
 }
 const edges=pairs.map(P=>[...P.values()].map(([b,c])=>[desc[b],desc[c]]));
 const rows=anchors.map(a=>{const row=Array(d).fill(null);A.forEach((b,i)=>{
   const r=rank.get(str(diff(a,b)));if(r!==undefined){assert.equal(row[r],null);row[r]=desc[i]}
 });return row});
 const F=seq(n).map(x=>seq(n).map(y=>seq(m).filter(i=>A[i][x]===y)));
 const high=omitOne?4:2,low=2;
 const cover=seq(n).map(()=>0);
 // With one omitted label, the lower bounds used below hold deterministically.
 function decodeNodes(Y,w,lists,isHigh,thresholdMax){
   Y.forEach(y=>cover[y]+=w[y]);
   let charged=0;
   for(let u=1;u<=thresholdMax;u++){
     const history=new Map();
     for(const y of Y.filter(y=>w[y]>=u))for(let i=0;i<s;i++){
       const value=X[i][y];
       if(!isHigh&&w[y]<low){stats.directSmall++;continue}
       const keys=lists(i,y);
       assert.equal(new Set(keys).size,keys.length);
       assert(keys.length>=(isHigh?w[y]/4:w[y]/2));
       const prev=keys.find(k=>history.has(k));
       if(prev===undefined){charged++;stats.rankCount++}
       else {assert.equal(history.get(prev),value);if(isHigh)stats.highCopies++;else stats.lowCopies++}
       for(const k of keys){
         if(history.has(k))assert.equal(history.get(k),value);
         history.set(k,value)
       }
     }
   }
   return charged;
 }
 const sortY=w=>seq(n).filter(y=>w[y]>0).sort((a,b)=>w[b]-w[a]||a-b);
 for(const x of seq(n)){
    const W=F[x].map(U=>U.length>=high?U.length:0);
    const Y=sortY(W),Z=new Map();
    for(const y of Y){
     const f=F[x][y];
     for(let mask=1;mask<(1<<s);mask++){
       const C=f.filter(b=>mask&(1<<block[b]));
       if(C.length>0&&2*C.length<=f.length){
         const found=new Set();
         for(const b of C)for(const c of f)if(!(mask&(1<<block[c]))){
           const r=rank.get(str(diff(A[b],A[c])));
           if(r===undefined)continue;
           assert.equal(L[r][x],x);
           const [bb,cc]=pairs[r].get(block[b]+"."+block[c]);
           assert.equal(A[bb][x],A[cc][x]);
           if(A[bb][x]!==y)stats.replacedWitnesses++;
           found.add(r);
         }
         assert(found.size>=f.length/4);stats.cutTests++;
       } else if(2*C.length>f.length){
         for(const a of anchors)assert(C.filter(b=>rank.has(str(diff(a,A[b])))).length>=f.length/4);
         stats.majorityTests++;
       }
     }
    }
    for(let h=high;h<=m;h*=2){
      const band=Y.filter(y=>W[y]>=h&&W[y]<2*h);
      if(!band.length)continue;
      let graph=[],cc=seq(s);
      const mass=y=>{let c=new Map();F[x][y].forEach(b=>c.set(cc[block[b]],1+(c.get(cc[block[b]])||0)));return c};
      const unfinished=y=>2*Math.max(...mass(y).values())<=W[y];
      const chosen=[];
      for(let stage=0;stage<Math.ceil(Math.log2(s))&&band.some(unfinished);stage++){
        stats.phases++;
        const before=band.filter(unfinished).map(y=>[y,mass(y).size]), old=[...cc];
        const cuts=before.flatMap(([y])=>[...mass(y).keys()].map(v=>[v,new Set(mass(y).keys())]));
        const hit=new Set();
        for(const r of shuffled(seq(d))){
          if(L[r][x]!==x)continue;
          const e=edges[r].map(([b,c])=>[b.l,c.l]);
          let useful=false;
          cuts.forEach(([v,T],z)=>{if(!hit.has(z)&&e.some(([l,k])=>old[l]===v&&old[k]!==v&&T.has(old[k]))){hit.add(z);useful=true}});
          if(useful){chosen.push(r);graph.push(...e)}
        }
        assert.equal(hit.size,cuts.length);
        cc=components(s,graph);
        for(const [y,z]of before)assert(2*mass(y).size<=z);
      }
      for(const y of band){
        assert(!unfinished(y));
        const v=[...mass(y).entries()].find(([z,c])=>2*c>W[y])[0];
        const b=F[x][y].find(b=>cc[block[b]]===v&&rank.has(str(diff(anchors[0],A[b]))));
        const seed=rank.get(str(diff(anchors[0],A[b])));
        // Only public descriptors, transmitted seed, y and graph indices used here.
        const root=rows[0][seed], known=new Map([[root.l,inv(root.d)[y]]]);
        for(let round=0;round<s;round++)for(const r of chosen)for(const [D,E]of edges[r]){
          if(known.has(D.l))known.set(E.l,inv(E.d)[D.d[known.get(D.l)]]);
          if(known.has(E.l))known.set(D.l,inv(D.d)[E.d[known.get(E.l)]]);
        }
        for(const [i,z] of known)assert.equal(z,anchors[i][x]);
        Z.set(y,known);
      }
    }
    const read=(i,y)=>seq(d).filter(r=>{
      const e=rows[i][r],K=Z.get(y);
      return e&&K.has(e.l)&&e.d[K.get(e.l)]===y;
    });
    assert(decodeNodes(Y,W,read,true,m)<=4*d);
 }
 let lowCharged=0;
 for(const residue of [0,1]){
    const S=seq(n).filter(x=>x%2===residue);
    const w=seq(n).map(y=>S.reduce((v,x)=>v+(F[x][y].length<high?F[x][y].length:0),0));
    const Y=sortY(w);
    const read=(i,y)=>S.flatMap(x=>seq(d).filter(r=>{
       const e=rows[i][r];return e&&e.d[anchors[e.l][x]]===y
    }).map(r=>r+"@"+x));
    lowCharged+=decodeNodes(Y,w,read,false,m);
 }
 assert(lowCharged<=2*n*d);assert(cover.every(c=>c===m));
}
const G=perms(seq(3));
for(let mask=1;mask<64;mask++){
 const A=G.filter((_,i)=>mask&(1<<i));
 for(const c of partitions(A.length))check(A,c,false);
}
for(const n of [4,5]){
 const G=perms(seq(n));
 for(let r=0;r<45;r++){
   const A=shuffled(G).slice(0,Math.min(G.length,12+rnd(25)));
   const s=2+rnd(5);
   const c=A.map((_,i)=>i<s?i:rnd(s));
   check(A,c,true);
 }
}
console.log(JSON.stringify(stats,null,2));
