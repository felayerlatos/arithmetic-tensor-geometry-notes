"""GPU proof scout: generate exact finite KQK clocks and invert a parity pattern.
Windows / Python 3.13, no pip packages; NVIDIA driver and matching NVRTC.
Example: py -3.13 -I -B reverse_gpu.py 7 9 11 --thresholds 3 4 5
The GPU outputs are computational evidence only, not axioms for the proofs.
"""
from pathlib import Path
import ctypes as C
import os,sys,struct,json,argparse,hashlib,time,itertools
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from tempo import start
if not __debug__:raise RuntimeError('assertions required')
I=C.c_int;U=C.c_uint;L=C.c_uint64;Z=C.c_size_t;P=C.c_void_p;S=C.c_char_p
ptr=C.byref
def api(lib,key,*typ):
    f=getattr(lib,key);f.argtypes=typ;f.restype=I
    def call(*a):
        rc=f(*a)
        if rc:raise RuntimeError(f'{key}: {rc}')
    return call
def mix(*a):return (P*len(a))(*(C.cast(ptr(x),P)for x in a))
def now():return time.perf_counter()
class GPU:
    def __init__(self,libdir,arch='sm_120',extra=b''):
        os.environ['PATH']=str(libdir)+os.pathsep+os.environ.get('PATH','')
        self.directory=os.add_dll_directory(str(libdir))
        nv=C.WinDLL(str(Path(libdir)/'nvrtc64_130_0.dll'))
        dr=C.WinDLL('nvcuda.dll')
        self.rt=nv; self.dr=dr
        self.allocs=[]; self.calls={}
        rt=lambda k,*a:api(nv,'nvrtc'+k,*a)
        cu=lambda k,*a:api(dr,'cu'+k,*a)
        cu('Init',U)(0);dev=I();cu('DeviceGet',P,I)(ptr(dev),0)
        self.dev=dev
        name=C.create_string_buffer(240);cu('DeviceGetName',P,I,I)(name,len(name),dev)
        self.name=name.value.decode()
        ctx=P();cu('DevicePrimaryCtxRetain',P,I)(ptr(ctx),dev);cu('CtxSetCurrent',P)(ctx)
        p=P()
        rt('CreateProgram',P,S,S,I,P,P)(ptr(p),(HERE/'reverse.cu').read_bytes()+b'\n'+extra,b'reverse.cu',0,None,None)
        opt=[b'--gpu-architecture='+arch.encode(),b'--std=c++17']
        try:rt('CompileProgram',P,I,P)(p,len(opt),(S*len(opt))(*opt))
        except Exception:
            z=Z();rt('GetProgramLogSize',P,P)(p,ptr(z))
            log=C.create_string_buffer(z.value);rt('GetProgramLog',P,P)(p,log)
            print(log.value.decode(errors='replace'));raise
        sz=Z();rt('GetCUBINSize',P,P)(p,ptr(sz))
        binary=C.create_string_buffer(sz.value);rt('GetCUBIN',P,P)(p,binary)
        mod=P();cu('ModuleLoadData',P,P)(ptr(mod),binary)
        rt('DestroyProgram',P)(ptr(p))
        self.mod=mod
        self.freeMem=cu('MemFree_v2',L);self.alloc=cu('MemAlloc_v2',P,Z)
        self.h2d=cu('MemcpyHtoD_v2',L,P,Z);self.d2h=cu('MemcpyDtoH_v2',P,L,Z)
        self.clear=cu('MemsetD8_v2',L,I,Z)
        self.sync=cu('CtxSynchronize');self.launch=cu('LaunchKernel',P,U,U,U,U,U,U,U,P,P,P)
        self.getfn=cu('ModuleGetFunction',P,P,S)
    def new(self,size,zero=False):
        p=L();self.alloc(ptr(p),size);self.allocs.append(p)
        if zero:self.clear(p,0,size)
        return p
    def send(self,raw):
        p=self.new(len(raw));self.h2d(p,raw,len(raw));return p
    def vector(self,seq):return self.send(struct.pack('<'+'i'*len(seq),*seq))
    def download(self,p,size):
        t=C.create_string_buffer(size)
        self.d2h(t,p,size)
        return t.raw
    def kernel(self,name,count,*args):
        if name not in self.calls:
            v=P();self.getfn(ptr(v),self.mod,name.encode());self.calls[name]=v
        self.launch(self.calls[name],(count+255)//256,1,1,256,1,1,0,None,mix(*args),None)
    def clear_allocs(self):
        self.sync()
        for p in self.allocs:self.freeMem(p)
        self.allocs.clear()
    def close(self):
        self.clear_allocs()
        api(self.dr,'cuModuleUnload',P)(self.mod)
        api(self.dr,'cuDevicePrimaryCtxRelease_v2',I)(self.dev)
        self.directory.close()

def solve(g,n):
    """Bit parallel exact minimax. Zero is unreachable/unlabelled, never true."""
    a=now()
    m=n**5
    safe,checked,cap,live,win,post=[g.new(4*m,True)for _ in range(6)]
    table=g.new(n**6,True);change=g.new(4)
    g.kernel('init',m,I(n),safe,checked,cap)
    g.kernel('prepare',m,I(n),safe,checked,cap,live)
    for k in range(1,3*n+1):
        g.clear(change,0,4)
        g.kernel('defend',m,I(n),safe,live,win,post)
        g.kernel('push',m,I(n),I(k),safe,post,win,table,change)
        if not any(g.download(change,4)):break
    else:raise RuntimeError('non-convergence')
    g.sync()
    return table,k-1,now()-a

def coords(n,b):return b%n,b//n
def index(n,p):return p[0]+p[1]*n
def at(raw,n,w,q,b):
    return raw[(index(n,w)*n*n+index(n,q))*n*n+index(n,b)]
def recover(n,raw,v,bs,pairs,cat,mode,k):
    wid=v>>20
    bi,wh=divmod(wid,len(pairs)**2);i,j=divmod(wh,len(pairs))
    b=coords(n,bs[bi]);ws=list(itertools.product(pairs[i],pairs[j]))
    qs=list(itertools.product(((v>>15)&31,(v>>10)&31),((v>>5)&31,v&31)))
    inv=cat//4;cross=cat//2%2
    a=[[at(raw,n,w,q,b)for q in qs]for w in ws]
    assert all(start(n,w,q,b)for w in ws for q in qs)
    for (i,j),z in itertools.product(itertools.product(range(2),repeat=2),range(4)):
        x=a[2*i+j][z]
        assert x and (mode!=2 or x in (k,k+1))
        assert bool(x&1 if not mode else x>k)==((z==(i+2*j if cross else 2*i+j))^bool(inv))
    if cat%2:assert len({max(abs(w[0]-b[0]),abs(w[1]-b[1]))for w in ws})==1
    return dict(B=b,W=ws,S=qs,table=a)

def scout(g,n,raw,db,thresholds,gather=0,all_cases=False):
    bs=[x+n*y for x in range((n+1)//2)for y in range(x,(n+1)//2)]
    pairs=list(itertools.combinations(range(n),2))
    v=g.vector(bs);u=g.vector([x+(y<<5)for x,y in pairs])
    N=len(bs)*n**3;m=len(bs)*len(pairs)**2
    ok=g.new(4*N);yes=g.new(4*N);results=g.new(16*8)
    blank=struct.pack('<16Q',*([0,(1<<64)-1]*8))
    out=[]
    more=g.new(8*(gather+1),True)
    for mode,k in [(0,0)]+[(a,h)for h in thresholds for a in (2,1)]:
        g.h2d(results,blank,len(blank))
        g.sync();t=now()
        g.kernel('pack',N,I(n),I(len(bs)),v,db,I(mode),I(k),ok,yes)
        g.kernel('find',32*m,I(n),I(len(bs)),I(len(pairs)),v,u,ok,yes,results,more,I(gather if mode==0 else 0),I(int(all_cases)))
        meta=struct.unpack('<16Q',g.download(results,len(blank)))
        dt=now()-t
        rows=[]
        for cat in range(8):
            count,s=meta[2*cat:2*cat+2]
            example=recover(n,raw,s,bs,pairs,cat,mode,k)if count else None
            rows.append(dict(invert=cat//4,cross=cat//2%2,constant_distance=cat%2,count=count,witness=example))
        if not mode and gather:
            cnt,=struct.unpack('<Q',g.download(more,8))
            assert cnt<=gather,(cnt,gather)
            assert cnt==sum(rows[i]['count']for i in ((2,6)if all_cases else (3,7)))
            vals=struct.unpack('<'+'Q'*(cnt+1),g.download(more,(cnt+1)*8))[1:]
            assert len(set(vals))==cnt
            dest=HERE/'_build';dest.mkdir(exist_ok=True)
            with (dest/f'cross{n}.tsv').open('w',encoding='ascii',newline='\n') as f:
                for val in sorted(vals):
                    inv=val>>62
                    p=recover(n,raw,val%(1<<62),bs,pairs,inv*4+2,0,0)
                    print(inv,*p['B'],*p['W'][0],*p['W'][3],*p['S'][0],*p['S'][3],*(v for r in p['table']for v in r),file=f)
        out.append(dict(mode=mode,level=k,seconds=round(dt,6),rows=rows))
        print(' ',('odd','> threshold','adjacent')[mode],k,'GPU ms',round(1000*dt,2),'crossed (high/all,high/fixed,low/all,low/fixed)',*[rows[i]['count']for i in (2,3,6,7)])
    return dict(canonical=len(bs),rectangles=m*len(pairs)**2,scans=out)
def rectangle(raw,n,b,rows,columns):
    assert all(start(n,w,q,b) for w in rows for q in columns)
    a=[[at(raw,n,w,q,b)for q in columns]for w in rows]
    assert min(map(min,a))>0
    return dict(B=b,W=rows,S=columns,table=a)
def patterns(raw,n):
    obj={}
    if n>=10:
        cases=[]
        W=tuple(itertools.product((0,3),(1,5)))
        goal=[[5,6,6,6],[6,6,5,6],[4,5,6,6],[6,6,4,5]]
        for t in range(n-9):
            S=tuple(itertools.product((7+t,9+t),(8+t,7+t)))
            case=rectangle(raw,n,(1,3),W,S)
            cases.append(case)
        obj['corner']=dict(tested=len(cases),different=[i for i,v in enumerate(cases)if v['table']!=goal],sample=cases[0])
    if n>=12:
        x=(n-1)//2
        W=tuple(itertools.product((x-3,x+3),(x,x+1)))
        S=tuple(itertools.product((x-3,x-4),(x+6,x+2)))
        case=rectangle(raw,n,(x,x),W,S)
        target=[[n-1-int(j==2*(i%2)+i//2)for j in range(4)] for i in range(4)]
        obj['central']=dict(matched=case['table']==target,sample=case)
        if n>=15 and n%2:
            W=tuple(itertools.product((x-2,x+1),(x-2,x+2)))
            S=tuple(itertools.product((x+3,x+7),(x+4,x+5)))
            odd=rectangle(raw,n,(x,x),W,S)
            obj['odd']=dict(matched=odd['table']==target,sample=odd)
    return obj

def run(g,n,args):
    assert 4<=n<=32
    db,height,t=solve(g,n)
    raw=g.download(db,n**6)
    digest=hashlib.sha256(raw).hexdigest()
    check=None
    base=HERE/'_build'/f'atlas{n}.bin'
    if args.compare and base.exists():
        with base.open('rb') as f:check=hashlib.file_digest(f,'sha256').hexdigest()==digest
        if not check:
            old=base.read_bytes()
            ids=list(itertools.islice((i for i,(x,y)in enumerate(zip(raw,old))if x!=y),4))
            raise RuntimeError([(i,old[i],raw[i])for i in ids])
    print(f'n={n} max={height} solve={t:.4f}s matched_cpu={check} sha256={digest}',flush=True)
    if args.tables:
        out=HERE/'_build';out.mkdir(exist_ok=True)
        (out/f'gpu{n}.bin').write_bytes(raw)
    obj=dict(side=n,max_clock=height,solve_seconds=round(t,6),sha256=digest,matched_cpu=check)
    obj.update(patterns(raw,n))
    levels=args.thresholds+([n-2] if args.center else [])
    obj.update(scout(g,n,raw,db,levels,args.gather,args.all))
    g.clear_allocs()
    return obj

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('n',type=int,nargs='+')
    ap.add_argument('--lib',default=os.environ.get('KQK_NVRTC_DIR',r'F:\localai\openviking\services\wemm-embedding\.venv\Lib\site-packages\torch\lib'))
    ap.add_argument('--arch',default='sm_120')
    ap.add_argument('--compare',action='store_true',help='compare optional independent Scale binary tables')
    ap.add_argument('--gather',type=int,default=0,help='write all crossed fixed-king-distance parity hits, up to this many')
    ap.add_argument('--all',action='store_true',help='also include nonconstant distances when gathering')
    ap.add_argument('--tables',action='store_true',help='save clocks in _build/gpuN.bin')
    ap.add_argument('--center',action='store_true',help='probe the additional threshold n-2')
    ap.add_argument('--thresholds',type=int,nargs='*',default=[])
    ap.add_argument('--output',default='_build/gpu-run.json')
    args=ap.parse_args()
    a=now()
    g=GPU(args.lib,args.arch)
    print('GPU:',g.name,'compile / context:',round(now()-a,3),flush=True)
    try:
        runinfo=dict(device=g.name,boards=[run(g,n,args) for n in args.n])
        dest=HERE/args.output;dest.parent.mkdir(exist_ok=True,parents=True)
        dest.write_text(json.dumps(runinfo,indent=1,ensure_ascii=False)+'\n','utf-8',newline='\n')
    finally:g.close()
if __name__=='__main__':main()
