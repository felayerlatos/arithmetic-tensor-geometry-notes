// Four candidate pivot bases. Only tabs that could improve the price
// are sent to the exact rational checker. No floating point predicates.
using SWord = unsigned long long;
template<int W> __device__ void mast(int start,int upto,int n1,int n2,int n3,int cap,
                                     const SWord *p,unsigned *cnt,unsigned *found) {
  int i=(int)(blockIdx.x*blockDim.x+threadIdx.x)+start;
  if (i>=upto) return;
  int u=i/n3,v=u/n2;
  int l=i%n3,k=u%n2,j=v%n1,h=v/n1;
  int total=0,reps=0,bad=0;
  #pragma unroll
  for(int t=0;t<W;t++){
    SWord a=p[h*W+t],b=p[(j+1000)*W+t],c=p[(k+2000)*W+t],d=p[(l+3000)*W+t];
    SWord e=a|b,f=c|d,g=(a&b)|(c&d)|(e&f),x=e|f;
    total+=__popcll(x);reps+=__popcll(g);
  }
  if(total!=9 || reps>4)return;
  atomicAdd(cnt,1u);
  // 4 vectors with a common factor cannot be independent (local dim 3).
  unsigned rows0=0u,rows1=0u,rows2=0u,rows3=0u;
  unsigned cols0=0u,cols1=0u,cols2=0u,cols3=0u;
  #pragma unroll
  for(int t=0;t<W;t++){
    SWord x=p[h*W+t]|p[(j+1000)*W+t]|p[(k+2000)*W+t]|p[(l+3000)*W+t];
    while(x){
      int q=64*t+__ffsll(x)-1;x&=x-1;
      unsigned r=1u<<(W==1?q/8:q/16),s=1u<<(W==1?q%8:q%16);
      rows3|=rows2&r; rows2|=rows1&r;rows1|=rows0&r;rows0|=r;
      cols3|=cols2&s; cols2|=cols1&s;cols1|=cols0&s;cols0|=s;
    }
  }
  if(rows3||cols3)return;
  unsigned pos=atomicAdd(cnt+1,1u);
  if(pos<cap)found[pos]=i;
}
extern "C" __global__ void sail1(int s,int u,int b,int c,int d,int cap,const SWord*p,unsigned*cnt,unsigned*out){
  mast<1>(s,u,b,c,d,cap,p,cnt,out);
}
extern "C" __global__ void sail4(int s,int u,int b,int c,int d,int cap,const SWord*p,unsigned*cnt,unsigned*out){
  mast<4>(s,u,b,c,d,cap,p,cnt,out);
}
