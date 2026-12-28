constexpr int n=4;
#include "relations.hpp"
// All four-color cross laws. Two internal colors on the tested side.
using Cell=array<V,n>;
using Co=array<int,10>;
int cnt[5],err[5];
int gl[16];
int tr[M];
constexpr int level=7;
int third=3;
// Conditions A. R has two copies in 001,010 or 001,100.
// B. Additionally one of 011,101,110. C. 001,010,101,110.
bool check(int r,int l,int s,int mode,Cell C,int dep){
 int D=accumulate(C[0].begin(),C[0].end(),0);D*=D;
 auto cf=[&](int a){
    Co Z;int m=0;
    for(int i=0;i<n;i++)for(int j=i;j<n;j++){
       int z=0;
       for(int b=a;b;b&=b-1){int u=__builtin_ctz(b);z+=C[i][u/4]*C[j][u%4]+C[j][u/4]*C[i][u%4];}
       Z[m++]=z-D;
    }
    return Z;
 };
 Co A=cf(r),B=cf(l),Y=cf(s);
 auto linear=[&](int a,int b,int c,int t){
    for(int i=0;i<10;i++)if(a*A[i]+b*B[i]+c*Y[i]>D*t)return false;
    return true;
 };
 if(mode<4){
   if(linear(4,4,0,mode==3?1:2))return true;
 }else{
   if(linear(1,0,0,0)||linear(0,0,1,0)||linear(1,0,1,0))return true;
   if(linear(3,2,0,0))return true;
   // 8(A+B)+(A-B)^2 <=0
   auto quart=[&](int g){
    for(int i=0;i<10;i++)for(int j=i;j<10;j++){
       if(ll(D)*(4*(A[i]+A[j]+B[i]+B[j])+g*(Y[i]+Y[j])) + ll(A[i]-B[i])*(A[j]-B[j])>0)return false;
    }
    return true;
   };
   for(int g:{0,1,2,3,4,5,6,7,8,10,12,16})if(quart(g))return true;
   if(dep>=1){
     // Combine repeated quartic monomials using base-5 exponent codes.
     int pw[]={1,5,25,125};
     int t=0,code[10],mul[10];
     for(int i=0;i<4;i++)for(int j=i;j<4;j++){code[t]=pw[i]+pw[j];mul[t++]=1+(i!=j);}
     ll K[501]={},L[501]={};
     for(int i=0;i<10;i++)for(int j=0;j<10;j++){
       K[code[i]+code[j]]+=(ll(D)*8*(A[i]+B[i])+ll(A[i]-B[i])*(A[j]-B[j]))*mul[i]*mul[j];
       L[code[i]+code[j]]+=ll(D)*Y[i]*mul[i]*mul[j];
     }
     for(int g=0;g<=20;g++){
       int i=0;for(;i<=500;i++)if(K[i]+g*L[i]>0)break;
       if(i==501)return true;
     }
   }

 }
 // Four corner simplices and eight cones over the central octahedron.
 if(dep==0){
   for(int i=0;i<4;i++)for(int side=0;side<3;side++){
    Cell E{};int m=1;
    for(int j=0;j<4;j++)if(j!=i){
       for(int k=0;k<4;k++)if(side==2?(k!=i&&k!=j):(k==i||k==j))E[m][k]=2;
       m++;
    }
    if(!side)E[0][i]=4;else E[0].fill(1);
    if(!check(r,l,s,mode,E,1))return false;
   }
   return true;
 }
 if(dep==level)return false;
 int u=-1,v=-1,best=-1;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
    int sum=0;for(int k=0;k<4;k++){int x=C[i][k]-C[j][k];sum+=x*x;}
    if(sum>best){best=sum;u=i;v=j;}
 }
 V mid; for(int i=0;i<4;i++)mid[i]=C[u][i]+C[v][i];
 for(auto &x:C)for(auto &y:x)y*=2;
 Cell E=C;C[u]=E[v]=mid;
 return check(r,l,s,mode,C,dep+1)&&check(r,l,s,mode,E,dep+1);
}
// Pivoted Bron-Kerbosch in the complement after removing looped vertices.
template<class F> void enumerateMax(int *g,F f){
 int start=0;
 for(int i=0;i<N;i++)if(!(g[i]>>i&1))start|=1<<i;
 auto rec=[&](auto &&self,int r,int p,int x)->void{
    if(!p){if(!x)f(r);return;}
    int k=__builtin_ctz(p|x);
    for(int z=p&(g[k]|1<<k);z;z&=z-1){
       int a=__builtin_ctz(z),b=1<<a;
       self(self,r|b,p&~(g[a]|b),x&~(g[a]|b));
       p^=b;x|=b;
    }
 };
 rec(rec,0,start,0);
}
// Conflict graph for the color-1 relation. Each allowed internal
// word forbids one or two of its entries jointly in each triangle.
void buildL(int r,int k){
 fill(gl,gl+16,0);
 auto no=[](int a,int b){gl[a]|=1<<b;gl[b]|=1<<a;};
 for(int x=0;x<4;x++)for(int y=0;y<4;y++)for(int z=0;z<4;z++){
     int a=4*x+y,b=4*x+z,c=4*y+z;
     int A=r>>a&1,B=r>>b&1,C=r>>c&1;
     if(A&&B)no(c,c);
     if(k==2){if(B&&C)no(a,a);}
     else if(A&&C)no(b,b);
     if(k==3){if(third==3&&A)no(b,c);if(third==5&&B)no(a,c);if(third==6&&C)no(a,b);}
     if(k==4&&B)no(a,c);
     if(k==4&&C)no(a,b);
 }
}
Cell root;
int main(){
 for(int i=0;i<4;i++)root[i][i]=1;
 for(int s=0;s<M;s++)tr[s]=permute(s,V{0,1,2,3},1);
 const int expected[]={0,3044,3044,13356,6270376};
 for(int k=1;k<=4;k++){
 for(third=3;third<=(k==3?6:3);third++)if(third!=4) for(int r=0;r<M;r++){
    V perm={0,1,2,3};
    bool canon=true;do{if(permute(r,perm,0)<r){canon=false;break;}}while(next_permutation(perm.begin(),perm.end()));
    if(!canon)continue;
    buildL(r,k);
    auto run=[&](int s,int *g){
       enumerateMax(g,[&](int l){
         cnt[k]++;
         if(!check(r,l,s,k,root,0)){
            if(err[k]++<5)cerr<<k<<" fail "<<r<<" "<<l<<" "<<s<<endl;
         }
       });
    };
    if(k<4)run(0,gl);
    else{
       build(r);
       int gg[16];copy(graph,graph+16,gg);
       auto rec=[&](auto&&self,int s,int p)->void{
           if(p==0){
              if(s>tr[s])return;
              build(s);for(int j=0;j<N;j++)graph[j]|=gl[j];
              run(s,graph);return;
           }
           int i=__builtin_ctz(p);p^=1<<i;
           self(self,s,p);
           if(!(gg[i]>>i&1))self(self,s|(1<<i),p&~gg[i]);
       };
       rec(rec,0,M-1);
    }
 }
 assert(cnt[k]==expected[k] && err[k]==0);
 cout<<"PASS C=4 binary internal, case "<<k<<", "<<cnt[k]<<" checks\n";
 }
}
