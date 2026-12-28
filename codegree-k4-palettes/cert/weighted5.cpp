#ifdef NDEBUG
#error "Assertions required"
#endif
// Branch on exclusions forced by tetrahedra. Rational bounds on the heavy-color probabilities.
#include <cstdio>
#include <cassert>
#include <vector>
#include <array>
#include <algorithm>
#include <cstdlib>
using namespace std;
constexpr int H=1024;
int n,m,p,g,edge[6][6],face[6][6][6],pairid[20][3],bits[20][3][8];
struct Slot{int f,a,b,j;};
vector<Slot> slots[15];
using Row=array<int,4>;
vector<Row> rows;
struct State{int L[15],U[15],out[20],in[20];};
int cost(int x,int y,int k){
    return ((k&1)?x*y:0)+((k&2)?x*(H-y):0)+((k&4)?(H-x)*y:0)+((k&8)?(H-x)*(H-y):0);
}
int lower(int x,int l,int u,int k){return min(cost(x,l,k),cost(x,u,k));}
int flip[16],slice[256][3][2];
// The lower envelope of the two endpoint lines is concave.
// Keep the crossing bracket, even when equality could occur at an endpoint.
bool tighten(State &s,int x,int y,int k,int limit,bool &change){
    int &l=s.L[x],&u=s.U[x],a=s.L[y],b=s.U[y];
    int cl=lower(l,a,b,k),cu=lower(u,a,b,k);
    if(cl>=limit&&cu>=limit)return false;
    if(u-l<=1)return true;
    if(cl>=limit||cu>=limit){
        int i=l,j=u;
        while(i+1<j){
            int z=(i+j)/2;
            if((lower(z,a,b,k)>=limit)==(cl>=limit))i=z;else j=z;
        }
        if(cl>=limit){change|=(l<i);l=i;}
        else {change|=(u>j);u=j;}
    }
    return true;
}
bool propagate(State &s){
    bool change=true;
    while(change){
        change=false;
        // Each conditioned sum of missing probabilities must be strictly below g/H^2.
        for(int i=0;i<p;i++)for(int h=0;h<2;h++){
            int avail=g,c[4],l=0;
            for(auto [f,x,y,j]:slots[i]){
                int k=slice[s.out[f]][j][h];
                c[l]=min(lower(s.L[x],s.L[y],s.U[y],k),lower(s.U[x],s.L[y],s.U[y],k));
                avail-=c[l++];
            }
            if(avail<=0)return false;
            l=0;
            for(auto [f,x,y,j]:slots[i]){
                int lim=avail+c[l++];
                if(lim>H*H)continue;
                int k=slice[s.out[f]][j][h];
                if(k&&(!tighten(s,x,y,k,lim,change)||!tighten(s,y,x,flip[k],lim,change)))return false;
                for(int b=0;b<4;b++){
                    int u=1<<bits[f][j][4*h+b];
                    if((s.out[f]|s.in[f])&u)continue;
                    int a=k|(1<<b);
                    if(lower(s.L[x],s.L[y],s.U[y],a)>=lim&&lower(s.U[x],s.L[y],s.U[y],a)>=lim){
                        s.in[f]|=u;
                    }
                }
            }
        }
        for(auto &r:rows){
            int k=0,v=0;
            for(int u:r){
                if(s.out[u>>3]>>(u&7)&1){k=5;break;}
                if(!(s.in[u>>3]>>(u&7)&1)){k++;v=u;}
            }
            if(!k)return false;
            if(k==1){change=true;s.out[v>>3]|=1<<(v&7);}
        }
    }
    return true;
}
long long calls;
bool dfs(State s,int depth){
    if(++calls>30000000)exit(2);
    if(calls%1000000==0){printf("%lld calls depth %d\n",calls,depth);fflush(stdout);}
    if(!propagate(s))return false;
    int best=0,t=-1,w[160]={};
    for(auto &r:rows){
        int k=0;
        for(int u:r){
            if(s.out[u>>3]>>(u&7)&1){k=5;break;}
            if(!(s.in[u>>3]>>(u&7)&1))k++;
        }
        if(k==5)continue;
        for(int u:r)if(!(s.in[u>>3]>>(u&7)&1)){
            w[u]+=1<<(2*(4-k)+3-__builtin_popcount(u&7));
            if(w[u]>best){t=u;best=w[u];}
        }
    }
    if(t>=0){
        State a=s;a.in[t>>3]|=1<<(t&7);
        s.out[t>>3]|=1<<(t&7);
        return dfs(a,depth+1)||dfs(s,depth+1);
    }
    int width=1,id=-1;
    for(int i=0;i<p;i++)if(s.U[i]-s.L[i]>width){width=s.U[i]-s.L[i];id=i;}
    if(id>=0){
        State a=s;a.L[id]=s.U[id]=(s.U[id]+s.L[id])/2;
        return dfs(a,depth+1)||dfs(s,depth+1);
    }
    for(int i=0;i<m;i++)printf("%d ",255-s.out[i]);puts("");
    for(int i=0;i<p;i++)printf("%d ",s.L[i]);puts("");
    return true;
}
int main(){
    n=5; g=H*H*5/4;
    State s={};
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
        edge[i][j]=p;s.L[p]=H/2;s.U[p++]=H;
    }
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
        face[i][j][k]=m;int *u=pairid[m];u[0]=edge[i][j];u[1]=edge[i][k];u[2]=edge[j][k];
        for(int a=0;a<3;a++){
            slots[u[a]].push_back({m,u[a==0?1:0],u[a==2?1:2],a});
            for(int b=0;b<8;b++){
                int h=b>>(2-a)&1,r=a==0?b%4:a==1?((b&4)>>1)+(b&1):b>>1;
                bits[m][a][4*h+r]=b;
                for(int l=0;l<256;l++)if(l>>b&1)slice[l][a][h]|=1<<r;
            }
        }
        m++;
        for(int l=0;l<i;l++)for(int r=0;r<64;r++){
            int a=r>>5,b=r>>4&1,c=r>>3&1,d=r>>2&1,e=r>>1&1,f=r&1;
            rows.push_back({face[l][i][j]*8+4*a+2*b+d,face[l][i][k]*8+4*a+2*c+e,face[l][j][k]*8+4*b+2*c+f,face[i][j][k]*8+4*d+2*e+f});
        }
    }
    for(int i=0;i<16;i++)flip[i]=(i&9)+((i&2)<<1)+((i&4)>>1);

    bool ok=false;int classes=0;
    vector<int> seen(1<<m);
    for(int mask=(1<<m)-1;mask>=0;mask--){
        if(seen[mask])continue;
        bool bad=false;
        for(auto &r:rows)if(!(r[0]&7)&&!(r[1]&7)&&!(r[2]&7)&&!(r[3]&7)){
            bool hit=true;for(int v:r)hit&=(mask>>(v>>3))&1;
            if(hit){bad=true;break;}
        }
        if(bad)continue;
        int a[6]={0,1,2,3,4,5};
        do{
            int z=0;
            for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)if(mask>>face[i][j][k]&1){
                int l=min({a[i],a[j],a[k]}),h=max({a[i],a[j],a[k]});
                z|=1<<face[l][a[i]+a[j]+a[k]-l-h][h];
            }
            seen[z]=1;
        }while(next_permutation(a,a+n));
        State u=s;
        for(int i=0;i<m;i++)(mask>>i&1?u.in[i]:u.out[i])=1;
        if(dfs(u,0)){ok=true;break;}
        classes++;
    }
    assert(!ok);
    assert(classes==23 && calls==636445);
    printf("m=%d weighted resolved upper bound, %d modal types, %lld nodes\n",n,classes,calls);
}
