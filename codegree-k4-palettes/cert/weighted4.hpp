// Four indices. In the dual K4, vertices are faces and edges are independent colors.
// Failure to close a box at the minimum grid width always aborts the proof.
#include <array>
#include <algorithm>
#include <cstdio>
#include <cassert>
#include <set>
namespace weighted {
using Quad=array<int,4>;
using Box=array<int,6>;
int ij[4][4],p[4]={0,1,2,3},rows[4][4];
int countQ=0,orbits=0;
set<Quad> done;
void mark_orbit(Quad q){
    do{
        for(int t=0;t<64;t++){
            Quad r={};
            for(int i=0;i<4;i++)for(int k=0;k<8;k++)if(q[p[i]]>>k&1){
                int x=0;
                for(int j=0;j<4;j++)if(j!=i)
                    x=2*x+(((k>>rows[p[i]][p[j]])^(t>>ij[i][j]))&1);
                r[i]|=1<<x;
            }
            done.insert(r);
        }
    }while(next_permutation(p,p+4));
}
const int H=4096;

int value(int mask,int x,int y){
    return ((mask&1)?x*y:0)+((mask&2)?x*(H-y):0)+((mask&4)?(H-x)*y:0)+((mask&8)?(H-x)*(H-y):0);
}
int slice[4][4][2],a[4][4],b[4][4];
void prepare(Quad q){
    for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(i!=j){
        int c=0;
        for(int k=0;k<4;k++)if(k!=i&&k!=j)
            (c++?b:a)[i][j]=ij[i][k];
        for(int col=0;col<2;col++){
            int r=0,v=0;
            for(int k=0;k<8;k++)if((k>>rows[i][j]&1)==col)r|=((q[i]>>k)&1)<<(v++);
            slice[i][j][col]=r;
        }
    }
}
int top(int i,int j,int k,Box &l, Box &h){
    int x=a[i][j],y=b[i][j],m=slice[i][j][k];
    return max({value(m,l[x],l[y]),value(m,h[x],l[y]),value(m,l[x],h[y]),value(m,h[x],h[y])});
}
bool check(Box l,Box h){
    int mx=0,t=-1;
    for(int i=0;i<4;i++)for(int j=0;j<i;j++)for(int k=0;k<2;k++){
        if(top(i,j,k,l,h)+top(j,i,k,l,h)<=5*H*H/4)return true;
    }
    for(int i=0;i<6;i++)if(h[i]-l[i]>mx){mx=h[i]-l[i];t=i;}
    if(mx<=1)return false;
    Box mid=h;mid[t]=(l[t]+h[t])/2;
    if(!check(l,mid))return false;
    l[t]=mid[t];return check(l,h);
}
Quad cur;
using I=__int128;
const int G=256;
const long long V=1LL*G*G*G;
long long mass(int i,Box &x){
    long long u=0;
    for(int j=0;j<8;j++)if(cur[i]>>j&1){
        long long a=1;
        for(int k=0;k<4;k++)if(k!=i){
            int t=x[ij[i][k]];a*=j>>rows[i][k]&1?G-t:t;
        }
        u+=a;
    }
    return u;
}
bool avg(Box l,Box h){
    int mx=0,t=-1;
    for(int i=0;i<6;i++)if(h[i]-l[i]>mx){mx=h[i]-l[i];t=i;}
    long long top[4]={};
    bool star[4]={true,true,true,true};
    // Fix 4 face probabilities at box vertices.
    for(int j=0;j<64;j++){
        Box x;long long s[4];
        for(int k=0;k<6;k++)x[k]=(j>>k&1)?l[k]:h[k];
        for(int i=0;i<4;i++){s[i]=mass(i,x);top[i]=max(top[i],s[i]);}
        for(int i=0;i<4;i++)if(I(s[(i+1)%4])*s[(i+2)%4]*s[(i+3)%4]>I(V-s[i])*V*V)star[i]=false;
    }
    sort(top,top+4);
    if((top[0]+top[1])*100000<=136465*V)return true;
    for(int i=0;i<4;i++)if(star[i]){
        // A product of the three other face densities has degree 2 in the three non-incident variables.
        // At each of 8 settings of the incident variables check all 27 Bernstein coefficients.
        int other[3],edge[3],c=0,d=0;
        for(int j=0;j<4;j++)for(int k=0;k<j;k++)
            if(j!=i&&k!=i)other[c++]=ij[j][k];else edge[d++]=ij[j][k];
        for(int j=0;j<8&&star[i];j++){
            Box x=l;
            for(int k=0;k<3;k++)if(j>>k&1)x[edge[k]]=h[edge[k]];
            I upper=I(V-mass(i,x))*V*V;
            I sum[27]={};
            for(int r=0;r<8;r++)for(int s=0;s<8;s++){
                int index=0;I z=1;
                for(int k=0;k<3;k++)index=3*index+((r>>k)&1)+((s>>k)&1);
                for(int k=0;k<4;k++)if(k!=i){
                    for(int a=0;a<4;a++)if(a!=k&&a!=i){
                        int b=ij[k][a],w=find(other,other+3,b)-other;
                        x[b]=((k<a?r:s)>>w&1)?h[b]:l[b];
                    }
                    z*=mass(k,x);
                }
                sum[index]+=z;
            }
            for(int r=0;r<27;r++)if(sum[r]>(upper<<((r%3==1)+(r/3%3==1)+(r/9==1))))star[i]=false;
        }
        if(star[i])return true;
    }
    if(mx<=1)return false;
    Box mid=h;mid[t]=(l[t]+h[t])/2;
    if(!avg(l,mid))return false;
    l[t]=mid[t];return avg(l,h);
}

void run(const vector<Quad>& quads){
    int e=0;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
        ij[i][j]=ij[j][i]=e++;rows[i][j]=3-j;rows[j][i]=2-i;
    }
    Box l={},h;h.fill(H);
    Box high;high.fill(G);
    for(auto q:quads){
        countQ++;if(done.count(q))continue;
        mark_orbit(q);prepare(q);orbits++;
        assert(check(l,h));
        cur=q;
        assert(avg(l,high));
    }
    assert(countQ==41504 && done.size()==41504 && orbits==75);
    printf("m=4 weighted binary upper bounds, %d orbits\n",orbits);
}

} // namespace weighted
