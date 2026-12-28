#ifdef NDEBUG
#error "Assertions required"
#endif
// Split a dual tetrahedron on a pair of opposite edges. A slice is two 3 x 3 relations.
#include <array>
#include <vector>
#include <cstdio>
#include <algorithm>
#include <cassert>
using namespace std;
using D=array<int,12>;
const int H=512,K=H*H;
int sizeM[H],row[H][3],col[H][3],tr[H],mul[H][H];
D deg[K],mx[K];
vector<int> adj[K],A;
void init(int minsize){
    for(int a=0;a<H;a++)for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(a>>(3*i+j)&1){
        sizeM[a]++;row[a][i]++;col[a][j]++;tr[a]|=1<<(3*j+i);
    }
    for(int a=0;a<H;a++)for(int b=0;b<H;b++){
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(a>>(3*i+j)&1)
            mul[a][b]|=((b>>(3*j))&7)<<(3*i);
        if(sizeM[a]+sizeM[b]<minsize)continue;
        int x=a*H+b; A.push_back(x);
        for(int i=0;i<3;i++){
            deg[x][i]=row[a][i];deg[x][i+3]=col[a][i];
            deg[x][i+6]=row[b][i];deg[x][i+9]=col[b][i];
        }
    }
    long long count=0;
    for(int x:A){
        int a=x/H,b=x%H;
        for(int z=0;z<H;z++){
            int allowed=511^mul[mul[tr[a]][z]][b];
            if(sizeM[z]+sizeM[allowed]<minsize)continue;
            for(int w=allowed;;w=(w-1)&allowed){
                if(sizeM[z]+sizeM[w]>=minsize){
                    int y=z*H+w;
                    adj[x].push_back(y);count++;
                    for(int i=0;i<12;i++)mx[x][i]=max(mx[x][i],deg[y][i]);
                }
                if(!w)break;
            }
        }
    }
    assert(A.size()==63004 && count==859872);
    printf("nodes %zu edges %lld\n",A.size(),count);
    // Labeled intersections b,d,c,e vs b,c,d,e.
    for(;;){
        for(int x:A){
            mx[x]={};
            for(int y:adj[x])for(int i=0;i<12;i++)mx[x][i]=max(mx[x][i],deg[y][i]);
        }
        long long prev=count;count=0;
        for(int x:A){
            auto &u=adj[x];
            u.erase(remove_if(u.begin(),u.end(),[&](int y){
                for(int i=0;i<12;i++){
                    int j=i+(i/3==1?3:(i/3==2?-3:0));
                    if(deg[x][i]+2*mx[y][i]+deg[y][j]+2*mx[x][j]<minsize)return true;
                }
                return false;
            }),u.end());
            count+=u.size();
        }
        printf("%lld surviving edges\n",count);
        if(prev==count)break;
    }
}
int main(){
    init(11);
    long long total=0;
    for(int x:A)for(int y:adj[x]) {
        int nc=0;
        // Permit unequal choices for the remaining two pairs, ignoring their mutual compatibility.
        vector<D> rows;
        for(int u:adj[y])if(u>=x)for(int v:adj[x])if(v>=y){
            if(mul[mul[tr[u/H]][v/H]][u%H]&(v%H))continue;
            D r;
            bool ok=true;
            for(int i=0;i<12;i++){
                int j=i+(i/3==1?3:(i/3==2?-3:0));
                r[i]=deg[u][i]+deg[v][j];
                if(r[i]+deg[x][i]+deg[y][j]+mx[y][i]+mx[x][j]<11){ok=false;break;}
            }
            if(ok)rows.push_back(r);
        }
        for(auto &r:rows)for(auto &s:rows){
            bool ok=true;
            for(int i=0;i<12;i++){
                int j=i+(i/3==1?3:(i/3==2?-3:0));
                if(r[i]+s[i]+deg[x][i]+deg[y][j]<11){ok=false;break;}
            }
            if(ok)nc++;
        }
        total+=nc;
    }
    assert(total==0);
    printf("%lld possible\n",total);
}
