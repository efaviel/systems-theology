// Exact six- or seven-deck candidate base pairs on eleven to thirteen active points.
#define main published_height_two_main
#include "../DeckGraphs/census.cpp"
#undef main

static uint64_t base_pairs;
static void only_deck(int i,int last,int sum) {
    if (i<a) {
        for (int w=1;w<=last;++w) if (sum+w*(a-i)>=b) {
            weight[i]=w;
            only_deck(i+1,w,sum+w);
        }
        return;
    }
    pile.clear();
    fill_matrix(0,0,0);
    sort(pile.begin(),pile.end());
    for (size_t j=1;j<pile.size();++j)
        for (size_t h=j;h>0 && pile[h-1].first==pile[j].first;--h) {
            auto x=unpack(pile[h-1].second), y=unpack(pile[j].second);
            if ((k>=7 && local_hash(x)!=local_hash(y)) || degrees(x)!=degrees(y) || deck(x)!=deck(y)) continue;
            ++base_pairs;
            cout<<"PAIR "<<a<<" "<<b;
            for (auto &m:{x,y}) {
                cout<<" |";
                for (int j=0;j<a;++j) cout<<" "<<m[j];
            }
            cout<<"\n";
        }
}
int main(int argc,char** argv) {
    if (argc!=1 && argc!=3) return 2;
    k=argc==1 ? 7 : atoi(argv[1]);
    const int n=argc==1 ? 13 : atoi(argv[2]);
    if ((k!=6 && k!=7) || n<11 || n>13) return 2;
    tags(); prepare_cards();
    for (a=3;a<=n/2;++a) {
        b=n-a; seen=base_pairs=0;
        prepare_rows(); only_deck(0,b,0);
        cout<<"TOTAL "<<a<<" "<<b<<" "<<seen<<" "<<base_pairs<<"\n";
    }
}
