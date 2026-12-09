// Run an ordinary one-tape TM from blank through its actual evaluator returns.
// A memoized node summarizes an exact finite block run, stopping at the first
// crossing OR monitored edge. Interior entry after a checkpoint is supported.
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Id=std::uint32_t;
struct Arm { int w, d, t; };
struct Exit { Id node; int q, h; std::uint64_t steps; bool checkpoint; };
struct Layer {
    std::vector<std::array<Id,2>> nodes{{0,0}};
    std::unordered_map<std::uint64_t,Id> intern;
    std::unordered_map<std::uint64_t,Exit> memo;
    Id pair(Id a,Id b) {
        if (!a && !b) return 0;
        if (nodes.size()>=std::numeric_limits<Id>::max()) throw std::overflow_error("node count");
        auto it=intern.emplace((std::uint64_t(a)<<32)|b,static_cast<Id>(nodes.size()));
        if (it.second) nodes.push_back({a,b});
        return it.first->second;
    }
};
class Tape {
    static constexpr int depth=12, width=1<<depth;
    std::vector<Layer> level=std::vector<Layer>(depth+1);
    std::map<long long,Id> pages;
    std::vector<Arm> rules;
    int entry, boot_last, return_last;
    static void plus(std::uint64_t& a,std::uint64_t b) {
        if (b>UINT64_MAX-a) throw std::overflow_error("step count");
        a+=b;
    }
    Exit step(int k,Id node,int st,int h) {
        if (k==0) {
            if (h!=0 || node>1) throw std::runtime_error("leaf coordinates");
            const Arm a=rules.at(2*st+node);
            if (a.t<0) throw std::runtime_error("premature HALT");
            bool cut=a.t==entry && (st==boot_last || st==return_last);
            return {static_cast<Id>(a.w),a.t,a.d,1,cut};
        }
        const int span=1<<k,half=span/2;
        bool edge=h==0||h==span-1;
        std::uint64_t key=(std::uint64_t(node)<<32)|(std::uint32_t(st)<<1)|(h==span-1);
        auto &l=level[k];
        if(edge) { auto it=l.memo.find(key); if(it!=l.memo.end()) return it->second; }
        auto children=l.nodes.at(node);std::uint64_t n=0;bool cut=false;
        while(!cut && h>=0 && h<span) {
            int side=h>=half;
            Exit e=step(k-1,children[side],st,h-side*half);
            children[side]=e.node;st=e.q;h=side*half+e.h;cut=e.checkpoint;plus(n,e.steps);
        }
        Exit e{l.pair(children[0],children[1]),st,h,n,cut};
        if(edge) l.memo.emplace(key,e);
        return e;
    }
    static long long page_of(long long h) {
        long long page=h/width;return h%width<0 ? page-1 : page;
    }
    void check_cells(int k,Id id,long long at,const std::string& expected,size_t& marks) {
        if(!id) return;
        if(!k) {
            if(id!=1 || at<0 || static_cast<std::uint64_t>(at)>=expected.size() || expected[at]!='1')
                throw std::runtime_error("physical mark disagrees with expected word or its blank exterior");
            ++marks;return;
        }
        auto parts=level[k].nodes.at(id);
        check_cells(k-1,parts[0],at,expected,marks);
        check_cells(k-1,parts[1],at+(1<<(k-1)),expected,marks);
    }
public:
    Tape(std::vector<Arm> rows,int port,int writer,int rewind):rules(std::move(rows)),entry(port),boot_last(writer),return_last(rewind){}
    void run(int count) {
        int st=0;long long head=0;std::uint64_t time=0;
        for(int checkpoint=0;checkpoint<count;checkpoint++) {
            std::string word;if(!(std::cin>>word)||word.empty())throw std::runtime_error("missing expected tape");
            size_t ones=0;for(char c:word){if(c!='0' && c!='1')throw std::runtime_error("bad tape symbol");ones+=c=='1';}
            bool cut=false;
            while(!cut) {
                auto p=page_of(head);auto it=pages.find(p);Id node=it==pages.end()?0:it->second;
                Exit e=step(depth,node,st,static_cast<int>(head-p*width));
                if(e.node)pages[p]=e.node;else pages.erase(p);
                head=p*width+e.h;st=e.q;plus(time,e.steps);cut=e.checkpoint;
            }
            if(st!=entry)throw std::runtime_error("wrong dispatcher entry");
            size_t marks=0;
            for(auto pair:pages) check_cells(depth,pair.second,pair.first*width-head,word,marks);
            if(marks!=ones)throw std::runtime_error("expected mark missing");
            std::cout<<checkpoint<<" "<<time<<" "<<st<<" "<<head<<" "<<word.size()<<" "<<marks<<"\n";
        }
    }
};
int main() {
    int n,entry,writer,rewind,count;
    if(!(std::cin>>n>>entry>>writer>>rewind>>count) || n<1 || n>5000 || count<1 || count>10000) return 2;
    std::vector<Arm> rules(2*n);
    for(auto& a:rules)if(!(std::cin>>a.w>>a.d>>a.t) || (a.w!=0&&a.w!=1) ||
                          (a.d!=1&&a.d!=-1) || a.t < -1 || a.t>=n)return 3;
    try {Tape(std::move(rules),entry,writer,rewind).run(count);}
    catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 4;}
}
