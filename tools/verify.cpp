// Project D V02: independent semantic interpreter, C++20, no generator or Lean code.
// Logical bounds are sets of words/planes. No 12-bit bit-sliced arithmetic.
// Compile with g++ -std=c++20 -O3. Malformed or out-of-range data is rejected.
#include <bits/stdc++.h>
using namespace std;
using V=vector<int>;
using Set=bitset<1296>;
using Planes=bitset<216>;
using Tuple=array<int,4>;
constexpr int axis[6][2]={{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
int slot[6][36][36],pof[1296][6],q,degree,top,X,number,whereAt;
bool thin;
V K;
Tuple w[1296];
Set fiber[216],nearby[1296];
Planes six[1296];
long long stats[256],linecount,used;
string file;
void must(bool test,int line){if(!test)throw runtime_error(file+" node="+to_string(number)+" check="+to_string(line)+" position="+to_string(whereAt));}
#define check(t) must(bool(t),__LINE__)
void init(){
  for(int i=0;i<1296;i++){
    w[i]={i/216,i/36%6,i/6%6,i%6};
    for(int t=0;t<6;t++){
      int p=t*36+6*w[i][axis[t][0]]+w[i][axis[t][1]];
      fiber[p].set(i);six[i].set(p);pof[i][t]=p;
    }
    for(int t=0;t<6;t++)slot[t][pof[i][t]%36][pof[i][5-t]%36]=i;
  }
  for(int i=0;i<1296;i++)for(int p:pof[i]) nearby[i]|=fiber[p];
}
struct State{
  Set canS,canF,S,F;
  Planes hole,full;
  State(){canS.set();canF.set();}
  void setS(int i){S.set(i);hole|=six[i];canF&=~nearby[i];}
  void setF(int i){F.set(i);full|=six[i];canF&=~nearby[i];canF.set(i);canS&=~nearby[i];}
  void setHole(int p){hole.set(p);canF&=~fiber[p];}
  void setFull(int p){full.set(p);canS&=~fiber[p];}
};
struct Node{V S,F,hole,full,fixed,ref;string code;};
vector<Node> nodes;
struct Parser{
  string_view rem;
  string_view word(char sep=' '){
    auto i=rem.find(sep);check(i!=string_view::npos && i!=0);
    auto value=rem.substr(0,i);rem.remove_prefix(i+1);return value;
  }
  static int parse(string_view t,int bound){
    int a=0;auto [p,e]=from_chars(t.data(),t.data()+t.size(),a);
    check(e==errc{}&&p==t.data()+t.size()&&a>=0&&a<bound);return a;
  }
  int read(int bound){return parse(word(),bound);}
  template<int n,int width>array<int,n> digits(){
    string_view s=word();check(!s.empty()&&s.size()*4<=size_t(n*width+3));
    array<int,n> ans={};int j=0;
    for(auto it=s.rbegin();it!=s.rend();it++){
      int a=*it>='a'?*it-'a'+10:*it-'0';
      check((*it>='a'&&*it<='f')||isdigit(*it));
      for(int k=0;k<4;k++,j++)if(a>>k&1){check(j<n*width);ans[j/width]|=1<<(j%width);}
    }
    return ans;
  }
  void linear(State& s,char op){
    bool m=op=='M'||op=='N',kill=op=='K'||op=='N';
    int alpha=read(2048);
    auto beta=digits<6,12>();auto y=digits<216,8>();
    int lhs=2*accumulate(y.begin(),y.end(),0),rhs=0;
    if(K.empty())rhs=2*beta[0]*(36-q);
    else for(int j=0;j<6;j++) rhs+=2*beta[j]*(6-K[j]);
    rhs+=m?alpha*max(0,X-int(s.S.count())):2*alpha*q;
    Set eqS=s.canS,eqF=s.canF;
    for(int i=0;i<1296;i++){
      if(!s.canS[i]&&!s.canF[i]&&!(m&&s.S[i]))continue;
      int val=0;for(int p:pof[i])val+=y[p];
      if(m&&s.S[i])rhs+=val;
      else if(s.canS[i]){check(val<=alpha);if(val<alpha)eqS.reset(i);}
      if(s.canF[i]){
        int b=beta[K.empty()?0:i/216];check(val<=b);if(val<b)eqF.reset(i);
      }
    }
    if(kill){check(lhs>rhs);}
    else {check(lhs==rhs);s.canS=eqS;s.canF=eqF;}
  }
  void refer(const State& s,bool sym){
    int j=read(nodes[number].ref.size());auto& child=nodes.at(nodes[number].ref[j]);
    int src[4]={0,1,2,3},inv[4]={0,1,2,3};int perm[4][6];
    for(auto& a:perm)iota(begin(a),end(a),0);
    if(sym){
      int source=read(256),inverse=read(256);auto table=digits<24,3>();
      for(int j=0;j<4;j++){src[j]=source>>(2*j)&3;inv[j]=inverse>>(2*j)&3;}
      for(int j=0;j<4;j++){
        check(inv[src[j]]==j);int mask=0;
        for(int a=0;a<6;a++){int v=table[6*j+a];perm[j][a]=v;mask|=1<<v;}
        check(mask==63);
      }
      if(!K.empty()){
        check(src[0]==0);
        for(int x=0;x<6;x++)check(K[x]==K[perm[0][x]]);
      }
    }
    auto point=[&](int n){
      int res=0;for(int i:src)res=res*6+perm[i][w[n][i]];return res;
    };
    auto plane=[&](int m){
      int t=m/36,a=axis[t][0],b=axis[t][1],x=perm[a][m/6%6],y=perm[b][m%6];
      int l=inv[a],r=inv[b];if(l>r){swap(l,r);swap(x,y);}
      for(int u=0;u<6;u++)if(axis[u][0]==l&&axis[u][1]==r)return u*36+6*x+y;
      throw runtime_error("plane");
    };
    Set ds;
    for(int i:child.S){check(s.S[point(i)]);ds.set(point(i));}
    for(int i:child.F)check(s.F[point(i)]);
    for(int p:child.hole)check(s.hole[plane(p)]);
    for(int p:child.full)check(s.full[plane(p)]);
    for(int p:child.fixed)check((fiber[plane(p)]&s.canS&~ds).none());
  }
  void run(State s,int depth=0){
    check(depth<512);
    for(;;){
      whereAt=nodes[number].code.size()-rem.size();
      auto token=word();check(token.size()==1);char op=token[0];
      stats[(unsigned char)op]++;
      if(op=='.'){check((s.hole&s.full).any()||(s.S&~s.canS).any()||(s.F&~s.canF).any());return;}
      if(op=='O'){check(int(s.S.count())>X);return;}
      if(op=='i'||op=='r'){refer(s,op=='r');return;}
      if(op=='d'||op=='f'){
        int n=read(1296);State left=s;
        if(op=='d'){left.setS(n);s.canS.reset(n);}else{left.setF(n);s.canF.reset(n);}
        run(left,depth+1);continue;
      }
      if(op=='K'||op=='L'||op=='M'||op=='N'){
        linear(s,op);if(op=='K'||op=='N')return;continue;
      }
      if(op=='T'){
        int axisId=read(4),x=read(6),y=read(6);check(x!=y);
        int delta=(y-x)*array<int,4>{216,36,6,1}[axisId];
        for(int i=0;i<1296;++i)if(w[i][axisId]==x){
          int j=i+delta;
          if(s.canS[i]||s.canF[i])check(s.S[j]||s.F[j]);
          if(s.canS[j]||s.canF[j])check(s.S[i]||s.F[i]);
        }
        return;
      }
      int t=read(6);
      if(op=='R'||op=='U'||op=='9'||op=='H'){
        int e=(op=='9'||op=='H')?read(2):0,x=read(6);
        auto plane=[&](int t,int e,int y){return 36*t+(e?6*y+x:6*x+y);};
        if(op=='9'){
          int u=read(6),a=read(2),b=read(6);
          if(!degree)check(axis[t][e]==axis[u][a] && s.hole[plane(u,a,b)]);
        }
        int y=read(6),p=plane(t,e,y),nh=0,nf=0;
        for(int i=0;i<6;i++)if(i!=y){nh+=s.hole[plane(t,e,i)];nf+=s.full[plane(t,e,i)];}
        if(op=='R'||op=='U')check(!K.empty()&&axis[t][e]==0);
        if(op=='R'||op=='9'){
          int lo=op=='9'?max(degree,2):K[x];check(nf+lo>=6);s.setHole(p);
        }else{check(nh>=(op=='H'?top:K[x]));s.setFull(p);}
        continue;
      }
      int r=read(36),p=36*t+r;
      if(op=='0'){check((s.canF&fiber[p]).none());s.setHole(p);continue;}
      int r2=(op=='5'||op=='6')?read(36):0,a=read(36),i=slot[t][r][a];
      int b=(op=='3'||op=='6'||op=='7')?read(36):0,j=slot[t][r][b];
      switch(op){
        case '1':check((s.canS&fiber[p]).reset(i).none());s.setFull(p);break;
        case '2':check(s.full[p]&&(s.canF&fiber[p]).reset(i).none());s.setF(i);break;
        case '3':check(s.hole[p]&&(s.canS&fiber[p]).reset(i).reset(j).none());s.setS(j);s.setS(i);break;
        case '4':{
          // A possible entry must lie on a rectangle in the same flattening.
          for(int u=0;u<36;u++)if(u!=r&&s.canS[slot[t][u][a]])
            for(int v=0;v<36;v++)if(v!=a&&s.canS[slot[t][r][v]])check(!s.canS[slot[t][u][v]]);
          s.canS.reset(i);break;
        }
        case '5':case '6':{
          check(r!=r2 && s.S[i]);
          for(int c=0;c<36;c++)if(c!=a&&(op=='5'||c!=b))
            check(!s.canS[slot[t][r][c]]||!s.canS[slot[t][r2][c]]);
          if(op=='5')s.canS.reset(slot[t][r2][a]);
          else{check(s.S[slot[t][r2][a]]);s.setS(slot[t][r2][b]);s.setS(j);}
          break;
        }
        case '7':check(thin&&a!=b&&s.S[i]&&s.S[j]);s.canS&=~Set(fiber[p]).reset(i).reset(j);break;
        case '8':{
          check(thin&&s.S[i]);int e=read(2);
          for(int c=0;c<36;c++)if(c!=a&&(e?c%6==a%6:c/6==a/6))s.canS.reset(slot[t][r][c]);
          break;
        }
        default:throw runtime_error("unknown action");
      }
    }
  }
};
void audit(string src){
  file=src;number=-1;whereAt=0;
  string name=filesystem::path(src).stem().string();
  check(name.size()>=6&&name[0]=='g'&&name[3]=='_');
  q=stoi(name.substr(1,2));thin=q==20||q==22;
  X=thin?2*q:q+23;degree=name[thin?5:4]-'0';
  K.clear();if(!thin)for(char c:name.substr(4))K.push_back(c-'0');
  if(thin)check(name[4]=='d'&&(degree==0||degree==2||degree==3));
  else check(q>=15&&q<=18&&K.size()==6&&is_sorted(K.begin(),K.end())&&accumulate(K.begin(),K.end(),0)==q);
  top=degree&&!thin?K.back():6;
  ifstream in(src);check(in.good());string line;nodes.clear();
  while(getline(in,line)){
    size_t b=line.find('|');check(b!=string::npos);int id=Parser::parse(string_view(line).substr(0,b),500000);
    if((int)nodes.size()<=id)nodes.resize(id+1);
    auto& n=nodes[id];check(n.code.empty());
    for(auto* lst:{&n.S,&n.F,&n.hole,&n.full,&n.fixed,&n.ref}){
      size_t end=line.find('|',b+1);check(end!=string::npos);int cap=lst==&n.ref?500000:(lst==&n.S||lst==&n.F?1296:216);
      if(end>b+1)while(b<end){size_t t=min(end,line.find(',',b+1));
          lst->push_back(Parser::parse(string_view(line).substr(b+1,t-b-1),cap));b=t;}
      b=end;
    }
    n.code=line.substr(b+1);check(!n.code.empty());
  }
  check(in.eof()&&!nodes.empty());V indegree(nodes.size()),stack;
  for(auto& n:nodes){check(!n.code.empty());for(int j:n.ref)indegree.at(j)++;}
  check(indegree[0]==0);stack.push_back(0);int seen=0;
  while(!stack.empty()){
    number=stack.back();stack.pop_back();seen++;auto& n=nodes[number];
    for(int j:n.ref)if(!--indegree[j])stack.push_back(j);
    State s;
    for(int i:n.S)s.setS(i);
    for(int i:n.F)s.setF(i);
    for(int m:n.hole)s.setHole(m);
    for(int m:n.full)s.setFull(m);
    for(int m:n.fixed)s.canS&=(~fiber[m]|s.S);
    Parser parser{n.code};parser.run(s);check(parser.rem.empty());
  }
  check(seen==(int)nodes.size());linecount+=seen;
  cout<<name<<"\t"<<seen<<"\tOK\n"<<flush;
}
int main(int argc,char**argv){
 try{
  init();check(argc>1);for(int i=1;i<argc;i++)audit(argv[i]);
  cout<<"files "<<argc-1<<" nodes "<<linecount<<"\n";
  for(int i=0;i<256;i++)if(stats[i])cout<<char(i)<<" "<<stats[i]<<"\n";
 }catch(const exception& e){cerr<<"REJECT "<<e.what()<<"\n";return 1;}
}
