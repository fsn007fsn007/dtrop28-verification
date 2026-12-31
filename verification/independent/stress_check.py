"""Independent audit of d_trop(7)=28. Written from the paper's definitions only.
gamma: generic tree DP for [7]-Roman domination (labels 0..8, help h(t)=max(t-1,0)).
Automaton: data parsed directly from dtrop28_lean/DTrop28/Data28.lean and the
Lean definitions colClass / colBase / armBase (re-implemented here)."""
import re, sys, random, itertools, json, time
LEAN = sys.argv[1]
INF = float('inf')
h = lambda t: max(t-1, 0)

# ---------- spine-and-arm tree ----------
def build(P):
    adj = []
    def new():
        adj.append([]); return len(adj)-1
    def edge(a,b): adj[a].append(b); adj[b].append(a)
    spine = []
    for C in P:
        v = new()
        if spine: edge(spine[-1], v)
        spine.append(v)
        for L in C:
            prev = v
            for _ in range(L):
                u = new(); edge(prev, u); prev = u
    return adj

def gamma_dp(adj, root=0):
    n = len(adj); order = []; parent = [-1]*n; seen=[False]*n; st=[root]; seen[root]=True
    while st:
        v = st.pop(); order.append(v)
        for u in adj[v]:
            if not seen[u]: seen[u]=True; parent[u]=v; st.append(u)
    # T[v][a][s]: min cost in subtree(v), f(v)=a, help from children = s (capped 7),
    # all children of v satisfied (their condition includes help h(a) from v).
    T = [None]*n
    for v in reversed(order):
        cur = [[INF]*8 for _ in range(9)]
        for a in range(9): cur[a][0] = a
        for c in adj[v]:
            if c == parent[v]: continue
            # best child contribution given parent label a: child label b, child children-help s'
            nxt = [[INF]*8 for _ in range(9)]
            for a in range(9):
                opts = {}  # help-to-v -> min cost
                for b in range(9):
                    need = 7 - b - h(a)
                    best = min((T[c][b][s] for s in range(8) if s >= need), default=INF)
                    if best < INF:
                        k = h(b); opts[k] = min(opts.get(k, INF), best)
                for s in range(8):
                    if cur[a][s] == INF: continue
                    for k, cost in opts.items():
                        t = min(7, s+k)
                        val = cur[a][s] + cost
                        if val < nxt[a][t]: nxt[a][t] = val
            cur = nxt
        T[v] = cur
    return min(T[root][a][s] for a in range(9) for s in range(8) if a + s >= 7)

def gamma_brute(adj):
    n = len(adj); best = INF
    for f in itertools.product(range(9), repeat=n):
        if all(f[v] + sum(h(f[u]) for u in adj[v]) >= 7 for v in range(n)):
            best = min(best, sum(f))
    return best

# ---------- automaton from Lean source ----------
src = open(LEAN + '/DTrop28/Data28.lean', encoding='utf8').read()
def arr(name):
    m = re.search(r'def ' + name + r' : [^\n]*:=\s*#\[(.*?)\]\n\ndef', src, re.S) or \
        re.search(r'def ' + name + r' : [^\n]*:=\s*#\[(.*)', src, re.S)
    return m
def ints(s): return [int(x) for x in re.findall(r'-?\d+', s)]
def block(name):
    i = src.index('def ' + name); j = src.index('\ndef ', i+1); return src[i:j]
INIT = ints(block('INIT28').split(':=',1)[1]); FIN = ints(block('FIN28').split(':=',1)[1])
BASE = ints(block('BASE12').split(':=',1)[1])
NM = ints(block('NMAT28').split(':=',1)[1]); assert len(NM) == 12*28*28
NMAT = [[NM[(c*28+i)*28:(c*28+i)*28+28] for i in range(28)] for c in range(12)]
def lists(name):
    b = block(name).split(':=',1)[1].strip()
    b = b.replace('#[', '[', 1)
    return json.loads(b.rstrip().rstrip(',')) if b.endswith(']') else None
CP = lists('CERT28_P'); CQ = lists('CERT28_Q')
CM = ints(block('CERT28_M').split(':=',1)[1]); CM = [CM[i*28:(i+1)*28] for i in range(28)]
assert len(INIT)==28==len(FIN) and len(BASE)==12 and len(CP)==28==len(CQ)

def armBase(L): m, r = divmod(L, 3); return 8*m if r < 2 else 8*(m+1)-1
def colClass(C):
    c10 = sum(1 for L in C if L == 1); c1 = sum(1 for L in C if L > 1 and L % 3 == 1)
    c2 = sum(1 for L in C if L % 3 == 2)
    return 4*min(c10+c1, 2) + min(c2, 3)
def auto(P):
    v = INIT[:]
    for C in P:
        c = colClass(C); sh = sum(armBase(L) for L in C) - BASE[c]; M = NMAT[c]
        v = [min(v[i] + M[i][j] for i in range(28)) + sh for j in range(28)]
    return min(v[i] + FIN[i] for i in range(28))


import collections
rng = random.Random(7028); out = {}
diag=[CM[i][i] for i in range(28)]
allv=[CM[i][j] for i in range(28) for j in range(28)]
sz={(i,j):len(build(CP[i]+CQ[j])) for i in range(28) for j in range(28)}
mx=max(sz.values()); out['max_V_at']=[k for k,v in sz.items() if v==mx]; out['gamma_range']=[min(allv),max(allv)]
out['margin_hist']=dict(sorted(collections.Counter(CM[i][j]+CM[j][i]-CM[i][i]-CM[j][j] for i in range(28) for j in range(i+1,28)).items()))
bad=[]; n=0; t0=time.time()
for trial in range(600):
    mode=trial%3
    if mode==0:   # huge p,q beyond saturation 25
        P=[[1]*rng.randint(0,60)+[4]*rng.randint(0,40)+[2]*rng.randint(0,70)+[5]*rng.randint(0,20)+[3]*rng.randint(0,5) for _ in range(rng.randint(1,3))]
    elif mode==1: # long spines, mostly bare/small columns
        P=[rng.choice([[],[],[1],[2],[3],[1,1],[2,2],[1,2],[6],[7]]) for _ in range(rng.randint(15,40))]
    else:         # mixed long arms and big counts
        P=[[rng.randint(1,30) for _ in range(rng.randint(0,30))] for _ in range(rng.randint(1,6))]
    a=auto(P); g=gamma_dp(build(P)); n+=1
    if a!=g: bad.append((P,a,g))
out['stress_tests']=n; out['stress_mismatches']=len(bad); out['examples']=bad[:2]; out['seconds']=round(time.time()-t0,1)
print(json.dumps(out,indent=1))
