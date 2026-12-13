#!/usr/bin/env python3
"""Build table5.tex from the certified n=5 results (results/SUMMARY.md data plus cloud upper bounds)."""
import json, sys, os
W={'0100','0010','0011','0110','1001','1100','1011','1101'}
def stock(v):
    best=None
    for m in range(3):
        if v[m:m+4] in W:
            b=7+min(m,2-m); best=max(best or 0,b)
    return best
# certified lower bounds and known upper bounds (results/SUMMARY.md on main)
rows={'000001':(4,4,'4'),'010101':(4,4,'4'),'011110':(7,7,''),'001010':(8,8,''),'001100':(8,8,''),
 '000111':(8,9,'9'),'010010':(8,9,'9'),'000010':(8,None,''),'000011':(8,None,'10'),'000100':(8,None,'9'),
 '000101':(8,None,''),'000110':(8,None,''),'001001':(8,None,'10'),'001011':(8,None,''),'001101':(8,None,''),
 '001110':(8,None,''),'010001':(8,None,''),'010110':(8,None,''),'011001':(8,None,'')}
names={'000001':'AND$_5$','010101':'XOR$_5$','000111':'MAJ$_5$','010010':'MOD$_3$, $r=1$','001001':r'MOD$_3$, $r\in\{0,2\}$'}
extra={}
p=sys.argv[1] if len(sys.argv)>1 else os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','results','upper_cloud.jsonl')
if os.path.exists(p):
    for l in open(p):
        if l.startswith('{'):
            r=json.loads(l)
            if r['result']=='SAT' and r['verified']:
                extra[r['vec']]=min(extra.get(r['vec'],99),r['s'])
            elif r['result']=='UNSAT':
                pass
out=[r'\begin{table}[t]',r'\centering\small',r'\begin{tabular}{lllcccc}',r'\toprule',
 r'$v_0\cdots v_5$ & $f=1$ at weights & name & Stockmeyer & lower & upper & Knuth \\',r'\midrule']
def key(v):
    lo,up,_=rows[v]; u=up or extra.get(v)
    return (0 if u==lo else 1, lo, v)
for v in sorted(rows,key=key):
    lo,up,kn=rows[v]
    u=up if up else extra.get(v)
    st=stock(v); st='--' if st is None else str(st)
    ws='\\{'+','.join(str(i) for i,c in enumerate(v) if c=='1')+'\\}'
    us='?' if u is None else str(u)
    if u is not None and u==lo: lo_s=f'\\textbf{{{lo}}}'; us=f'\\textbf{{{u}}}'
    else: lo_s=str(lo)
    out.append(f'{v} & ${ws}$ & {names.get(v,"")} & {st} & {lo_s} & {us} & {kn} \\\\')
out+= [r'\bottomrule',r'\end{tabular}',
 r"""\caption{Circuit sizes of the 5-input symmetric functions, one per class under output negation and input complementation. ``Stockmeyer'' is the best bound of Theorem~\ref{thm:stockmeyer} at $n=5$ (-- when the value vector has no window in $W$). ``Lower'' is certified by LRAT proofs checked by cake\_lpr and Lean; ``upper'' is a decoded circuit checked on all 32 inputs. Bold entries are exact. Upper bounds not in our earlier runs come from \lean{results/upper\_cloud.jsonl}. ``Knuth'' lists values from Knuth~\cite[\S7.1.2]{knuth4a} as recorded in our results file. For MAJ$_5$ and MOD$_3$ ($r=1$), uncapped $s=8$ runs are in progress.}""",r'\label{tab:n5}',r'\end{table}']
open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'table5.tex'),'w').write('\n'.join(out)+'\n')
print('\n'.join(out))
