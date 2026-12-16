# Source labels, A is initial and Z is terminal. Each edit is relative to its own row.
BASE = {
19:'1LB0LM_1RC1RN_1RD1RC_0LE1RQ_1LF1LE_0LG1LE_1RH1RI_0RH0RC_0RJ1RH_1RZ0RK_1LS1RL_1RK1RJ_1LA1LM_0LA0RO_0LC1RP_0LA1RN_0LR1LA_0RI1LR_0LS0LA',
20:'1RB0RB_1LC1RA_1LD1RE_0RF1LG_0LH0LI_0RJ1RK_1LD0LD_1LL0LL_0LM1LE_1RZ0RN_1LO0RA_1LP1LH_0LQ0LP_1RR0RS_0RN1RF_1RO1LM_0RD1RO_1RT1RN_1LT1RN_0LL0RB',
21:'1LB0LB_1LC1LA_1RD1LE_0RF1RG_1LH0LC_1RI0RJ_0RK1RL_0RL1RK_1RM1RF_1LM1RF_0RN0RF_1RO0RP_0LB0RQ_1LR1RS_1LT1RZ_1RQ0RQ_1LN1RP_0RG1LT_0LA0LU_1LR0LR_0LE1LS'}
EDITS = {19:{'F1':'1RE','G0':'1RQ','N0':'0LO','O0':'0LQ','S1':'0LB'},20:{'C0':'0RD','N0':'1RS','R0':'0LA','R1':'1RT','T1':'1RR'},21:{'H1':'0RE'}}

def machine(n,changed=False):
    rows=BASE[n].split('_')
    assert len(rows)==n
    m={}
    for i,row in enumerate(rows):
        assert len(row)==6
        q=chr(i+65)
        for b in range(2):
            a=row[3*b:3*b+3]
            if changed: a=EDITS[n].get(q+str(b),a)
            w,d,r=a
            assert w in '01' and d in 'LR' and (r=='Z' or 65<=ord(r)<65+n)
            m[q,b]=int(w),1 if d=='R' else -1,r
    assert len(m)==2*n
    return m
