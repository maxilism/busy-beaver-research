# A path-cost bound for the ten-state comparison

Original mathematical note and structural audit by **maxilism** ([CC BY 4.0](../../../../LICENSE)). Count the first writing halt as one action. Write `S` for this time, `N` for the number of ones *before* the halt write. Subscripts 1 and + denote respectively

```text
n1    1RB0RA_1LC1LF_1RD0LB_1RA1LE_1LI0LC_0RG1LD_1RH1LG_1LC0RG_0LJ0LI_1RZ0LC
STEP+ 1RE1LG_0LB1LD_1LH1LA_0LB0LC_1RD1RF_0RE1RG_0RF1RE_1RC1LI_0LJ0LH_1RZ1LB
```

**Result:** `S₁ < N₁⁴ < N₊ < S₊` from blank. The first inequality is a clock bound for this particular program, not a general score-to-time principle. The second uses growth slack in the published bounds, not merely strict score improvement.

## Sources and method

This argument uses existing reachability and arithmetic theorems as mathematical inputs. Below, `n1` lemma names refer to `BB10/verify/multifile/BB10_n1{,_bound,_exact,_fgh}.v` in pinned `jeff87654/busy-beaver@830ef24141c48b7e779e4d8a024440ea6e36c26f`; `STEP+` names refer to [`support/verification/bb-x-2/ten-parity/BlankRun.v`](../../bb-x-2/ten-parity/BlankRun.v). [`verify.py`](verify.py) checks source hashes, machine tables, and the 443 generated subpaths. The induction, arithmetic bounds, and assembly below are a paper proof with executable local checks, not a new Coq kernel theorem.

## 1. The growing word (only at selected cuts)

Use the B-forms of `BB10_n1.v`: a finite word of digit tokens, then separator D(0), accumulator D(a), then H reading the first blank to their right; D(t) has length `2t+1`. Include any FarP/FarE prefix. Let W count cells of this entire displayed word (not its H cell). Split at R1, R2, H_B, S0_B, P1_B, P2_B, P3_B, P4_B and E_B. These suffice between `init_reach` and the last `HALT_B`: `reach_per` uses CLR,H,S0,CLR,P4,CLR after initialization; each PERIOD uses P1,DEP9,P2,CLR,P3,DEP9,P4,CLR; ENDGAME uses P1,DEP9,E,CLR. `PERIODS` iterates PERIOD exactly JJ times. DEP9 expands to R2 then CLR; CLR recursively expands to R1/R2 and empty paths only (induction on depth, then remaining units). Reassociation of tokens costs nothing. Thus this is a finite decomposition of the actual run. Boot is 6447 actions; reserve the entire last EV_HALT and the final write separately.

Here are the increases of W on those cuts, in the variables of the indicated source lemma:

| R1 | R2 | H_B | S0_B | P1_B | P2_B | P3_B | P4_B | E_B |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|2a+10|6|4a+27|7|10|6|10|6|6|

To obtain the table, sum `2t+1` over both token lists including separator and accumulator; count FarP(k,m) as `5(k+2)+11+3m+3+2` and FarE(k) as `5k+44`. For example P2 removes a parked token of length `3+6p`, removes six length-3 counter digits, and increases active depth from `w+1` to `w+2p+2`. R2 decreases the borrowed token by six cells and replaces one length-3 `D(1)` by `D(3+a)`, while resetting `a` to 4. None of these counts presumes monotonicity at individual TM steps.

At the last B-form W is `5k+44+1+3w+1+2f+1`. `HALT_exact` and `ones_c_halt` give `N₁=2w+f+3k+22` on its continuation. Hence every cut has W ≤ `2N₁+3`; the number of increasing segments plus the last EV_HALT is ≤ `2N₁+4`. Determinism makes the count here the one in `fgh_level`: a halting configuration admits no further defined step, and its finite tape has a unique ones count.

## 2. Bounding the paths *inside* the cuts

For a microconfiguration put `s = 2 + length(hull of all ones and the head)` (inclusive interval). Translation of the whole tape has no cost in this size. One literal step increases s by at most one, even on wholly blank tape.

Consider the 443 consecutively generated lemmas from the first `cr_AR_101_001` through `EV_HALT`. Define h = 1 plus the maximum h of named nonrecursive callees (empty max 0), and d = maximum callee d plus 1 if there is a local induction, plus 0 otherwise. Omit the tail call to the induction hypothesis. **Claim:** at entry size s each path costs at most `C^h s^d`, `C=2^20000`. In this family h ≤ 8, d ≤ 2. In particular a family member costs at most `C^8 s²`.

* Both sides of each lemma are split-tape terms. On the two half-tapes together there are at most 72 single cells plus word powers whose base lengths sum to at most 27, and at most two tails. Each natural parameter is an exponent on an input block containing a 1. Thus it is ≤ s; the length through the last 1 of any input tail is also ≤ s. Every exponent and nonconstant tail at output comes from the inputs. The output s is ≤ `72+27s+2s+4 ≤ 128s`.
* Straight-line bodies have at most 1024 sites counting `do b step` as b sites, one `progress_intro` as one, and each named subpath as one. Therefore before each site the size is ≤ `128^1024 s ≤ 2^8192 s`. By induction on h each site costs ≤ `C^(h-1) (2^8192 s)^d`. Multiplication by 1024 is absorbed by C since d ≤ 2.
* Non-crossing inductive bodies have a zero-cost base, one named round, then the recursive call with the first counter decreased and the second increased by one, all remaining parameters unchanged. Thus there are n ≤ s rounds, each starting at size ≤ `128s`, with degree ≤ d−1 and height ≤ h−1. For the 11 elementary crossings, direct execution on a single block without reading either tail takes at most 12 actions; repeating gives ≤ 12n.

[`verify.py`](verify.py) parses the confined generated grammar, checks the explicit successor-call shape, both tape templates, literal charges, and the acyclic named-call ranks/degrees, and replays all 11 crossings.

## 3. Total charge

Set `L=2N₁+10`. At any B cut, s ≤ W+3 ≤ L. The special-event wrappers call just their named EV lemma modulo equalities; R2 calls R2M. These and EV_HALT cost at most `C^8 L²` each. R1 calls PRO then PASSES(3+a,2,l) with `3+a ≤ L` passes, each starting at size ≤ L; both PASS and PRO have d=1, so R1 costs ≤ `2 C^8 L²`.

Summing over at most L segments including EV_HALT gives `S₁ ≤ 6448 + 2 C^8 L³`; 6448 is boot plus the one J0 write. By `fgh_lower_64`, `N₁ > f_{ω+1}(64) > 2^(2^64) > 2^160010`. Now L ≤ 3N₁, so the summed time is less than `2^160010 N₁³ < N₁⁴`.

## 4. Spending one hierarchy iteration

Let `b=6·(2 ↑^37 3)`, `U=g^b(b)`, and `q=floor(g(2^65540)/2)` where `g(x)=f_ω(x)`. The n1 theorem `fgh_level` gives `N₁<U`. For U ≥ 16, `U⁴ < U·2^U ≤ g(U)`. In `ten-parity/BlankRun.v`, `n1_upper_lt_f_omega_44` and `f_omega_44_lt_half` give `b < g(44) < q`, so `b+1 ≤ q`. Monotonicity gives `g(U)=g^(b+1)(b) ≤ g^q(q)`. By `ten_parity_step_plus_bisim`, the STEP+ literal halts with pre-write `N₊ > g^q(q)`. Starting blank, each transition adds at most one 1, and J0 writes 1 over 0, so `S₊ ≥ N₊+1`, giving `S₁ < N₁⁴ < N₊ < S₊`.

Replay with `python3 -IB support/verification/runtime/verify.py check 10 --cache <DIR>`.
