# X5e Triple-Record C99 Literal Replay Receipts (141x2, 109x3, 91x4)

- Unified Source: `x5e_source.py` / `x5e_source.json` (221 states, 333/333 live arms, source SHA-256 `d8cdb03fa337b77c4a8a5ba0178ce1c93c5028cc323814e3421a275041c93978`)
- Compiler: `gcc -std=c99 -O3 -Wall -Wextra -Werror replay_x5e.c -o replay_x5e` (0 warnings, embedded FIPS 180-4 SHA-256, zero memoization, zero scan batching)
- Explicit milestone arguments passed to Mode 1 (100% source-free raw physical first): `1363446611 1552979968`

```text
Compiled replay_x5e cleanly with -std=c99 -O3 -Wall -Wextra -Werror (0 warnings)!

==================== X5e 141x2 (BINARY) ====================
Loaded physical table: Q=2, 141 states, file SHA-256 = f18a7c37e33fed017c2783f79903bad644ab1fb88070ba48f2e88b2f9032e266
Loaded lockstep spec: 221 source states, reflected=1

=== MODE 1: PURE RAW PHYSICAL 1-STEP BLANK-TAPE REPLAY (Q=2, ZERO SOURCE, ZERO MEMOIZATION) ===
  RAW MS#0 step=2250 phys_q=87 phys_head=88 extent=[0,99] phys_nz=63 sha256=d8d539fa2bba8a5c3a619670038dc88fd2baa24f0a916b2a5cf7b3863d0e1c70
  RAW MS#1 step=25642 phys_q=38 phys_head=126 extent=[-1,155] phys_nz=126 sha256=523aad813b336396c37460325c0de27b78ad2defc72107d0bbb7bbec667ba03a
  RAW MS#2 step=1363446611 phys_q=87 phys_head=250967 extent=[-1,251094] phys_nz=243519 sha256=4bf81f4f5b2b284934fea50e7827f9b0a38429fd9f014f17abb77c52e1f11d76
  RAW MS#3 step=1552979968 phys_q=87 phys_head=258336 extent=[-1,258650] phys_nz=250590 sha256=4894d7106cc5eb605d53bed63e40f09b3871ffce452ba664c2e57dc6efdf09f9

=== MODE 2: STRICT 1-STEP LOCKSTEP PHYSICAL-vs-LOGICAL + MATHEMATICAL ORACLE (Q=2) ===
  ORACLE BLANK_T2            : len=89 ones=63 left_debris=0 right_debris=0 bit_diffs=0
  LOCKSTEP MS#0 exact match with RAW SHA256=d8d539fa2bba8a5c3a619670038dc88fd2baa24f0a916b2a5cf7b3863d0e1c70 (0 divergences so far)
  ORACLE BLANK_W124_P2       : len=128 ones=126 left_debris=0 right_debris=0 bit_diffs=0
  LOCKSTEP MS#1 exact match with RAW SHA256=523aad813b336396c37460325c0de27b78ad2defc72107d0bbb7bbec667ba03a (0 divergences so far)
  ORACLE BLANK_T60           : len=250969 ones=243519 left_debris=0 right_debris=0 bit_diffs=0
  LOCKSTEP MS#2 exact match with RAW SHA256=4bf81f4f5b2b284934fea50e7827f9b0a38429fd9f014f17abb77c52e1f11d76 (0 divergences so far)
  ORACLE BLANK_T60_POS1      : len=258338 ones=250590 left_debris=0 right_debris=0 bit_diffs=0
  LOCKSTEP MS#3 exact match with RAW SHA256=4894d7106cc5eb605d53bed63e40f09b3871ffce452ba664c2e57dc6efdf09f9 (0 divergences so far)
LOCKSTEP BLANK REPLAY PASS: ALL 1552979968 STEPS 0 DIVERGENCES, 0 UNDEF ARMS, 0 DEBRIS, 0 BIT DIFFS!

=== MODE 3: PREPARED PHYSICAL FIXTURES (TERMINAL HALT, PRECURSOR CALL A, BATCH) ===
  PREPARED TERMINAL T_2 (P=3) LITERAL HALT PASS: steps=23266 phys_halt_arm=(13,0) phys_head=-4
  ORACLE PREP_BATCH_P4_TO_P3 : len=129 ones=127 left_debris=0 right_debris=0 bit_diffs=0
  PREPARED BATCH T_2 (P=4 -> W'=124, P'=3) PASS: steps=23398
  ORACLE PREP_CALLA_T6       : len=666 ones=560 left_debris=0 right_debris=0 bit_diffs=0
  PREPARED PRECURSOR Call A (W=16, P=0 -> T_6, P'=16) PASS: steps=64411
  ORACLE PREP_CALLA_T6_POS1  : len=745 ones=611 left_debris=0 right_debris=0 bit_diffs=0
  PREPARED PRECURSOR T_6 (6 nulls + 1st pos) PASS: steps=125484

=== MODE 4: NEGATIVE CONTROL (MUTATE 1 LIVE ARM) ===
  NEGATIVE CONTROL PASS: single-arm mutation caught at step 0!

ALL C99 LITERAL REPLAYS, LOCKSTEP CHECKS, ORACLE CHECKS, AND NEGATIVE CONTROLS PASSED 100%!

X5e 141x2 (BINARY) RC=0, elapsed=21.17s

==================== X5e 109x3 (TERNARY) ====================
Loaded physical table: Q=3, 109 states, file SHA-256 = 2bf816a607c37d162b394e0feb3adee9c24a56204167876b9f4bdab39927cd53
Loaded lockstep spec: 221 source states, reflected=1

=== MODE 1: PURE RAW PHYSICAL 1-STEP BLANK-TAPE REPLAY (Q=3, ZERO SOURCE, ZERO MEMOIZATION) ===
  RAW MS#0 step=2250 phys_q=17 phys_head=88 extent=[0,99] phys_nz=63 sha256=d8d539fa2bba8a5c3a619670038dc88fd2baa24f0a916b2a5cf7b3863d0e1c70
  RAW MS#1 step=25642 phys_q=67 phys_head=126 extent=[-1,155] phys_nz=128 sha256=788cc7b755fca575fbee6e6a91f1a04f681c0b9ba806ad609883caea4d7fb0e3
  RAW MS#2 step=1363446611 phys_q=17 phys_head=250967 extent=[-1,251094] phys_nz=243519 sha256=4bf81f4f5b2b284934fea50e7827f9b0a38429fd9f014f17abb77c52e1f11d76
  RAW MS#3 step=1552979968 phys_q=17 phys_head=258336 extent=[-1,258650] phys_nz=250590 sha256=4894d7106cc5eb605d53bed63e40f09b3871ffce452ba664c2e57dc6efdf09f9

=== MODE 2: STRICT 1-STEP LOCKSTEP PHYSICAL-vs-LOGICAL + MATHEMATICAL ORACLE (Q=3) ===
  ORACLE BLANK_T2            : len=89 ones=63 left_debris=0 right_debris=0 bit_diffs=0
  LOCKSTEP MS#0 exact match with RAW SHA256=d8d539fa2bba8a5c3a619670038dc88fd2baa24f0a916b2a5cf7b3863d0e1c70 (0 divergences so far)
  ORACLE BLANK_W124_P2       : len=128 ones=126 left_debris=0 right_debris=0 bit_diffs=0
  LOCKSTEP MS#1 exact match with RAW SHA256=788cc7b755fca575fbee6e6a91f1a04f681c0b9ba806ad609883caea4d7fb0e3 (0 divergences so far)
  ORACLE BLANK_T60           : len=250969 ones=243519 left_debris=0 right_debris=0 bit_diffs=0
  LOCKSTEP MS#2 exact match with RAW SHA256=4bf81f4f5b2b284934fea50e7827f9b0a38429fd9f014f17abb77c52e1f11d76 (0 divergences so far)
  ORACLE BLANK_T60_POS1      : len=258338 ones=250590 left_debris=0 right_debris=0 bit_diffs=0
  LOCKSTEP MS#3 exact match with RAW SHA256=4894d7106cc5eb605d53bed63e40f09b3871ffce452ba664c2e57dc6efdf09f9 (0 divergences so far)
LOCKSTEP BLANK REPLAY PASS: ALL 1552979968 STEPS 0 DIVERGENCES, 0 UNDEF ARMS, 0 DEBRIS, 0 BIT DIFFS!

=== MODE 3: PREPARED PHYSICAL FIXTURES (TERMINAL HALT, PRECURSOR CALL A, BATCH) ===
  PREPARED TERMINAL T_2 (P=3) LITERAL HALT PASS: steps=23266 phys_halt_arm=(5,0) phys_head=-4
  ORACLE PREP_BATCH_P4_TO_P3 : len=129 ones=127 left_debris=0 right_debris=0 bit_diffs=0
  PREPARED BATCH T_2 (P=4 -> W'=124, P'=3) PASS: steps=23398
  ORACLE PREP_CALLA_T6       : len=666 ones=560 left_debris=0 right_debris=0 bit_diffs=0
  PREPARED PRECURSOR Call A (W=16, P=0 -> T_6, P'=16) PASS: steps=64411
  ORACLE PREP_CALLA_T6_POS1  : len=745 ones=611 left_debris=0 right_debris=0 bit_diffs=0
  PREPARED PRECURSOR T_6 (6 nulls + 1st pos) PASS: steps=125484

=== MODE 4: NEGATIVE CONTROL (MUTATE 1 LIVE ARM) ===
  NEGATIVE CONTROL PASS: single-arm mutation caught at step 0!

ALL C99 LITERAL REPLAYS, LOCKSTEP CHECKS, ORACLE CHECKS, AND NEGATIVE CONTROLS PASSED 100%!

X5e 109x3 (TERNARY) RC=0, elapsed=21.17s

==================== X5e 91x4 (QUATERNARY) ====================
Loaded physical table: Q=4, 91 states, file SHA-256 = 135b1c4fd46d2d88524136a49010ca29ec0ab153f614929f361ee64dcdea90c1
Loaded lockstep spec: 221 source states, reflected=1

=== MODE 1: PURE RAW PHYSICAL 1-STEP BLANK-TAPE REPLAY (Q=4, ZERO SOURCE, ZERO MEMOIZATION) ===
  RAW MS#0 step=2250 phys_q=56 phys_head=88 extent=[0,99] phys_nz=74 sha256=ebfed822f5736434a71f38343a674e9ee20b38f719dc404b9ad89928fd3e98e8
  RAW MS#1 step=25642 phys_q=7 phys_head=126 extent=[-1,155] phys_nz=155 sha256=c05138f34bd860da0e0f76bd2082eb04f49a334182864929b3cd55f7644d5d12
  RAW MS#2 step=1363446611 phys_q=56 phys_head=250967 extent=[-1,251094] phys_nz=243646 sha256=5a7099e00cd23b09e09c1941569a36e7e69afb2c1ccc15fcfd68a8526b50b126
  RAW MS#3 step=1552979968 phys_q=56 phys_head=258336 extent=[-1,258650] phys_nz=250904 sha256=b0be07160e6863b42870fe173fc93230c56e22dfa090a01f2f9d2f32e83f72d7

=== MODE 2: STRICT 1-STEP LOCKSTEP PHYSICAL-vs-LOGICAL + MATHEMATICAL ORACLE (Q=4) ===
  ORACLE BLANK_T2            : len=89 ones=63 left_debris=0 right_debris=0 bit_diffs=0
  LOCKSTEP MS#0 exact match with RAW SHA256=ebfed822f5736434a71f38343a674e9ee20b38f719dc404b9ad89928fd3e98e8 (0 divergences so far)
  ORACLE BLANK_W124_P2       : len=128 ones=126 left_debris=0 right_debris=0 bit_diffs=0
  LOCKSTEP MS#1 exact match with RAW SHA256=c05138f34bd860da0e0f76bd2082eb04f49a334182864929b3cd55f7644d5d12 (0 divergences so far)
  ORACLE BLANK_T60           : len=250969 ones=243519 left_debris=0 right_debris=0 bit_diffs=0
  LOCKSTEP MS#2 exact match with RAW SHA256=5a7099e00cd23b09e09c1941569a36e7e69afb2c1ccc15fcfd68a8526b50b126 (0 divergences so far)
  ORACLE BLANK_T60_POS1      : len=258338 ones=250590 left_debris=0 right_debris=0 bit_diffs=0
  LOCKSTEP MS#3 exact match with RAW SHA256=b0be07160e6863b42870fe173fc93230c56e22dfa090a01f2f9d2f32e83f72d7 (0 divergences so far)
LOCKSTEP BLANK REPLAY PASS: ALL 1552979968 STEPS 0 DIVERGENCES, 0 UNDEF ARMS, 0 DEBRIS, 0 BIT DIFFS!

=== MODE 3: PREPARED PHYSICAL FIXTURES (TERMINAL HALT, PRECURSOR CALL A, BATCH) ===
  PREPARED TERMINAL T_2 (P=3) LITERAL HALT PASS: steps=23266 phys_halt_arm=(6,0) phys_head=-4
  ORACLE PREP_BATCH_P4_TO_P3 : len=129 ones=127 left_debris=0 right_debris=0 bit_diffs=0
  PREPARED BATCH T_2 (P=4 -> W'=124, P'=3) PASS: steps=23398
  ORACLE PREP_CALLA_T6       : len=666 ones=560 left_debris=0 right_debris=0 bit_diffs=0
  PREPARED PRECURSOR Call A (W=16, P=0 -> T_6, P'=16) PASS: steps=64411
  ORACLE PREP_CALLA_T6_POS1  : len=745 ones=611 left_debris=0 right_debris=0 bit_diffs=0
  PREPARED PRECURSOR T_6 (6 nulls + 1st pos) PASS: steps=125484

=== MODE 4: NEGATIVE CONTROL (MUTATE 1 LIVE ARM) ===
  NEGATIVE CONTROL PASS: single-arm mutation caught at step 0!

ALL C99 LITERAL REPLAYS, LOCKSTEP CHECKS, ORACLE CHECKS, AND NEGATIVE CONTROLS PASSED 100%!

X5e 91x4 (QUATERNARY) RC=0, elapsed=21.17s

*** ALL THREE CHAMPIONS (141x2, 109x3, 91x4) PASSED 100% C99 LITERAL REPLAYS! ***
```

© 2026 maxilism. [CC BY 4.0](LICENSE).
