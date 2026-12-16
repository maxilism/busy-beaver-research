# Blank-Tape-to-HALT Smoke Machines (`BB(114)` to `BB(136)`)

maxilism · CC BY 4.0

These five companion binary Turing machines are compiled through the exact same `DAG-DFS v5` + `OPS_HYBRID1` + 51-state `Delta_2_EFB v8 c3` pipeline used for `SRPD-228`, `RPD-272`, and `ARD2-298`. Each machine boots from the all-zero blank tape $`0^\infty`$, passes bit-for-bit handoff verification at `D0:0` (`eval_offset + 6`, zero mismatches and zero debris), and executes to the unique canonical halt transition `(eval_offset + 34, 0) = [0, "L", "Z"]` (`0LZ`) with zero evaluator-to-writer escapes.

## Verified Blank-Tape-to-HALT Runs

| Machine | States (`writer + eval`) | Static Reachability | BLC Source (`source.blc`) | `HANDOFF_D0` Step (`bits`) | Exact Halt Step (`0` escapes) | Fresh `D0:0` Returns |
|---|---:|---:|---|---:|---:|---:|
| `SMOKE_C0` | **114** (`63 + 51`) | `114/114` | `C_0` (`6`b) | `199,778` (`614`b) | **`11,664,869`** | `76` |
| `SMOKE_C1` | **118** (`67 + 51`) | `118/118` | `C_1` (`11`b) | `266,671` (`710`b) | **`80,956,622`** | `145` |
| `SMOKE_C2` | **118** (`67 + 51`) | `118/118` | `C_2` (`16`b) | `341,619` (`806`b) | **`204,243,054`** | `214` |
| `SMOKE_HARDY_C0` | **126** (`75 + 51`) | `126/126` | `(\m.\n. m (\u. n) n) 0 0 -> 0` (`33`b) | `2,589,614` (`2,248`b) | **`1,961,851,459`** | `300` |
| `SMOKE_HARDY0` | **136** (`85 + 51`) | `136/136` | `(\m.\g.\n. m (\u. g (\v. v) m) n) 0 0 2 -> 2` (`67`b) | `7,628,242` (`3,876`b) | **`14,067,508,463`** | `497` |

Every one of the five machines, including `SMOKE_HARDY0` at `14,067,508,463` steps, matches bit-for-bit under both exact Block-12 replay (`sim_halt_block12.c`) and literal 1-step-at-a-time C99 execution (`../sim_full_c99.c`). The progression `76`, `145`, `214` (`+69` fresh `D0:0` returns per Church successor) on `SMOKE_C0`, `SMOKE_C1`, and `SMOKE_C2` confirms that `OPS_HYBRID1`'s `TAIL` genuinely iterates Church numerals before halting at `Z`.

## Files

- Each subdirectory (`SMOKE_C0/`, `SMOKE_C1/`, `SMOKE_C2/`, `SMOKE_HARDY_C0/`, `SMOKE_HARDY0/`) contains `table.tm` (1-line canonical extended TNF), `table.tbl` (flat C99 table), `table.json` (structured table and metadata), `source.blc`, `best.slp`, `want_2bit.txt`, and the captured blank-tape-to-HALT log (`sim_halt_literal.txt` or `sim_halt_block12.txt`).
- `sim_halt_block12.c`: Exact 12-bit-block C99 blank-tape-to-HALT simulator.

## C99 Replay Commands

```sh
gcc -O3 -march=native -o sim_full_c99 ../sim_full_c99.c
./sim_full_c99 SMOKE_C0/table.tbl SMOKE_C0/want_2bit.txt 63 999999
./sim_full_c99 SMOKE_C1/table.tbl SMOKE_C1/want_2bit.txt 67 999999
./sim_full_c99 SMOKE_C2/table.tbl SMOKE_C2/want_2bit.txt 67 999999
./sim_full_c99 SMOKE_HARDY_C0/table.tbl SMOKE_HARDY_C0/want_2bit.txt 75 999999

gcc -O3 -march=native -o sim_halt_block12 sim_halt_block12.c
./sim_halt_block12 SMOKE_HARDY0/table.tbl SMOKE_HARDY0/want_2bit.txt 85 999999 0
```
