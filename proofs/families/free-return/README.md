# Free Return

Each machine starts in state 0 on a blank two-way tape and halts after at least $D^5(99)+c$ steps, including the halt transition. $D^5(99)$ is Loader’s number.

| States × symbols | Term (bits) | Halts on 0 in state | $c$ |
|---|---:|---:|---:|
| [140 × 3](BB140x3.lean) | 397 | 79 | 1,318,212 |
| [84 × 4](BB84x4.lean) | 397 | 23 | 1,298,955 |
| [64 × 5](BB64x5.lean) | 397 | 18 | 1,275,939 |
| [56 × 6](BB56x6.lean) | 397 | 8 | 249,358 |
| [45 × 7](BB45x7.lean) | 384 | 7 | 606,064 |

Each file gives the table in `transitions`. Lean checks it against the machine in `result`. States use `A` to `Y`, then `a` to `z`, then `[51]` onward. `Z` means halt.

## Verify

Build the [155-state proof](../../binary/free-return-155/) and [384-bit proof](../../lambda/loader-384/). Set `BB155` and `BLC384` to their absolute build output paths. Run from this directory.

```sh
(
set -eu
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cp ./*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:$BB155:$BLC384"
bin=$(dirname "$(elan which lean)")
for m in Multi Binary Letters BB140x3 BB84x4 BB64x5 BB56x6 BB45x7
do
  "$bin/lean" -j1 -M 3072 -DwarningAsError=true -o "$m.olean" "$m.lean"
  "$bin/leanchecker" "$m"
done
)
```

The machines adapt [Free Return by hzyhhzy](https://github.com/hzyhhzy/busy-beaver-results/tree/35942391f7851d460f493f8730b5b4e7d8ca0319/bb208) to the [397-bit](../../lambda/loader-397/) and [384-bit](../../lambda/loader-384/) terms.

© 2027 maxilism. [CC BY 4.0](../../../LICENSE) applies to original contributions.
