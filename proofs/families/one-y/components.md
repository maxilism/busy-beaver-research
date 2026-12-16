# Formal components of the 1-Y and BM4 comparison

The [Lean source archive](lean-components.zip) contains 24 project modules as directly extractable `.lean` files. The native eight-entry theorem and the multidigit card-value identity are proved in the accompanying papers. The formal components establish the underlying bounds, prefix properties and arbitrary-copy cover used there. [Full word argument](native/proof.md) · [Source hashes](component-hashes.json)

The fast verification reads every member of the archive, checks the complete inventory and verifies the SHA-256 of its original bytes. To compile the components, install Lean 4.33.1 with elan and obtain clean checkouts of the two [pinned dependencies](SOURCES.md). From this directory run the following command, supplying the two checkout directories in the indicated order.

```sh
python3 -IB components.py --build "$ONE_Y_CHECKOUT" "$LAVER_CHECKOUT"
```

The command checks the commits, builds the specified dependency modules with Lake, compiles the project modules in a fresh temporary directory, and checks the transitive axioms of every local declaration. All 686 local declarations passed with the allowed axioms `propext`, `Classical.choice` and `Quot.sound`. The seven cover and relative-evaluator results have individual printed axiom sets. [Component checker](components.py) · [Cover and relative declarations](cover/checked-declarations.md)

## Component guide


### Bounds

Assembly of the earlier three- and four-entry quantitative bounds from the 1-Y termination theorem.

### Clock

Inequalities for the increasing clock and costs of successive phases.

### Dyad

Equivalence of unit-top 1-Y forests and the literal BM4 cut in parent coordinates.

### Final

The four-entry theorem, its halting run and the strict three-entry bound.

### FinalCore

Composition of the clock, separator and hierarchy results.

### Forest

Quantitative BM4 estimates for a finite dyadic triangle.

### ForestRuns

Increasing-clock runs bounded from below by their BM4 forest budgets.

### Game

The full-block clocked game on legal words, including termination and prefix preservation.

### Hierarchy

Relation between finite numerical BM4 stack evaluations and their values.

### HierarchyFromForest

Transfer of a parent-forest computation to the numerical hierarchy.

### HierarchyWF

Well-foundedness for proper BM4 steps on the generated digits.

### Launch

Geometry of the launch from the two-entry word (1,3).

### MultiCover

Ancestor covers for arbitrary copy counts, positive preparation and the bare-tip shortening criterion.

### Relative

The relative numerical evaluator, its trace and its specialization to successor.

### Runs

Finite moves, visits to proper prefixes, sequence of copies and uniqueness of the finishing clock.

### Seeds

Exact 1-Y cuts of the initial words and repeated blocks.

### Separator

Translation of an active suffix through the 1-Y parent searches.

### SeparatorCoord

Coordinate translations used in the copied graph.

### SeparatorCopy

Translation of copied parent coordinates in each layer.

### SeparatorLower

Translation through the lower layers of the expanded mountain.

### SeparatorResult

Recovery of numerical output from the translated component.

### Transfer

Synchronization of dyadic 1-Y launches and forest computations.

### TriangleLaunch

Initialization of the forest estimate by the literal native launch.

### Warm

Initial moves and available clock budget for the three-entry word.

Original exposition and local formal proofs © 2026 maxilism, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Dependencies and credits](SOURCES.md)
