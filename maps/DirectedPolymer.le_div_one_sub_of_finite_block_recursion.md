# Theorem 7.11 · Uniform bound for a delayed recursion — dependency map

[Interactive map](DirectedPolymer.le_div_one_sub_of_finite_block_recursion.html) · [Dependency data](DirectedPolymer.le_div_one_sub_of_finite_block_recursion.json) · [Theorem 7.11 · Uniform bound for a delayed recursion](../results/DirectedPolymer.le_div_one_sub_of_finite_block_recursion.md)

## Using the theorem

```lean
import DirectedPolymer.FractionalMoments
#check DirectedPolymer.le_div_one_sub_of_finite_block_recursion
```

One import loads the prerequisites. Index time by nonnegative integers and take a nonnegative forcing bound. The coefficient controlling the previous values must be strictly less than one.

Suppose the first L terms are at most B ≥ 0, where L is a positive integer. For n ≥ L suppose the nth term is at most B plus ρ times the maximum of the terms indexed from 0 to n − L, where 0 ≤ ρ < 1. Every term is then at most B/(1 − ρ).

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

No path to or from another indexed declaration.

## All indexed dependencies (0)

No earlier indexed library dependency.

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
