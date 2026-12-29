# Theorem 7.10 · Uniform bound for a convolution inequality — dependency map

[Interactive map](DirectedPolymer.le_div_one_sub_tsum_of_renewal_convolution_inequality.html) · [Dependency data](DirectedPolymer.le_div_one_sub_tsum_of_renewal_convolution_inequality.json) · [Theorem 7.10 · Uniform bound for a convolution inequality](../results/DirectedPolymer.le_div_one_sub_tsum_of_renewal_convolution_inequality.md)

## Using the theorem

```lean
import DirectedPolymer.FractionalMoments
#check DirectedPolymer.le_div_one_sub_tsum_of_renewal_convolution_inequality
```

One import loads the prerequisites. Index time by nonnegative integers and take a nonnegative forcing bound. The coefficient controlling the previous values must be strictly less than one.

If a sequence is bounded above by a constant B ≥ 0 plus its convolution with nonnegative weights of total mass less than one, each term is at most B divided by one minus that mass.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Uniform bound for a convolution inequality” uses “Comparing two renewal inequalities”.

## All indexed dependencies (1)

### Additional ingredients in the proof

- [Theorem 9.29 · Comparing two renewal inequalities](../results/DirectedPolymer.le_of_renewal_convolution_inequalities.md) · theorem · `DirectedPolymer.le_of_renewal_convolution_inequalities` · [map](DirectedPolymer.le_of_renewal_convolution_inequalities.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
