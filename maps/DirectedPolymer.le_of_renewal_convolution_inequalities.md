# Theorem 9.29 · Comparing two renewal inequalities — dependency map

[Interactive map](DirectedPolymer.le_of_renewal_convolution_inequalities.html) · [Dependency data](DirectedPolymer.le_of_renewal_convolution_inequalities.json) · [Theorem 9.29 · Comparing two renewal inequalities](../results/DirectedPolymer.le_of_renewal_convolution_inequalities.md)

## Using the theorem

```lean
import DirectedPolymer.Renewal.Equations
#check DirectedPolymer.le_of_renewal_convolution_inequalities
```

One import loads the prerequisites. For the renewal mass use positive gaps and m ≤ n. In a homogeneous convolution inequality, the value at j is compared with earlier values weighted by q at gaps from 1 through j.

Suppose a ≤ b + q ∗ a and c ≥ b + q ∗ c, where the convolution uses nonnegative weights q on positive gaps. Then a ≤ c at every time. The sequences a, b and c can have either sign.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Uniform bound for a convolution inequality” uses “Comparing two renewal inequalities”.

## All indexed dependencies (0)

No earlier indexed library dependency.

## Used by (1)

### Changes of measure and coarse graining

- [Theorem 7.10 · Uniform bound for a convolution inequality](../results/DirectedPolymer.le_div_one_sub_tsum_of_renewal_convolution_inequality.md) · theorem · `DirectedPolymer.le_div_one_sub_tsum_of_renewal_convolution_inequality` · [map](DirectedPolymer.le_div_one_sub_tsum_of_renewal_convolution_inequality.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
