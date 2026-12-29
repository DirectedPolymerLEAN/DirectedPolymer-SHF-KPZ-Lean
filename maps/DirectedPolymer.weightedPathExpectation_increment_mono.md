# Theorem 17.10 · Monotonicity of the mean absolute change in weighted path expectations — dependency map

[Interactive map](DirectedPolymer.weightedPathExpectation_increment_mono.html) · [Dependency data](DirectedPolymer.weightedPathExpectation_increment_mono.json) · [Theorem 17.10 · Monotonicity of the mean absolute change in weighted path expectations](../results/DirectedPolymer.weightedPathExpectation_increment_mono.md)

## Using the theorem

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.weightedPathExpectation_increment_mono
```

One import loads the prerequisites. Use independent nonnegative, integrable site weights of mean one. Check the measurability and bounds on the functions of the path in the statement.

For independent nonnegative mean-one site weights and measurable functions 0 ≤ F ≤ G with G integrable under the reference law, compare weighted expectations at m ≤ N. The expected absolute change for F is at most that for G.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Comparing the change in two weighted path expectations” uses “Weighted expectation of a function of the full increment sequence”.

“Comparing the change in two weighted path expectations” shares an internal proof step with “Harris inequality on a countable product”. The public counterpart is outside the dependency count.

“Weighted expectation of a function of the full increment sequence” uses “Reference law on infinite sequences of increments”.

## All indexed dependencies (3)

### Named in the type

- [Definition 17.4 · Reference law on infinite sequences of increments](../results/DirectedPolymer.referenceWalkIncrementLaw.md) · definition · `DirectedPolymer.referenceWalkIncrementLaw` · [map](DirectedPolymer.referenceWalkIncrementLaw.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 17.6 · Weighted expectation of a function of the full increment sequence](../results/DirectedPolymer.weightedPathExpectation.md) · definition · `DirectedPolymer.weightedPathExpectation` · [map](DirectedPolymer.weightedPathExpectation.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 17.12 · Error bound for replacing the first increments](../results/DirectedPolymer.abs_weightedPathExpectation_sub_mean_le.md) · theorem · `DirectedPolymer.abs_weightedPathExpectation_sub_mean_le` · [map](DirectedPolymer.abs_weightedPathExpectation_sub_mean_le.md)
- [Theorem 17.8 · Harris inequality on a countable product](../results/DirectedPolymer.integral_mul_ge_of_monotone_infinitePi.md) · theorem · `DirectedPolymer.integral_mul_ge_of_monotone_infinitePi` · [map](DirectedPolymer.integral_mul_ge_of_monotone_infinitePi.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
