# Theorem 17.30 · Maximal inequality for weighted expectations of a centered function of the increments — dependency map

[Interactive map](DirectedPolymer.weightedPathExpectation_maximal_ineq.html) · [Dependency data](DirectedPolymer.weightedPathExpectation_maximal_ineq.json) · [Theorem 17.30 · Maximal inequality for weighted expectations of a centered function of the increments](../results/DirectedPolymer.weightedPathExpectation_maximal_ineq.md)

## Using the theorem

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.weightedPathExpectation_maximal_ineq
```

One import loads the prerequisites. The independent nonnegative site weights are integrable with mean one. The measurable function takes values in [0,1].

For a measurable function with values in [0,1], subtract its reference mean times the partition function from its unnormalized weighted integral at each time. Fix 0 ≤ m ≤ N and u > 0. Multiply the probability that the absolute difference reaches u by time N by u. The product is bounded by the sum of two mean absolute changes. The first is the change in the partition function from m to N. The second is the change in the function when the first m increments are replaced by independent copies under the reference law.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Maximal inequality for weighted expectations of a centered function of the increments” uses “An error bound from replacing early increments”.

“Maximal inequality for weighted expectations of a centered function of the increments” shares an internal proof step with “Harris inequality on a countable product”. The public counterpart is outside the dependency count.

“An error bound from replacing early increments” uses “Weighted expectation of a function of the full increment sequence”.

## All indexed dependencies (4)

### Named in the type

- [Definition 17.4 · Reference law on infinite sequences of increments](../results/DirectedPolymer.referenceWalkIncrementLaw.md) · definition · `DirectedPolymer.referenceWalkIncrementLaw` · [map](DirectedPolymer.referenceWalkIncrementLaw.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 17.6 · Weighted expectation of a function of the full increment sequence](../results/DirectedPolymer.weightedPathExpectation.md) · definition · `DirectedPolymer.weightedPathExpectation` · [map](DirectedPolymer.weightedPathExpectation.md)

### Additional ingredients in the proof

- [Theorem 17.12 · Error bound for replacing the first increments](../results/DirectedPolymer.abs_weightedPathExpectation_sub_mean_le.md) · theorem · `DirectedPolymer.abs_weightedPathExpectation_sub_mean_le` · [map](DirectedPolymer.abs_weightedPathExpectation_sub_mean_le.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 17.33 · Almost sure decay of the error in polymer expectations under summability assumptions](../results/DirectedPolymer.ae_polymerExpectation_sub_referenceWalk_of_summable.md) · theorem · `DirectedPolymer.ae_polymerExpectation_sub_referenceWalk_of_summable` · [map](DirectedPolymer.ae_polymerExpectation_sub_referenceWalk_of_summable.md)
- [Theorem 17.8 · Harris inequality on a countable product](../results/DirectedPolymer.integral_mul_ge_of_monotone_infinitePi.md) · theorem · `DirectedPolymer.integral_mul_ge_of_monotone_infinitePi` · [map](DirectedPolymer.integral_mul_ge_of_monotone_infinitePi.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
