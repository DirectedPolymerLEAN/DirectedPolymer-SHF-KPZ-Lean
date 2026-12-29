# Theorem 4.31 · Bounds on the first two moments of minus the logarithm of a weighted mean — dependency map

[Interactive map](DirectedPolymer.weightedMean_log_expectation_and_second_moment_le.html) · [Dependency data](DirectedPolymer.weightedMean_log_expectation_and_second_moment_le.json) · [Theorem 4.31 · Bounds on the first two moments of minus the logarithm of a weighted mean](../results/DirectedPolymer.weightedMean_log_expectation_and_second_moment_le.md)

## Using the theorem

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments
#check DirectedPolymer.weightedMean_log_expectation_and_second_moment_le
```

One import loads the prerequisites. Write Z = ∑ᵢ πᵢYᵢ on a countable index set. The deterministic coefficients are nonnegative and sum to one. The Yᵢ are independent, almost surely positive, integrable and of mean one. Their laws may differ. For a common B ≥ 1, each Yᵢ² and each (max(0,−log Yᵢ))² is integrable with expectation at most B.

Write Z = ∑ᵢ πᵢYᵢ on a countable index set. The deterministic coefficients are nonnegative and sum to one. The Yᵢ are independent, almost surely positive, integrable and of mean one. Their laws may differ. For a common B ≥ 1, each Yᵢ² and each (max(0,−log Yᵢ))² is integrable with expectation at most B. The series for Z converges almost surely to a positive number. The log and its square are integrable. Both −E[log Z] and E[(log Z)²] are at most C ∑ᵢ πᵢ².

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Cumulative predictive overlap and the negative logarithm of Wₙ” uses “Bounds on the first two moments of minus the logarithm of a weighted mean”.

“Average endpoint overlap criterion for negative normalized free energy” uses “Bounds on the first two moments of minus the logarithm of a weighted mean”.

## All indexed dependencies (0)

No earlier indexed library dependency.

## Used by (2)

### Visits and overlap

- [Theorem 6.6 · Cumulative predictive overlap and the negative logarithm of Wₙ](../results/DirectedPolymer.neg_log_normalizedPointToPlane_eventually_comparable_to_predictiveEndpointOverlap.md) · theorem · `DirectedPolymer.neg_log_normalizedPointToPlane_eventually_comparable_to_predictiveEndpointOverlap` · [map](DirectedPolymer.neg_log_normalizedPointToPlane_eventually_comparable_to_predictiveEndpointOverlap.md)

### Delocalization and removal of a layer

- [Theorem 14.3 · Average endpoint overlap criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap` · [map](DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.md)

## Common internal steps outside the counts

- [Theorem 4.33 · Finite-volume free energy and predictive overlap](../results/DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds.md) · theorem · `DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds` · [map](DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds.md)
- [Theorem 4.34 · Uniform bounds on free energy via predictive overlap](../results/DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc.md) · theorem · `DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc` · [map](DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc.md)
- [Theorem 4.32 · Lower bound on minus the expected logarithm of a weighted mean](../results/DirectedPolymer.weightedMean_neg_log_expectation_ge.md) · theorem · `DirectedPolymer.weightedMean_neg_log_expectation_ge` · [map](DirectedPolymer.weightedMean_neg_log_expectation_ge.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
