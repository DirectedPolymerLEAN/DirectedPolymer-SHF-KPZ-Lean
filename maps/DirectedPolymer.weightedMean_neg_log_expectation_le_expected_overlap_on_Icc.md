# Theorem 14.13 · Logarithmic loss of a weighted mean — dependency map

[Interactive map](DirectedPolymer.weightedMean_neg_log_expectation_le_expected_overlap_on_Icc.html) · [Dependency data](DirectedPolymer.weightedMean_neg_log_expectation_le_expected_overlap_on_Icc.json) · [Theorem 14.13 · Logarithmic loss of a weighted mean](../results/DirectedPolymer.weightedMean_neg_log_expectation_le_expected_overlap_on_Icc.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.OverlapAndLayerRemoval.B5
#check DirectedPolymer.weightedMean_neg_log_expectation_le_expected_overlap_on_Icc
```

One import loads the prerequisites. Fix an upper inverse temperature b > 0 and ε ≥ 0. Assume integrable disorder and a finite exponential moment at b. If ε = 0, require a finite exponential moment at twice the upper inverse temperature as well.

Let Z be the weighted mean of independent copies of the normalized site weight at β, with countable probabilities πᵢ. Divide each weighted term by Z to obtain qᵢ. Then log Z is integrable and 0 ≤ −E[log Z] ≤ ε + C E[∑ᵢ qᵢ²]. One C works for all π and 0 ≤ β ≤ b.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Controlling the logarithmic loss of a weighted mean” uses “The normalized weight has mean one”.

“Controlling the logarithmic loss of a weighted mean” shares an internal proof step with “Overlap after reweighting a countable probability vector”. The public counterpart is outside the dependency count.

“The normalized weight has mean one” uses “A normalized site weight”.

## All indexed dependencies (3)

### Named in the type

- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)

### Additional ingredients in the proof

- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · definition · `DirectedPolymer.annealedFreeEnergy` · [map](DirectedPolymer.annealedFreeEnergy.md)
- [Theorem 1.58 · Mean of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_mean_one.md) · theorem · `DirectedPolymer.normalizedDisorderWeight_mean_one` · [map](DirectedPolymer.normalizedDisorderWeight_mean_one.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 14.14 · One-layer loss and the overlap at that time](../results/DirectedPolymer.expected_log_partitionFunction_increment_le_expected_overlap_on_Icc.md) · theorem · `DirectedPolymer.expected_log_partitionFunction_increment_le_expected_overlap_on_Icc` · [map](DirectedPolymer.expected_log_partitionFunction_increment_le_expected_overlap_on_Icc.md)
- [Theorem 14.12 · Overlap after reweighting a countable probability vector](../results/DirectedPolymer.expected_overlap_after_reweighting_ge.md) · theorem · `DirectedPolymer.expected_overlap_after_reweighting_ge` · [map](DirectedPolymer.expected_overlap_after_reweighting_ge.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
