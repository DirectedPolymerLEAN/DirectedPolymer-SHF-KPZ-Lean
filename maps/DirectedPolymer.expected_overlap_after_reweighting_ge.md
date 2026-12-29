# Theorem 14.12 · Overlap after reweighting a countable probability vector — dependency map

[Interactive map](DirectedPolymer.expected_overlap_after_reweighting_ge.html) · [Dependency data](DirectedPolymer.expected_overlap_after_reweighting_ge.json) · [Theorem 14.12 · Overlap after reweighting a countable probability vector](../results/DirectedPolymer.expected_overlap_after_reweighting_ge.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.OverlapAndLayerRemoval.B4
#check DirectedPolymer.expected_overlap_after_reweighting_ge
```

One import loads the prerequisites. Take a countable probability vector and positive random weights of mean one. The weights may be dependent. Impose the common lower moment bound stated above.

Let π be a countable probability vector and let Yᵢ be positive random variables of mean one. Normalize the products πᵢYᵢ to probabilities qᵢ. If E[Yᵢ^(2/3)] ≥ a ≥ 0 for all i, then E[∑ᵢ qᵢ²] ≥ a³ ∑ᵢ πᵢ². The weights may be dependent.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

No path to or from another indexed declaration.

## All indexed dependencies (0)

No earlier indexed library dependency.

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 14.13 · Logarithmic loss of a weighted mean](../results/DirectedPolymer.weightedMean_neg_log_expectation_le_expected_overlap_on_Icc.md) · theorem · `DirectedPolymer.weightedMean_neg_log_expectation_le_expected_overlap_on_Icc` · [map](DirectedPolymer.weightedMean_neg_log_expectation_le_expected_overlap_on_Icc.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
