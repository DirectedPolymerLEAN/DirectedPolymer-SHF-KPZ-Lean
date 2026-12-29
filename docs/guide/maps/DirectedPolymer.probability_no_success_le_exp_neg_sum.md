# Theorem 7.37 · Exponential bound for failure of all trials — dependency map

[Interactive map](DirectedPolymer.probability_no_success_le_exp_neg_sum.html) · [Dependency data](DirectedPolymer.probability_no_success_le_exp_neg_sum.json) · [Theorem 7.37 · Exponential bound for failure of all trials](../results/DirectedPolymer.probability_no_success_le_exp_neg_sum.md)

## Using the theorem

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.probability_no_success_le_exp_neg_sum
```

One import loads the prerequisites. The probability space is fixed. For a product of failure probabilities use independent trials with events measurable up to null sets. In the sampling result the joint law is a product measure and the targets are measurable sets of pairs.

For a finite family of independent events measurable in the completion, the probability that none occurs is at most the exponential of minus the sum of their probabilities.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Exponential bound for no success” shares an internal proof step with “Exact probability of no success”. The public counterpart is outside the dependency count.

## All indexed dependencies (0)

No earlier indexed library dependency.

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 7.36 · Probability of no success in independent trials](../results/DirectedPolymer.probability_no_success_eq_prod.md) · theorem · `DirectedPolymer.probability_no_success_eq_prod` · [map](DirectedPolymer.probability_no_success_eq_prod.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
