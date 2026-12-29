# Theorem 7.36 · Probability of no success in independent trials — dependency map

[Interactive map](DirectedPolymer.probability_no_success_eq_prod.html) · [Dependency data](DirectedPolymer.probability_no_success_eq_prod.json) · [Theorem 7.36 · Probability of no success in independent trials](../results/DirectedPolymer.probability_no_success_eq_prod.md)

## Using the theorem

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.probability_no_success_eq_prod
```

One import loads the prerequisites. The probability space is fixed. For a product of failure probabilities use independent trials with events measurable up to null sets. In the sampling result the joint law is a product measure and the targets are measurable sets of pairs.

For finitely many independent events measurable in the completion of the probability space, the probability that none occurs is the product of their failure probabilities.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

No path to or from another indexed declaration.

## All indexed dependencies (0)

No earlier indexed library dependency.

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 7.35 · Probability that no block partition function exceeds a threshold along the distinguished path](../results/DirectedPolymer.probability_all_partitionFunctions_along_spine_le.md) · theorem · `DirectedPolymer.probability_all_partitionFunctions_along_spine_le` · [map](DirectedPolymer.probability_all_partitionFunctions_along_spine_le.md)
- [Theorem 7.37 · Exponential bound for failure of all trials](../results/DirectedPolymer.probability_no_success_le_exp_neg_sum.md) · theorem · `DirectedPolymer.probability_no_success_le_exp_neg_sum` · [map](DirectedPolymer.probability_no_success_le_exp_neg_sum.md)
- [Theorem 7.38 · Failure bound under a common lower bound on success](../results/DirectedPolymer.probability_no_success_le_pow_and_exp.md) · theorem · `DirectedPolymer.probability_no_success_le_pow_and_exp` · [map](DirectedPolymer.probability_no_success_le_pow_and_exp.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
