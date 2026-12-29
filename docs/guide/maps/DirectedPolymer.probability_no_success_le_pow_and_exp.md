# Theorem 7.38 · Failure bound under a common lower bound on success — dependency map

[Interactive map](DirectedPolymer.probability_no_success_le_pow_and_exp.html) · [Dependency data](DirectedPolymer.probability_no_success_le_pow_and_exp.json) · [Theorem 7.38 · Failure bound under a common lower bound on success](../results/DirectedPolymer.probability_no_success_le_pow_and_exp.md)

## Using the theorem

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.probability_no_success_le_pow_and_exp
```

One import loads the prerequisites. The probability space is fixed. For a product of failure probabilities use independent trials with events measurable up to null sets. In the sampling result the joint law is a product measure and the targets are measurable sets of pairs.

For k independent trials, if each success probability is at least p, the probability of no success is at most (1 − p)ᵏ, which is at most exp(−kp).

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Trials with a common lower bound on success” shares an internal proof step with “Exact probability of no success”. The public counterpart is outside the dependency count.

## All indexed dependencies (0)

No earlier indexed library dependency.

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 7.35 · Probability that no block partition function exceeds a threshold along the distinguished path](../results/DirectedPolymer.probability_all_partitionFunctions_along_spine_le.md) · theorem · `DirectedPolymer.probability_all_partitionFunctions_along_spine_le` · [map](DirectedPolymer.probability_all_partitionFunctions_along_spine_le.md)
- [Theorem 7.36 · Probability of no success in independent trials](../results/DirectedPolymer.probability_no_success_eq_prod.md) · theorem · `DirectedPolymer.probability_no_success_eq_prod` · [map](DirectedPolymer.probability_no_success_eq_prod.md)
- [Theorem 7.39 · Bound on the probability of missing a target](../results/DirectedPolymer.probability_some_target_missed_le_card_mul_exp.md) · theorem · `DirectedPolymer.probability_some_target_missed_le_card_mul_exp` · [map](DirectedPolymer.probability_some_target_missed_le_card_mul_exp.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
