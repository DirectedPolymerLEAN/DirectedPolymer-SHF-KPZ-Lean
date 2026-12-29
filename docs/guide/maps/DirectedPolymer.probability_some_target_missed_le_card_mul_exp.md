# Theorem 7.39 · Bound on the probability of missing a target — dependency map

[Interactive map](DirectedPolymer.probability_some_target_missed_le_card_mul_exp.html) · [Dependency data](DirectedPolymer.probability_some_target_missed_le_card_mul_exp.json) · [Theorem 7.39 · Bound on the probability of missing a target](../results/DirectedPolymer.probability_some_target_missed_le_card_mul_exp.md)

## Using the theorem

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.probability_some_target_missed_le_card_mul_exp
```

One import loads the prerequisites. The probability space is fixed. For a product of failure probabilities use independent trials with events measurable up to null sets. In the sampling result the joint law is a product measure and the targets are measurable sets of pairs.

Consider finitely many targets and k trials. If, for each target, the trials are independent and each succeeds with probability at least p, the chance that any target is missed is at most the number of targets times exp(−kp). Different targets can use the same trials.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Missing one of finitely many targets” shares an internal proof step with “Trials with a common lower bound on success”. The public counterpart is outside the dependency count.

## All indexed dependencies (0)

No earlier indexed library dependency.

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 7.38 · Failure bound under a common lower bound on success](../results/DirectedPolymer.probability_no_success_le_pow_and_exp.md) · theorem · `DirectedPolymer.probability_no_success_le_pow_and_exp` · [map](DirectedPolymer.probability_no_success_le_pow_and_exp.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
