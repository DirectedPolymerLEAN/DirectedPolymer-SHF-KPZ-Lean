# Theorem 7.40 · Probability of missing at least one target with a common set of independent samples — dependency map

[Interactive map](DirectedPolymer.probability_some_target_missed_by_independent_samples.html) · [Dependency data](DirectedPolymer.probability_some_target_missed_by_independent_samples.json) · [Theorem 7.40 · Probability of missing at least one target with a common set of independent samples](../results/DirectedPolymer.probability_some_target_missed_by_independent_samples.md)

## Using the theorem

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.probability_some_target_missed_by_independent_samples
```

One import loads the prerequisites. The probability space is fixed. For a product of failure probabilities use independent trials with events measurable up to null sets. In the sampling result the joint law is a product measure and the targets are measurable sets of pairs.

Draw a point and k candidates independently, with a common law for the candidates. Each target is a measurable set of pairs. A candidate hits a target if the drawn point and the candidate form a pair in that set. For each target, consider the probability that its conditional chance of a hit with one candidate, given the drawn point, is at most b. The sum of these probabilities plus the number of targets times exp(−kb) bounds the probability that at least one target is missed by all candidates.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

No path to or from another indexed declaration.

## All indexed dependencies (0)

No earlier indexed library dependency.

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
