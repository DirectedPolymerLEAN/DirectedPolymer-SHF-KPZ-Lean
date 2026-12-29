# Theorem 15.4 · Mixed centered moments at different inverse temperatures — dependency map

[Interactive map](DirectedPolymer.normalizedDisorderWeight_mixed_centered_moment.html) · [Dependency data](DirectedPolymer.normalizedDisorderWeight_mixed_centered_moment.json) · [Theorem 15.4 · Mixed centered moments at different inverse temperatures](../results/DirectedPolymer.normalizedDisorderWeight_mixed_centered_moment.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.DisorderMoments.M13_2
#check DirectedPolymer.normalizedDisorderWeight_mixed_centered_moment
```

One import loads the prerequisites. Every subset sum of the finitely many inverse temperatures must have a finite exponential moment, including the full sum.

The product of the centered normalized weights at a single site is integrable. Its expectation is the alternating sum over subsets of the exponential moment at the sum of the selected temperatures divided by the product of their individual exponential moments. The sign is negative for an odd number of omitted indices.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

No path to or from another indexed declaration.

## All indexed dependencies (0)

No earlier indexed library dependency.

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
