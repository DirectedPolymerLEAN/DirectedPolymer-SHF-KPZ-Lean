# Theorem 7.20 · Fractional moment of a density via an event — dependency map

[Interactive map](DirectedPolymer.lintegral_rpow_le_of_withDensity_event.html) · [Dependency data](DirectedPolymer.lintegral_rpow_le_of_withDensity_event.json) · [Theorem 7.20 · Fractional moment of a density via an event](../results/DirectedPolymer.lintegral_rpow_le_of_withDensity_event.md)

## Using the theorem

```lean
import DirectedPolymer.SizeBiasedDisorder
#check DirectedPolymer.lintegral_rpow_le_of_withDensity_event
```

One import loads the prerequisites. The event bound applies to any nonnegative density of mean one. In the polymer application the density is the normalized partition function with a free endpoint on a fixed interval. Probability and expectation statements for the polymer use independent coordinates of law ν, apart from the empty interval.

Let D be an almost everywhere measurable nonnegative density of mean one under a probability law. For a measurable event A and 0 < θ < 1, the moment of order θ of D is at most the original probability of A raised to 1 − θ plus the weighted probability of its complement raised to θ.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

No path to or from another indexed declaration.

## All indexed dependencies (0)

No earlier indexed library dependency.

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
