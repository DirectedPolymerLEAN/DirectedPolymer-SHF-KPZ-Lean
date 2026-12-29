# Theorem 19.4 · Pathwise representation of size bias — dependency map

[Interactive map](DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_eq_tsum_pathTiltedDisorderMeasure.html) · [Dependency data](DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_eq_tsum_pathTiltedDisorderMeasure.json) · [Theorem 19.4 · Pathwise representation of size bias](../results/DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_eq_tsum_pathTiltedDisorderMeasure.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.PathTiltAndSingleCell.PathAverage
#check DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_eq_tsum_pathTiltedDisorderMeasure
```

One import loads the prerequisites. Let P be any measure on the underlying space Ω. Assume that each disorder coordinate at times m < t ≤ n is measurable almost everywhere with respect to P. The reference law ν used to normalize the weights is a probability law with a finite exponential moment at β.

Let g be a nonnegative extended-real-valued function on Ω, measurable almost everywhere with respect to P. The integral of g times the normalized partition function with respect to P equals a sum over reference paths. Each term is the reference probability of the path times the integral of g under the measure tilted along that path.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“A pathwise representation of size bias” uses “Summing path masses instead of endpoints”.

“A pathwise representation of size bias” uses “Normalized partition function with a free endpoint”.

“A pathwise representation of size bias” uses “Tilting the field along a fixed path”.

“Summing path masses instead of endpoints” uses “Partition function with a free endpoint”.

“Normalized partition function with a free endpoint” uses “Normalized partition function with a fixed endpoint”.

“Tilting the field along a fixed path” uses “Product of the arrival weights”.

## All indexed dependencies (15)

### Named in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 7.26 · Tilting the field along a fixed path](../results/DirectedPolymer.pathTiltedDisorderMeasure.md) · definition · `DirectedPolymer.pathTiltedDisorderMeasure` · [map](DirectedPolymer.pathTiltedDisorderMeasure.md)

### Through terms in the type

- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · definition · `DirectedPolymer.gibbsFactor` · [map](DirectedPolymer.gibbsFactor.md)
- [Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunction` · [map](DirectedPolymer.normalizedPointToPointPartitionFunction.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

### Additional ingredients in the proof

- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 19.6 · Separating good and exceptional paths under a tilt](../results/DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_le_of_good_paths.md) · theorem · `DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_le_of_good_paths` · [map](DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_le_of_good_paths.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
