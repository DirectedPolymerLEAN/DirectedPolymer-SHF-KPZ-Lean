# Theorem 19.6 · Separating good and exceptional paths under a tilt — dependency map

[Interactive map](DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_le_of_good_paths.html) · [Dependency data](DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_le_of_good_paths.json) · [Theorem 19.6 · Separating good and exceptional paths under a tilt](../results/DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_le_of_good_paths.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.PathTiltAndSingleCell.GoodPaths
#check DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_le_of_good_paths
```

One import loads the prerequisites. Use independent coordinates of common law ν and admissible β. The nonnegative function is almost everywhere measurable, with the stated almost sure upper bound and integral bound along every good path.

Suppose a nonnegative function is bounded almost surely by M and its integral under the tilt along every path in a set G is at most δ. Its integral against the normalized partition function is at most δ times the reference probability of G plus M times that of its complement.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Separating good and exceptional paths under a tilt” shares an internal proof step with “A pathwise representation of size bias”. The public counterpart is outside the dependency count.

“Separating good and exceptional paths under a tilt” uses “Independence under a fixed path tilt”.

“Separating good and exceptional paths under a tilt” uses “Normalized partition function with a free endpoint”.

The internal step shared with “A pathwise representation of size bias” uses “Tilting the field along a fixed path”.

“Independence under a fixed path tilt” uses “Independence and one-site laws after tilting”.

## All indexed dependencies (20)

### Named in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 7.26 · Tilting the field along a fixed path](../results/DirectedPolymer.pathTiltedDisorderMeasure.md) · definition · `DirectedPolymer.pathTiltedDisorderMeasure` · [map](DirectedPolymer.pathTiltedDisorderMeasure.md)

### Through terms in the type

- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · definition · `DirectedPolymer.gibbsFactor` · [map](DirectedPolymer.gibbsFactor.md)
- [Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunction` · [map](DirectedPolymer.normalizedPointToPointPartitionFunction.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

### Additional ingredients in the proof

- [Definition 5.4 · Density for a finite exponential tilt](../results/DirectedPolymer.finiteEnvironmentTiltDensity.md) · definition · `DirectedPolymer.finiteEnvironmentTiltDensity` · [map](DirectedPolymer.finiteEnvironmentTiltDensity.md)
- [Theorem 5.7 · Independence and one-site laws after tilting](../results/DirectedPolymer.iIndepFun_and_identDistrib_finite_environment_tilt.md) · theorem · `DirectedPolymer.iIndepFun_and_identDistrib_finite_environment_tilt` · [map](DirectedPolymer.iIndepFun_and_identDistrib_finite_environment_tilt.md)
- [Theorem 7.30 · Independence of site variables under a path tilt](../results/DirectedPolymer.pathTiltedDisorderMeasure_spec.md) · theorem · `DirectedPolymer.pathTiltedDisorderMeasure_spec` · [map](DirectedPolymer.pathTiltedDisorderMeasure_spec.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Definition 7.25 · Sites visited by the distinguished path](../results/DirectedPolymer.spineSites.md) · definition · `DirectedPolymer.spineSites` · [map](DirectedPolymer.spineSites.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Theorem 5.6 · Probability measure under a finite exponential tilt](../results/DirectedPolymer.finite_environment_tilt_eq_withDensity_and_isProbabilityMeasure.md) · theorem · `DirectedPolymer.finite_environment_tilt_eq_withDensity_and_isProbabilityMeasure` · [map](DirectedPolymer.finite_environment_tilt_eq_withDensity_and_isProbabilityMeasure.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 19.4 · Pathwise representation of size bias](../results/DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_eq_tsum_pathTiltedDisorderMeasure.md) · theorem · `DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_eq_tsum_pathTiltedDisorderMeasure` · [map](DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_eq_tsum_pathTiltedDisorderMeasure.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
