# Theorem 15.13 · Moment bounds for partition functions averaged over starting sites in Gaussian disorder — dependency map

[Interactive map](DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian.html) · [Dependency data](DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian.json) · [Theorem 15.13 · Moment bounds for partition functions averaged over starting sites in Gaussian disorder](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.GaussianPartitionFunction.P3
#check DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian
```

One import loads the prerequisites. The distribution of the initial site is fixed independently of the field. The mean of the Gaussian disorder is arbitrary and the variance may be zero.

For independent Gaussian disorder of any common mean and variance v ≥ 0, the average W over starting sites has mean one and log W has a law of Ehrhard type. The variance and negative moment bounds apply for every real β, with E[W²] ≤ exp((n − m)vβ²) for every walk and starting distribution.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Moment bounds for partition functions averaged over starting sites in Gaussian disorder” uses “Representing a law by a monotone convex function of a Gaussian”.

“Moment bounds for partition functions averaged over starting sites in Gaussian disorder” uses “Moment bounds after exponential normalization”.

“Moment bounds for partition functions averaged over starting sites in Gaussian disorder” uses “Two paths in the same environment”.

“Representing a law by a monotone convex function of a Gaussian” uses “Real probability laws of Ehrhard type”.

“Two paths in the same environment” uses “Counting meetings after the starting point”.

“Moment bounds after exponential normalization” uses “Real probability laws of Ehrhard type”.

## All indexed dependencies (29)

### Named in the type

- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction.md)
- [Definition 15.7 · Real probability laws of Ehrhard type](../results/Critical2DKPZ.IsEhrhardType.md) · definition · `Critical2DKPZ.IsEhrhardType` · [map](Critical2DKPZ.IsEhrhardType.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · definition · `DirectedPolymer.gibbsFactor` · [map](DirectedPolymer.gibbsFactor.md)
- [Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunction` · [map](DirectedPolymer.normalizedPointToPointPartitionFunction.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

### Additional ingredients in the proof

- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · definition · `DirectedPolymer.annealedFreeEnergy` · [map](DirectedPolymer.annealedFreeEnergy.md)
- [Theorem 15.10 · Weak limits of laws of Ehrhard type](../results/DirectedPolymer.isEhrhardType_of_tendsto.md) · theorem · `DirectedPolymer.isEhrhardType_of_tendsto` · [map](DirectedPolymer.isEhrhardType_of_tendsto.md)
- [Theorem 15.8 · Laws of convex functions of Gaussian vectors](../results/DirectedPolymer.isEhrhardType_map_of_convex_gaussian.md) · theorem · `DirectedPolymer.isEhrhardType_map_of_convex_gaussian` · [map](DirectedPolymer.isEhrhardType_map_of_convex_gaussian.md)
- [Definition 4.4 · Collision count at positive times](../results/DirectedPolymer.pathCollisionLocalTime.md) · definition · `DirectedPolymer.pathCollisionLocalTime` · [map](DirectedPolymer.pathCollisionLocalTime.md)
- [Theorem 15.11 · Negative exponential moments of laws of Ehrhard type](../results/DirectedPolymer.integrable_exp_mul_of_isEhrhardType.md) · theorem · `DirectedPolymer.integrable_exp_mul_of_isEhrhardType` · [map](DirectedPolymer.integrable_exp_mul_of_isEhrhardType.md)
- [Theorem 1.60 · Mean normalized point-to-plane partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md)
- [Definition 8.1 · Ratio of the log moment generating function to its argument](../results/Critical2DKPZ.logMGFRatio.md) · definition · `Critical2DKPZ.logMGFRatio` · [map](Critical2DKPZ.logMGFRatio.md)
- [Theorem 15.12 · Moments of exponentially normalized laws of Ehrhard type](../results/DirectedPolymer.isEhrhardType_normalized_moment_bounds.md) · theorem · `DirectedPolymer.isEhrhardType_normalized_moment_bounds` · [map](DirectedPolymer.isEhrhardType_normalized_moment_bounds.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Theorem 1.12 · Positivity of the point-to-plane partition function](../results/DirectedPolymer.pointToPlanePartitionFunction_pos.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_pos` · [map](DirectedPolymer.pointToPlanePartitionFunction_pos.md)
- [Theorem 15.9 · Gaussian representation of laws of Ehrhard type](../results/DirectedPolymer.isEhrhardType_iff_exists_monotone_convex.md) · theorem · `DirectedPolymer.isEhrhardType_iff_exists_monotone_convex` · [map](DirectedPolymer.isEhrhardType_iff_exists_monotone_convex.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Theorem 4.10 · Second moment from the collision count](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment.md)
- [Theorem 1.59 · Partition functions with normalized site weights](../results/DirectedPolymer.normalizedPartitionFunctions_eq_partitionFunctions_with_normalized_weights.md) · theorem · `DirectedPolymer.normalizedPartitionFunctions_eq_partitionFunctions_with_normalized_weights` · [map](DirectedPolymer.normalizedPartitionFunctions_eq_partitionFunctions_with_normalized_weights.md)
- [Definition 4.7 · Variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeightVariance.md) · definition · `DirectedPolymer.normalizedDisorderWeightVariance` · [map](DirectedPolymer.normalizedDisorderWeightVariance.md)
- [Theorem 4.9 · Finiteness of the variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance.md) · theorem · `DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance` · [map](DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance.md)

## Used by (1)

### Spatial covariance and meetings of two paths

- [Theorem 13.20 · Exponential collision and overlap bounds for Gaussian disorder](../results/DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md) · theorem · `DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian` · [map](DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
