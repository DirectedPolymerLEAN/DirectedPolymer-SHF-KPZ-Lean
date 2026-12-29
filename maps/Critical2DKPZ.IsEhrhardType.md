# Definition 15.7 · Real probability laws of Ehrhard type — dependency map

[Interactive map](Critical2DKPZ.IsEhrhardType.html) · [Dependency data](Critical2DKPZ.IsEhrhardType.json) · [Definition 15.7 · Real probability laws of Ehrhard type](../results/Critical2DKPZ.IsEhrhardType.md)

## Using the definition

```lean
import DirectedPolymer.GaussianConvexity.Critical2DKPZ.Definitions.IsEhrhardType
#check Critical2DKPZ.IsEhrhardType
```

One import loads the prerequisites. Use a probability measure on the real line. For a limit use weak convergence to a probability law. For a moment bound impose the Ehrhard property and the normalization in the statement.

A probability law on the real line is of Ehrhard type if it is a point mass or satisfies the following condition. For every real a, the probability of X < a is less than one. Wherever this probability is positive, applying the inverse standard normal distribution function to it gives a concave function of a.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Representing a law by a monotone convex function of a Gaussian” uses “Real probability laws of Ehrhard type”.

“Finiteness of negative exponential moments” uses “Real probability laws of Ehrhard type”.

“Moment bounds after exponential normalization” uses “Real probability laws of Ehrhard type”.

## All indexed dependencies (0)

No earlier indexed library dependency.

## Used by (7)

### Spatial covariance and meetings of two paths

- [Theorem 13.20 · Exponential collision and overlap bounds for Gaussian disorder](../results/DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md) · theorem · `DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian` · [map](DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md)

### Site weights, Gaussian disorder and concentration

- [Theorem 15.13 · Moment bounds for partition functions averaged over starting sites in Gaussian disorder](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian.md)
- [Theorem 15.10 · Weak limits of laws of Ehrhard type](../results/DirectedPolymer.isEhrhardType_of_tendsto.md) · theorem · `DirectedPolymer.isEhrhardType_of_tendsto` · [map](DirectedPolymer.isEhrhardType_of_tendsto.md)
- [Theorem 15.8 · Laws of convex functions of Gaussian vectors](../results/DirectedPolymer.isEhrhardType_map_of_convex_gaussian.md) · theorem · `DirectedPolymer.isEhrhardType_map_of_convex_gaussian` · [map](DirectedPolymer.isEhrhardType_map_of_convex_gaussian.md)
- [Theorem 15.11 · Negative exponential moments of laws of Ehrhard type](../results/DirectedPolymer.integrable_exp_mul_of_isEhrhardType.md) · theorem · `DirectedPolymer.integrable_exp_mul_of_isEhrhardType` · [map](DirectedPolymer.integrable_exp_mul_of_isEhrhardType.md)
- [Theorem 15.12 · Moments of exponentially normalized laws of Ehrhard type](../results/DirectedPolymer.isEhrhardType_normalized_moment_bounds.md) · theorem · `DirectedPolymer.isEhrhardType_normalized_moment_bounds` · [map](DirectedPolymer.isEhrhardType_normalized_moment_bounds.md)
- [Theorem 15.9 · Gaussian representation of laws of Ehrhard type](../results/DirectedPolymer.isEhrhardType_iff_exists_monotone_convex.md) · theorem · `DirectedPolymer.isEhrhardType_iff_exists_monotone_convex` · [map](DirectedPolymer.isEhrhardType_iff_exists_monotone_convex.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
