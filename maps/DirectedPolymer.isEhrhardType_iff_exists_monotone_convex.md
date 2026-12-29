# Theorem 15.9 · Gaussian representation of laws of Ehrhard type — dependency map

[Interactive map](DirectedPolymer.isEhrhardType_iff_exists_monotone_convex.html) · [Dependency data](DirectedPolymer.isEhrhardType_iff_exists_monotone_convex.json) · [Theorem 15.9 · Gaussian representation of laws of Ehrhard type](../results/DirectedPolymer.isEhrhardType_iff_exists_monotone_convex.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.GaussianConvexity.G2
#check DirectedPolymer.isEhrhardType_iff_exists_monotone_convex
```

One import loads the prerequisites. Start with any measure on the real line. Either side of the equivalence implies that it is a probability measure.

A measure on the real line is of Ehrhard type exactly when it is the law of h(G) for a standard normal variable G and a nondecreasing convex function h on the real line. Constant functions are allowed.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Representing a law by a monotone convex function of a Gaussian” uses “Real probability laws of Ehrhard type”.

## All indexed dependencies (1)

### Named in the type

- [Definition 15.7 · Real probability laws of Ehrhard type](../results/Critical2DKPZ.IsEhrhardType.md) · definition · `Critical2DKPZ.IsEhrhardType` · [map](Critical2DKPZ.IsEhrhardType.md)

## Used by (2)

### Spatial covariance and meetings of two paths

- [Theorem 13.20 · Exponential collision and overlap bounds for Gaussian disorder](../results/DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md) · theorem · `DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian` · [map](DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md)

### Site weights, Gaussian disorder and concentration

- [Theorem 15.13 · Moment bounds for partition functions averaged over starting sites in Gaussian disorder](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
