# Definition 8.1 · Ratio of the log moment generating function to its argument — dependency map

[Interactive map](Critical2DKPZ.logMGFRatio.html) · [Dependency data](Critical2DKPZ.logMGFRatio.json) · [Definition 8.1 · Ratio of the log moment generating function to its argument](../results/Critical2DKPZ.logMGFRatio.md)

## Using the definition

```lean
import DirectedPolymer.GaussianConvexity.Critical2DKPZ.Definitions.LogMGFRatio
#check Critical2DKPZ.logMGFRatio
```

One import loads the prerequisites. For a probabilistic reading take a probability measure μ. At q = 0 assume F is integrable. At other q require a positive finite integral of exp(qF).

For a random variable F, divide log E[exp(qF)] by q when q ≠ 0. At q = 0 use the mean of F. Check finiteness of the relevant integrals when applying this definition.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Moment bounds after exponential normalization” uses “Logarithm of the exponential moment divided by its parameter”.

## All indexed dependencies (0)

No earlier indexed library dependency.

## Used by (3)

### Spatial covariance and meetings of two paths

- [Theorem 13.20 · Exponential collision and overlap bounds for Gaussian disorder](../results/DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md) · theorem · `DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian` · [map](DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md)

### Site weights, Gaussian disorder and concentration

- [Theorem 15.13 · Moment bounds for partition functions averaged over starting sites in Gaussian disorder](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian.md)
- [Theorem 15.12 · Moments of exponentially normalized laws of Ehrhard type](../results/DirectedPolymer.isEhrhardType_normalized_moment_bounds.md) · theorem · `DirectedPolymer.isEhrhardType_normalized_moment_bounds` · [map](DirectedPolymer.isEhrhardType_normalized_moment_bounds.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
