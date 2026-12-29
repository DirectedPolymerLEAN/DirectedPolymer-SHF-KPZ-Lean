# Theorem 15.12 · Moments of exponentially normalized laws of Ehrhard type — dependency map

[Interactive map](DirectedPolymer.isEhrhardType_normalized_moment_bounds.html) · [Dependency data](DirectedPolymer.isEhrhardType_normalized_moment_bounds.json) · [Theorem 15.12 · Moments of exponentially normalized laws of Ehrhard type](../results/DirectedPolymer.isEhrhardType_normalized_moment_bounds.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.GaussianConvexity.M1
#check DirectedPolymer.isEhrhardType_normalized_moment_bounds
```

One import loads the prerequisites. Use a probability measure on the real line. For a limit use weak convergence to a probability law. For a moment bound impose the Ehrhard property and the normalization in the statement.

If X has a law of Ehrhard type and E[exp(X)] = 1, then X is square integrable and Var(X) ≤ −2E[X]. For every q ≥ 0, log E[exp(−qX)] ≤ −qE[X] + q² Var(X)/2. If M = E[exp(2X)] is finite, then −2E[X] ≤ log M and E[exp(−qX)] ≤ M^(q(q+1)/2).

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Moment bounds after exponential normalization” uses “Real probability laws of Ehrhard type”.

“Moment bounds after exponential normalization” uses “Logarithm of the exponential moment divided by its parameter”.

## All indexed dependencies (2)

### Named in the type

- [Definition 15.7 · Real probability laws of Ehrhard type](../results/Critical2DKPZ.IsEhrhardType.md) · definition · `Critical2DKPZ.IsEhrhardType` · [map](Critical2DKPZ.IsEhrhardType.md)

### Additional ingredients in the proof

- [Definition 8.1 · Ratio of the log moment generating function to its argument](../results/Critical2DKPZ.logMGFRatio.md) · definition · `Critical2DKPZ.logMGFRatio` · [map](Critical2DKPZ.logMGFRatio.md)

## Used by (2)

### Spatial covariance and meetings of two paths

- [Theorem 13.20 · Exponential collision and overlap bounds for Gaussian disorder](../results/DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md) · theorem · `DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian` · [map](DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md)

### Site weights, Gaussian disorder and concentration

- [Theorem 15.13 · Moment bounds for partition functions averaged over starting sites in Gaussian disorder](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
