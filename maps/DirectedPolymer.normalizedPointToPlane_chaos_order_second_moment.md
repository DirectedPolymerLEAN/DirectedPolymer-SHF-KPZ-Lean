# Theorem 18.3 · Second moment at a fixed degree of the polymer expansion — dependency map

[Interactive map](DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.html) · [Dependency data](DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.json) · [Theorem 18.3 · Second moment at a fixed degree of the polymer expansion](../results/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.PolymerChaos.PC6_3
#check DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment
```

One import loads the prerequisites. Use independent copies of a disorder with admissible β and finite variance of the normalized weight.

The free endpoint component of degree k has second moment (σ(β)²)^k times the cumulative k-fold convolution of the meeting probabilities through n − m. Summing these contributions above K gives the mean squared truncation error.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Second moment at a fixed degree of the polymer expansion” shares an internal proof step with “The polynomial chaos expansion of the partition function”. The public counterpart is outside the dependency count.

“Second moment at a fixed degree of the polymer expansion” uses “Decomposition into homogeneous components”.

“Second moment at a fixed degree of the polymer expansion” uses “A weighted intersection identity for inclusion coefficients”.

The internal step shared with “The polynomial chaos expansion of the partition function” uses “Expansion for a random set of bounded size”.

“Decomposition into homogeneous components” uses “Polynomial chaos in mean square”.

## All indexed dependencies (28)

### Named in the type

- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Definition 9.4 · Convolution with a prescribed number of gaps](../results/DirectedPolymer.renewalKernelConvolution.md) · definition · `DirectedPolymer.renewalKernelConvolution` · [map](DirectedPolymer.renewalKernelConvolution.md)
- [Definition 4.5 · Meeting probability at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability.md) · definition · `DirectedPolymer.referenceWalkCollisionProbability` · [map](DirectedPolymer.referenceWalkCollisionProbability.md)
- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction.md)
- [Definition 18.1 · Polynomial chaos in mean square](../results/DirectedPolymer.HasPolynomialChaos.md) · definition · `DirectedPolymer.HasPolynomialChaos` · [map](DirectedPolymer.HasPolynomialChaos.md)
- [Definition 18.19 · Weighted sum over paths with prescribed arrivals](../results/DirectedPolymer.referenceWalkVisitWeight.md) · definition · `DirectedPolymer.referenceWalkVisitWeight` · [map](DirectedPolymer.referenceWalkVisitWeight.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 4.7 · Variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeightVariance.md) · definition · `DirectedPolymer.normalizedDisorderWeightVariance` · [map](DirectedPolymer.normalizedDisorderWeightVariance.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 18.18 · Arrival times and sites of a path](../results/DirectedPolymer.pathArrivalSites.md) · definition · `DirectedPolymer.pathArrivalSites` · [map](DirectedPolymer.pathArrivalSites.md)
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · definition · `DirectedPolymer.gibbsFactor` · [map](DirectedPolymer.gibbsFactor.md)
- [Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunction` · [map](DirectedPolymer.normalizedPointToPointPartitionFunction.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 18.4 · Monomial indexed by a finite set](../results/DirectedPolymer.chaosMonomial.md) · definition · `DirectedPolymer.chaosMonomial` · [map](DirectedPolymer.chaosMonomial.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

### Additional ingredients in the proof

- [Theorem 18.16 · Weighted intersection identity for inclusion coefficients](../results/DirectedPolymer.sum_inclusion_mul_eq_sum_inter.md) · theorem · `DirectedPolymer.sum_inclusion_mul_eq_sum_inter` · [map](DirectedPolymer.sum_inclusion_mul_eq_sum_inter.md)
- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · definition · `DirectedPolymer.annealedFreeEnergy` · [map](DirectedPolymer.annealedFreeEnergy.md)
- [Definition 4.4 · Collision count at positive times](../results/DirectedPolymer.pathCollisionLocalTime.md) · definition · `DirectedPolymer.pathCollisionLocalTime` · [map](DirectedPolymer.pathCollisionLocalTime.md)
- [Theorem 18.13 · Decomposition into homogeneous components](../results/DirectedPolymer.HasPolynomialChaos.exists_homogeneous.md) · theorem · `DirectedPolymer.HasPolynomialChaos.exists_homogeneous` · [map](DirectedPolymer.HasPolynomialChaos.exists_homogeneous.md)
- [Theorem 18.17 · Expansion for a random set of bounded size](../results/DirectedPolymer.randomSet_partitionFunction_chaos.md) · theorem · `DirectedPolymer.randomSet_partitionFunction_chaos` · [map](DirectedPolymer.randomSet_partitionFunction_chaos.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Definition 1.56 · Transition probability of the reference walk](../results/DirectedPolymer.referenceWalkTransitionProbability.md) · definition · `DirectedPolymer.referenceWalkTransitionProbability` · [map](DirectedPolymer.referenceWalkTransitionProbability.md)
- [Theorem 18.9 · Uniqueness of coefficients for monomials with positive second moment](../results/DirectedPolymer.HasPolynomialChaos.ae_eq_iff.md) · theorem · `DirectedPolymer.HasPolynomialChaos.ae_eq_iff` · [map](DirectedPolymer.HasPolynomialChaos.ae_eq_iff.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 18.22 · Independence and moments of centered site weights](../results/DirectedPolymer.normalizedDisorderWeight_sub_one_independent_moments.md) · theorem · `DirectedPolymer.normalizedDisorderWeight_sub_one_independent_moments` · [map](DirectedPolymer.normalizedDisorderWeight_sub_one_independent_moments.md)
- [Theorem 18.2 · Polynomial chaos expansion of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md) · theorem · `DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos` · [map](DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
