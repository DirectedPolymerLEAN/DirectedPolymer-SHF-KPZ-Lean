# Theorem 3.19 · Zero-one law for weak disorder — dependency map

[Interactive map](DirectedPolymer.disorder_zero_one_law.html) · [Dependency data](DirectedPolymer.disorder_zero_one_law.json) · [Theorem 3.19 · Zero-one law for weak disorder](../results/DirectedPolymer.disorder_zero_one_law.md)

## Using the theorem

```lean
import DirectedPolymer.DisorderPhases
#check DirectedPolymer.disorder_zero_one_law
```

One import loads the prerequisites. Work from time zero at a fixed site with admissible β and a measurable independent field of common law ν.

Work from time zero at a fixed site with admissible β and a measurable independent field of common law ν. The event that the limiting normalized partition function is zero has probability zero or one. Exactly one of weak and strong disorder holds.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“The zero-one law for the phase” uses “Almost sure convergence to a finite limit”.

“The zero-one law for the phase” uses “Weak disorder”.

“The zero-one law for the phase” uses “Strong disorder”.

“Almost sure convergence to a finite limit” uses “The martingale property in the disorder filtration”.

## All indexed dependencies (26)

### Named in the type

- [Definition 3.21 · Lower limit of the normalized partition functions](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 3.13 · Strong disorder](../results/DirectedPolymer.StrongDisorder.md) · definition · `DirectedPolymer.StrongDisorder` · [map](DirectedPolymer.StrongDisorder.md)
- [Definition 3.1 · Weak disorder](../results/DirectedPolymer.WeakDisorder.md) · definition · `DirectedPolymer.WeakDisorder` · [map](DirectedPolymer.WeakDisorder.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · definition · `DirectedPolymer.gibbsFactor` · [map](DirectedPolymer.gibbsFactor.md)
- [Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunction` · [map](DirectedPolymer.normalizedPointToPointPartitionFunction.md)
- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

### Additional ingredients in the proof

- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Theorem 1.63 · Real-valued martingale version of the normalized partition function](../results/DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction.md) · theorem · `DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction.md)
- [Theorem 3.22 · Almost sure convergence of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit.md)
- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · definition · `DirectedPolymer.annealedFreeEnergy` · [map](DirectedPolymer.annealedFreeEnergy.md)
- [Theorem 1.21 · Concatenation with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction_concatenation.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_concatenation` · [map](DirectedPolymer.pointToPlanePartitionFunction_concatenation.md)
- [Theorem 1.60 · Mean normalized point-to-plane partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md)
- [Definition 1.57 · Disorder filtration](../results/DirectedPolymer.disorderFiltration.md) · definition · `DirectedPolymer.disorderFiltration` · [map](DirectedPolymer.disorderFiltration.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Definition 3.12 · Space and time shifts of the environment](../results/DirectedPolymer.environmentShift.md) · definition · `DirectedPolymer.environmentShift` · [map](DirectedPolymer.environmentShift.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Theorem 1.62 · Martingale property of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property.md)
- [Definition 1.56 · Transition probability of the reference walk](../results/DirectedPolymer.referenceWalkTransitionProbability.md) · definition · `DirectedPolymer.referenceWalkTransitionProbability` · [map](DirectedPolymer.referenceWalkTransitionProbability.md)

## Used by (28)

### Martingales and disorder phases

- [Theorem 3.11 · Strong disorder above the critical point](../results/DirectedPolymer.strongDisorder_of_criticalInverseTemperature_lt.md) · theorem · `DirectedPolymer.strongDisorder_of_criticalInverseTemperature_lt` · [map](DirectedPolymer.strongDisorder_of_criticalInverseTemperature_lt.md)
- [Theorem 3.9 · Weak disorder at lower inverse temperatures](../results/DirectedPolymer.weakDisorder_of_inverseTemperature_le.md) · theorem · `DirectedPolymer.weakDisorder_of_inverseTemperature_le` · [map](DirectedPolymer.weakDisorder_of_inverseTemperature_le.md)
- [Theorem 3.3 · Weak disorder below the critical point](../results/DirectedPolymer.weakDisorder_of_lt_criticalInverseTemperature.md) · theorem · `DirectedPolymer.weakDisorder_of_lt_criticalInverseTemperature` · [map](DirectedPolymer.weakDisorder_of_lt_criticalInverseTemperature.md)

### Free energy and critical points

- [Theorem 5.2 · Zero normalized free energy up to the critical point](../results/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature` · [map](DirectedPolymer.normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature.md)

### Changes of measure and coarse graining

- [Theorem 7.3 · Negative normalized free energy implies strong disorder](../results/DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg.md) · theorem · `DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg` · [map](DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg.md)

### Collision and entropy criteria

- [Theorem 10.7 · Collision criterion for vanishing critical inverse temperatures](../results/DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.md) · theorem · `DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top` · [map](DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.md)
- [Theorem 10.6 · Simultaneous vanishing of the two critical inverse temperatures](../results/DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero.md) · theorem · `DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero` · [map](DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero.md)

### Convex order and disorder phases

- [Theorem 11.3 · Transfer of disorder phases by convex order](../results/DirectedPolymer.disorderPhases_of_convexOrder.md) · theorem · `DirectedPolymer.disorderPhases_of_convexOrder` · [map](DirectedPolymer.disorderPhases_of_convexOrder.md)
- [Theorem 11.16 · Weak disorder and integrability of the all-time supremum of Wₙ](../results/DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top.md) · theorem · `DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top` · [map](DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top.md)

### Crossings and moments in weak disorder

- [Theorem 12.10 · Disorder phases from the mean at the first crossing](../results/DirectedPolymer.disorderPhases_iff_first_crossing_mean.md) · theorem · `DirectedPolymer.disorderPhases_iff_first_crossing_mean` · [map](DirectedPolymer.disorderPhases_iff_first_crossing_mean.md)
- [Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md) · theorem · `DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound` · [map](DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md)

### Delocalization and removal of a layer

- [Theorem 14.3 · Average endpoint overlap criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap` · [map](DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.md)
- [Theorem 14.7 · Vanishing mean overlap below the critical inverse temperature](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_lt_criticalInverseTemperature.md) · theorem · `DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_lt_criticalInverseTemperature` · [map](DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_lt_criticalInverseTemperature.md)
- [Theorem 14.8 · Vanishing mean maximal overlap on macroscopic intervals for 0 < β < β_c](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature.md) · theorem · `DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature` · [map](DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature.md)

### Invariance principles and Brownian motion

- [Theorem 17.32 · Brownian limit with vanishing mean of the maximal error over terminal times](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup.md) · theorem · `DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup` · [map](DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup.md)
- [Theorem 17.39 · Almost sure Brownian limit of infinite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · theorem · `DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment` · [map](DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)
- [Theorem 17.38 · Almost sure Brownian limit of finite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · theorem · `DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment` · [map](DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)
- [Theorem 17.34 · Almost sure Brownian limit of finite-volume polymer laws under a polynomial L¹ rate for Wₙ](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md) · theorem · `DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate` · [map](DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md)
- [Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · theorem · `DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment` · [map](DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)
- [Theorem 17.37 · Almost sure Brownian limit of infinite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · theorem · `DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment` · [map](DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)
- [Theorem 17.33 · Almost sure decay of the error in polymer expectations under summability assumptions](../results/DirectedPolymer.ae_polymerExpectation_sub_referenceWalk_of_summable.md) · theorem · `DirectedPolymer.ae_polymerExpectation_sub_referenceWalk_of_summable` · [map](DirectedPolymer.ae_polymerExpectation_sub_referenceWalk_of_summable.md)
- [Theorem 17.35 · Almost sure Brownian limit of infinite-volume polymer laws under a polynomial L¹ rate for Wₙ](../results/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md) · theorem · `DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_rate` · [map](DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md)
- [Theorem 17.31 · Vanishing expected supremum of the error in polymer expectations under weak disorder for bounded functions asymptotically insensitive in mean to initial increments](../results/DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_mean_sup.md) · theorem · `DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_mean_sup` · [map](DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_mean_sup.md)

### Changes of measure and negative free energy

- [Theorem 19.32 · Weak disorder at the critical inverse temperature for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature.md) · theorem · `DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature` · [map](DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature.md)
- [Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt` · [map](DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md)
- [Theorem 19.30 · Equivalence of strong and very strong disorder above the second-moment threshold](../results/DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt.md) · theorem · `DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt` · [map](DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt.md)
- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md) · theorem · `DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg` · [map](DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md)
- [Theorem 19.31 · Weak disorder at criticality above the second-moment threshold](../results/DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt.md) · theorem · `DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt` · [map](DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
