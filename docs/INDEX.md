# Directed Polymer, SHF and KPZ · Mathematical index

[Search the guide](https://directedpolymerlean.github.io/DirectedPolymer-SHF-KPZ-Lean/) · [AI assistant guide](guide/AGENT-GUIDE.md) · [Sources](SOURCES.md) · [Credits](../CREDITS.md)

The numbers agree with the [numbered register](https://directedpolymerlean.github.io/DirectedPolymer-SHF-KPZ-Lean/numbers.html). Each topic groups related results, so the numbers can appear out of order. Select a title for assumptions and scope. Select the Lean name for the source. Use the import shown with the entry. For a machine-readable index use the [catalogue](guide/catalogue.json).

| Topic | Theorems | Definitions | Abbreviations | Total |
| --- | ---: | ---: | ---: | ---: |
| [Paths and partition functions](#foundations) | 38 | 23 | 2 | 63 |
| [Random walks and collisions](#walks) | 29 | 3 | 0 | 32 |
| [Martingales and disorder phases](#phases) | 20 | 5 | 0 | 25 |
| [Second moments and convergence](#moments) | 28 | 6 | 0 | 34 |
| [Free energy and critical points](#free-energy) | 38 | 8 | 0 | 46 |
| [Visits and overlap](#overlap) | 16 | 3 | 0 | 19 |
| [Changes of measure and coarse graining](#bias) | 36 | 8 | 0 | 44 |
| [Gaussian disorder and logarithms](#gaussian) | 0 | 1 | 0 | 1 |
| [Renewal equations and second moments](#renewal) | 26 | 5 | 0 | 31 |
| [Collision and entropy criteria](#collision-criteria) | 10 | 4 | 0 | 14 |
| [Convex order and disorder phases](#convex-order) | 16 | 3 | 0 | 19 |
| [Crossings and moments in weak disorder](#crossings) | 13 | 2 | 0 | 15 |
| [Spatial covariance and meetings of two paths](#spatial) | 24 | 4 | 0 | 28 |
| [Delocalization and removal of a layer](#delocalization) | 15 | 0 | 0 | 15 |
| [Site weights, Gaussian disorder and concentration](#site-weights) | 19 | 1 | 0 | 20 |
| [Infinite-volume polymer measures](#infinite-volume) | 15 | 4 | 0 | 19 |
| [Invariance principles and Brownian motion](#invariance) | 33 | 6 | 0 | 39 |
| [Polynomial chaos and the polymer expansion](#chaos) | 18 | 4 | 0 | 22 |
| [Changes of measure and negative free energy](#negative-free-energy) | 29 | 3 | 0 | 32 |
| **Total** | **423** | **93** | **2** | **518** |

<a id="foundations"></a>

## Paths and partition functions

[Topic guide](guide/topics/paths.md)

### Reference paths and weights

- [Abbreviation 1.4 · Site in the integer lattice](guide/results/DirectedPolymer.LatticeSite.md)  
  `import DirectedPolymer`  
  [`DirectedPolymer.LatticeSite`](../DirectedPolymer/Foundations/LatticeSite.lean)

- [Abbreviation 1.5 · Finite sequence of walk increments](guide/results/DirectedPolymer.PathIncrements.md)  
  `import DirectedPolymer`  
  [`DirectedPolymer.PathIncrements`](../DirectedPolymer/Foundations/PathIncrements.lean)

- [Definition 1.6 · Walk position at a given time](guide/results/DirectedPolymer.pathPosition.md)  
  `import DirectedPolymer`  
  [`DirectedPolymer.pathPosition`](../DirectedPolymer/Foundations/PathPosition.lean)

- [Definition 1.7 · Reference probability of an increment sequence](guide/results/DirectedPolymer.referencePathProbability.md)  
  `import DirectedPolymer`  
  [`DirectedPolymer.referencePathProbability`](../DirectedPolymer/Foundations/ReferencePathProbability.lean)

- [Definition 1.8 · Product of site weights along a path](guide/results/DirectedPolymer.pathWeight.md)  
  `import DirectedPolymer`  
  [`DirectedPolymer.pathWeight`](../DirectedPolymer/Foundations/PathWeight.lean)

- [Definition 1.9 · Unnormalized mass of a path](guide/results/DirectedPolymer.unnormalizedPolymerWeight.md)  
  `import DirectedPolymer`  
  [`DirectedPolymer.unnormalizedPolymerWeight`](../DirectedPolymer/Foundations/UnnormalizedPolymerWeight.lean)

### Two terminal conditions

- [Definition 1.10 · Partition function with a fixed endpoint](guide/results/DirectedPolymer.pointToPointPartitionFunction.md)  
  `import DirectedPolymer`  
  [`DirectedPolymer.pointToPointPartitionFunction`](../DirectedPolymer/Foundations/PointToPointPartitionFunction.lean)

- [Definition 1.1 · Partition function with a free endpoint](guide/results/DirectedPolymer.pointToPlanePartitionFunction.md)  
  `import DirectedPolymer`  
  [`DirectedPolymer.pointToPlanePartitionFunction`](../DirectedPolymer/Foundations/PointToPlanePartitionFunction.lean)

- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](guide/results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)  
  `import DirectedPolymer`  
  [`DirectedPolymer.pointToPlanePartitionFunction_eq_tsum`](../DirectedPolymer/Foundations/PointToPlanePartitionFunctionSum.lean)

- [Theorem 1.12 · Positivity of the point-to-plane partition function](guide/results/DirectedPolymer.pointToPlanePartitionFunction_pos.md)  
  `import DirectedPolymer`  
  [`DirectedPolymer.pointToPlanePartitionFunction_pos`](../DirectedPolymer/Foundations/PointToPlanePartitionFunctionPositive.lean)

- [Definition 1.13 · Polymer measure on paths](guide/results/DirectedPolymer.polymerMeasure.md)  
  `import DirectedPolymer`  
  [`DirectedPolymer.polymerMeasure`](../DirectedPolymer/Foundations/PolymerMeasure.lean)

### Gibbs weights and finite support

- [Definition 1.14 · Gibbs weight at a single site](guide/results/DirectedPolymer.gibbsFactor.md)  
  `import DirectedPolymer`  
  [`DirectedPolymer.gibbsFactor`](../DirectedPolymer/Foundations/GibbsFactor.lean)

- [Definition 1.15 · Simple symmetric increment law](guide/results/DirectedPolymer.simpleSymmetricStepDistribution.md)  
  `import DirectedPolymer.FiniteVolume`  
  [`DirectedPolymer.simpleSymmetricStepDistribution`](../DirectedPolymer/ReferenceWalk/SimpleSymmetric.lean)

- [Theorem 1.16 · Finiteness of the point-to-plane partition function for finitely supported steps](guide/results/DirectedPolymer.pointToPlanePartitionFunction_ne_top_of_finite_support.md)  
  `import DirectedPolymer.FiniteVolume`  
  [`DirectedPolymer.pointToPlanePartitionFunction_ne_top_of_finite_support`](../DirectedPolymer/Frozen/FiniteVolume/PointToPlanePartitionFunctionFiniteSupport.lean)

- [Theorem 1.17 · Finiteness of the point-to-point partition function for finitely supported steps](guide/results/DirectedPolymer.pointToPointPartitionFunction_ne_top_of_finite_support.md)  
  `import DirectedPolymer.FiniteVolume`  
  [`DirectedPolymer.pointToPointPartitionFunction_ne_top_of_finite_support`](../DirectedPolymer/Frozen/FiniteVolume/PointToPointPartitionFunctionFiniteSupport.lean)

### Cutting and conditioning a path

- [Theorem 1.18 · Point-to-point partition function at zero duration](guide/results/DirectedPolymer.pointToPointPartitionFunction_zero_duration.md)  
  `import DirectedPolymer.FiniteVolume.Identities`  
  [`DirectedPolymer.pointToPointPartitionFunction_zero_duration`](../DirectedPolymer/Frozen/FiniteVolumeIdentities/PointToPointPartitionFunctionZeroDuration.lean)

- [Theorem 1.19 · Point-to-plane partition function at zero duration](guide/results/DirectedPolymer.pointToPlanePartitionFunction_zero_duration.md)  
  `import DirectedPolymer.FiniteVolume.Identities`  
  [`DirectedPolymer.pointToPlanePartitionFunction_zero_duration`](../DirectedPolymer/Frozen/FiniteVolumeIdentities/PointToPlanePartitionFunctionZeroDuration.lean)

- [Theorem 1.20 · Concatenation with fixed endpoints](guide/results/DirectedPolymer.pointToPointPartitionFunction_concatenation.md)  
  `import DirectedPolymer.FiniteVolume.Identities`  
  [`DirectedPolymer.pointToPointPartitionFunction_concatenation`](../DirectedPolymer/Frozen/FiniteVolumeIdentities/PointToPointPartitionFunctionConcatenation.lean)

- [Theorem 1.21 · Concatenation with a free endpoint](guide/results/DirectedPolymer.pointToPlanePartitionFunction_concatenation.md)  
  `import DirectedPolymer.FiniteVolume.Identities`  
  [`DirectedPolymer.pointToPlanePartitionFunction_concatenation`](../DirectedPolymer/Frozen/FiniteVolumeIdentities/PointToPlanePartitionFunctionConcatenation.lean)

- [Theorem 1.2 · Endpoint distribution of a finite polymer](guide/results/DirectedPolymer.polymerMeasure_endpoint_probability.md)  
  `import DirectedPolymer.FiniteVolume.Identities`  
  [`DirectedPolymer.polymerMeasure_endpoint_probability`](../DirectedPolymer/Frozen/FiniteVolumeIdentities/PolymerMeasureEndpointProbability.lean)

### Changing one site weight

- [Definition 1.22 · Partition function with a terminal condition](guide/results/DirectedPolymer.partitionFunctionWithTerminalCondition.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.partitionFunctionWithTerminalCondition`](../DirectedPolymer/PolymerAndWalkIdentities/D1.lean)

- [Definition 1.23 · Polymer law with a terminal condition](guide/results/DirectedPolymer.polymerMeasureWithTerminalCondition.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.polymerMeasureWithTerminalCondition`](../DirectedPolymer/PolymerAndWalkIdentities/D2.lean)

- [Theorem 1.24 · Effect of one site weight on the partition function](guide/results/DirectedPolymer.partitionFunction_mul_site_weight.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.partitionFunction_mul_site_weight`](../DirectedPolymer/Frozen/PolymerAndWalkIdentities/A1.lean)

- [Theorem 1.25 · Effect of one site weight on a polymer expectation](guide/results/DirectedPolymer.polymerExpectation_mul_site_weight.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.polymerExpectation_mul_site_weight`](../DirectedPolymer/Frozen/PolymerAndWalkIdentities/A2.lean)

### Differentiating at a single site

- [Theorem 1.26 · Visit probability after changing the disorder at one site](guide/results/DirectedPolymer.polymerVisitProbability_update_site_from_zero.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.polymerVisitProbability_update_site_from_zero`](../DirectedPolymer/Frozen/PolymerAndWalkIdentities/A3.lean)

- [Theorem 1.27 · Single-site derivative of the log partition function](guide/results/DirectedPolymer.hasDerivAt_log_partitionFunction_update_site.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.hasDerivAt_log_partitionFunction_update_site`](../DirectedPolymer/Frozen/PolymerAndWalkIdentities/A4.lean)

- [Theorem 1.28 · Single-site derivative of a polymer expectation](guide/results/DirectedPolymer.hasDerivAt_polymerExpectation_update_site.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.hasDerivAt_polymerExpectation_update_site`](../DirectedPolymer/Frozen/PolymerAndWalkIdentities/A5.lean)

- [Theorem 1.29 · Squared derivatives of the log partition function and visit probabilities](guide/results/DirectedPolymer.sum_sq_deriv_log_partitionFunction_eq_sum_sq_visit.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.sum_sq_deriv_log_partitionFunction_eq_sum_sq_visit`](../DirectedPolymer/Frozen/PolymerAndWalkIdentities/A6.lean)

- [Theorem 1.30 · Squared derivatives of the log partition function and expected interval overlap](guide/results/DirectedPolymer.sum_sq_deriv_log_pointToPlane_eq_expectedIntervalOverlap.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.sum_sq_deriv_log_pointToPlane_eq_expectedIntervalOverlap`](../DirectedPolymer/Frozen/PolymerAndWalkIdentities/A7.lean)

### Transitions in each direction

- [Definition 1.31 · Forward polymer transition probabilities](guide/results/DirectedPolymer.forwardPolymerTransitionProbability.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.forwardPolymerTransitionProbability`](../DirectedPolymer/PolymerAndWalkIdentities/D3.lean)

- [Definition 1.32 · Backward polymer transition probabilities](guide/results/DirectedPolymer.backwardPolymerTransitionProbability.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.backwardPolymerTransitionProbability`](../DirectedPolymer/PolymerAndWalkIdentities/D4.lean)

- [Theorem 1.33 · Forward Markov property of the polymer](guide/results/DirectedPolymer.polymerMeasure_future_given_past.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.polymerMeasure_future_given_past`](../DirectedPolymer/Frozen/PolymerAndWalkIdentities/B1.lean)

- [Theorem 1.34 · Backward Markov property of the polymer](guide/results/DirectedPolymer.polymerMeasure_past_given_future.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.polymerMeasure_past_given_future`](../DirectedPolymer/Frozen/PolymerAndWalkIdentities/B2.lean)

- [Theorem 1.35 · Forward transitions from partition functions](guide/results/DirectedPolymer.forwardPolymerTransitionProbability_eq_partition_function_ratio.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.forwardPolymerTransitionProbability_eq_partition_function_ratio`](../DirectedPolymer/Frozen/PolymerAndWalkIdentities/B3.lean)

- [Theorem 1.36 · One-step forward polymer transition](guide/results/DirectedPolymer.forwardPolymerTransitionProbability_one_step.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.forwardPolymerTransitionProbability_one_step`](../DirectedPolymer/Frozen/PolymerAndWalkIdentities/B4.lean)

- [Theorem 1.37 · One-step backward polymer transition](guide/results/DirectedPolymer.backwardPolymerTransitionProbability_one_step.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.backwardPolymerTransitionProbability_one_step`](../DirectedPolymer/Frozen/PolymerAndWalkIdentities/B5.lean)

- [Theorem 1.38 · Composition of forward polymer transitions](guide/results/DirectedPolymer.forwardPolymerTransitionProbability_chapmanKolmogorov.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.forwardPolymerTransitionProbability_chapmanKolmogorov`](../DirectedPolymer/Frozen/PolymerAndWalkIdentities/B6.lean)

- [Theorem 1.39 · Composition of backward polymer transitions](guide/results/DirectedPolymer.backwardPolymerTransitionProbability_chapmanKolmogorov.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.backwardPolymerTransitionProbability_chapmanKolmogorov`](../DirectedPolymer/Frozen/PolymerAndWalkIdentities/B7.lean)

### Returning and meeting

- [Definition 1.40 · First return probability at a fixed time](guide/results/DirectedPolymer.referenceWalkFirstReturnProbability.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.referenceWalkFirstReturnProbability`](../DirectedPolymer/PolymerAndWalkIdentities/D5.lean)

- [Definition 1.41 · Probability of return to the origin](guide/results/DirectedPolymer.referenceWalkReturnProbability.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.referenceWalkReturnProbability`](../DirectedPolymer/PolymerAndWalkIdentities/D6.lean)

- [Definition 1.42 · Probability that two walks meet again](guide/results/DirectedPolymer.referenceWalkMeetingProbability.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.referenceWalkMeetingProbability`](../DirectedPolymer/PolymerAndWalkIdentities/D7.lean)

- [Theorem 1.43 · First return decomposition](guide/results/DirectedPolymer.referenceWalk_first_return_renewal.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.referenceWalk_first_return_renewal`](../DirectedPolymer/Frozen/PolymerAndWalkIdentities/C1.lean)

- [Theorem 1.44 · First meeting and first return of the difference walk](guide/results/DirectedPolymer.referenceWalkFirstReturnProbability_differenceStepDistribution.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.referenceWalkFirstReturnProbability_differenceStepDistribution`](../DirectedPolymer/Frozen/PolymerAndWalkIdentities/C2.lean)

- [Theorem 1.45 · Meeting probability via the difference walk](guide/results/DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability`](../DirectedPolymer/Frozen/PolymerAndWalkIdentities/C3.lean)

- [Theorem 1.46 · Meeting probability for simple symmetric walks](guide/results/DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability`](../DirectedPolymer/Frozen/PolymerAndWalkIdentities/C4.lean)

### The total number of meetings

- [Theorem 1.47 · Limiting tail probabilities for the number of meetings](guide/results/DirectedPolymer.tendsto_referenceWalk_collision_probabilities.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.tendsto_referenceWalk_collision_probabilities`](../DirectedPolymer/Frozen/PolymerAndWalkIdentities/C5.lean)

- [Theorem 1.48 · Distribution of the total number of meetings](guide/results/DirectedPolymer.referenceWalk_total_collisions_geometric.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.referenceWalk_total_collisions_geometric`](../DirectedPolymer/Frozen/PolymerAndWalkIdentities/C6.lean)

- [Theorem 1.49 · Expected number of meetings from the probability of meeting again](guide/results/DirectedPolymer.referenceWalkCollisionGreenFunction_eq_meeting_probability_div.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.referenceWalkCollisionGreenFunction_eq_meeting_probability_div`](../DirectedPolymer/Frozen/PolymerAndWalkIdentities/C7.lean)

### Equivalent second-moment criteria

- [Theorem 1.50 · Second-moment criterion via the meeting probability](guide/results/DirectedPolymer.normalizedPointToPlane_second_moment_iff_meeting_probability.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.normalizedPointToPlane_second_moment_iff_meeting_probability`](../DirectedPolymer/Frozen/PolymerAndWalkIdentities/C8.lean)

- [Theorem 1.51 · Second-moment criterion via exponential moments](guide/results/DirectedPolymer.normalizedPointToPlane_second_moment_iff_exp_mul_meeting_probability.md)  
  `import DirectedPolymer.PolymerAndWalkIdentities`  
  [`DirectedPolymer.normalizedPointToPlane_second_moment_iff_exp_mul_meeting_probability`](../DirectedPolymer/Frozen/PolymerAndWalkIdentities/C9.lean)

### Normalization

- [Definition 1.52 · Annealed free energy](guide/results/DirectedPolymer.annealedFreeEnergy.md)  
  `import DirectedPolymer.RandomEnvironment`  
  [`DirectedPolymer.annealedFreeEnergy`](../DirectedPolymer/RandomEnvironment/AnnealedFreeEnergy.lean)

- [Definition 1.53 · Normalized site weight](guide/results/DirectedPolymer.normalizedDisorderWeight.md)  
  `import DirectedPolymer.RandomEnvironment`  
  [`DirectedPolymer.normalizedDisorderWeight`](../DirectedPolymer/RandomEnvironment/NormalizedDisorderWeight.lean)

- [Definition 1.54 · Field of normalized site weights](guide/results/DirectedPolymer.normalizedGibbsFactor.md)  
  `import DirectedPolymer.RandomEnvironment`  
  [`DirectedPolymer.normalizedGibbsFactor`](../DirectedPolymer/RandomEnvironment/NormalizedGibbsFactor.lean)

- [Definition 1.55 · Normalized partition function with a fixed endpoint](guide/results/DirectedPolymer.normalizedPointToPointPartitionFunction.md)  
  `import DirectedPolymer.RandomEnvironment`  
  [`DirectedPolymer.normalizedPointToPointPartitionFunction`](../DirectedPolymer/RandomEnvironment/NormalizedPointToPointPartitionFunction.lean)

- [Definition 1.3 · Normalized partition function with a free endpoint](guide/results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md)  
  `import DirectedPolymer.RandomEnvironment`  
  [`DirectedPolymer.normalizedPointToPlanePartitionFunction`](../DirectedPolymer/RandomEnvironment/NormalizedPointToPlanePartitionFunction.lean)

### The reference law and the field

- [Definition 1.56 · Transition probability of the reference walk](guide/results/DirectedPolymer.referenceWalkTransitionProbability.md)  
  `import DirectedPolymer.RandomEnvironment`  
  [`DirectedPolymer.referenceWalkTransitionProbability`](../DirectedPolymer/ReferenceWalk/TransitionProbability.lean)

- [Definition 1.57 · Disorder filtration](guide/results/DirectedPolymer.disorderFiltration.md)  
  `import DirectedPolymer.RandomEnvironment`  
  [`DirectedPolymer.disorderFiltration`](../DirectedPolymer/RandomEnvironment/DisorderFiltration.lean)

- [Theorem 1.58 · Mean of a normalized site weight](guide/results/DirectedPolymer.normalizedDisorderWeight_mean_one.md)  
  `import DirectedPolymer.RandomEnvironment`  
  [`DirectedPolymer.normalizedDisorderWeight_mean_one`](../DirectedPolymer/Frozen/NormalizationAndMartingale/NormalizedDisorderWeightMeanOne.lean)

- [Theorem 1.59 · Partition functions with normalized site weights](guide/results/DirectedPolymer.normalizedPartitionFunctions_eq_partitionFunctions_with_normalized_weights.md)  
  `import DirectedPolymer.RandomEnvironment`  
  [`DirectedPolymer.normalizedPartitionFunctions_eq_partitionFunctions_with_normalized_weights`](../DirectedPolymer/Frozen/NormalizationAndMartingale/NormalizedPartitionFunctionsNormalization.lean)

### First moments and martingales

- [Theorem 1.60 · Mean normalized point-to-plane partition function](guide/results/DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md)  
  `import DirectedPolymer.RandomEnvironment`  
  [`DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment`](../DirectedPolymer/Frozen/NormalizationAndMartingale/NormalizedPointToPlaneFirstMoment.lean)

- [Theorem 1.61 · Mean normalized point-to-point partition function](guide/results/DirectedPolymer.normalizedPointToPointPartitionFunction_first_moment.md)  
  `import DirectedPolymer.RandomEnvironment`  
  [`DirectedPolymer.normalizedPointToPointPartitionFunction_first_moment`](../DirectedPolymer/Frozen/NormalizationAndMartingale/NormalizedPointToPointFirstMoment.lean)

- [Theorem 1.62 · Martingale property of the normalized partition function](guide/results/DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property.md)  
  `import DirectedPolymer.RandomEnvironment`  
  [`DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property`](../DirectedPolymer/Frozen/NormalizationAndMartingale/NormalizedPointToPlaneMartingaleProperty.lean)

- [Theorem 1.63 · Real-valued martingale version of the normalized partition function](guide/results/DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction.md)  
  `import DirectedPolymer.RandomEnvironment`  
  [`DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction`](../DirectedPolymer/Frozen/NormalizationAndMartingale/NormalizedPointToPlaneRealMartingaleVersion.lean)

<a id="walks"></a>

## Random walks and collisions

[Topic guide](guide/topics/walks.md)

### Difference walks and affine dimension

- [Definition 2.4 · Increment law of the difference walk](guide/results/DirectedPolymer.differenceStepDistribution.md)  
  `import DirectedPolymer.ReferenceWalk.Estimates`  
  [`DirectedPolymer.differenceStepDistribution`](../DirectedPolymer/ReferenceWalk/DifferenceStepDistribution.lean)

- [Definition 2.1 · Affine dimension of the step support](guide/results/DirectedPolymer.stepDistributionSupportAffineDimension.md)  
  `import DirectedPolymer.ReferenceWalk.Estimates`  
  [`DirectedPolymer.stepDistributionSupportAffineDimension`](../DirectedPolymer/ReferenceWalk/StepDistributionSupportAffineDimension.lean)

- [Theorem 2.5 · Composition of reference walk transitions](guide/results/DirectedPolymer.referenceWalkTransitionProbability_concatenation.md)  
  `import DirectedPolymer.ReferenceWalk.Estimates`  
  [`DirectedPolymer.referenceWalkTransitionProbability_concatenation`](../DirectedPolymer/Frozen/ReferenceWalkEstimates/TransitionConcatenation.lean)

- [Theorem 2.6 · Meeting probability via return at a fixed time](guide/results/DirectedPolymer.referenceWalkCollisionProbability_eq_difference_return_probability.md)  
  `import DirectedPolymer.ReferenceWalk.Estimates`  
  [`DirectedPolymer.referenceWalkCollisionProbability_eq_difference_return_probability`](../DirectedPolymer/Frozen/ReferenceWalkEstimates/CollisionDifferenceReturn.lean)

- [Theorem 2.7 · Meeting probability via even-time return for symmetric increments](guide/results/DirectedPolymer.referenceWalkCollisionProbability_eq_return_probability_of_symmetric.md)  
  `import DirectedPolymer.ReferenceWalk.Estimates`  
  [`DirectedPolymer.referenceWalkCollisionProbability_eq_return_probability_of_symmetric`](../DirectedPolymer/Frozen/ReferenceWalkEstimates/CollisionSymmetricReturn.lean)

### Decay from the dimension of the support

- [Theorem 2.8 · Transition bound in terms of affine dimension](guide/results/DirectedPolymer.referenceWalkTransitionProbability_upper.md)  
  `import DirectedPolymer.ReferenceWalk.Estimates`  
  [`DirectedPolymer.referenceWalkTransitionProbability_upper`](../DirectedPolymer/Frozen/ReferenceWalkEstimates/TransitionUpperBound.lean)

- [Theorem 2.9 · Sufficient condition for summability of weighted collision probabilities](guide/results/DirectedPolymer.referenceWalkCollisionProbability_rpow_summable.md)  
  `import DirectedPolymer.ReferenceWalk.Estimates`  
  [`DirectedPolymer.referenceWalkCollisionProbability_rpow_summable`](../DirectedPolymer/Frozen/ReferenceWalkEstimates/WeightedCollisionProbabilitySummability.lean)

- [Theorem 2.10 · Positivity of the collision sum](guide/results/DirectedPolymer.referenceWalkCollisionGreenFunction_pos.md)  
  `import DirectedPolymer.ReferenceWalk.Estimates`  
  [`DirectedPolymer.referenceWalkCollisionGreenFunction_pos`](../DirectedPolymer/Frozen/ReferenceWalkEstimates/CollisionGreenPositivity.lean)

- [Theorem 2.11 · Finite collision sum in affine dimension at least three](guide/results/DirectedPolymer.referenceWalkCollisionGreenFunction_lt_top.md)  
  `import DirectedPolymer.ReferenceWalk.Estimates`  
  [`DirectedPolymer.referenceWalkCollisionGreenFunction_lt_top`](../DirectedPolymer/Frozen/ReferenceWalkEstimates/CollisionGreenFiniteness.lean)

- [Theorem 2.12 · Finite time-weighted collision sum in affine dimension at least five](guide/results/DirectedPolymer.referenceWalkCollisionProbability_first_moment_summable.md)  
  `import DirectedPolymer.ReferenceWalk.Estimates`  
  [`DirectedPolymer.referenceWalkCollisionProbability_first_moment_summable`](../DirectedPolymer/Frozen/ReferenceWalkEstimates/TimeWeightedCollisionProbabilitySummability.lean)

### Simple symmetric walk

- [Theorem 2.13 · Affine dimension for simple symmetric walk](guide/results/DirectedPolymer.stepDistributionSupportAffineDimension_simpleSymmetric.md)  
  `import DirectedPolymer.ReferenceWalk.Estimates`  
  [`DirectedPolymer.stepDistributionSupportAffineDimension_simpleSymmetric`](../DirectedPolymer/Frozen/ReferenceWalkEstimates/SimpleSymmetricSupportDimension.lean)

- [Theorem 2.14 · Meeting and even-time return for simple symmetric walk](guide/results/DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_eq_return_probability.md)  
  `import DirectedPolymer.ReferenceWalk.Estimates`  
  [`DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_eq_return_probability`](../DirectedPolymer/Frozen/ReferenceWalkEstimates/SimpleSymmetricCollisionReturn.lean)

- [Theorem 2.15 · Transition bound for simple symmetric walk](guide/results/DirectedPolymer.referenceWalkTransitionProbability_simpleSymmetric_upper.md)  
  `import DirectedPolymer.ReferenceWalk.Estimates`  
  [`DirectedPolymer.referenceWalkTransitionProbability_simpleSymmetric_upper`](../DirectedPolymer/Frozen/ReferenceWalkEstimates/SimpleSymmetricTransitionUpperBound.lean)

- [Theorem 2.16 · Weighted collision sum for simple symmetric walk](guide/results/DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_rpow_summable.md)  
  `import DirectedPolymer.ReferenceWalk.Estimates`  
  [`DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_rpow_summable`](../DirectedPolymer/Frozen/ReferenceWalkEstimates/SimpleSymmetricWeightedCollisionProbabilitySummability.lean)

- [Theorem 2.2 · Finite collision sum for simple symmetric walks in dimension at least three](guide/results/DirectedPolymer.referenceWalkCollisionGreenFunction_simpleSymmetric_lt_top.md)  
  `import DirectedPolymer.ReferenceWalk.Estimates`  
  [`DirectedPolymer.referenceWalkCollisionGreenFunction_simpleSymmetric_lt_top`](../DirectedPolymer/Frozen/ReferenceWalkEstimates/SimpleSymmetricCollisionGreenFiniteness.lean)

- [Theorem 2.17 · Finite time-weighted collision sum for simple symmetric walks in d ≥ 5](guide/results/DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_first_moment_summable.md)  
  `import DirectedPolymer.ReferenceWalk.Estimates`  
  [`DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_first_moment_summable`](../DirectedPolymer/Frozen/ReferenceWalkEstimates/SimpleSymmetricTimeWeightedCollisionProbabilitySummability.lean)

### Lower bounds and exponential estimates

- [Theorem 2.18 · Two-sided bounds on the probability of meeting at a fixed time](guide/results/DirectedPolymer.referenceWalkCollisionProbability_two_sided_of_memLp.md)  
  `import DirectedPolymer.ReferenceWalkExtensions`  
  [`DirectedPolymer.referenceWalkCollisionProbability_two_sided_of_memLp`](../DirectedPolymer/Frozen/ReferenceWalkExtensions/CollisionTwoSided.lean)

- [Theorem 2.19 · Gaussian upper bound for transition probabilities](guide/results/DirectedPolymer.referenceWalkTransitionProbability_gaussian_upper.md)  
  `import DirectedPolymer.ReferenceWalkExtensions`  
  [`DirectedPolymer.referenceWalkTransitionProbability_gaussian_upper`](../DirectedPolymer/Frozen/ReferenceWalkExtensions/GaussianUpper.lean)

- [Theorem 2.20 · Exponential bound for the maximum displacement](guide/results/DirectedPolymer.referenceWalk_maximal_displacement_le_of_subgaussian.md)  
  `import DirectedPolymer.ReferenceWalkExtensions`  
  [`DirectedPolymer.referenceWalk_maximal_displacement_le_of_subgaussian`](../DirectedPolymer/Frozen/ReferenceWalkExtensions/MaximalDisplacement.lean)

### Cells and polynomial displacement bounds

- [Definition 2.21 · Half-open lattice cells](guide/results/DirectedPolymer.coarseLatticeCell.md)  
  `import DirectedPolymer.WalkBounds`  
  [`DirectedPolymer.coarseLatticeCell`](../DirectedPolymer/ReferenceWalk/CoarseLatticeCell.lean)

- [Theorem 2.22 · Kolmogorov’s maximal inequality for vectors](guide/results/DirectedPolymer.kolmogorov_maximal_inequality.md)  
  `import DirectedPolymer.WalkBounds`  
  [`DirectedPolymer.kolmogorov_maximal_inequality`](../DirectedPolymer/Frozen/WalkBounds/KolmogorovMaximal.lean)

- [Theorem 2.23 · Tail bound for the maximum displacement of a centered walk with finite step variance](guide/results/DirectedPolymer.referenceWalk_maximal_displacement_le.md)  
  `import DirectedPolymer.WalkBounds`  
  [`DirectedPolymer.referenceWalk_maximal_displacement_le`](../DirectedPolymer/Frozen/WalkBounds/MaximalDisplacement.lean)

- [Theorem 2.24 · Tail bound for displacement between two times for a centered walk with finite step variance](guide/results/DirectedPolymer.referenceWalk_displacement_le.md)  
  `import DirectedPolymer.WalkBounds`  
  [`DirectedPolymer.referenceWalk_displacement_le`](../DirectedPolymer/Frozen/WalkBounds/Displacement.lean)

- [Theorem 2.25 · First and second moments of a simple symmetric step](guide/results/DirectedPolymer.simpleSymmetricStepDistribution_mean_and_second_moment.md)  
  `import DirectedPolymer.WalkBounds`  
  [`DirectedPolymer.simpleSymmetricStepDistribution_mean_and_second_moment`](../DirectedPolymer/Frozen/WalkBounds/SimpleSymmetricMoments.lean)

- [Theorem 2.26 · Tail bound for the maximum displacement of a simple symmetric walk](guide/results/DirectedPolymer.referenceWalk_maximal_displacement_simpleSymmetric_le.md)  
  `import DirectedPolymer.WalkBounds`  
  [`DirectedPolymer.referenceWalk_maximal_displacement_simpleSymmetric_le`](../DirectedPolymer/Frozen/WalkBounds/SimpleSymmetricMaximal.lean)

- [Theorem 2.27 · Tail bound for displacement between two times for a simple symmetric walk](guide/results/DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le.md)  
  `import DirectedPolymer.WalkBounds`  
  [`DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le`](../DirectedPolymer/Frozen/WalkBounds/SimpleSymmetricDisplacement.lean)

### Subgaussian displacements and distant cells

- [Theorem 2.28 · Exponential bound for displacement between two times](guide/results/DirectedPolymer.referenceWalk_displacement_le_of_subgaussian.md)  
  `import DirectedPolymer.WalkBounds`  
  [`DirectedPolymer.referenceWalk_displacement_le_of_subgaussian`](../DirectedPolymer/Frozen/WalkBounds/SubgaussianDisplacement.lean)

- [Theorem 2.29 · Subgaussian bound for a simple symmetric step](guide/results/DirectedPolymer.simpleSymmetricStepDistribution_hasSubgaussianMGF.md)  
  `import DirectedPolymer.WalkBounds`  
  [`DirectedPolymer.simpleSymmetricStepDistribution_hasSubgaussianMGF`](../DirectedPolymer/Frozen/WalkBounds/SimpleSymmetricSubgaussian.lean)

- [Theorem 2.30 · Exponential displacement bound for simple symmetric walk](guide/results/DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le_exp.md)  
  `import DirectedPolymer.WalkBounds`  
  [`DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le_exp`](../DirectedPolymer/Frozen/WalkBounds/SimpleSymmetricExponentialBound.lean)

- [Theorem 2.31 · Bound on the probability of ending in a specified cell](guide/results/DirectedPolymer.referenceWalk_probability_coarseLatticeCell_le.md)  
  `import DirectedPolymer.WalkBounds`  
  [`DirectedPolymer.referenceWalk_probability_coarseLatticeCell_le`](../DirectedPolymer/Frozen/WalkBounds/CellProbability.lean)

- [Theorem 2.32 · Uniform tail bound for powers of endpoint probabilities of distant cells](guide/results/DirectedPolymer.referenceWalk_coarseLatticeCell_fractional_moment_tail.md)  
  `import DirectedPolymer.WalkBounds`  
  [`DirectedPolymer.referenceWalk_coarseLatticeCell_fractional_moment_tail`](../DirectedPolymer/Frozen/WalkBounds/CellTail.lean)

### Threshold for summability of weighted collision probabilities

- [Theorem 2.3 · Summability of weighted collision probabilities](guide/results/DirectedPolymer.referenceWalkCollisionProbability_rpow_summable_iff_of_memLp.md)  
  `import DirectedPolymer.WeightedCollisionSummability`  
  [`DirectedPolymer.referenceWalkCollisionProbability_rpow_summable_iff_of_memLp`](../DirectedPolymer/Frozen/WeightedCollisionSummability/Criterion.lean)

<a id="phases"></a>

## Martingales and disorder phases

[Topic guide](guide/topics/phases.md)

### The phase threshold

- [Definition 3.4 · Critical inverse temperature for weak disorder](guide/results/DirectedPolymer.criticalInverseTemperature.md)  
  `import DirectedPolymer.CriticalInverseTemperature`  
  [`DirectedPolymer.criticalInverseTemperature`](../DirectedPolymer/CriticalInverseTemperature/Definition.lean)

- [Theorem 3.5 · Monotonicity of truncated means in inverse temperature](guide/results/DirectedPolymer.lintegral_min_normalizedPointToPlanePartitionFunction_le_of_inverseTemperature_le.md)  
  `import DirectedPolymer.CriticalInverseTemperature`  
  [`DirectedPolymer.lintegral_min_normalizedPointToPlanePartitionFunction_le_of_inverseTemperature_le`](../DirectedPolymer/Frozen/CriticalInverseTemperature/A1.lean)

- [Theorem 3.6 · Truncated mean criterion for strong disorder](guide/results/DirectedPolymer.strongDisorder_iff_tendsto_lintegral_min_one_zero.md)  
  `import DirectedPolymer.CriticalInverseTemperature`  
  [`DirectedPolymer.strongDisorder_iff_tendsto_lintegral_min_one_zero`](../DirectedPolymer/Frozen/CriticalInverseTemperature/A2.lean)

- [Theorem 3.7 · Reduction of both disorder phases to the origin in the product environment](guide/results/DirectedPolymer.disorderPhases_iff_canonical.md)  
  `import DirectedPolymer.CriticalInverseTemperature`  
  [`DirectedPolymer.disorderPhases_iff_canonical`](../DirectedPolymer/Frozen/CriticalInverseTemperature/B1.lean)

- [Theorem 3.8 · Weak disorder at zero inverse temperature](guide/results/DirectedPolymer.weakDisorder_zero.md)  
  `import DirectedPolymer.CriticalInverseTemperature`  
  [`DirectedPolymer.weakDisorder_zero`](../DirectedPolymer/Frozen/CriticalInverseTemperature/B2.lean)

- [Theorem 3.9 · Weak disorder at lower inverse temperatures](guide/results/DirectedPolymer.weakDisorder_of_inverseTemperature_le.md)  
  `import DirectedPolymer.CriticalInverseTemperature`  
  [`DirectedPolymer.weakDisorder_of_inverseTemperature_le`](../DirectedPolymer/Frozen/CriticalInverseTemperature/B3.lean)

- [Theorem 3.10 · Strong disorder at higher inverse temperatures](guide/results/DirectedPolymer.strongDisorder_of_inverseTemperature_le.md)  
  `import DirectedPolymer.CriticalInverseTemperature`  
  [`DirectedPolymer.strongDisorder_of_inverseTemperature_le`](../DirectedPolymer/Frozen/CriticalInverseTemperature/B4.lean)

- [Theorem 3.3 · Weak disorder below the critical point](guide/results/DirectedPolymer.weakDisorder_of_lt_criticalInverseTemperature.md)  
  `import DirectedPolymer.CriticalInverseTemperature`  
  [`DirectedPolymer.weakDisorder_of_lt_criticalInverseTemperature`](../DirectedPolymer/Frozen/CriticalInverseTemperature/B5.lean)

- [Theorem 3.11 · Strong disorder above the critical point](guide/results/DirectedPolymer.strongDisorder_of_criticalInverseTemperature_lt.md)  
  `import DirectedPolymer.CriticalInverseTemperature`  
  [`DirectedPolymer.strongDisorder_of_criticalInverseTemperature_lt`](../DirectedPolymer/Frozen/CriticalInverseTemperature/B6.lean)

### Translations of the field

- [Definition 3.12 · Space and time shifts of the environment](guide/results/DirectedPolymer.environmentShift.md)  
  `import DirectedPolymer.DisorderPhases`  
  [`DirectedPolymer.environmentShift`](../DirectedPolymer/RandomEnvironment/EnvironmentShift.lean)

- [Definition 3.1 · Weak disorder](guide/results/DirectedPolymer.WeakDisorder.md)  
  `import DirectedPolymer.DisorderPhases`  
  [`DirectedPolymer.WeakDisorder`](../DirectedPolymer/RandomEnvironment/WeakDisorder.lean)

- [Definition 3.13 · Strong disorder](guide/results/DirectedPolymer.StrongDisorder.md)  
  `import DirectedPolymer.DisorderPhases`  
  [`DirectedPolymer.StrongDisorder`](../DirectedPolymer/RandomEnvironment/StrongDisorder.lean)

- [Theorem 3.14 · Composition of environment shifts](guide/results/DirectedPolymer.environmentShift_zero_and_comp.md)  
  `import DirectedPolymer.DisorderPhases`  
  [`DirectedPolymer.environmentShift_zero_and_comp`](../DirectedPolymer/Frozen/DisorderPhases/EnvironmentShiftLaws.lean)

- [Theorem 3.15 · Translation of partition functions](guide/results/DirectedPolymer.partitionFunctions_environmentShift.md)  
  `import DirectedPolymer.DisorderPhases`  
  [`DirectedPolymer.partitionFunctions_environmentShift`](../DirectedPolymer/Frozen/DisorderPhases/PartitionFunctionsEnvironmentShift.lean)

- [Theorem 3.16 · Translation of normalized partition functions](guide/results/DirectedPolymer.normalizedPartitionFunctions_environmentShift.md)  
  `import DirectedPolymer.DisorderPhases`  
  [`DirectedPolymer.normalizedPartitionFunctions_environmentShift`](../DirectedPolymer/Frozen/DisorderPhases/NormalizedPartitionFunctionsEnvironmentShift.lean)

- [Theorem 3.17 · Shift invariance of the disorder law](guide/results/DirectedPolymer.environmentShift_preserves_iid_law.md)  
  `import DirectedPolymer.DisorderPhases`  
  [`DirectedPolymer.environmentShift_preserves_iid_law`](../DirectedPolymer/Frozen/DisorderPhases/EnvironmentShiftPreservesIidLaw.lean)

### Identifying the phase

- [Theorem 3.18 · Disorder phases from the lower limit of the normalized partition function](guide/results/DirectedPolymer.disorderPhases_iff_lowerLimit.md)  
  `import DirectedPolymer.DisorderPhases`  
  [`DirectedPolymer.disorderPhases_iff_lowerLimit`](../DirectedPolymer/Frozen/DisorderPhases/DisorderPhasesLowerLimit.lean)

- [Theorem 3.19 · Zero-one law for weak disorder](guide/results/DirectedPolymer.disorder_zero_one_law.md)  
  `import DirectedPolymer.DisorderPhases`  
  [`DirectedPolymer.disorder_zero_one_law`](../DirectedPolymer/Frozen/DisorderPhases/DisorderZeroOneLaw.lean)

- [Theorem 3.2 · Uniform integrability criterion for weak disorder](guide/results/DirectedPolymer.disorderPhases_iff_uniformIntegrable.md)  
  `import DirectedPolymer.DisorderPhases`  
  [`DirectedPolymer.disorderPhases_iff_uniformIntegrable`](../DirectedPolymer/Frozen/DisorderPhases/DisorderPhasesUniformIntegrability.lean)

- [Theorem 3.20 · Invariance of the phase under shifts](guide/results/DirectedPolymer.disorderPhases_environmentShift.md)  
  `import DirectedPolymer.DisorderPhases`  
  [`DirectedPolymer.disorderPhases_environmentShift`](../DirectedPolymer/Frozen/DisorderPhases/DisorderPhasesEnvironmentShift.lean)

### The martingale limit

- [Definition 3.21 · Lower limit of the normalized partition functions](guide/results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit.md)  
  `import DirectedPolymer.MartingaleLimits`  
  [`DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit`](../DirectedPolymer/RandomEnvironment/NormalizedPointToPlanePartitionFunctionLowerLimit.lean)

- [Theorem 3.22 · Almost sure convergence of the normalized partition function](guide/results/DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit.md)  
  `import DirectedPolymer.MartingaleLimits`  
  [`DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit`](../DirectedPolymer/Frozen/MartingaleLimits/AlmostSureConvergence.lean)

- [Theorem 3.23 · Uniform integrability and preservation of the mean](guide/results/DirectedPolymer.normalizedPointToPlanePartitionFunction_uniformIntegrable_iff.md)  
  `import DirectedPolymer.MartingaleLimits`  
  [`DirectedPolymer.normalizedPointToPlanePartitionFunction_uniformIntegrable_iff`](../DirectedPolymer/Frozen/MartingaleLimits/UniformIntegrability.lean)

- [Theorem 3.24 · Convergence of fractional moments of the normalized partition function](guide/results/DirectedPolymer.normalizedPointToPlanePartitionFunction_fractional_moments_tendsto.md)  
  `import DirectedPolymer.MartingaleLimits`  
  [`DirectedPolymer.normalizedPointToPlanePartitionFunction_fractional_moments_tendsto`](../DirectedPolymer/Frozen/MartingaleLimits/FractionalMoments.lean)

- [Theorem 3.25 · Maximal and fractional moments in strong disorder](guide/results/DirectedPolymer.normalizedPointToPlanePartitionFunction_strong_disorder_consequences.md)  
  `import DirectedPolymer.MartingaleLimits`  
  [`DirectedPolymer.normalizedPointToPlanePartitionFunction_strong_disorder_consequences`](../DirectedPolymer/Frozen/MartingaleLimits/StrongDisorderConsequences.lean)

<a id="moments"></a>

## Second moments and convergence

[Topic guide](guide/topics/second-moments.md)

### Two walks in one environment

- [Definition 4.4 · Collision count at positive times](guide/results/DirectedPolymer.pathCollisionLocalTime.md)  
  `import DirectedPolymer.CollisionSecondMoments`  
  [`DirectedPolymer.pathCollisionLocalTime`](../DirectedPolymer/ReferenceWalk/PathCollisionLocalTime.lean)

- [Definition 4.5 · Meeting probability at a fixed time](guide/results/DirectedPolymer.referenceWalkCollisionProbability.md)  
  `import DirectedPolymer.CollisionSecondMoments`  
  [`DirectedPolymer.referenceWalkCollisionProbability`](../DirectedPolymer/ReferenceWalk/CollisionProbability.lean)

- [Definition 4.6 · Collision Green function](guide/results/DirectedPolymer.referenceWalkCollisionGreenFunction.md)  
  `import DirectedPolymer.CollisionSecondMoments`  
  [`DirectedPolymer.referenceWalkCollisionGreenFunction`](../DirectedPolymer/ReferenceWalk/CollisionGreenFunction.lean)

- [Definition 4.7 · Variance of a normalized site weight](guide/results/DirectedPolymer.normalizedDisorderWeightVariance.md)  
  `import DirectedPolymer.CollisionSecondMoments`  
  [`DirectedPolymer.normalizedDisorderWeightVariance`](../DirectedPolymer/RandomEnvironment/NormalizedDisorderWeightVariance.lean)

- [Theorem 4.8 · Meeting probability from transition probabilities](guide/results/DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.md)  
  `import DirectedPolymer.CollisionSecondMoments`  
  [`DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq`](../DirectedPolymer/Frozen/CollisionSecondMoments/CollisionProbabilityIdentity.lean)

- [Theorem 4.9 · Finiteness of the variance of a normalized site weight](guide/results/DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance.md)  
  `import DirectedPolymer.CollisionSecondMoments`  
  [`DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance`](../DirectedPolymer/Frozen/CollisionSecondMoments/NormalizedDisorderWeightVariance.lean)

- [Theorem 4.10 · Second moment from the collision count](guide/results/DirectedPolymer.normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment.md)  
  `import DirectedPolymer.CollisionSecondMoments`  
  [`DirectedPolymer.normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment`](../DirectedPolymer/Frozen/CollisionSecondMoments/PartitionFunctionSecondMoment.lean)

- [Theorem 4.11 · Geometric bound on exponential moments of the collision count](guide/results/DirectedPolymer.referenceWalk_collision_moment_le_of_variance_mul_green_lt_one.md)  
  `import DirectedPolymer.CollisionSecondMoments`  
  [`DirectedPolymer.referenceWalk_collision_moment_le_of_variance_mul_green_lt_one`](../DirectedPolymer/Frozen/CollisionSecondMoments/UniformCollisionMomentBound.lean)

### The criterion and its consequences

- [Theorem 4.13 · Weak disorder under the second-moment condition](guide/results/DirectedPolymer.normalizedPointToPlane_second_moment_bound_and_weakDisorder.md)  
  `import DirectedPolymer.CollisionSecondMoments`  
  [`DirectedPolymer.normalizedPointToPlane_second_moment_bound_and_weakDisorder`](../DirectedPolymer/Frozen/CollisionSecondMoments/SecondMomentWeakDisorderCriterion.lean)

### Convergence and its rate

- [Theorem 4.2 · Bounded second moments and convergence in L²](guide/results/DirectedPolymer.normalizedPointToPlanePartitionFunction_bounded_second_moments_iff_tendsto_L2.md)  
  `import DirectedPolymer.L2AndConcentration`  
  [`DirectedPolymer.normalizedPointToPlanePartitionFunction_bounded_second_moments_iff_tendsto_L2`](../DirectedPolymer/Frozen/L2AndConcentration/BoundedMoments.lean)

- [Theorem 4.18 · Mean squared error from the second moment of the limit](guide/results/DirectedPolymer.normalizedPointToPlanePartitionFunction_limit_second_moment_and_mean_square_error.md)  
  `import DirectedPolymer.L2AndConcentration`  
  [`DirectedPolymer.normalizedPointToPlanePartitionFunction_limit_second_moment_and_mean_square_error`](../DirectedPolymer/Frozen/L2AndConcentration/LimitError.lean)

- [Theorem 4.19 · L² convergence under the second-moment condition](guide/results/DirectedPolymer.normalizedPointToPlanePartitionFunction_tendsto_L2_of_variance_mul_green_lt_one.md)  
  `import DirectedPolymer.L2AndConcentration`  
  [`DirectedPolymer.normalizedPointToPlanePartitionFunction_tendsto_L2_of_variance_mul_green_lt_one`](../DirectedPolymer/Frozen/L2AndConcentration/CollisionCriterion.lean)

### Concentration of the log partition function

- [Theorem 4.23 · Centered log partition function under normalization](guide/results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_eq_normalized.md)  
  `import DirectedPolymer.L2AndConcentration`  
  [`DirectedPolymer.log_pointToPlanePartitionFunction_centered_eq_normalized`](../DirectedPolymer/Frozen/L2AndConcentration/CenteredLogarithms.lean)

- [Theorem 4.24 · Exponential moment bound near zero for the centered log partition function](guide/results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le.md)  
  `import DirectedPolymer.L2AndConcentration`  
  [`DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le`](../DirectedPolymer/Frozen/L2AndConcentration/ExponentialMoment.lean)

- [Theorem 4.25 · Two-sided deviations of the log partition function](guide/results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_tail_le.md)  
  `import DirectedPolymer.L2AndConcentration`  
  [`DirectedPolymer.log_pointToPlanePartitionFunction_centered_tail_le`](../DirectedPolymer/Frozen/L2AndConcentration/Tail.lean)

- [Theorem 4.26 · Expected maximum of absolute centered log partition functions](guide/results/DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le.md)  
  `import DirectedPolymer.L2AndConcentration`  
  [`DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le`](../DirectedPolymer/Frozen/L2AndConcentration/FiniteMaximum.lean)

### Convergence and its rate

- [Theorem 4.20 · Tail of a defective renewal measure](guide/results/DirectedPolymer.tendsto_renewalMassFunction_tail_div_gap_tail.md)  
  `import DirectedPolymer.MeanSquareConvergenceRate`  
  [`DirectedPolymer.tendsto_renewalMassFunction_tail_div_gap_tail`](../DirectedPolymer/Frozen/MeanSquareConvergenceRate/Renewal.lean)

- [Theorem 4.21 · Asymptotic ratio of the mean squared error to the tail sum of collision probabilities](guide/results/DirectedPolymer.normalizedPointToPlane_tendsto_mean_square_error_div_collision_tail.md)  
  `import DirectedPolymer.MeanSquareConvergenceRate`  
  [`DirectedPolymer.normalizedPointToPlane_tendsto_mean_square_error_div_collision_tail`](../DirectedPolymer/Frozen/MeanSquareConvergenceRate/Ratio.lean)

- [Theorem 4.22 · Two-sided power bounds for the mean squared error](guide/results/DirectedPolymer.normalizedPointToPlane_mean_square_error_two_sided_of_memLp.md)  
  `import DirectedPolymer.MeanSquareConvergenceRate`  
  [`DirectedPolymer.normalizedPointToPlane_mean_square_error_two_sided_of_memLp`](../DirectedPolymer/Frozen/MeanSquareConvergenceRate/Bounds.lean)

### Predicting the next endpoint

- [Definition 4.27 · Predictive endpoint distribution](guide/results/DirectedPolymer.predictiveEndpointProbability.md)  
  `import DirectedPolymer.PredictiveOverlapAndSecondMoments`  
  [`DirectedPolymer.predictiveEndpointProbability`](../DirectedPolymer/PredictiveOverlapAndSecondMoments/PredictiveEndpointProbability.lean)

- [Definition 4.28 · Predictive endpoint overlap](guide/results/DirectedPolymer.predictiveEndpointOverlap.md)  
  `import DirectedPolymer.PredictiveOverlapAndSecondMoments`  
  [`DirectedPolymer.predictiveEndpointOverlap`](../DirectedPolymer/PredictiveOverlapAndSecondMoments/PredictiveEndpointOverlap.lean)

- [Theorem 4.31 · Bounds on the first two moments of minus the logarithm of a weighted mean](guide/results/DirectedPolymer.weightedMean_log_expectation_and_second_moment_le.md)  
  `import DirectedPolymer.PredictiveOverlapAndSecondMoments`  
  [`DirectedPolymer.weightedMean_log_expectation_and_second_moment_le`](../DirectedPolymer/Frozen/PredictiveOverlapAndSecondMoments/A1.lean)

- [Theorem 4.32 · Lower bound on minus the expected logarithm of a weighted mean](guide/results/DirectedPolymer.weightedMean_neg_log_expectation_ge.md)  
  `import DirectedPolymer.PredictiveOverlapAndSecondMoments`  
  [`DirectedPolymer.weightedMean_neg_log_expectation_ge`](../DirectedPolymer/Frozen/PredictiveOverlapAndSecondMoments/A2.lean)

- [Theorem 4.29 · Normalization of the predictive endpoint distribution](guide/results/DirectedPolymer.predictiveEndpointProbability_normalization_and_overlap_bounds.md)  
  `import DirectedPolymer.PredictiveOverlapAndSecondMoments`  
  [`DirectedPolymer.predictiveEndpointProbability_normalization_and_overlap_bounds`](../DirectedPolymer/Frozen/PredictiveOverlapAndSecondMoments/A3.lean)

- [Theorem 4.30 · Partition function ratio after adding one layer](guide/results/DirectedPolymer.normalizedPointToPlane_ratio_eq_predictive_weighted_mean.md)  
  `import DirectedPolymer.PredictiveOverlapAndSecondMoments`  
  [`DirectedPolymer.normalizedPointToPlane_ratio_eq_predictive_weighted_mean`](../DirectedPolymer/Frozen/PredictiveOverlapAndSecondMoments/A4.lean)

- [Theorem 4.33 · Finite-volume free energy and predictive overlap](guide/results/DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds.md)  
  `import DirectedPolymer.PredictiveOverlapAndSecondMoments`  
  [`DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds`](../DirectedPolymer/Frozen/PredictiveOverlapAndSecondMoments/A5.lean)

- [Theorem 4.34 · Uniform bounds on free energy via predictive overlap](guide/results/DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc.md)  
  `import DirectedPolymer.PredictiveOverlapAndSecondMoments`  
  [`DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc`](../DirectedPolymer/Frozen/PredictiveOverlapAndSecondMoments/A6.lean)

### The criterion and its consequences

- [Theorem 4.14 · Collision criterion for convergence in L²](guide/results/DirectedPolymer.normalizedPointToPlane_tendsto_L2_iff_variance_mul_green_lt_one.md)  
  `import DirectedPolymer.PredictiveOverlapAndSecondMoments`  
  [`DirectedPolymer.normalizedPointToPlane_tendsto_L2_iff_variance_mul_green_lt_one`](../DirectedPolymer/Frozen/PredictiveOverlapAndSecondMoments/B1.lean)

- [Theorem 4.15 · Second moment of the limit in the L² regime](guide/results/DirectedPolymer.normalizedPointToPlane_limit_second_moment_of_variance_mul_green_lt_one.md)  
  `import DirectedPolymer.PredictiveOverlapAndSecondMoments`  
  [`DirectedPolymer.normalizedPointToPlane_limit_second_moment_of_variance_mul_green_lt_one`](../DirectedPolymer/Frozen/PredictiveOverlapAndSecondMoments/B2.lean)

- [Theorem 4.16 · Infinite second moment of the limit outside the L² regime in weak disorder](guide/results/DirectedPolymer.normalizedPointToPlane_limit_second_moment_eq_top_of_weakDisorder.md)  
  `import DirectedPolymer.PredictiveOverlapAndSecondMoments`  
  [`DirectedPolymer.normalizedPointToPlane_limit_second_moment_eq_top_of_weakDisorder`](../DirectedPolymer/Frozen/PredictiveOverlapAndSecondMoments/B3.lean)

- [Theorem 4.17 · Supremum of the mean squared deviation of Wₙ from one](guide/results/DirectedPolymer.normalizedPointToPlane_iSup_mean_square_deviation_from_one.md)  
  `import DirectedPolymer.PredictiveOverlapAndSecondMoments`  
  [`DirectedPolymer.normalizedPointToPlane_iSup_mean_square_deviation_from_one`](../DirectedPolymer/Frozen/PredictiveOverlapAndSecondMoments/B4.lean)

- [Theorem 4.3 · Uniform second-moment bounds at small inverse temperature](guide/results/DirectedPolymer.normalizedPointToPlane_uniform_small_beta_and_weakDisorder.md)  
  `import DirectedPolymer.PredictiveOverlapAndSecondMoments`  
  [`DirectedPolymer.normalizedPointToPlane_uniform_small_beta_and_weakDisorder`](../DirectedPolymer/Frozen/PredictiveOverlapAndSecondMoments/B5.lean)

### Two walks in one environment

- [Theorem 4.12 · Exact limit of the collision generating function](guide/results/DirectedPolymer.referenceWalk_collision_moment_monotone_and_iSup.md)  
  `import DirectedPolymer.SharpSecondMoments`  
  [`DirectedPolymer.referenceWalk_collision_moment_monotone_and_iSup`](../DirectedPolymer/Frozen/SharpSecondMoments/Walk.lean)

### The criterion and its consequences

- [Theorem 4.1 · Sharp second-moment criterion](guide/results/DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.md)  
  `import DirectedPolymer.SharpSecondMoments`  
  [`DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion`](../DirectedPolymer/Frozen/SharpSecondMoments/Polymer.lean)

<a id="free-energy"></a>

## Free energy and critical points

[Topic guide](guide/topics/free-energy.md)

### Independent exponential tilts

- [Definition 5.4 · Density for a finite exponential tilt](guide/results/DirectedPolymer.finiteEnvironmentTiltDensity.md)  
  `import DirectedPolymer.EnvironmentTilts`  
  [`DirectedPolymer.finiteEnvironmentTiltDensity`](../DirectedPolymer/RandomEnvironment/FiniteEnvironmentTiltDensity.lean)

- [Theorem 5.5 · Mean of the product density for exponential tilting](guide/results/DirectedPolymer.integrable_finiteEnvironmentTiltDensity_and_integral_eq_one.md)  
  `import DirectedPolymer.EnvironmentTilts`  
  [`DirectedPolymer.integrable_finiteEnvironmentTiltDensity_and_integral_eq_one`](../DirectedPolymer/Frozen/EnvironmentTilts/DensityNormalization.lean)

- [Theorem 5.6 · Probability measure under a finite exponential tilt](guide/results/DirectedPolymer.finite_environment_tilt_eq_withDensity_and_isProbabilityMeasure.md)  
  `import DirectedPolymer.EnvironmentTilts`  
  [`DirectedPolymer.finite_environment_tilt_eq_withDensity_and_isProbabilityMeasure`](../DirectedPolymer/Frozen/EnvironmentTilts/TiltedMeasure.lean)

- [Theorem 5.7 · Independence and one-site laws after tilting](guide/results/DirectedPolymer.iIndepFun_and_identDistrib_finite_environment_tilt.md)  
  `import DirectedPolymer.EnvironmentTilts`  
  [`DirectedPolymer.iIndepFun_and_identDistrib_finite_environment_tilt`](../DirectedPolymer/Frozen/EnvironmentTilts/CoordinateLaws.lean)

- [Theorem 5.8 · Moments of the product density for exponential tilting](guide/results/DirectedPolymer.integrable_finiteEnvironmentTiltDensity_rpow_and_integral_eq.md)  
  `import DirectedPolymer.EnvironmentTilts`  
  [`DirectedPolymer.integrable_finiteEnvironmentTiltDensity_rpow_and_integral_eq`](../DirectedPolymer/Frozen/EnvironmentTilts/DensityMoments.lean)

- [Theorem 5.9 · Exponential bound on the cost of small tilts](guide/results/DirectedPolymer.exists_uniform_finite_environment_tilt_cost_bound.md)  
  `import DirectedPolymer.EnvironmentTilts`  
  [`DirectedPolymer.exists_uniform_finite_environment_tilt_cost_bound`](../DirectedPolymer/Frozen/EnvironmentTilts/QuadraticCost.lean)

- [Theorem 5.10 · Bounding a fractional moment under the original law by a change of measure](guide/results/DirectedPolymer.integrable_rpow_and_integral_rpow_le_finite_environment_tilt.md)  
  `import DirectedPolymer.EnvironmentTilts`  
  [`DirectedPolymer.integrable_rpow_and_integral_rpow_le_finite_environment_tilt`](../DirectedPolymer/Frozen/EnvironmentTilts/FractionalMomentBound.lean)

### Visits and interval overlap

- [Definition 5.11 · Polymer visit probability](guide/results/DirectedPolymer.polymerVisitProbability.md)  
  `import DirectedPolymer.FiniteVolume.Overlaps`  
  [`DirectedPolymer.polymerVisitProbability`](../DirectedPolymer/FiniteVolume/PolymerVisitProbability.lean)

- [Definition 5.12 · Overlap with a fixed path](guide/results/DirectedPolymer.conditionalOverlap.md)  
  `import DirectedPolymer.FiniteVolume.Overlaps`  
  [`DirectedPolymer.conditionalOverlap`](../DirectedPolymer/FiniteVolume/ConditionalOverlap.lean)

- [Definition 5.13 · Expected overlap on a time interval](guide/results/DirectedPolymer.expectedIntervalOverlap.md)  
  `import DirectedPolymer.FiniteVolume.Overlaps`  
  [`DirectedPolymer.expectedIntervalOverlap`](../DirectedPolymer/FiniteVolume/ExpectedIntervalOverlap.lean)

- [Theorem 5.14 · Normalization of visit probabilities](guide/results/DirectedPolymer.polymerVisitProbability_normalization_and_bounds.md)  
  `import DirectedPolymer.FiniteVolume.Overlaps`  
  [`DirectedPolymer.polymerVisitProbability_normalization_and_bounds`](../DirectedPolymer/Frozen/GibbsOverlap/VisitProbability.lean)

- [Theorem 5.15 · Visit probability from two partition functions](guide/results/DirectedPolymer.polymerVisitProbability_eq_partition_function_ratio.md)  
  `import DirectedPolymer.FiniteVolume.Overlaps`  
  [`DirectedPolymer.polymerVisitProbability_eq_partition_function_ratio`](../DirectedPolymer/Frozen/GibbsOverlap/VisitPartitionRatio.lean)

- [Theorem 5.16 · Bounds on conditional and expected interval overlap](guide/results/DirectedPolymer.conditionalOverlap_and_expectedIntervalOverlap_bounds.md)  
  `import DirectedPolymer.FiniteVolume.Overlaps`  
  [`DirectedPolymer.conditionalOverlap_and_expectedIntervalOverlap_bounds`](../DirectedPolymer/Frozen/GibbsOverlap/OverlapBounds.lean)

- [Theorem 5.17 · Conditional overlap as an expected fraction of meetings](guide/results/DirectedPolymer.conditionalOverlap_eq_polymer_expectation_of_path_overlap.md)  
  `import DirectedPolymer.FiniteVolume.Overlaps`  
  [`DirectedPolymer.conditionalOverlap_eq_polymer_expectation_of_path_overlap`](../DirectedPolymer/Frozen/GibbsOverlap/ConditionalExpectation.lean)

- [Theorem 5.18 · Averaging the conditional overlap](guide/results/DirectedPolymer.tsum_polymerMeasure_mul_conditionalOverlap_eq_expectedIntervalOverlap.md)  
  `import DirectedPolymer.FiniteVolume.Overlaps`  
  [`DirectedPolymer.tsum_polymerMeasure_mul_conditionalOverlap_eq_expectedIntervalOverlap`](../DirectedPolymer/Frozen/GibbsOverlap/MeanConditionalOverlap.lean)

- [Theorem 5.19 · Interval overlap of two independent polymer paths](guide/results/DirectedPolymer.expectedIntervalOverlap_eq_two_independent_polymer_paths.md)  
  `import DirectedPolymer.FiniteVolume.Overlaps`  
  [`DirectedPolymer.expectedIntervalOverlap_eq_two_independent_polymer_paths`](../DirectedPolymer/Frozen/GibbsOverlap/TwoPathOverlap.lean)

### Expected logarithms at finite duration

- [Definition 5.20 · Normalized finite-volume free energy](guide/results/DirectedPolymer.normalizedFiniteFreeEnergy.md)  
  `import DirectedPolymer.FreeEnergy`  
  [`DirectedPolymer.normalizedFiniteFreeEnergy`](../DirectedPolymer/FreeEnergy/NormalizedFiniteFreeEnergy.lean)

- [Definition 5.21 · Sum of moments of normalized point-to-point partition functions over endpoints](guide/results/DirectedPolymer.normalizedPointToPointPartitionFunctionMomentSum.md)  
  `import DirectedPolymer.FreeEnergy`  
  [`DirectedPolymer.normalizedPointToPointPartitionFunctionMomentSum`](../DirectedPolymer/FreeEnergy/NormalizedPointToPointPartitionFunctionMomentSum.lean)

- [Theorem 5.22 · Positivity and log integrability of the partition function](guide/results/DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log.md)  
  `import DirectedPolymer.FreeEnergy`  
  [`DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log`](../DirectedPolymer/Frozen/FreeEnergy/LogIntegrability.lean)

- [Theorem 5.23 · Bounds on normalized finite-volume free energy](guide/results/DirectedPolymer.normalizedFiniteFreeEnergy_bounds.md)  
  `import DirectedPolymer.FreeEnergy`  
  [`DirectedPolymer.normalizedFiniteFreeEnergy_bounds`](../DirectedPolymer/Frozen/FreeEnergy/Bounds.lean)

- [Theorem 5.24 · Superadditivity of the expected log partition function](guide/results/DirectedPolymer.expected_log_normalizedPointToPlanePartitionFunction_superadditive.md)  
  `import DirectedPolymer.FreeEnergy`  
  [`DirectedPolymer.expected_log_normalizedPointToPlanePartitionFunction_superadditive`](../DirectedPolymer/Frozen/FreeEnergy/Superadditivity.lean)

- [Theorem 5.25 · Common limit of the expected logarithm of Wₙ per step](guide/results/DirectedPolymer.exists_unique_normalized_free_energy_limit.md)  
  `import DirectedPolymer.FreeEnergy`  
  [`DirectedPolymer.exists_unique_normalized_free_energy_limit`](../DirectedPolymer/Frozen/FreeEnergy/ExpectedLimit.lean)

### Log partition functions and moments of point-to-point partition functions

- [Theorem 5.26 · Deterministic limit of the logarithm of Wₙ per step](guide/results/DirectedPolymer.exists_unique_normalized_free_energy_ae_L1_limit.md)  
  `import DirectedPolymer.FreeEnergy`  
  [`DirectedPolymer.exists_unique_normalized_free_energy_ae_L1_limit`](../DirectedPolymer/Frozen/FreeEnergy/AlmostSureL1Limit.lean)

- [Theorem 5.27 · Negative normalized free energy from fractional moments of point-to-point partition functions](guide/results/DirectedPolymer.normalized_free_energy_neg_of_endpoint_fractional_moment_sum_lt_one.md)  
  `import DirectedPolymer.FreeEnergy`  
  [`DirectedPolymer.normalized_free_energy_neg_of_endpoint_fractional_moment_sum_lt_one`](../DirectedPolymer/Frozen/FreeEnergy/EndpointFractionalMomentCriterion.lean)

### Normalized limiting free energy

- [Definition 5.1 · Normalized limiting free energy](guide/results/DirectedPolymer.normalizedFreeEnergy.md)  
  `import DirectedPolymer.FreeEnergy.Limits`  
  [`DirectedPolymer.normalizedFreeEnergy`](../DirectedPolymer/FreeEnergy/NormalizedFreeEnergy.lean)

- [Theorem 5.28 · Limit, supremum and bounds for normalized free energy](guide/results/DirectedPolymer.normalizedFreeEnergy_characterization.md)  
  `import DirectedPolymer.FreeEnergy.Limits`  
  [`DirectedPolymer.normalizedFreeEnergy_characterization`](../DirectedPolymer/Frozen/FreeEnergyLimits/Characterization.lean)

- [Theorem 5.29 · Finite-volume free energy independent of starting site and probability space](guide/results/DirectedPolymer.normalizedFiniteFreeEnergy_eq_of_iid_laws.md)  
  `import DirectedPolymer.FreeEnergy.Limits`  
  [`DirectedPolymer.normalizedFiniteFreeEnergy_eq_of_iid_laws`](../DirectedPolymer/Frozen/FreeEnergyLimits/RealizationInvariance.lean)

- [Theorem 5.30 · Almost sure and mean convergence to normalized free energy](guide/results/DirectedPolymer.normalizedFreeEnergy_ae_L1_limit.md)  
  `import DirectedPolymer.FreeEnergy.Limits`  
  [`DirectedPolymer.normalizedFreeEnergy_ae_L1_limit`](../DirectedPolymer/Frozen/FreeEnergyLimits/AlmostSureL1Limit.lean)

- [Theorem 5.31 · Free energy at inverse temperature zero](guide/results/DirectedPolymer.normalizedFreeEnergy_zero.md)  
  `import DirectedPolymer.FreeEnergy.Limits`  
  [`DirectedPolymer.normalizedFreeEnergy_zero`](../DirectedPolymer/Frozen/FreeEnergyLimits/Zero.lean)

- [Theorem 5.32 · Monotonicity of normalized free energy](guide/results/DirectedPolymer.normalizedFreeEnergy_le_of_temperature_le.md)  
  `import DirectedPolymer.FreeEnergy.Limits`  
  [`DirectedPolymer.normalizedFreeEnergy_le_of_temperature_le`](../DirectedPolymer/Frozen/FreeEnergyLimits/TemperatureMonotonicity.lean)

- [Theorem 5.33 · Limit of the unnormalized free energy](guide/results/DirectedPolymer.original_expected_log_partition_function_tendsto.md)  
  `import DirectedPolymer.FreeEnergy.Limits`  
  [`DirectedPolymer.original_expected_log_partition_function_tendsto`](../DirectedPolymer/Frozen/FreeEnergyLimits/OriginalExpectedLimit.lean)

### The second-moment threshold

- [Definition 5.34 · Critical inverse temperature for bounded second moments](guide/results/DirectedPolymer.l2CriticalInverseTemperature.md)  
  `import DirectedPolymer.FreeEnergyAndL2`  
  [`DirectedPolymer.l2CriticalInverseTemperature`](../DirectedPolymer/FreeEnergyAndL2/Definition.lean)

### Convexity and the critical point

- [Theorem 5.35 · Convexity of finite-volume free energy before normalization](guide/results/DirectedPolymer.finiteFreeEnergy_convex.md)  
  `import DirectedPolymer.FreeEnergyAndL2`  
  [`DirectedPolymer.finiteFreeEnergy_convex`](../DirectedPolymer/Frozen/FreeEnergyAndL2/A1.lean)

- [Theorem 5.36 · Convexity of limiting free energy before normalization](guide/results/DirectedPolymer.freeEnergy_convex.md)  
  `import DirectedPolymer.FreeEnergyAndL2`  
  [`DirectedPolymer.freeEnergy_convex`](../DirectedPolymer/Frozen/FreeEnergyAndL2/A2.lean)

- [Theorem 5.37 · Variation of finite-volume normalized free energy](guide/results/DirectedPolymer.normalizedFiniteFreeEnergy_sub_bounds.md)  
  `import DirectedPolymer.FreeEnergyAndL2`  
  [`DirectedPolymer.normalizedFiniteFreeEnergy_sub_bounds`](../DirectedPolymer/Frozen/FreeEnergyAndL2/A3.lean)

- [Theorem 5.38 · Variation of limiting normalized free energy](guide/results/DirectedPolymer.normalizedFreeEnergy_sub_bounds.md)  
  `import DirectedPolymer.FreeEnergyAndL2`  
  [`DirectedPolymer.normalizedFreeEnergy_sub_bounds`](../DirectedPolymer/Frozen/FreeEnergyAndL2/A4.lean)

- [Theorem 5.39 · Continuity and uniform convergence of free energies](guide/results/DirectedPolymer.freeEnergy_continuous_and_tendstoUniformly.md)  
  `import DirectedPolymer.FreeEnergyAndL2`  
  [`DirectedPolymer.freeEnergy_continuous_and_tendstoUniformly`](../DirectedPolymer/Frozen/FreeEnergyAndL2/A5.lean)

- [Theorem 5.2 · Zero normalized free energy up to the critical point](guide/results/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature.md)  
  `import DirectedPolymer.FreeEnergyAndL2`  
  [`DirectedPolymer.normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature`](../DirectedPolymer/Frozen/FreeEnergyAndL2/A6.lean)

### Comparing the two critical inverse temperatures

- [Theorem 5.40 · Monotonicity of the variance of a normalized weight](guide/results/DirectedPolymer.normalizedDisorderWeightVariance_mono_and_strictMono_of_finite.md)  
  `import DirectedPolymer.FreeEnergyAndL2`  
  [`DirectedPolymer.normalizedDisorderWeightVariance_mono_and_strictMono_of_finite`](../DirectedPolymer/Frozen/FreeEnergyAndL2/B1.lean)

- [Theorem 5.41 · Strict collision bound below the second-moment threshold](guide/results/DirectedPolymer.variance_mul_collisionGreenFunction_lt_one_of_lt_l2CriticalInverseTemperature.md)  
  `import DirectedPolymer.FreeEnergyAndL2`  
  [`DirectedPolymer.variance_mul_collisionGreenFunction_lt_one_of_lt_l2CriticalInverseTemperature`](../DirectedPolymer/Frozen/FreeEnergyAndL2/B2.lean)

- [Theorem 5.42 · Reverse collision bound above the second-moment threshold](guide/results/DirectedPolymer.one_lt_variance_mul_collisionGreenFunction_of_l2CriticalInverseTemperature_lt.md)  
  `import DirectedPolymer.FreeEnergyAndL2`  
  [`DirectedPolymer.one_lt_variance_mul_collisionGreenFunction_of_l2CriticalInverseTemperature_lt`](../DirectedPolymer/Frozen/FreeEnergyAndL2/B3.lean)

- [Theorem 5.43 · Second-moment threshold via uniform moment bounds](guide/results/DirectedPolymer.l2CriticalInverseTemperature_eq_sSup_of_bounded_second_moments.md)  
  `import DirectedPolymer.FreeEnergyAndL2`  
  [`DirectedPolymer.l2CriticalInverseTemperature_eq_sSup_of_bounded_second_moments`](../DirectedPolymer/Frozen/FreeEnergyAndL2/B4.lean)

- [Theorem 5.44 · The second-moment threshold is at most the weak-disorder threshold](guide/results/DirectedPolymer.l2CriticalInverseTemperature_le_criticalInverseTemperature.md)  
  `import DirectedPolymer.FreeEnergyAndL2`  
  [`DirectedPolymer.l2CriticalInverseTemperature_le_criticalInverseTemperature`](../DirectedPolymer/Frozen/FreeEnergyAndL2/B5.lean)

- [Theorem 5.45 · Positivity criterion for the second-moment threshold](guide/results/DirectedPolymer.l2CriticalInverseTemperature_pos_iff.md)  
  `import DirectedPolymer.FreeEnergyAndL2`  
  [`DirectedPolymer.l2CriticalInverseTemperature_pos_iff`](../DirectedPolymer/Frozen/FreeEnergyAndL2/B6.lean)

- [Theorem 5.46 · Positive thresholds in affine dimension at least three](guide/results/DirectedPolymer.criticalInverseTemperatures_pos_of_three_le_supportAffineDimension.md)  
  `import DirectedPolymer.FreeEnergyAndL2`  
  [`DirectedPolymer.criticalInverseTemperatures_pos_of_three_le_supportAffineDimension`](../DirectedPolymer/Frozen/FreeEnergyAndL2/B7.lean)

- [Theorem 5.3 · Collision bound at the second-moment threshold](guide/results/DirectedPolymer.l2CriticalInverseTemperature_endpoint.md)  
  `import DirectedPolymer.FreeEnergyAndL2`  
  [`DirectedPolymer.l2CriticalInverseTemperature_endpoint`](../DirectedPolymer/Frozen/FreeEnergyAndL2/B8.lean)

<a id="overlap"></a>

## Visits and overlap

[Topic guide](guide/topics/overlap.md)

### Endpoint and predictive overlaps

- [Theorem 6.1 · Predictive and endpoint overlap at successive times](guide/results/DirectedPolymer.predictiveEndpointOverlap_comparison_with_endpointOverlap.md)  
  `import DirectedPolymer.EndpointOverlapAndWeakDisorder`  
  [`DirectedPolymer.predictiveEndpointOverlap_comparison_with_endpointOverlap`](../DirectedPolymer/Frozen/EndpointOverlapAndWeakDisorder/A1.lean)

- [Theorem 6.4 · Almost sure summability of endpoint and predictive overlaps on the event W∞ > 0](guide/results/DirectedPolymer.summable_endpointOverlap_of_positive_partitionFunction_limit_ae.md)  
  `import DirectedPolymer.EndpointOverlapAndWeakDisorder`  
  [`DirectedPolymer.summable_endpointOverlap_of_positive_partitionFunction_limit_ae`](../DirectedPolymer/Frozen/EndpointOverlapAndWeakDisorder/A2.lean)

- [Theorem 6.5 · Strong disorder and almost sure divergence of the endpoint overlap series](guide/results/DirectedPolymer.strongDisorder_iff_not_summable_endpointOverlap.md)  
  `import DirectedPolymer.EndpointOverlapAndWeakDisorder`  
  [`DirectedPolymer.strongDisorder_iff_not_summable_endpointOverlap`](../DirectedPolymer/Frozen/EndpointOverlapAndWeakDisorder/A3.lean)

- [Theorem 6.6 · Cumulative predictive overlap and the negative logarithm of Wₙ](guide/results/DirectedPolymer.neg_log_normalizedPointToPlane_eventually_comparable_to_predictiveEndpointOverlap.md)  
  `import DirectedPolymer.EndpointOverlapAndWeakDisorder`  
  [`DirectedPolymer.neg_log_normalizedPointToPlane_eventually_comparable_to_predictiveEndpointOverlap`](../DirectedPolymer/Frozen/EndpointOverlapAndWeakDisorder/A4.lean)

### Locations of high overlap

- [Definition 6.7 · Polymer bridge between two specified sites](guide/results/DirectedPolymer.pointToPointPolymerMeasure.md)  
  `import DirectedPolymer.LocalizationAndBridges`  
  [`DirectedPolymer.pointToPointPolymerMeasure`](../DirectedPolymer/LocalizationAndBridges/D1.lean)

- [Definition 6.8 · Increments of a path segment](guide/results/DirectedPolymer.pathSegmentIncrements.md)  
  `import DirectedPolymer.LocalizationAndBridges`  
  [`DirectedPolymer.pathSegmentIncrements`](../DirectedPolymer/LocalizationAndBridges/D2.lean)

- [Theorem 6.9 · Maximal overlap for a countable path law](guide/results/DirectedPolymer.expected_overlap_bounds_for_path_law.md)  
  `import DirectedPolymer.LocalizationAndBridges`  
  [`DirectedPolymer.expected_overlap_bounds_for_path_law`](../DirectedPolymer/Frozen/LocalizationAndBridges/L0.lean)

- [Theorem 6.10 · Conditional overlap bound for a fixed path](guide/results/DirectedPolymer.conditionalOverlap_sq_le_expectedIntervalOverlap.md)  
  `import DirectedPolymer.LocalizationAndBridges`  
  [`DirectedPolymer.conditionalOverlap_sq_le_expectedIntervalOverlap`](../DirectedPolymer/Frozen/LocalizationAndBridges/L1.lean)

- [Theorem 6.2 · Existence of a path with at least average overlap](guide/results/DirectedPolymer.exists_mem_support_expectedIntervalOverlap_le_conditionalOverlap.md)  
  `import DirectedPolymer.LocalizationAndBridges`  
  [`DirectedPolymer.exists_mem_support_expectedIntervalOverlap_le_conditionalOverlap`](../DirectedPolymer/Frozen/LocalizationAndBridges/L2.lean)

- [Theorem 6.11 · Expected interval overlap via maximal conditional overlap](guide/results/DirectedPolymer.expectedIntervalOverlap_bounds_by_iSup_conditionalOverlap.md)  
  `import DirectedPolymer.LocalizationAndBridges`  
  [`DirectedPolymer.expectedIntervalOverlap_bounds_by_iSup_conditionalOverlap`](../DirectedPolymer/Frozen/LocalizationAndBridges/L3.lean)

### Conditioning and bridges

- [Theorem 6.12 · Reachable endpoints and positivity of the partition function](guide/results/DirectedPolymer.pointToPointPartitionFunction_pos_iff.md)  
  `import DirectedPolymer.LocalizationAndBridges`  
  [`DirectedPolymer.pointToPointPartitionFunction_pos_iff`](../DirectedPolymer/Frozen/LocalizationAndBridges/B1.lean)

- [Theorem 6.13 · Probability of a path under a polymer bridge](guide/results/DirectedPolymer.pointToPointPolymerMeasure_apply.md)  
  `import DirectedPolymer.LocalizationAndBridges`  
  [`DirectedPolymer.pointToPointPolymerMeasure_apply`](../DirectedPolymer/Frozen/LocalizationAndBridges/B2.lean)

- [Theorem 6.3 · Polymer bridge by conditioning on the endpoint](guide/results/DirectedPolymer.polymerMeasure_filter_endpoint_eq_pointToPointPolymerMeasure.md)  
  `import DirectedPolymer.LocalizationAndBridges`  
  [`DirectedPolymer.polymerMeasure_filter_endpoint_eq_pointToPointPolymerMeasure`](../DirectedPolymer/Frozen/LocalizationAndBridges/B3.lean)

- [Theorem 6.14 · One-time marginal of a polymer bridge](guide/results/DirectedPolymer.pointToPointPolymerMeasure_position.md)  
  `import DirectedPolymer.LocalizationAndBridges`  
  [`DirectedPolymer.pointToPointPolymerMeasure_position`](../DirectedPolymer/Frozen/LocalizationAndBridges/B4.lean)

- [Theorem 6.15 · Two-time marginal of a polymer with a free endpoint](guide/results/DirectedPolymer.polymerMeasure_two_positions.md)  
  `import DirectedPolymer.LocalizationAndBridges`  
  [`DirectedPolymer.polymerMeasure_two_positions`](../DirectedPolymer/Frozen/LocalizationAndBridges/B5.lean)

- [Theorem 6.16 · Conditional independence of three polymer segments](guide/results/DirectedPolymer.polymerMeasure_filter_two_positions.md)  
  `import DirectedPolymer.LocalizationAndBridges`  
  [`DirectedPolymer.polymerMeasure_filter_two_positions`](../DirectedPolymer/Frozen/LocalizationAndBridges/B6.lean)

- [Theorem 6.17 · Conditional independence of three bridge segments](guide/results/DirectedPolymer.pointToPointPolymerMeasure_filter_two_positions.md)  
  `import DirectedPolymer.LocalizationAndBridges`  
  [`DirectedPolymer.pointToPointPolymerMeasure_filter_two_positions`](../DirectedPolymer/Frozen/LocalizationAndBridges/B7.lean)

- [Theorem 6.18 · Bridge law of a segment given the exterior](guide/results/DirectedPolymer.pathSegmentIncrements_given_exterior.md)  
  `import DirectedPolymer.LocalizationAndBridges`  
  [`DirectedPolymer.pathSegmentIncrements_given_exterior`](../DirectedPolymer/Frozen/LocalizationAndBridges/B8.lean)

### Removing a time layer

- [Definition 6.19 · Removal of one time layer](guide/results/DirectedPolymer.weightWithoutTimeLayer.md)  
  `import DirectedPolymer.OverlapAndLayerRemoval`  
  [`DirectedPolymer.weightWithoutTimeLayer`](../DirectedPolymer/OverlapAndLayerRemoval/WeightWithoutTimeLayer.lean)

<a id="bias"></a>

## Changes of measure and coarse graining

[Topic guide](guide/topics/changes-of-measure.md)

### A block argument for negative free energy

- [Theorem 7.4 · Normalized free energy bound from geometric bounds on moments](guide/results/DirectedPolymer.normalizedFreeEnergy_le_of_geometric_moment_bound.md)  
  `import DirectedPolymer.CoarseGraining`  
  [`DirectedPolymer.normalizedFreeEnergy_le_of_geometric_moment_bound`](../DirectedPolymer/Frozen/CoarseGraining/GeometricMomentBound.lean)

- [Theorem 7.5 · Fractional moment iteration over a partition into cells](guide/results/DirectedPolymer.fractional_moment_bound_of_coarse_graining.md)  
  `import DirectedPolymer.CoarseGraining`  
  [`DirectedPolymer.fractional_moment_bound_of_coarse_graining`](../DirectedPolymer/Frozen/CoarseGraining/FractionalMomentBound.lean)

- [Theorem 7.6 · Weighted block criterion for negative normalized free energy](guide/results/DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction.md)  
  `import DirectedPolymer.CoarseGraining`  
  [`DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction`](../DirectedPolymer/Frozen/CoarseGraining/SmallWeightedPartitionFunction.lean)

### Fractional powers and weighting

- [Theorem 7.1 · Fractional power of a finite sum](guide/results/DirectedPolymer.rpow_sum_abs_le_sum_rpow_abs.md)  
  `import DirectedPolymer.FractionalMoments`  
  [`DirectedPolymer.rpow_sum_abs_le_sum_rpow_abs`](../DirectedPolymer/Frozen/FractionalMoments/FinitePowerSum.lean)

- [Theorem 7.7 · Fractional power of a nonnegative infinite sum](guide/results/DirectedPolymer.rpow_tsum_le_tsum_rpow.md)  
  `import DirectedPolymer.FractionalMoments`  
  [`DirectedPolymer.rpow_tsum_le_tsum_rpow`](../DirectedPolymer/Frozen/FractionalMoments/InfinitePowerSum.lean)

- [Theorem 7.8 · Hölder’s inequality with a change of measure](guide/results/DirectedPolymer.integrable_rpow_and_integral_rpow_le_change_of_measure.md)  
  `import DirectedPolymer.FractionalMoments`  
  [`DirectedPolymer.integrable_rpow_and_integral_rpow_le_change_of_measure`](../DirectedPolymer/Frozen/FractionalMoments/WeightedHolder.lean)

- [Theorem 7.9 · Jensen’s inequality for fractional moments](guide/results/DirectedPolymer.integrable_rpow_and_integral_rpow_le.md)  
  `import DirectedPolymer.FractionalMoments`  
  [`DirectedPolymer.integrable_rpow_and_integral_rpow_le`](../DirectedPolymer/Frozen/FractionalMoments/ProbabilityMomentBound.lean)

### Uniform recursive estimates

- [Theorem 7.10 · Uniform bound for a convolution inequality](guide/results/DirectedPolymer.le_div_one_sub_tsum_of_renewal_convolution_inequality.md)  
  `import DirectedPolymer.FractionalMoments`  
  [`DirectedPolymer.le_div_one_sub_tsum_of_renewal_convolution_inequality`](../DirectedPolymer/Frozen/FractionalMoments/UniformConvolutionBound.lean)

- [Theorem 7.11 · Uniform bound for a delayed recursion](guide/results/DirectedPolymer.le_div_one_sub_of_finite_block_recursion.md)  
  `import DirectedPolymer.FractionalMoments`  
  [`DirectedPolymer.le_div_one_sub_of_finite_block_recursion`](../DirectedPolymer/Frozen/FractionalMoments/FiniteBlockBound.lean)

### Short blocks and strict exceedance

- [Theorem 7.12 · Square-root moment bound from a short-block tail](guide/results/DirectedPolymer.exists_small_sqrt_moment_simpleSymmetric_of_logarithmic_short_block_tail.md)  
  `import DirectedPolymer.Frozen.ShortBlockTails.SimpleSymmetricSquareRoot`  
  [`DirectedPolymer.exists_small_sqrt_moment_simpleSymmetric_of_logarithmic_short_block_tail`](../DirectedPolymer/Frozen/ShortBlockTails/SimpleSymmetricSquareRoot.lean)

- [Definition 7.13 · Exceedance event over successive blocks](guide/results/DirectedPolymer.blockPartitionFunctionExceedanceEvent.md)  
  `import DirectedPolymer.RandomEnvironment.BlockPartitionFunctionExceedanceEvent`  
  [`DirectedPolymer.blockPartitionFunctionExceedanceEvent`](../DirectedPolymer/RandomEnvironment/BlockPartitionFunctionExceedanceEvent.lean)

- [Definition 7.14 · Logarithmic short-block tail condition](guide/results/DirectedPolymer.HasLogarithmicShortBlockTail.md)  
  `import DirectedPolymer.RandomEnvironment.HasLogarithmicShortBlockTail`  
  [`DirectedPolymer.HasLogarithmicShortBlockTail`](../DirectedPolymer/RandomEnvironment/HasLogarithmicShortBlockTail.lean)

### Bias by the partition function

- [Definition 7.2 · Size bias by the normalized partition function](guide/results/DirectedPolymer.sizeBiasedDisorderMeasure.md)  
  `import DirectedPolymer.SizeBiasedDisorder`  
  [`DirectedPolymer.sizeBiasedDisorderMeasure`](../DirectedPolymer/RandomEnvironment/SizeBiasedDisorderMeasure.lean)

- [Theorem 7.15 · Event probabilities under size bias](guide/results/DirectedPolymer.sizeBiasedDisorderMeasure_spec.md)  
  `import DirectedPolymer.SizeBiasedDisorder`  
  [`DirectedPolymer.sizeBiasedDisorderMeasure_spec`](../DirectedPolymer/Frozen/SizeBiasedDisorder/Law.lean)

- [Theorem 7.16 · Size bias over an empty interval](guide/results/DirectedPolymer.sizeBiasedDisorderMeasure_self.md)  
  `import DirectedPolymer.SizeBiasedDisorder`  
  [`DirectedPolymer.sizeBiasedDisorderMeasure_self`](../DirectedPolymer/Frozen/SizeBiasedDisorder/ZeroDuration.lean)

- [Theorem 7.17 · Nonnegative integrals under size bias](guide/results/DirectedPolymer.lintegral_sizeBiasedDisorderMeasure.md)  
  `import DirectedPolymer.SizeBiasedDisorder`  
  [`DirectedPolymer.lintegral_sizeBiasedDisorderMeasure`](../DirectedPolymer/Frozen/SizeBiasedDisorder/NonnegativeExpectation.lean)

- [Theorem 7.18 · Integrability under size bias](guide/results/DirectedPolymer.integrable_sizeBiasedDisorderMeasure_iff.md)  
  `import DirectedPolymer.SizeBiasedDisorder`  
  [`DirectedPolymer.integrable_sizeBiasedDisorderMeasure_iff`](../DirectedPolymer/Frozen/SizeBiasedDisorder/Integrability.lean)

- [Theorem 7.19 · Real expectations under size bias](guide/results/DirectedPolymer.integral_sizeBiasedDisorderMeasure.md)  
  `import DirectedPolymer.SizeBiasedDisorder`  
  [`DirectedPolymer.integral_sizeBiasedDisorderMeasure`](../DirectedPolymer/Frozen/SizeBiasedDisorder/Expectation.lean)

- [Theorem 7.20 · Fractional moment of a density via an event](guide/results/DirectedPolymer.lintegral_rpow_le_of_withDensity_event.md)  
  `import DirectedPolymer.SizeBiasedDisorder`  
  [`DirectedPolymer.lintegral_rpow_le_of_withDensity_event`](../DirectedPolymer/Frozen/SizeBiasedDisorder/FractionalMomentWithDensity.lean)

- [Theorem 7.21 · Fractional moment bound for the normalized partition function via an event](guide/results/DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_sizeBiasedDisorderMeasure_event.md)  
  `import DirectedPolymer.SizeBiasedDisorder`  
  [`DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_sizeBiasedDisorderMeasure_event`](../DirectedPolymer/Frozen/SizeBiasedDisorder/FractionalMomentPolymer.lean)

### Joint law of paths and fields

- [Definition 7.22 · Joint measure of the path and environment under size bias](guide/results/DirectedPolymer.sizeBiasedPathDisorderMeasure.md)  
  `import DirectedPolymer.SizeBiasedPathDisorder`  
  [`DirectedPolymer.sizeBiasedPathDisorderMeasure`](../DirectedPolymer/RandomEnvironment/SizeBiasedPathDisorderMeasure.lean)

- [Theorem 7.23 · Environment marginal under size bias](guide/results/DirectedPolymer.sizeBiasedPathDisorderMeasure_map_snd.md)  
  `import DirectedPolymer.SizeBiasedPathDisorder`  
  [`DirectedPolymer.sizeBiasedPathDisorderMeasure_map_snd`](../DirectedPolymer/Frozen/SizeBiasedPathDisorder/DisorderMarginal.lean)

- [Theorem 7.24 · Path marginal under size bias](guide/results/DirectedPolymer.sizeBiasedPathDisorderMeasure_spec.md)  
  `import DirectedPolymer.SizeBiasedPathDisorder`  
  [`DirectedPolymer.sizeBiasedPathDisorderMeasure_spec`](../DirectedPolymer/Frozen/SizeBiasedPathDisorder/ProbabilityAndPathMarginal.lean)

### Replacement along a distinguished path

- [Definition 7.25 · Sites visited by the distinguished path](guide/results/DirectedPolymer.spineSites.md)  
  `import DirectedPolymer.Spine`  
  [`DirectedPolymer.spineSites`](../DirectedPolymer/RandomEnvironment/SpineSites.lean)

- [Definition 7.26 · Tilting the field along a fixed path](guide/results/DirectedPolymer.pathTiltedDisorderMeasure.md)  
  `import DirectedPolymer.Spine`  
  [`DirectedPolymer.pathTiltedDisorderMeasure`](../DirectedPolymer/RandomEnvironment/PathTiltedDisorderMeasure.lean)

- [Definition 7.27 · Replacing the field along the distinguished path](guide/results/DirectedPolymer.spineEnvironment.md)  
  `import DirectedPolymer.Spine`  
  [`DirectedPolymer.spineEnvironment`](../DirectedPolymer/RandomEnvironment/SpineEnvironment.lean)

- [Definition 7.28 · A block viewed from the current path position](guide/results/DirectedPolymer.spineBlock.md)  
  `import DirectedPolymer.Spine`  
  [`DirectedPolymer.spineBlock`](../DirectedPolymer/RandomEnvironment/SpineBlock.lean)

- [Theorem 7.29 · Joint mass of a path and a disorder event under size bias](guide/results/DirectedPolymer.sizeBiasedPathDisorderMeasure_apply_singleton_prod.md)  
  `import DirectedPolymer.Spine`  
  [`DirectedPolymer.sizeBiasedPathDisorderMeasure_apply_singleton_prod`](../DirectedPolymer/Frozen/Spine/SizeBiasedPathDisorderMeasureApplySingletonProd.lean)

- [Theorem 7.30 · Independence of site variables under a path tilt](guide/results/DirectedPolymer.pathTiltedDisorderMeasure_spec.md)  
  `import DirectedPolymer.Spine`  
  [`DirectedPolymer.pathTiltedDisorderMeasure_spec`](../DirectedPolymer/Frozen/Spine/PathTiltedDisorderMeasureSpec.lean)

- [Theorem 7.31 · Joint law by replacement along the path](guide/results/DirectedPolymer.sizeBiasedPathDisorderMeasure_spine_representation.md)  
  `import DirectedPolymer.Spine`  
  [`DirectedPolymer.sizeBiasedPathDisorderMeasure_spine_representation`](../DirectedPolymer/Frozen/Spine/SizeBiasedPathDisorderMeasureSpineRepresentation.lean)

- [Theorem 7.32 · Size-biased field by replacement along the path](guide/results/DirectedPolymer.sizeBiasedDisorderMeasure_spine_representation.md)  
  `import DirectedPolymer.Spine`  
  [`DirectedPolymer.sizeBiasedDisorderMeasure_spine_representation`](../DirectedPolymer/Frozen/Spine/SizeBiasedDisorderMeasureSpineRepresentation.lean)

### Blocks along the path

- [Theorem 7.33 · Independence of disjoint blocks along the path](guide/results/DirectedPolymer.iIndepFun_and_identDistrib_spineBlock.md)  
  `import DirectedPolymer.Spine`  
  [`DirectedPolymer.iIndepFun_and_identDistrib_spineBlock`](../DirectedPolymer/Frozen/SpineBlocks/IIndepFunAndIdentDistribSpineBlock.lean)

- [Theorem 7.34 · Independence of block partition functions along a path](guide/results/DirectedPolymer.iIndepFun_and_identDistrib_partitionFunction_along_spine.md)  
  `import DirectedPolymer.Spine`  
  [`DirectedPolymer.iIndepFun_and_identDistrib_partitionFunction_along_spine`](../DirectedPolymer/Frozen/SpineBlocks/IIndepFunAndIdentDistribPartitionFunctionAlongSpine.lean)

- [Theorem 7.35 · Probability that no block partition function exceeds a threshold along the distinguished path](guide/results/DirectedPolymer.probability_all_partitionFunctions_along_spine_le.md)  
  `import DirectedPolymer.Spine`  
  [`DirectedPolymer.probability_all_partitionFunctions_along_spine_le`](../DirectedPolymer/Frozen/SpineBlocks/ProbabilityAllPartitionFunctionsAlongSpineLe.lean)

### Repeated trials and missed targets

- [Theorem 7.36 · Probability of no success in independent trials](guide/results/DirectedPolymer.probability_no_success_eq_prod.md)  
  `import DirectedPolymer.Spine`  
  [`DirectedPolymer.probability_no_success_eq_prod`](../DirectedPolymer/Frozen/IndependentTrials/ProbabilityNoSuccessEqProd.lean)

- [Theorem 7.37 · Exponential bound for failure of all trials](guide/results/DirectedPolymer.probability_no_success_le_exp_neg_sum.md)  
  `import DirectedPolymer.Spine`  
  [`DirectedPolymer.probability_no_success_le_exp_neg_sum`](../DirectedPolymer/Frozen/IndependentTrials/ProbabilityNoSuccessLeExpNegSum.lean)

- [Theorem 7.38 · Failure bound under a common lower bound on success](guide/results/DirectedPolymer.probability_no_success_le_pow_and_exp.md)  
  `import DirectedPolymer.Spine`  
  [`DirectedPolymer.probability_no_success_le_pow_and_exp`](../DirectedPolymer/Frozen/IndependentTrials/ProbabilityNoSuccessLePowAndExp.lean)

- [Theorem 7.39 · Bound on the probability of missing a target](guide/results/DirectedPolymer.probability_some_target_missed_le_card_mul_exp.md)  
  `import DirectedPolymer.Spine`  
  [`DirectedPolymer.probability_some_target_missed_le_card_mul_exp`](../DirectedPolymer/Frozen/IndependentTrials/ProbabilitySomeTargetMissedLeCardMulExp.lean)

- [Theorem 7.40 · Probability of missing at least one target with a common set of independent samples](guide/results/DirectedPolymer.probability_some_target_missed_by_independent_samples.md)  
  `import DirectedPolymer.Spine`  
  [`DirectedPolymer.probability_some_target_missed_by_independent_samples`](../DirectedPolymer/Frozen/IndependentTrials/ProbabilitySomeTargetMissedByIndependentSamples.lean)

### Restrictions of a tilted field

- [Theorem 7.41 · Marginal law of a tilted environment](guide/results/DirectedPolymer.identDistrib_restrict_finite_environment_tilt.md)  
  `import DirectedPolymer.TiltedBlocksAndDisorder`  
  [`DirectedPolymer.identDistrib_restrict_finite_environment_tilt`](../DirectedPolymer/Frozen/TiltedBlocksAndDisorder/FiniteTiltRestriction.lean)

- [Theorem 7.42 · Marginal law under a tilt along a path](guide/results/DirectedPolymer.identDistrib_block_pathTiltedDisorderMeasure.md)  
  `import DirectedPolymer.TiltedBlocksAndDisorder`  
  [`DirectedPolymer.identDistrib_block_pathTiltedDisorderMeasure`](../DirectedPolymer/Frozen/TiltedBlocksAndDisorder/FixedPathBlock.lean)

- [Theorem 7.43 · Independence for disjoint coordinate sets](guide/results/DirectedPolymer.iIndepFun_of_disjoint_coordinate_sets.md)  
  `import DirectedPolymer.TiltedBlocksAndDisorder`  
  [`DirectedPolymer.iIndepFun_of_disjoint_coordinate_sets`](../DirectedPolymer/Frozen/TiltedBlocksAndDisorder/DisjointCoordinateSets.lean)

### Using the sign of free energy

- [Theorem 7.44 · Weak disorder implies zero normalized free energy](guide/results/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_weakDisorder.md)  
  `import DirectedPolymer.TiltedBlocksAndDisorder`  
  [`DirectedPolymer.normalizedFreeEnergy_eq_zero_of_weakDisorder`](../DirectedPolymer/Frozen/TiltedBlocksAndDisorder/WeakDisorderZeroFreeEnergy.lean)

- [Theorem 7.3 · Negative normalized free energy implies strong disorder](guide/results/DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg.md)  
  `import DirectedPolymer.TiltedBlocksAndDisorder`  
  [`DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg`](../DirectedPolymer/Frozen/TiltedBlocksAndDisorder/NegativeFreeEnergyStrongDisorder.lean)

<a id="gaussian"></a>

## Gaussian disorder and logarithms

[Topic guide](guide/topics/logarithms.md)

### A logarithmic moment convention

- [Definition 8.1 · Ratio of the log moment generating function to its argument](guide/results/Critical2DKPZ.logMGFRatio.md)  
  `import DirectedPolymer.GaussianConvexity.Critical2DKPZ.Definitions.LogMGFRatio`  
  [`Critical2DKPZ.logMGFRatio`](../DirectedPolymer/GaussianConvexity/Critical2DKPZ/Definitions/LogMGFRatio.lean)

<a id="renewal"></a>

## Renewal equations and second moments

[Topic guide](guide/topics/renewals.md)

### Weights over successive gaps

- [Definition 9.4 · Convolution with a prescribed number of gaps](guide/results/DirectedPolymer.renewalKernelConvolution.md)  
  `import DirectedPolymer.Renewal`  
  [`DirectedPolymer.renewalKernelConvolution`](../DirectedPolymer/Renewal/KernelConvolution.lean)

- [Theorem 9.5 · Effect of exponential tilting on convolution](guide/results/DirectedPolymer.renewalKernelConvolution_exp_tilt.md)  
  `import DirectedPolymer.Renewal`  
  [`DirectedPolymer.renewalKernelConvolution_exp_tilt`](../DirectedPolymer/Frozen/RenewalConvolutionTilting/ExponentialTilting.lean)

### Renewal mass and tilting

- [Definition 9.1 · Renewal mass between two times](guide/results/DirectedPolymer.renewalMassFunction.md)  
  `import DirectedPolymer.Renewal.BasicEstimates`  
  [`DirectedPolymer.renewalMassFunction`](../DirectedPolymer/Renewal/RenewalMassFunction.lean)

- [Definition 9.6 · Normalization of exponentially tilted gap weights](guide/results/DirectedPolymer.exponentiallyTiltedRenewalKernel.md)  
  `import DirectedPolymer.Renewal.BasicEstimates`  
  [`DirectedPolymer.exponentiallyTiltedRenewalKernel`](../DirectedPolymer/Renewal/ExponentiallyTiltedRenewalKernel.lean)

- [Theorem 9.7 · Nonnegative convolution powers](guide/results/DirectedPolymer.renewalKernelConvolution_nonneg.md)  
  `import DirectedPolymer.Renewal.BasicEstimates`  
  [`DirectedPolymer.renewalKernelConvolution_nonneg`](../DirectedPolymer/Frozen/BasicRenewalEstimates/ConvolutionNonnegative.lean)

- [Theorem 9.8 · Comparison of convolution powers](guide/results/DirectedPolymer.renewalKernelConvolution_mono.md)  
  `import DirectedPolymer.Renewal.BasicEstimates`  
  [`DirectedPolymer.renewalKernelConvolution_mono`](../DirectedPolymer/Frozen/BasicRenewalEstimates/ConvolutionMonotone.lean)

- [Theorem 9.9 · Total mass of a convolution power](guide/results/DirectedPolymer.renewalKernelConvolution_summable_and_tsum.md)  
  `import DirectedPolymer.Renewal.BasicEstimates`  
  [`DirectedPolymer.renewalKernelConvolution_summable_and_tsum`](../DirectedPolymer/Frozen/BasicRenewalEstimates/ConvolutionTotal.lean)

- [Theorem 9.10 · Summability under a nonpositive tilt](guide/results/DirectedPolymer.summable_and_pos_exponentiallyTiltedRenewalWeights_of_nonpos.md)  
  `import DirectedPolymer.Renewal.BasicEstimates`  
  [`DirectedPolymer.summable_and_pos_exponentiallyTiltedRenewalWeights_of_nonpos`](../DirectedPolymer/Frozen/BasicRenewalEstimates/NonpositiveTilt.lean)

- [Theorem 9.11 · Total mass of the normalized tilted kernel](guide/results/DirectedPolymer.exponentiallyTiltedRenewalKernel_nonneg_summable_and_tsum.md)  
  `import DirectedPolymer.Renewal.BasicEstimates`  
  [`DirectedPolymer.exponentiallyTiltedRenewalKernel_nonneg_summable_and_tsum`](../DirectedPolymer/Frozen/BasicRenewalEstimates/TiltedKernelProbability.lean)

- [Theorem 9.12 · Renewal mass bounds for kernels with row sums at most one](guide/results/DirectedPolymer.renewalMassFunction_nonneg_and_le_one.md)  
  `import DirectedPolymer.Renewal.BasicEstimates`  
  [`DirectedPolymer.renewalMassFunction_nonneg_and_le_one`](../DirectedPolymer/Frozen/BasicRenewalEstimates/RenewalMassBound.lean)

- [Theorem 9.2 · Total renewal mass for a defective renewal law](guide/results/DirectedPolymer.renewalMassFunction_summable_and_tsum_of_tsum_lt_one.md)  
  `import DirectedPolymer.Renewal.BasicEstimates`  
  [`DirectedPolymer.renewalMassFunction_summable_and_tsum_of_tsum_lt_one`](../DirectedPolymer/Frozen/BasicRenewalEstimates/DefectiveRenewalTotal.lean)

### Counting renewals

- [Definition 9.13 · Number of positive renewal times](guide/results/DirectedPolymer.renewalCount.md)  
  `import DirectedPolymer.Renewal.Counts`  
  [`DirectedPolymer.renewalCount`](../DirectedPolymer/Renewal/RenewalCount.lean)

- [Definition 9.3 · Laplace transform of the renewal count](guide/results/DirectedPolymer.renewalCountLaplaceTransform.md)  
  `import DirectedPolymer.Renewal.Counts`  
  [`DirectedPolymer.renewalCountLaplaceTransform`](../DirectedPolymer/Renewal/RenewalCountLaplaceTransform.lean)

- [Theorem 9.14 · Renewal count bounded by the time horizon](guide/results/DirectedPolymer.renewalCount_le_horizon.md)  
  `import DirectedPolymer.Renewal.Counts`  
  [`DirectedPolymer.renewalCount_le_horizon`](../DirectedPolymer/Frozen/RenewalCounts/CountBound.lean)

- [Theorem 9.15 · Renewal count transform at zero time or zero penalty](guide/results/DirectedPolymer.renewalCountLaplaceTransform_initial_values.md)  
  `import DirectedPolymer.Renewal.Counts`  
  [`DirectedPolymer.renewalCountLaplaceTransform_initial_values`](../DirectedPolymer/Frozen/RenewalCounts/InitialValues.lean)

- [Theorem 9.16 · Bounds on the renewal count transform](guide/results/DirectedPolymer.renewalCountLaplaceTransform_pos_and_le_one.md)  
  `import DirectedPolymer.Renewal.Counts`  
  [`DirectedPolymer.renewalCountLaplaceTransform_pos_and_le_one`](../DirectedPolymer/Frozen/RenewalCounts/PositiveAndBounded.lean)

- [Theorem 9.17 · Monotonicity of the renewal count transform in time](guide/results/DirectedPolymer.renewalCountLaplaceTransform_antitone_horizon.md)  
  `import DirectedPolymer.Renewal.Counts`  
  [`DirectedPolymer.renewalCountLaplaceTransform_antitone_horizon`](../DirectedPolymer/Frozen/RenewalCounts/HorizonMonotonicity.lean)

- [Theorem 9.18 · Monotonicity of the renewal count transform in the penalty](guide/results/DirectedPolymer.renewalCountLaplaceTransform_antitone_penalty.md)  
  `import DirectedPolymer.Renewal.Counts`  
  [`DirectedPolymer.renewalCountLaplaceTransform_antitone_penalty`](../DirectedPolymer/Frozen/RenewalCounts/PenaltyMonotonicity.lean)

- [Theorem 9.19 · First-gap decomposition of the renewal count transform](guide/results/DirectedPolymer.renewalCountLaplaceTransform_eq_first_gap.md)  
  `import DirectedPolymer.Renewal.Counts`  
  [`DirectedPolymer.renewalCountLaplaceTransform_eq_first_gap`](../DirectedPolymer/Frozen/RenewalCounts/FirstGap.lean)

- [Theorem 9.20 · Comparison of renewal count transforms by gap tails](guide/results/DirectedPolymer.renewalCountLaplaceTransform_le_of_survival_le.md)  
  `import DirectedPolymer.Renewal.Counts`  
  [`DirectedPolymer.renewalCountLaplaceTransform_le_of_survival_le`](../DirectedPolymer/Frozen/RenewalCounts/SurvivalComparison.lean)

### Decay of the renewal count transform

- [Theorem 9.21 · Transform bound from a fractional gap moment](guide/results/DirectedPolymer.renewalCountLaplaceTransform_le_of_finite_gap_moment.md)  
  `import DirectedPolymer.Renewal.Counts`  
  [`DirectedPolymer.renewalCountLaplaceTransform_le_of_finite_gap_moment`](../DirectedPolymer/Frozen/RenewalCounts/FiniteGapMoment.lean)

- [Theorem 9.22 · Transform bound from a truncated gap mean](guide/results/DirectedPolymer.renewalCountLaplaceTransform_le_exp_add_truncated_gap_mean.md)  
  `import DirectedPolymer.Renewal.Counts`  
  [`DirectedPolymer.renewalCountLaplaceTransform_le_exp_add_truncated_gap_mean`](../DirectedPolymer/Frozen/RenewalCounts/CappedGapMean.lean)

- [Theorem 9.23 · Transform decay under an inverse-square bound on gap probabilities](guide/results/DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_quadratic_gap_bound.md)  
  `import DirectedPolymer.Renewal.Counts`  
  [`DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_quadratic_gap_bound`](../DirectedPolymer/Frozen/RenewalCounts/QuadraticGapBoundDecay.lean)

- [Theorem 9.24 · Transform decay under power-law gap asymptotics](guide/results/DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_gap_asymptotics.md)  
  `import DirectedPolymer.Renewal.Counts`  
  [`DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_gap_asymptotics`](../DirectedPolymer/Frozen/RenewalCounts/GapAsymptoticsDecay.lean)

### Renewal equations and inequalities

- [Theorem 9.25 · Renewal mass at the starting time](guide/results/DirectedPolymer.renewalMassFunction_self.md)  
  `import DirectedPolymer.Renewal.Equations`  
  [`DirectedPolymer.renewalMassFunction_self`](../DirectedPolymer/Frozen/RenewalEquations/Self.lean)

- [Theorem 9.26 · Renewal equation at the first gap](guide/results/DirectedPolymer.renewalMassFunction_eq_sum_first_gap.md)  
  `import DirectedPolymer.Renewal.Equations`  
  [`DirectedPolymer.renewalMassFunction_eq_sum_first_gap`](../DirectedPolymer/Frozen/RenewalEquations/FirstGap.lean)

- [Theorem 9.27 · Renewal equation at the last gap](guide/results/DirectedPolymer.renewalMassFunction_eq_sum_last_gap.md)  
  `import DirectedPolymer.Renewal.Equations`  
  [`DirectedPolymer.renewalMassFunction_eq_sum_last_gap`](../DirectedPolymer/Frozen/RenewalEquations/LastGap.lean)

- [Theorem 9.28 · Comparison of renewal masses](guide/results/DirectedPolymer.renewalMassFunction_mono.md)  
  `import DirectedPolymer.Renewal.Equations`  
  [`DirectedPolymer.renewalMassFunction_mono`](../DirectedPolymer/Frozen/RenewalEquations/MassComparison.lean)

- [Theorem 9.29 · Comparing two renewal inequalities](guide/results/DirectedPolymer.le_of_renewal_convolution_inequalities.md)  
  `import DirectedPolymer.Renewal.Equations`  
  [`DirectedPolymer.le_of_renewal_convolution_inequalities`](../DirectedPolymer/Frozen/RenewalEquations/InequalityComparison.lean)

- [Theorem 9.30 · Bound on partial sums of a renewal inequality](guide/results/DirectedPolymer.sum_range_le_of_renewal_convolution_inequality.md)  
  `import DirectedPolymer.Renewal.Equations`  
  [`DirectedPolymer.sum_range_le_of_renewal_convolution_inequality`](../DirectedPolymer/Frozen/RenewalEquations/PartialSums.lean)

- [Theorem 9.31 · Summability from a renewal inequality](guide/results/DirectedPolymer.summable_and_tsum_le_of_renewal_convolution_inequality.md)  
  `import DirectedPolymer.Renewal.Equations`  
  [`DirectedPolymer.summable_and_tsum_le_of_renewal_convolution_inequality`](../DirectedPolymer/Frozen/RenewalEquations/Summability.lean)

<a id="collision-criteria"></a>

## Collision and entropy criteria

[Topic guide](guide/topics/phases-more.md)

### Recurrence of collisions

- [Definition 10.4 · Total variation under the one-site tilt](guide/results/DirectedPolymer.disorderTiltTotalVariationDistance.md)  
  `import DirectedPolymer.AlmostSureInvariance`  
  [`DirectedPolymer.disorderTiltTotalVariationDistance`](../DirectedPolymer/RecurrentCollisions/DisorderTiltTotalVariationDistance.lean)

- [Definition 10.5 · Laplace transform of the collision count](guide/results/DirectedPolymer.referenceWalkCollisionLocalTimeLaplaceTransform.md)  
  `import DirectedPolymer.AlmostSureInvariance`  
  [`DirectedPolymer.referenceWalkCollisionLocalTimeLaplaceTransform`](../DirectedPolymer/RecurrentCollisions/ReferenceWalkCollisionLocalTimeLaplaceTransform.lean)

- [Theorem 10.1 · Recurrent collisions imply strong disorder for nonconstant disorder and admissible β ≠ 0](guide/results/DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.md)  
  `import DirectedPolymer.Frozen.RecurrentCollisions.A2`  
  [`DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top`](../DirectedPolymer/Frozen/RecurrentCollisions/A2.lean)

- [Theorem 10.6 · Simultaneous vanishing of the two critical inverse temperatures](guide/results/DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero.md)  
  `import DirectedPolymer.Frozen.RecurrentCollisions.A3`  
  [`DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero`](../DirectedPolymer/Frozen/RecurrentCollisions/A3.lean)

- [Theorem 10.7 · Collision criterion for vanishing critical inverse temperatures](guide/results/DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.md)  
  `import DirectedPolymer.Frozen.RecurrentCollisions.A4`  
  [`DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top`](../DirectedPolymer/Frozen/RecurrentCollisions/A4.lean)

- [Theorem 10.8 · Affine dimension criterion for recurrent collisions with finite step variance](guide/results/DirectedPolymer.referenceWalkCollisionGreenFunction_eq_top_iff_of_memLp.md)  
  `import DirectedPolymer.AlmostSureInvariance`  
  [`DirectedPolymer.referenceWalkCollisionGreenFunction_eq_top_iff_of_memLp`](../DirectedPolymer/Frozen/RecurrentCollisions/C1.lean)

### Entropy and the size-biased law

- [Definition 10.9 · Disorder mass at its essential supremum](guide/results/DirectedPolymer.disorderMassAtEssentialSupremum.md)  
  `import DirectedPolymer.Frozen.EntropyCriteria.A3`  
  [`DirectedPolymer.disorderMassAtEssentialSupremum`](../DirectedPolymer/EntropyCriteria/DisorderMassAtEssentialSupremum.lean)

- [Definition 10.10 · Entropy of the increment distribution](guide/results/DirectedPolymer.referenceWalkIncrementEntropy.md)  
  `import DirectedPolymer.Frozen.EntropyCriteria.A3`  
  [`DirectedPolymer.referenceWalkIncrementEntropy`](../DirectedPolymer/EntropyCriteria/ReferenceWalkIncrementEntropy.lean)

- [Theorem 10.11 · Strong disorder and divergence in probability of Wₙ under size bias](guide/results/DirectedPolymer.strongDisorder_iff_sizeBiased_tail_tendsto_one.md)  
  `import DirectedPolymer.Frozen.EntropyCriteria.A3`  
  [`DirectedPolymer.strongDisorder_iff_sizeBiased_tail_tendsto_one`](../DirectedPolymer/Frozen/EntropyCriteria/A3.lean)

- [Theorem 10.2 · Entropy criterion for strong disorder](guide/results/DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv.md)  
  `import DirectedPolymer.Frozen.EntropyCriteria.B4`  
  [`DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv`](../DirectedPolymer/Frozen/EntropyCriteria/B4.lean)

### The second-moment boundary

- [Theorem 10.12 · Weak disorder from a uniform moment bound of order greater than one](guide/results/DirectedPolymer.weakDisorder_of_uniform_rpow_moment_bound.md)  
  `import DirectedPolymer.Frozen.HigherMoments.WeakDisorderCriterion`  
  [`DirectedPolymer.weakDisorder_of_uniform_rpow_moment_bound`](../DirectedPolymer/Frozen/HigherMoments/WeakDisorderCriterion.lean)

- [Theorem 10.13 · A uniform moment bound of some order above one up to the L² boundary for simple symmetric walk](guide/results/DirectedPolymer.simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one.md)  
  `import DirectedPolymer.Frozen.HigherMoments.SimpleSymmetricCriticalMoment`  
  [`DirectedPolymer.simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one`](../DirectedPolymer/Frozen/HigherMoments/SimpleSymmetricCriticalMoment.lean)

- [Theorem 10.14 · Necessary condition for strong disorder of simple symmetric walk](guide/results/DirectedPolymer.simpleSymmetric_one_lt_variance_mul_green_of_strongDisorder.md)  
  `import DirectedPolymer.Frozen.HigherMoments.SimpleSymmetricStrongDisorderCondition`  
  [`DirectedPolymer.simpleSymmetric_one_lt_variance_mul_green_of_strongDisorder`](../DirectedPolymer/Frozen/HigherMoments/SimpleSymmetricStrongDisorderCondition.lean)

- [Theorem 10.3 · Weak disorder up to the second-moment boundary for simple symmetric walk](guide/results/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md)  
  `import DirectedPolymer.Frozen.HigherMoments.SimpleSymmetricWeakDisorder`  
  [`DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one`](../DirectedPolymer/Frozen/HigherMoments/SimpleSymmetricWeakDisorder.lean)

<a id="convex-order"></a>

## Convex order and disorder phases

[Topic guide](guide/topics/comparisons.md)

### Convex order of random variables

- [Definition 11.4 · Convex order of probability measures](guide/results/DirectedPolymer.ConvexOrder.md)  
  `import DirectedPolymer.Frozen.PolymerComparisons.A3`  
  [`DirectedPolymer.ConvexOrder`](../DirectedPolymer/PolymerComparisons/ConvexOrder.lean)

- [Theorem 11.1 · Convex order by excess above a threshold](guide/results/DirectedPolymer.convexOrder_iff_integral_posPart_le.md)  
  `import DirectedPolymer.Frozen.PolymerComparisons.A1`  
  [`DirectedPolymer.convexOrder_iff_integral_posPart_le`](../DirectedPolymer/Frozen/PolymerComparisons/A1.lean)

- [Theorem 11.5 · Convex order by truncated means](guide/results/DirectedPolymer.convexOrder_iff_integral_min_ge_of_nonneg.md)  
  `import DirectedPolymer.Frozen.PolymerComparisons.A2`  
  [`DirectedPolymer.convexOrder_iff_integral_min_ge_of_nonneg`](../DirectedPolymer/Frozen/PolymerComparisons/A2.lean)

- [Theorem 11.6 · Conditional expectation decreases variability in convex order](guide/results/DirectedPolymer.convexOrder_condExp.md)  
  `import DirectedPolymer.Frozen.PolymerComparisons.A3`  
  [`DirectedPolymer.convexOrder_condExp`](../DirectedPolymer/Frozen/PolymerComparisons/A3.lean)

- [Theorem 11.7 · Convex order for functions convex on the positive half-line](guide/results/DirectedPolymer.ConvexOrder.integral_le_of_convexOn_Ioi.md)  
  `import DirectedPolymer.Frozen.PolymerComparisons.A4`  
  [`DirectedPolymer.ConvexOrder.integral_le_of_convexOn_Ioi`](../DirectedPolymer/Frozen/PolymerComparisons/A4.lean)

- [Theorem 11.8 · Convex order and moments of order at least one](guide/results/DirectedPolymer.ConvexOrder.lintegral_rpow_le_of_nonneg.md)  
  `import DirectedPolymer.Frozen.PolymerComparisons.A5`  
  [`DirectedPolymer.ConvexOrder.lintegral_rpow_le_of_nonneg`](../DirectedPolymer/Frozen/PolymerComparisons/A5.lean)

- [Theorem 11.9 · Fractional moments under convex order](guide/results/DirectedPolymer.ConvexOrder.lintegral_rpow_ge_of_nonneg.md)  
  `import DirectedPolymer.Frozen.PolymerComparisons.A6`  
  [`DirectedPolymer.ConvexOrder.lintegral_rpow_ge_of_nonneg`](../DirectedPolymer/Frozen/PolymerComparisons/A6.lean)

### Polymer laws at finite times

- [Definition 11.10 · Law of the normalized partition function](guide/results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw.md)  
  `import DirectedPolymer.Frozen.PolymerComparisons.A3`  
  [`DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw`](../DirectedPolymer/PolymerComparisons/NormalizedPointToPlanePartitionFunctionLaw.lean)

- [Theorem 11.11 · Independence of the partition function law from the starting point](guide/results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw_eq_map_and_mean.md)  
  `import DirectedPolymer.Frozen.PolymerComparisons.B1`  
  [`DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw_eq_map_and_mean`](../DirectedPolymer/Frozen/PolymerComparisons/B1.lean)

- [Theorem 11.2 · Convex order of normalized partition functions as inverse temperature varies](guide/results/DirectedPolymer.convexOrder_of_inverseTemperature_le.md)  
  `import DirectedPolymer.Frozen.PolymerComparisons.B2`  
  [`DirectedPolymer.convexOrder_of_inverseTemperature_le`](../DirectedPolymer/Frozen/PolymerComparisons/B2.lean)

- [Theorem 11.12 · Convex order from normalized site weights to normalized partition functions](guide/results/DirectedPolymer.convexOrder_of_normalizedDisorderWeight.md)  
  `import DirectedPolymer.Frozen.PolymerComparisons.B3`  
  [`DirectedPolymer.convexOrder_of_normalizedDisorderWeight`](../DirectedPolymer/Frozen/PolymerComparisons/B3.lean)

- [Theorem 11.13 · Convex order of normalized partition functions under convolution of step laws](guide/results/DirectedPolymer.convexOrder_of_convolution.md)  
  `import DirectedPolymer.Frozen.PolymerComparisons.B4`  
  [`DirectedPolymer.convexOrder_of_convolution`](../DirectedPolymer/Frozen/PolymerComparisons/B4.lean)

- [Theorem 11.14 · Conditional expectation of a convex function of the partition function ratio](guide/results/DirectedPolymer.condExp_convex_ratio_le.md)  
  `import DirectedPolymer.Frozen.NegativeMoments.A3`  
  [`DirectedPolymer.condExp_convex_ratio_le`](../DirectedPolymer/Frozen/PolymerComparisons/C1.lean)

### Consequences at large times

- [Theorem 11.3 · Transfer of disorder phases by convex order](guide/results/DirectedPolymer.disorderPhases_of_convexOrder.md)  
  `import DirectedPolymer.Frozen.PolymerComparisons.B5`  
  [`DirectedPolymer.disorderPhases_of_convexOrder`](../DirectedPolymer/Frozen/PolymerComparisons/B5.lean)

- [Theorem 11.15 · Comparison of normalized free energies by convex order](guide/results/DirectedPolymer.normalizedFreeEnergy_le_of_convexOrder.md)  
  `import DirectedPolymer.Frozen.PolymerComparisons.B6`  
  [`DirectedPolymer.normalizedFreeEnergy_le_of_convexOrder`](../DirectedPolymer/Frozen/PolymerComparisons/B6.lean)

- [Theorem 11.16 · Weak disorder and integrability of the all-time supremum of Wₙ](guide/results/DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top.md)  
  `import DirectedPolymer.Frozen.StoppedMoments.C3`  
  [`DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top`](../DirectedPolymer/Frozen/PolymerComparisons/C4.lean)

- [Definition 11.17 · Integrability exponent of the normalized partition function](guide/results/DirectedPolymer.partitionFunctionIntegrabilityExponent.md)  
  `import DirectedPolymer.Frozen.PolymerComparisons.A3`  
  [`DirectedPolymer.partitionFunctionIntegrabilityExponent`](../DirectedPolymer/PolymerComparisons/PartitionFunctionIntegrabilityExponent.lean)

- [Theorem 11.18 · Comparison of integrability exponents by convex order](guide/results/DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_convexOrder.md)  
  `import DirectedPolymer.Frozen.PolymerComparisons.C6`  
  [`DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_convexOrder`](../DirectedPolymer/Frozen/PolymerComparisons/C6.lean)

- [Theorem 11.19 · Integrability exponent as a function of inverse temperature](guide/results/DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_inverseTemperature_le.md)  
  `import DirectedPolymer.Frozen.PolymerComparisons.C7`  
  [`DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_inverseTemperature_le`](../DirectedPolymer/Frozen/PolymerComparisons/C7.lean)

<a id="crossings"></a>

## Crossings and moments in weak disorder

[Topic guide](guide/topics/crossings.md)

### The first upward crossing

- [Definition 12.4 · First crossing time after time zero](guide/results/DirectedPolymer.firstCrossingTime.md)  
  `import DirectedPolymer.Frozen.StoppedMoments.B3`  
  [`DirectedPolymer.firstCrossingTime`](../DirectedPolymer/StoppedMoments/FirstCrossingTime.lean)

- [Definition 12.5 · Value at the first crossing](guide/results/DirectedPolymer.valueAtFirstCrossing.md)  
  `import DirectedPolymer.Frozen.StoppedMoments.B3`  
  [`DirectedPolymer.valueAtFirstCrossing`](../DirectedPolymer/StoppedMoments/ValueAtFirstCrossing.lean)

- [Theorem 12.6 · Characterization of the first crossing time](guide/results/DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing.md)  
  `import DirectedPolymer.Frozen.FirstCrossings.A1`  
  [`DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing`](../DirectedPolymer/Frozen/StoppedMoments/B1.lean)

- [Theorem 12.7 · The first crossing is a stopping time](guide/results/DirectedPolymer.isStoppingTime_firstCrossingTime_normalizedPointToPlane.md)  
  `import DirectedPolymer.Frozen.FirstCrossings.A1`  
  [`DirectedPolymer.isStoppingTime_firstCrossingTime_normalizedPointToPlane`](../DirectedPolymer/Frozen/StoppedMoments/B2.lean)

- [Theorem 12.8 · Decomposition of the mean at the first crossing](guide/results/DirectedPolymer.normalizedPointToPlane_first_crossing_decomposition.md)  
  `import DirectedPolymer.Frozen.FirstCrossings.A1`  
  [`DirectedPolymer.normalizedPointToPlane_first_crossing_decomposition`](../DirectedPolymer/Frozen/FirstCrossings/A1.lean)

- [Theorem 12.9 · Limiting mean identity and crossing probability bound](guide/results/DirectedPolymer.normalizedPointToPlane_first_crossing_identity_and_probability_le.md)  
  `import DirectedPolymer.Frozen.FirstCrossings.A2`  
  [`DirectedPolymer.normalizedPointToPlane_first_crossing_identity_and_probability_le`](../DirectedPolymer/Frozen/FirstCrossings/A2.lean)

- [Theorem 12.10 · Disorder phases from the mean at the first crossing](guide/results/DirectedPolymer.disorderPhases_iff_first_crossing_mean.md)  
  `import DirectedPolymer.Frozen.FirstCrossings.A3`  
  [`DirectedPolymer.disorderPhases_iff_first_crossing_mean`](../DirectedPolymer/Frozen/FirstCrossings/A3.lean)

### Positive moments

- [Theorem 12.11 · Finite-time moment bound from a single site](guide/results/DirectedPolymer.normalizedPointToPlane_moment_le_single_site_moment_pow.md)  
  `import DirectedPolymer.Frozen.StoppedMoments.B3`  
  [`DirectedPolymer.normalizedPointToPlane_moment_le_single_site_moment_pow`](../DirectedPolymer/Frozen/StoppedMoments/B3.lean)

- [Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2](guide/results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md)  
  `import DirectedPolymer.Frozen.StoppedMoments.C3`  
  [`DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound`](../DirectedPolymer/Frozen/StoppedMoments/C3.lean)

### Downward crossings and negative moments

- [Theorem 12.2 · Weak disorder criterion via a uniform negative moment bound](guide/results/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md)  
  `import DirectedPolymer.Frozen.NegativeMomentsAndCollisions.A4`  
  [`DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound`](../DirectedPolymer/Frozen/NegativeMomentsAndCollisions/A4.lean)

- [Theorem 12.3 · First downward crossing criterion for a fixed negative moment](guide/results/DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment.md)  
  `import DirectedPolymer.Frozen.NegativeMoments.A3`  
  [`DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment`](../DirectedPolymer/Frozen/NegativeMoments/A3.lean)

- [Theorem 12.12 · Monotone convergence of negative moments](guide/results/DirectedPolymer.normalizedPointToPlane_negative_moment_limit_and_supremum.md)  
  `import DirectedPolymer.Frozen.NegativeMoments.B1`  
  [`DirectedPolymer.normalizedPointToPlane_negative_moment_limit_and_supremum`](../DirectedPolymer/Frozen/NegativeMoments/B1.lean)

- [Theorem 12.13 · Lower tail of the all-time infimum of the normalized partition function](guide/results/DirectedPolymer.measure_inf_normalizedPointToPlane_le.md)  
  `import DirectedPolymer.Frozen.NegativeMoments.B2`  
  [`DirectedPolymer.measure_inf_normalizedPointToPlane_le`](../DirectedPolymer/Frozen/NegativeMoments/B2.lean)

### Logarithms of the partition function

- [Theorem 12.14 · Positive moments of the supremum of |log Wₙ|](guide/results/DirectedPolymer.normalizedPointToPlane_log_maximal_moment_lt_top.md)  
  `import DirectedPolymer.Frozen.NegativeMoments.B3`  
  [`DirectedPolymer.normalizedPointToPlane_log_maximal_moment_lt_top`](../DirectedPolymer/Frozen/NegativeMoments/B3.lean)

- [Theorem 12.15 · Almost sure and Lᵖ convergence of log Wₙ for every p > 0](guide/results/DirectedPolymer.normalizedPointToPlane_log_tendsto_Lp.md)  
  `import DirectedPolymer.Frozen.NegativeMoments.B4`  
  [`DirectedPolymer.normalizedPointToPlane_log_tendsto_Lp`](../DirectedPolymer/Frozen/NegativeMoments/B4.lean)

<a id="spatial"></a>

## Spatial covariance and meetings of two paths

[Topic guide](guide/topics/mixed.md)

### Meeting probabilities and mixed second moments

- [Definition 13.4 · Meeting probability at a fixed time from two starting sites](guide/results/DirectedPolymer.referenceWalkCollisionProbabilityFromSites.md)  
  `import DirectedPolymer.AlmostSureInvariance`  
  [`DirectedPolymer.referenceWalkCollisionProbabilityFromSites`](../DirectedPolymer/MixedSecondMomentsAndOverlap/D1.lean)

- [Definition 13.5 · Collision Green function for two starting sites](guide/results/DirectedPolymer.referenceWalkCollisionGreenFunctionFromSites.md)  
  `import DirectedPolymer.AlmostSureInvariance`  
  [`DirectedPolymer.referenceWalkCollisionGreenFunctionFromSites`](../DirectedPolymer/MixedSecondMomentsAndOverlap/D2.lean)

- [Definition 13.6 · Meeting count for paths of different lengths](guide/results/DirectedPolymer.pathCollisionLocalTimeFromSites.md)  
  `import DirectedPolymer.AlmostSureInvariance`  
  [`DirectedPolymer.pathCollisionLocalTimeFromSites`](../DirectedPolymer/MixedSecondMomentsAndOverlap/D3.lean)

- [Definition 13.7 · Expectation under two independent polymer laws](guide/results/DirectedPolymer.polymerPairExpectation.md)  
  `import DirectedPolymer.AlmostSureInvariance`  
  [`DirectedPolymer.polymerPairExpectation`](../DirectedPolymer/MixedSecondMomentsAndOverlap/D4.lean)

- [Theorem 13.8 · Meeting probability via the transition law of the difference walk](guide/results/DirectedPolymer.referenceWalkCollisionProbabilityFromSites_identities_and_bound.md)  
  `import DirectedPolymer.AlmostSureInvariance`  
  [`DirectedPolymer.referenceWalkCollisionProbabilityFromSites_identities_and_bound`](../DirectedPolymer/Frozen/MixedSecondMomentsAndOverlap/A1.lean)

- [Theorem 13.9 · Averaging a weighted expectation over a pair of polymer paths](guide/results/DirectedPolymer.normalizedPointToPlane_mul_polymerPairExpectation_lintegral.md)  
  `import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A2`  
  [`DirectedPolymer.normalizedPointToPlane_mul_polymerPairExpectation_lintegral`](../DirectedPolymer/Frozen/MixedSecondMomentsAndOverlap/A2.lean)

- [Theorem 13.1 · Mixed second moment for unequal durations](guide/results/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md)  
  `import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A3`  
  [`DirectedPolymer.normalizedPointToPlane_mixed_second_moment`](../DirectedPolymer/Frozen/MixedSecondMomentsAndOverlap/A3.lean)

- [Theorem 13.10 · Spatial covariance of normalized partition functions at finite durations](guide/results/DirectedPolymer.normalizedPointToPlane_covariance.md)  
  `import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A4`  
  [`DirectedPolymer.normalizedPointToPlane_covariance`](../DirectedPolymer/Frozen/MixedSecondMomentsAndOverlap/A4.lean)

### Long times and spatial averages

- [Theorem 13.11 · Limiting spatial covariance and a finite-time error bound](guide/results/DirectedPolymer.normalizedPointToPlane_covariance_limit_and_error.md)  
  `import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A5`  
  [`DirectedPolymer.normalizedPointToPlane_covariance_limit_and_error`](../DirectedPolymer/Frozen/MixedSecondMomentsAndOverlap/A5.lean)

- [Theorem 13.2 · Spatial covariance decay uniform over both durations](guide/results/DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly.md)  
  `import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A6`  
  [`DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly`](../DirectedPolymer/Frozen/MixedSecondMomentsAndOverlap/A6.lean)

- [Theorem 13.12 · Mixed second moment for two starting distributions](guide/results/DirectedPolymer.normalizedPointToPlane_averaged_mixed_second_moment.md)  
  `import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A7`  
  [`DirectedPolymer.normalizedPointToPlane_averaged_mixed_second_moment`](../DirectedPolymer/Frozen/MixedSecondMomentsAndOverlap/A7.lean)

- [Theorem 13.13 · Renewal representation of the second moment](guide/results/DirectedPolymer.normalizedPointToPlane_second_moments_eq_renewal_sums.md)  
  `import DirectedPolymer.Frozen.RenewalMoments.M5_2`  
  [`DirectedPolymer.normalizedPointToPlane_second_moments_eq_renewal_sums`](../DirectedPolymer/Frozen/RenewalMoments/M5_2.lean)

- [Theorem 13.14 · Transition-averaged mixed second moments and covariance](guide/results/DirectedPolymer.normalizedPointToPlane_transition_averaged_mixed_second_moment_and_covariance.md)  
  `import DirectedPolymer.Frozen.TransitionAveragedMoments.M1`  
  [`DirectedPolymer.normalizedPointToPlane_transition_averaged_mixed_second_moment_and_covariance`](../DirectedPolymer/Frozen/TransitionAveragedMoments/M1.lean)

### Tilting by the number of meetings

- [Theorem 13.15 · Criterion for a positive collision tilt](guide/results/DirectedPolymer.exists_positive_collision_tilt_iff.md)  
  `import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B1`  
  [`DirectedPolymer.exists_positive_collision_tilt_iff`](../DirectedPolymer/Frozen/MixedSecondMomentsAndOverlap/B1.lean)

- [Theorem 13.16 · Weighted exponential moments of the meeting count](guide/results/DirectedPolymer.normalizedPointToPlane_weighted_collision_exponential_moment_iSup.md)  
  `import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B2`  
  [`DirectedPolymer.normalizedPointToPlane_weighted_collision_exponential_moment_iSup`](../DirectedPolymer/Frozen/MixedSecondMomentsAndOverlap/B2.lean)

- [Theorem 13.17 · Exponential collision bound from a negative moment](guide/results/DirectedPolymer.polymer_collision_exponential_moment_le_of_inverse_moment.md)  
  `import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B3`  
  [`DirectedPolymer.polymer_collision_exponential_moment_le_of_inverse_moment`](../DirectedPolymer/Frozen/MixedSecondMomentsAndOverlap/B3.lean)

- [Theorem 13.18 · Mean overlap bound from a logarithmic moment](guide/results/DirectedPolymer.expected_full_path_overlap_le_of_log_moment.md)  
  `import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B4`  
  [`DirectedPolymer.expected_full_path_overlap_le_of_log_moment`](../DirectedPolymer/Frozen/MixedSecondMomentsAndOverlap/B4.lean)

- [Theorem 13.19 · Lower bound on the expected full-path overlap](guide/results/DirectedPolymer.expected_full_path_overlap_ge_of_finite_second_moment.md)  
  `import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B5`  
  [`DirectedPolymer.expected_full_path_overlap_ge_of_finite_second_moment`](../DirectedPolymer/Frozen/MixedSecondMomentsAndOverlap/B5.lean)

- [Theorem 13.20 · Exponential collision and overlap bounds for Gaussian disorder](guide/results/DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md)  
  `import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B6`  
  [`DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian`](../DirectedPolymer/Frozen/MixedSecondMomentsAndOverlap/B6.lean)

### Bounds for full-path overlap

- [Theorem 13.21 · Uniform bound on minus the expected logarithm of the normalized partition function](guide/results/DirectedPolymer.neg_expected_log_normalizedPointToPlane_le_of_variance_mul_green_lt_one.md)  
  `import DirectedPolymer.Frozen.FullPathOverlapSecondMomentRegime.C1`  
  [`DirectedPolymer.neg_expected_log_normalizedPointToPlane_le_of_variance_mul_green_lt_one`](../DirectedPolymer/Frozen/FullPathOverlapSecondMomentRegime/C1.lean)

- [Theorem 13.22 · Explicit two-sided bounds on mean full-path overlap](guide/results/DirectedPolymer.expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one.md)  
  `import DirectedPolymer.Frozen.FullPathOverlapSecondMomentRegime.C2`  
  [`DirectedPolymer.expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one`](../DirectedPolymer/Frozen/FullPathOverlapSecondMomentRegime/C2.lean)

- [Theorem 13.3 · Expected full-path overlap of order 1/N for a polymer of length N](guide/results/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md)  
  `import DirectedPolymer.Frozen.FullPathOverlapSecondMomentRegime.C3`  
  [`DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds`](../DirectedPolymer/Frozen/FullPathOverlapSecondMomentRegime/C3.lean)

- [Theorem 13.23 · Uniform exponential moments of the meeting count and its conditional mean](guide/results/DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap.md)  
  `import DirectedPolymer.Frozen.NegativeMomentsAndCollisions.C1`  
  [`DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap`](../DirectedPolymer/Frozen/NegativeMomentsAndCollisions/C1.lean)

- [Theorem 13.24 · Logarithmic bound on the conditional mean meeting count over all durations](guide/results/DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le.md)  
  `import DirectedPolymer.Frozen.NegativeMomentsAndCollisions.C2`  
  [`DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le`](../DirectedPolymer/Frozen/NegativeMomentsAndCollisions/C2.lean)

### Conditional counts as the duration grows

- [Theorem 13.25 · Almost sure convergence of the conditional mean meeting count](guide/results/DirectedPolymer.ae_tendsto_expected_collision_count_of_variance_mul_green_lt_one.md)  
  `import DirectedPolymer.Frozen.OverlapAndDowncrossing.A1`  
  [`DirectedPolymer.ae_tendsto_expected_collision_count_of_variance_mul_green_lt_one`](../DirectedPolymer/Frozen/OverlapAndDowncrossing/A1.lean)

- [Theorem 13.26 · Almost sure boundedness of the conditional mean meeting counts](guide/results/DirectedPolymer.ae_iSup_expected_collision_count_lt_top_of_variance_mul_green_lt_one.md)  
  `import DirectedPolymer.Frozen.OverlapAndDowncrossing.A2`  
  [`DirectedPolymer.ae_iSup_expected_collision_count_lt_top_of_variance_mul_green_lt_one`](../DirectedPolymer/Frozen/OverlapAndDowncrossing/A2.lean)

- [Theorem 13.27 · Exponential tail of the maximal conditional mean meeting count](guide/results/DirectedPolymer.measure_iSup_expected_collision_count_ge_le.md)  
  `import DirectedPolymer.Frozen.OverlapAndDowncrossing.A3`  
  [`DirectedPolymer.measure_iSup_expected_collision_count_ge_le`](../DirectedPolymer/Frozen/OverlapAndDowncrossing/A3.lean)

- [Theorem 13.28 · Convergence in Lʳ of the conditional mean meeting count for every r > 0](guide/results/DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.md)  
  `import DirectedPolymer.Frozen.OverlapAndDowncrossing.A4`  
  [`DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one`](../DirectedPolymer/Frozen/OverlapAndDowncrossing/A4.lean)

<a id="delocalization"></a>

## Delocalization and removal of a layer

[Topic guide](guide/topics/delocalization.md)

### Visit probabilities and overlap

- [Theorem 14.3 · Average endpoint overlap criterion for negative normalized free energy](guide/results/DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.md)  
  `import DirectedPolymer.Frozen.EndpointOverlapAndWeakDisorder.A5`  
  [`DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap`](../DirectedPolymer/Frozen/EndpointOverlapAndWeakDisorder/A5.lean)

- [Theorem 14.4 · Weighted bound on the largest visit probability](guide/results/DirectedPolymer.integral_normalizedPointToPlane_mul_sup_polymerVisitProbability_le.md)  
  `import DirectedPolymer.Frozen.EndpointOverlapAndWeakDisorder.B1`  
  [`DirectedPolymer.integral_normalizedPointToPlane_mul_sup_polymerVisitProbability_le`](../DirectedPolymer/Frozen/EndpointOverlapAndWeakDisorder/B1.lean)

- [Theorem 14.1 · Delocalization in weak disorder via the expected supremum of visit probabilities](guide/results/DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder.md)  
  `import DirectedPolymer.Frozen.EndpointOverlapAndWeakDisorder.B2`  
  [`DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder`](../DirectedPolymer/Frozen/EndpointOverlapAndWeakDisorder/B2.lean)

- [Theorem 14.5 · Vanishing expected supremum of single-time overlap over terminal times in weak disorder with nonconstant normalized weights](guide/results/DirectedPolymer.tendsto_expected_sup_single_time_overlap_zero_of_weakDisorder.md)  
  `import DirectedPolymer.Frozen.EndpointOverlapAndWeakDisorder.B3`  
  [`DirectedPolymer.tendsto_expected_sup_single_time_overlap_zero_of_weakDisorder`](../DirectedPolymer/Frozen/EndpointOverlapAndWeakDisorder/B3.lean)

- [Theorem 14.6 · Vanishing expected full-path overlap in weak disorder](guide/results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_weakDisorder.md)  
  `import DirectedPolymer.Frozen.EndpointOverlapAndWeakDisorder.B4`  
  [`DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_weakDisorder`](../DirectedPolymer/Frozen/EndpointOverlapAndWeakDisorder/B4.lean)

- [Theorem 14.2 · Vanishing mean maximal overlap on macroscopic intervals in weak disorder](guide/results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_weakDisorder.md)  
  `import DirectedPolymer.Frozen.EndpointOverlapAndWeakDisorder.B5`  
  [`DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_weakDisorder`](../DirectedPolymer/Frozen/EndpointOverlapAndWeakDisorder/B5.lean)

- [Theorem 14.7 · Vanishing mean overlap below the critical inverse temperature](guide/results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_lt_criticalInverseTemperature.md)  
  `import DirectedPolymer.Frozen.CriticalInverseTemperature.C1`  
  [`DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_lt_criticalInverseTemperature`](../DirectedPolymer/Frozen/CriticalInverseTemperature/C1.lean)

- [Theorem 14.8 · Vanishing mean maximal overlap on macroscopic intervals for 0 < β < β_c](guide/results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature.md)  
  `import DirectedPolymer.Frozen.CriticalInverseTemperature.C2`  
  [`DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature`](../DirectedPolymer/Frozen/CriticalInverseTemperature/C2.lean)

### Removing and restoring a layer

- [Theorem 14.9 · Visit probabilities after restoring a time layer](guide/results/DirectedPolymer.partitionFunction_ratio_and_polymerVisitProbability_restore_time_layer.md)  
  `import DirectedPolymer.Frozen.OverlapAndLayerRemoval.B1`  
  [`DirectedPolymer.partitionFunction_ratio_and_polymerVisitProbability_restore_time_layer`](../DirectedPolymer/Frozen/OverlapAndLayerRemoval/B1.lean)

- [Theorem 14.10 · Predictive endpoint law after removing the last layer](guide/results/DirectedPolymer.polymerVisitProbability_without_terminal_layer_eq_predictiveEndpointProbability.md)  
  `import DirectedPolymer.Frozen.OverlapAndLayerRemoval.B2`  
  [`DirectedPolymer.polymerVisitProbability_without_terminal_layer_eq_predictiveEndpointProbability`](../DirectedPolymer/Frozen/OverlapAndLayerRemoval/B2.lean)

- [Theorem 14.11 · Expected log of the normalized partition function after removing one layer](guide/results/DirectedPolymer.expected_log_partitionFunction_without_time_layer_ge.md)  
  `import DirectedPolymer.Frozen.OverlapAndLayerRemoval.B3`  
  [`DirectedPolymer.expected_log_partitionFunction_without_time_layer_ge`](../DirectedPolymer/Frozen/OverlapAndLayerRemoval/B3.lean)

- [Theorem 14.12 · Overlap after reweighting a countable probability vector](guide/results/DirectedPolymer.expected_overlap_after_reweighting_ge.md)  
  `import DirectedPolymer.Frozen.OverlapAndLayerRemoval.B4`  
  [`DirectedPolymer.expected_overlap_after_reweighting_ge`](../DirectedPolymer/Frozen/OverlapAndLayerRemoval/B4.lean)

- [Theorem 14.13 · Logarithmic loss of a weighted mean](guide/results/DirectedPolymer.weightedMean_neg_log_expectation_le_expected_overlap_on_Icc.md)  
  `import DirectedPolymer.Frozen.OverlapAndLayerRemoval.B5`  
  [`DirectedPolymer.weightedMean_neg_log_expectation_le_expected_overlap_on_Icc`](../DirectedPolymer/Frozen/OverlapAndLayerRemoval/B5.lean)

- [Theorem 14.14 · One-layer loss and the overlap at that time](guide/results/DirectedPolymer.expected_log_partitionFunction_increment_le_expected_overlap_on_Icc.md)  
  `import DirectedPolymer.Frozen.OverlapAndLayerRemoval.B6`  
  [`DirectedPolymer.expected_log_partitionFunction_increment_le_expected_overlap_on_Icc`](../DirectedPolymer/Frozen/OverlapAndLayerRemoval/B6.lean)

- [Theorem 14.15 · Finite-volume free energy bound via overlaps at successive durations](guide/results/DirectedPolymer.neg_normalizedFiniteFreeEnergy_le_average_expected_full_path_overlap_on_Icc.md)  
  `import DirectedPolymer.Frozen.OverlapAndLayerRemoval.B7`  
  [`DirectedPolymer.neg_normalizedFiniteFreeEnergy_le_average_expected_full_path_overlap_on_Icc`](../DirectedPolymer/Frozen/OverlapAndLayerRemoval/B7.lean)

<a id="site-weights"></a>

## Site weights, Gaussian disorder and concentration

[Topic guide](guide/topics/weights.md)

### Changing the inverse temperature

- [Theorem 15.1 · Real moments of a normalized site weight](guide/results/DirectedPolymer.normalizedDisorderWeight_real_moment.md)  
  `import DirectedPolymer.Frozen.DisorderMoments.M13_1`  
  [`DirectedPolymer.normalizedDisorderWeight_real_moment`](../DirectedPolymer/Frozen/DisorderMoments/M13_1.lean)

- [Theorem 15.4 · Mixed centered moments at different inverse temperatures](guide/results/DirectedPolymer.normalizedDisorderWeight_mixed_centered_moment.md)  
  `import DirectedPolymer.Frozen.DisorderMoments.M13_2`  
  [`DirectedPolymer.normalizedDisorderWeight_mixed_centered_moment`](../DirectedPolymer/Frozen/DisorderMoments/M13_2.lean)

- [Theorem 15.5 · Right derivative of the normalized weight at zero](guide/results/DirectedPolymer.normalizedDisorderWeight_sub_one_tendsto_Lp.md)  
  `import DirectedPolymer.Frozen.DisorderMoments.M13_3`  
  [`DirectedPolymer.normalizedDisorderWeight_sub_one_tendsto_Lp`](../DirectedPolymer/Frozen/DisorderMoments/M13_3.lean)

- [Theorem 15.6 · Site weight variance as inverse temperature tends to zero](guide/results/DirectedPolymer.normalizedDisorderWeightVariance_tendsto_div_sq.md)  
  `import DirectedPolymer.Frozen.DisorderMoments.M13_4`  
  [`DirectedPolymer.normalizedDisorderWeightVariance_tendsto_div_sq`](../DirectedPolymer/Frozen/DisorderMoments/M13_4.lean)

### Convex functions of Gaussian variables

- [Definition 15.7 · Real probability laws of Ehrhard type](guide/results/Critical2DKPZ.IsEhrhardType.md)  
  `import DirectedPolymer.GaussianConvexity.Critical2DKPZ.Definitions.IsEhrhardType`  
  [`Critical2DKPZ.IsEhrhardType`](../DirectedPolymer/GaussianConvexity/Critical2DKPZ/Definitions/IsEhrhardType.lean)

- [Theorem 15.8 · Laws of convex functions of Gaussian vectors](guide/results/DirectedPolymer.isEhrhardType_map_of_convex_gaussian.md)  
  `import DirectedPolymer.Frozen.GaussianConvexity.G1`  
  [`DirectedPolymer.isEhrhardType_map_of_convex_gaussian`](../DirectedPolymer/Frozen/GaussianConvexity/G1.lean)

- [Theorem 15.9 · Gaussian representation of laws of Ehrhard type](guide/results/DirectedPolymer.isEhrhardType_iff_exists_monotone_convex.md)  
  `import DirectedPolymer.Frozen.GaussianConvexity.G2`  
  [`DirectedPolymer.isEhrhardType_iff_exists_monotone_convex`](../DirectedPolymer/Frozen/GaussianConvexity/G2.lean)

- [Theorem 15.10 · Weak limits of laws of Ehrhard type](guide/results/DirectedPolymer.isEhrhardType_of_tendsto.md)  
  `import DirectedPolymer.Frozen.GaussianConvexity.G3`  
  [`DirectedPolymer.isEhrhardType_of_tendsto`](../DirectedPolymer/Frozen/GaussianConvexity/G3.lean)

- [Theorem 15.11 · Negative exponential moments of laws of Ehrhard type](guide/results/DirectedPolymer.integrable_exp_mul_of_isEhrhardType.md)  
  `import DirectedPolymer.Frozen.GaussianConvexity.G4`  
  [`DirectedPolymer.integrable_exp_mul_of_isEhrhardType`](../DirectedPolymer/Frozen/GaussianConvexity/G4.lean)

- [Theorem 15.12 · Moments of exponentially normalized laws of Ehrhard type](guide/results/DirectedPolymer.isEhrhardType_normalized_moment_bounds.md)  
  `import DirectedPolymer.Frozen.GaussianConvexity.M1`  
  [`DirectedPolymer.isEhrhardType_normalized_moment_bounds`](../DirectedPolymer/Frozen/GaussianConvexity/M1.lean)

- [Theorem 15.13 · Moment bounds for partition functions averaged over starting sites in Gaussian disorder](guide/results/DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian.md)  
  `import DirectedPolymer.Frozen.GaussianPartitionFunction.P3`  
  [`DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian`](../DirectedPolymer/Frozen/GaussianPartitionFunction/P3.lean)

### Free energy and overlap for Gaussian disorder

- [Theorem 15.2 · Derivative of normalized finite-volume free energy in Gaussian disorder](guide/results/DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian.md)  
  `import DirectedPolymer.Frozen.GaussianFreeEnergyOverlap.B`  
  [`DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian`](../DirectedPolymer/Frozen/GaussianFreeEnergyOverlap/B.lean)

- [Theorem 15.14 · Normalized finite-volume free energy as an overlap integral for Gaussian disorder](guide/results/DirectedPolymer.neg_normalizedFiniteFreeEnergy_eq_integral_overlap_gaussian.md)  
  `import DirectedPolymer.Frozen.GaussianFreeEnergyOverlap.C`  
  [`DirectedPolymer.neg_normalizedFiniteFreeEnergy_eq_integral_overlap_gaussian`](../DirectedPolymer/Frozen/GaussianFreeEnergyOverlap/C.lean)

- [Theorem 15.15 · Limiting mean overlap for Gaussian disorder when the normalized free energy is differentiable](guide/results/DirectedPolymer.tendsto_expected_full_path_overlap_of_differentiable_gaussian.md)  
  `import DirectedPolymer.Frozen.GaussianFreeEnergyOverlap.D`  
  [`DirectedPolymer.tendsto_expected_full_path_overlap_of_differentiable_gaussian`](../DirectedPolymer/Frozen/GaussianFreeEnergyOverlap/D.lean)

- [Theorem 15.16 · Quadratic lower bound on −F_N in terms of mean overlap for Gaussian disorder](guide/results/DirectedPolymer.expected_full_path_overlap_sq_le_neg_normalizedFiniteFreeEnergy_gaussian.md)  
  `import DirectedPolymer.Frozen.OverlapAndLayerRemoval.A1`  
  [`DirectedPolymer.expected_full_path_overlap_sq_le_neg_normalizedFiniteFreeEnergy_gaussian`](../DirectedPolymer/Frozen/OverlapAndLayerRemoval/A1.lean)

- [Theorem 15.17 · Vanishing mean overlap at zero normalized free energy for Gaussian disorder of positive variance and β ≠ 0](guide/results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.md)  
  `import DirectedPolymer.Frozen.OverlapAndLayerRemoval.A2`  
  [`DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian`](../DirectedPolymer/Frozen/OverlapAndLayerRemoval/A2.lean)

- [Theorem 15.18 · Vanishing mean maximal overlap on macroscopic intervals at zero normalized free energy for Gaussian disorder of positive variance and β ≠ 0](guide/results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.md)  
  `import DirectedPolymer.Frozen.OverlapAndLayerRemoval.A3`  
  [`DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian`](../DirectedPolymer/Frozen/OverlapAndLayerRemoval/A3.lean)

### Fluctuations of the logarithm

- [Theorem 15.3 · Explicit exponential moment bound for the centered log partition function](guide/results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le_explicit.md)  
  `import DirectedPolymer.Frozen.LogPartitionFunctionConcentration.C1`  
  [`DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le_explicit`](../DirectedPolymer/Frozen/LogPartitionFunctionConcentration/C1.lean)

- [Theorem 15.19 · Explicit tail estimates for the centered log partition function](guide/results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_tail_le_explicit.md)  
  `import DirectedPolymer.Frozen.LogPartitionFunctionConcentration.C2`  
  [`DirectedPolymer.log_pointToPlanePartitionFunction_centered_tail_le_explicit`](../DirectedPolymer/Frozen/LogPartitionFunctionConcentration/C2.lean)

- [Theorem 15.20 · Explicit bound on the expected maximum of absolute centered log partition functions](guide/results/DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le_explicit.md)  
  `import DirectedPolymer.Frozen.LogPartitionFunctionConcentration.C3`  
  [`DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le_explicit`](../DirectedPolymer/Frozen/LogPartitionFunctionConcentration/C3.lean)

<a id="infinite-volume"></a>

## Infinite-volume polymer measures

[Topic guide](guide/topics/infinite.md)

### Transition laws and initial segments

- [Definition 16.4 · Lower limit of the normalized partition function from a general start](guide/results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom`](../DirectedPolymer/InfiniteVolume/NormalizedPointToPlanePartitionFunctionLowerLimitFrom.lean)

- [Definition 16.5 · Infinite-volume initial segment probabilities](guide/results/DirectedPolymer.infiniteVolumePolymerPrefixProbability.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.infiniteVolumePolymerPrefixProbability`](../DirectedPolymer/InfiniteVolume/InfiniteVolumePolymerPrefixProbability.lean)

- [Definition 16.6 · Infinite-volume transition probabilities](guide/results/DirectedPolymer.infiniteVolumePolymerTransitionProbability.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.infiniteVolumePolymerTransitionProbability`](../DirectedPolymer/InfiniteVolume/InfiniteVolumePolymerTransitionProbability.lean)

- [Definition 16.7 · Finite-volume initial segment probabilities](guide/results/DirectedPolymer.polymerPrefixProbability.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.polymerPrefixProbability`](../DirectedPolymer/InfiniteVolume/PolymerPrefixProbability.lean)

- [Theorem 16.8 · Decomposition of the limiting partition function at an intermediate time](guide/results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom_restart.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom_restart`](../DirectedPolymer/Frozen/InfiniteVolume/A1.lean)

- [Theorem 16.9 · One-step transitions in infinite volume](guide/results/DirectedPolymer.infiniteVolumePolymerTransitionProbability_one_step_and_sum.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.infiniteVolumePolymerTransitionProbability_one_step_and_sum`](../DirectedPolymer/Frozen/InfiniteVolume/A2.lean)

- [Theorem 16.10 · Composition of infinite-volume transitions](guide/results/DirectedPolymer.infiniteVolumePolymerTransitionProbability_chapmanKolmogorov.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.infiniteVolumePolymerTransitionProbability_chapmanKolmogorov`](../DirectedPolymer/Frozen/InfiniteVolume/A3.lean)

- [Theorem 16.11 · Consistency of infinite-volume initial segment probabilities](guide/results/DirectedPolymer.infiniteVolumePolymerPrefixProbability_consistent.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.infiniteVolumePolymerPrefixProbability_consistent`](../DirectedPolymer/Frozen/InfiniteVolume/A4.lean)

- [Theorem 16.12 · Finite-volume initial segment probability as a partition function ratio](guide/results/DirectedPolymer.polymerPrefixProbability_eq_partition_function_ratio.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.polymerPrefixProbability_eq_partition_function_ratio`](../DirectedPolymer/Frozen/InfiniteVolume/A5.lean)

- [Theorem 16.1 · Existence of the infinite-volume polymer measure](guide/results/DirectedPolymer.exists_infiniteVolumePolymerMeasure.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.exists_infiniteVolumePolymerMeasure`](../DirectedPolymer/Frozen/InfiniteVolume/A6.lean)

### Convergence and its uniformity

- [Theorem 16.2 · Almost sure convergence in total variation on each fixed initial segment](guide/results/DirectedPolymer.ae_tendsto_polymerPrefixProbability_totalVariation.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.ae_tendsto_polymerPrefixProbability_totalVariation`](../DirectedPolymer/Frozen/InfiniteVolume/A7.lean)

- [Theorem 16.3 · Convergence in mean in total variation, uniformly over initial segment lengths](guide/results/DirectedPolymer.polymerPrefixProbability_totalVariation_uniform.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.polymerPrefixProbability_totalVariation_uniform`](../DirectedPolymer/Frozen/InfiniteVolume/A8.lean)

- [Theorem 16.13 · Almost sure convergence of visit probabilities at a fixed time](guide/results/DirectedPolymer.ae_tendsto_polymerVisitProbability_totalVariation.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.ae_tendsto_polymerVisitProbability_totalVariation`](../DirectedPolymer/Frozen/InfiniteVolume/A9.lean)

### Infinite paths and late meetings

- [Theorem 16.14 · Almost sure convergence to the infinite-volume conditional mean meeting count](guide/results/DirectedPolymer.ae_tendsto_expected_collision_count_infiniteVolume.md)  
  `import DirectedPolymer.Frozen.InfiniteVolume.B1`  
  [`DirectedPolymer.ae_tendsto_expected_collision_count_infiniteVolume`](../DirectedPolymer/Frozen/InfiniteVolume/B1.lean)

- [Theorem 16.15 · Uniform weighted bound on late meetings](guide/results/DirectedPolymer.weighted_expected_collision_count_tail_iSup.md)  
  `import DirectedPolymer.Frozen.InfiniteVolume.C1`  
  [`DirectedPolymer.weighted_expected_collision_count_tail_iSup`](../DirectedPolymer/Frozen/InfiniteVolume/C1.lean)

- [Theorem 16.16 · Weighted mean number of meetings in infinite volume](guide/results/DirectedPolymer.weighted_expected_collision_count_infiniteVolume.md)  
  `import DirectedPolymer.Frozen.InfiniteVolume.C2`  
  [`DirectedPolymer.weighted_expected_collision_count_infiniteVolume`](../DirectedPolymer/Frozen/InfiniteVolume/C2.lean)

- [Theorem 16.17 · Tail bound on the maximal conditional mean number of late meetings](guide/results/DirectedPolymer.measure_iSup_expected_collision_count_tail_ge_le.md)  
  `import DirectedPolymer.Frozen.InfiniteVolume.C3`  
  [`DirectedPolymer.measure_iSup_expected_collision_count_tail_ge_le`](../DirectedPolymer/Frozen/InfiniteVolume/C3.lean)

- [Theorem 16.18 · Vanishing conditional mean of late meetings uniformly over terminal times](guide/results/DirectedPolymer.ae_tendsto_iSup_expected_collision_count_tail_zero.md)  
  `import DirectedPolymer.Frozen.InfiniteVolume.C4`  
  [`DirectedPolymer.ae_tendsto_iSup_expected_collision_count_tail_zero`](../DirectedPolymer/Frozen/InfiniteVolume/C4.lean)

- [Theorem 16.19 · Almost sure convergence of visit probabilities in ℓ² over times and sites](guide/results/DirectedPolymer.ae_tendsto_polymerVisitProbability_sum_squared_error_zero.md)  
  `import DirectedPolymer.Frozen.InfiniteVolume.C5`  
  [`DirectedPolymer.ae_tendsto_polymerVisitProbability_sum_squared_error_zero`](../DirectedPolymer/Frozen/InfiniteVolume/C5.lean)

<a id="invariance"></a>

## Invariance principles and Brownian motion

[Topic guide](guide/topics/paths-limit.md)

### The reference walk and functions of its increments

- [Definition 17.4 · Reference law on infinite sequences of increments](guide/results/DirectedPolymer.referenceWalkIncrementLaw.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.referenceWalkIncrementLaw`](../DirectedPolymer/InvariancePrinciple/ReferenceWalkIncrementLaw.lean)

- [Definition 17.5 · Centered and rescaled path with linear interpolation](guide/results/DirectedPolymer.rescaledWalkPath.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.rescaledWalkPath`](../DirectedPolymer/InvariancePrinciple/RescaledWalkPath.lean)

- [Definition 17.6 · Weighted expectation of a function of the full increment sequence](guide/results/DirectedPolymer.weightedPathExpectation.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.weightedPathExpectation`](../DirectedPolymer/InvariancePrinciple/WeightedPathExpectation.lean)

- [Definition 17.7 · Normalized weighted expectation of a function of the increments](guide/results/DirectedPolymer.polymerExpectation.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.polymerExpectation`](../DirectedPolymer/InvariancePrinciple/PolymerExpectation.lean)

### Replacing the initial increments

- [Theorem 17.8 · Harris inequality on a countable product](guide/results/DirectedPolymer.integral_mul_ge_of_monotone_infinitePi.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.integral_mul_ge_of_monotone_infinitePi`](../DirectedPolymer/Frozen/InvariancePrinciple/A1.lean)

- [Theorem 17.9 · Averaging a weighted path expectation over disorder](guide/results/DirectedPolymer.integrable_weightedPathExpectation_and_integral.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.integrable_weightedPathExpectation_and_integral`](../DirectedPolymer/Frozen/InvariancePrinciple/A2.lean)

- [Theorem 17.10 · Monotonicity of the mean absolute change in weighted path expectations](guide/results/DirectedPolymer.weightedPathExpectation_increment_mono.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.weightedPathExpectation_increment_mono`](../DirectedPolymer/Frozen/InvariancePrinciple/A3.lean)

- [Theorem 17.11 · Probabilities of initial segments under the finite-volume polymer law](guide/results/DirectedPolymer.weightedPathExpectation_one_and_polymerExpectation_cylinder.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.weightedPathExpectation_one_and_polymerExpectation_cylinder`](../DirectedPolymer/Frozen/InvariancePrinciple/A4.lean)

- [Theorem 17.12 · Error bound for replacing the first increments](guide/results/DirectedPolymer.abs_weightedPathExpectation_sub_mean_le.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.abs_weightedPathExpectation_sub_mean_le`](../DirectedPolymer/Frozen/InvariancePrinciple/B1.lean)

- [Theorem 17.13 · Uniform comparison with the reference walk for future increments](guide/results/DirectedPolymer.polymerExpectation_future_increments_uniform.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.polymerExpectation_future_increments_uniform`](../DirectedPolymer/Frozen/InvariancePrinciple/B2.lean)

- [Theorem 17.14 · Comparison of polymer and random walk expectations for functions insensitive to changes in the initial increments](guide/results/DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_uniform.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_uniform`](../DirectedPolymer/Frozen/InvariancePrinciple/B3.lean)

### Transferring a limit law from the reference walk

- [Theorem 17.15 · Transfer of convergence in law from the walk to finite-volume polymer measures](guide/results/DirectedPolymer.polymerExpectation_tendsto_of_referenceWalk.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.polymerExpectation_tendsto_of_referenceWalk`](../DirectedPolymer/Frozen/InvariancePrinciple/C1.lean)

- [Theorem 17.16 · Transfer of convergence in law from the walk to infinite-volume polymer measures](guide/results/DirectedPolymer.infiniteVolumePolymerExpectation_tendsto_of_referenceWalk.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.infiniteVolumePolymerExpectation_tendsto_of_referenceWalk`](../DirectedPolymer/Frozen/InvariancePrinciple/C2.lean)

- [Theorem 17.17 · Finite-volume path limit at a general spatial scale](guide/results/DirectedPolymer.polymerExpectation_rescaledWalkPath_tendsto.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.polymerExpectation_rescaledWalkPath_tendsto`](../DirectedPolymer/Frozen/InvariancePrinciple/C3.lean)

- [Theorem 17.18 · Infinite-volume path limit at a general spatial scale](guide/results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_tendsto.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_tendsto`](../DirectedPolymer/Frozen/InvariancePrinciple/C4.lean)

### Donsker’s theorem for the walk

- [Definition 17.19 · Covariance matrix of a single increment](guide/results/DirectedPolymer.referenceWalkCovariance.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.referenceWalkCovariance`](../DirectedPolymer/Donsker/ReferenceWalkCovariance.lean)

- [Definition 17.20 · Brownian motion with a prescribed covariance matrix](guide/results/DirectedPolymer.IsBrownianMotionLaw.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.IsBrownianMotionLaw`](../DirectedPolymer/Donsker/IsBrownianMotionLaw.lean)

- [Theorem 17.21 · Variance of a linear functional of one increment](guide/results/DirectedPolymer.referenceWalkCovariance_posSemidef_and_variance.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.referenceWalkCovariance_posSemidef_and_variance`](../DirectedPolymer/Frozen/Donsker/A1.lean)

- [Theorem 17.22 · Finite-dimensional convergence of the rescaled walk](guide/results/DirectedPolymer.rescaledWalkPath_finiteDimensional_tendsto.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.rescaledWalkPath_finiteDimensional_tendsto`](../DirectedPolymer/Frozen/Donsker/A2.lean)

- [Theorem 17.23 · Tightness of the rescaled walk on continuous paths](guide/results/DirectedPolymer.rescaledWalkPath_isTightMeasureSet.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.rescaledWalkPath_isTightMeasureSet`](../DirectedPolymer/Frozen/Donsker/A3.lean)

- [Theorem 17.24 · Existence and uniqueness of the Brownian limit law](guide/results/DirectedPolymer.existsUnique_brownianMotionLaw_referenceWalkCovariance.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.existsUnique_brownianMotionLaw_referenceWalkCovariance`](../DirectedPolymer/Frozen/Donsker/B1.lean)

- [Theorem 17.25 · Donsker’s theorem for the centered reference walk](guide/results/DirectedPolymer.rescaledWalkPath_tendstoInDistribution.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.rescaledWalkPath_tendstoInDistribution`](../DirectedPolymer/Frozen/Donsker/B2.lean)

- [Theorem 17.26 · Covariance for simple symmetric walk](guide/results/DirectedPolymer.simpleSymmetricStepDistribution_referenceWalkCovariance.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.simpleSymmetricStepDistribution_referenceWalkCovariance`](../DirectedPolymer/Frozen/Donsker/B3.lean)

- [Theorem 17.27 · Donsker’s theorem for simple symmetric walk](guide/results/DirectedPolymer.simpleSymmetric_rescaledWalkPath_tendstoInDistribution.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.simpleSymmetric_rescaledWalkPath_tendstoInDistribution`](../DirectedPolymer/Frozen/Donsker/B4.lean)

### Brownian limits in weak disorder

- [Theorem 17.1 · Finite-volume invariance principle in mean under weak disorder](guide/results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit`](../DirectedPolymer/Frozen/Donsker/C1.lean)

- [Theorem 17.2 · Infinite-volume invariance principle in mean under weak disorder](guide/results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit`](../DirectedPolymer/Frozen/Donsker/C2.lean)

- [Theorem 17.28 · Brownian limit of finite-volume polymer laws for simple symmetric walk](guide/results/DirectedPolymer.simpleSymmetric_polymerExpectation_rescaledWalkPath_brownian_limit.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.simpleSymmetric_polymerExpectation_rescaledWalkPath_brownian_limit`](../DirectedPolymer/Frozen/Donsker/C3.lean)

- [Theorem 17.29 · Brownian limit of infinite-volume polymer laws for simple symmetric walk](guide/results/DirectedPolymer.simpleSymmetric_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md)  
  `import DirectedPolymer.Donsker`  
  [`DirectedPolymer.simpleSymmetric_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit`](../DirectedPolymer/Frozen/Donsker/C4.lean)

### Maximal inequalities and almost sure convergence

- [Theorem 17.30 · Maximal inequality for weighted expectations of a centered function of the increments](guide/results/DirectedPolymer.weightedPathExpectation_maximal_ineq.md)  
  `import DirectedPolymer.AlmostSureInvariance`  
  [`DirectedPolymer.weightedPathExpectation_maximal_ineq`](../DirectedPolymer/Frozen/AlmostSureInvariance/A1.lean)

- [Theorem 17.31 · Vanishing expected supremum of the error in polymer expectations under weak disorder for bounded functions asymptotically insensitive in mean to initial increments](guide/results/DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_mean_sup.md)  
  `import DirectedPolymer.AlmostSureInvariance`  
  [`DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_mean_sup`](../DirectedPolymer/Frozen/AlmostSureInvariance/A2.lean)

- [Theorem 17.32 · Brownian limit with vanishing mean of the maximal error over terminal times](guide/results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup.md)  
  `import DirectedPolymer.AlmostSureInvariance`  
  [`DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup`](../DirectedPolymer/Frozen/AlmostSureInvariance/A3.lean)

- [Theorem 17.33 · Almost sure decay of the error in polymer expectations under summability assumptions](guide/results/DirectedPolymer.ae_polymerExpectation_sub_referenceWalk_of_summable.md)  
  `import DirectedPolymer.AlmostSureInvariance`  
  [`DirectedPolymer.ae_polymerExpectation_sub_referenceWalk_of_summable`](../DirectedPolymer/Frozen/AlmostSureInvariance/B1.lean)

### Almost sure Brownian limits

- [Theorem 17.34 · Almost sure Brownian limit of finite-volume polymer laws under a polynomial L¹ rate for Wₙ](guide/results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md)  
  `import DirectedPolymer.AlmostSureInvariance`  
  [`DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate`](../DirectedPolymer/Frozen/AlmostSureInvariance/B2.lean)

- [Theorem 17.35 · Almost sure Brownian limit of infinite-volume polymer laws under a polynomial L¹ rate for Wₙ](guide/results/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md)  
  `import DirectedPolymer.AlmostSureInvariance`  
  [`DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_rate`](../DirectedPolymer/Frozen/AlmostSureInvariance/B3.lean)

- [Theorem 17.36 · Rate of convergence in mean of Wₙ in the L² regime](guide/results/DirectedPolymer.normalizedPointToPlane_mean_abs_error_le_of_second_moment.md)  
  `import DirectedPolymer.AlmostSureInvariance`  
  [`DirectedPolymer.normalizedPointToPlane_mean_abs_error_le_of_second_moment`](../DirectedPolymer/Frozen/AlmostSureInvariance/C1.lean)

- [Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](guide/results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)  
  `import DirectedPolymer.AlmostSureInvariance`  
  [`DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment`](../DirectedPolymer/Frozen/AlmostSureInvariance/C2.lean)

- [Theorem 17.37 · Almost sure Brownian limit of infinite-volume polymer laws in the L² regime](guide/results/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)  
  `import DirectedPolymer.AlmostSureInvariance`  
  [`DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment`](../DirectedPolymer/Frozen/AlmostSureInvariance/C3.lean)

- [Theorem 17.38 · Almost sure Brownian limit of finite-volume polymer laws for simple symmetric walk](guide/results/DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)  
  `import DirectedPolymer.AlmostSureInvariance`  
  [`DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment`](../DirectedPolymer/Frozen/AlmostSureInvariance/C4.lean)

- [Theorem 17.39 · Almost sure Brownian limit of infinite-volume polymer laws for simple symmetric walk](guide/results/DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)  
  `import DirectedPolymer.AlmostSureInvariance`  
  [`DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment`](../DirectedPolymer/Frozen/AlmostSureInvariance/C5.lean)

<a id="chaos"></a>

## Polynomial chaos and the polymer expansion

[Topic guide](guide/topics/polynomial.md)

### Expansions and orthogonality

- [Definition 18.4 · Monomial indexed by a finite set](guide/results/DirectedPolymer.chaosMonomial.md)  
  `import DirectedPolymer.PolynomialChaos.ChaosMonomial`  
  [`DirectedPolymer.chaosMonomial`](../DirectedPolymer/PolynomialChaos/ChaosMonomial.lean)

- [Definition 18.1 · Polynomial chaos in mean square](guide/results/DirectedPolymer.HasPolynomialChaos.md)  
  `import DirectedPolymer.PolynomialChaos.HasPolynomialChaos`  
  [`DirectedPolymer.HasPolynomialChaos`](../DirectedPolymer/PolynomialChaos/HasPolynomialChaos.lean)

- [Theorem 18.5 · Orthogonality of monomials on different sets](guide/results/DirectedPolymer.integral_chaosMonomial_mul.md)  
  `import DirectedPolymer.Frozen.PolynomialChaos.PC1_1`  
  [`DirectedPolymer.integral_chaosMonomial_mul`](../DirectedPolymer/Frozen/PolynomialChaos/PC1_1.lean)

- [Theorem 18.6 · Weighted square-summability criterion for polynomial chaos](guide/results/DirectedPolymer.exists_hasPolynomialChaos_iff.md)  
  `import DirectedPolymer.Frozen.PolynomialChaos.PC1_2`  
  [`DirectedPolymer.exists_hasPolynomialChaos_iff`](../DirectedPolymer/Frozen/PolynomialChaos/PC1_2.lean)

- [Theorem 18.7 · Mean and second moment from the coefficients](guide/results/DirectedPolymer.HasPolynomialChaos.moments.md)  
  `import DirectedPolymer.Frozen.PolynomialChaos.PC1_3`  
  [`DirectedPolymer.HasPolynomialChaos.moments`](../DirectedPolymer/Frozen/PolynomialChaos/PC1_3.lean)

- [Theorem 18.8 · Covariance for two fields coupled at each site](guide/results/DirectedPolymer.HasPolynomialChaos.integral_mul.md)  
  `import DirectedPolymer.Frozen.PolynomialChaos.PC1_4`  
  [`DirectedPolymer.HasPolynomialChaos.integral_mul`](../DirectedPolymer/Frozen/PolynomialChaos/PC1_4.lean)

- [Theorem 18.9 · Uniqueness of coefficients for monomials with positive second moment](guide/results/DirectedPolymer.HasPolynomialChaos.ae_eq_iff.md)  
  `import DirectedPolymer.Frozen.PolynomialChaos.PC1_5`  
  [`DirectedPolymer.HasPolynomialChaos.ae_eq_iff`](../DirectedPolymer/Frozen/PolynomialChaos/PC1_5.lean)

- [Theorem 18.10 · Approximation by finite sets of coordinates](guide/results/DirectedPolymer.HasPolynomialChaos.tendsto_powerset.md)  
  `import DirectedPolymer.Frozen.PolynomialChaos.PC1_6`  
  [`DirectedPolymer.HasPolynomialChaos.tendsto_powerset`](../DirectedPolymer/Frozen/PolynomialChaos/PC1_6.lean)

### Projection and resampling

- [Theorem 18.11 · Projection onto a family of monomials](guide/results/DirectedPolymer.HasPolynomialChaos.restrict.md)  
  `import DirectedPolymer.Frozen.PolynomialChaos.PC2_1`  
  [`DirectedPolymer.HasPolynomialChaos.restrict`](../DirectedPolymer/Frozen/PolynomialChaos/PC2_1.lean)

- [Theorem 18.12 · Conditional expectation given selected coordinates](guide/results/DirectedPolymer.HasPolynomialChaos.condExp.md)  
  `import DirectedPolymer.Frozen.PolynomialChaos.PC2_2`  
  [`DirectedPolymer.HasPolynomialChaos.condExp`](../DirectedPolymer/Frozen/PolynomialChaos/PC2_2.lean)

- [Theorem 18.13 · Decomposition into homogeneous components](guide/results/DirectedPolymer.HasPolynomialChaos.exists_homogeneous.md)  
  `import DirectedPolymer.Frozen.PolynomialChaos.PC2_3`  
  [`DirectedPolymer.HasPolynomialChaos.exists_homogeneous`](../DirectedPolymer/Frozen/PolynomialChaos/PC2_3.lean)

- [Theorem 18.14 · Covariance after independent resampling](guide/results/DirectedPolymer.HasPolynomialChaos.resample.md)  
  `import DirectedPolymer.Frozen.PolynomialChaos.PC2_4`  
  [`DirectedPolymer.HasPolynomialChaos.resample`](../DirectedPolymer/Frozen/PolynomialChaos/PC2_4.lean)

### Products indexed by sets

- [Theorem 18.15 · Expansion of weighted sums of products](guide/results/DirectedPolymer.hasPolynomialChaos_sum_prod_one_add.md)  
  `import DirectedPolymer.Frozen.PolynomialChaos.PC3_1`  
  [`DirectedPolymer.hasPolynomialChaos_sum_prod_one_add`](../DirectedPolymer/Frozen/PolynomialChaos/PC3_1.lean)

- [Theorem 18.16 · Weighted intersection identity for inclusion coefficients](guide/results/DirectedPolymer.sum_inclusion_mul_eq_sum_inter.md)  
  `import DirectedPolymer.Frozen.PolynomialChaos.PC3_2`  
  [`DirectedPolymer.sum_inclusion_mul_eq_sum_inter`](../DirectedPolymer/Frozen/PolynomialChaos/PC3_2.lean)

- [Theorem 18.17 · Expansion for a random set of bounded size](guide/results/DirectedPolymer.randomSet_partitionFunction_chaos.md)  
  `import DirectedPolymer.Frozen.PolynomialChaos.PC3_3`  
  [`DirectedPolymer.randomSet_partitionFunction_chaos`](../DirectedPolymer/Frozen/PolynomialChaos/PC3_3.lean)

### Arrival sites and polymer coefficients

- [Definition 18.18 · Arrival times and sites of a path](guide/results/DirectedPolymer.pathArrivalSites.md)  
  `import DirectedPolymer.PolymerChaos.PathArrivalSites`  
  [`DirectedPolymer.pathArrivalSites`](../DirectedPolymer/PolymerChaos/PathArrivalSites.lean)

- [Definition 18.19 · Weighted sum over paths with prescribed arrivals](guide/results/DirectedPolymer.referenceWalkVisitWeight.md)  
  `import DirectedPolymer.PolymerChaos.ReferenceWalkVisitWeight`  
  [`DirectedPolymer.referenceWalkVisitWeight`](../DirectedPolymer/PolymerChaos/ReferenceWalkVisitWeight.lean)

- [Theorem 18.20 · Support and bound for a visit coefficient](guide/results/DirectedPolymer.referenceWalkVisitWeight_support_and_bound.md)  
  `import DirectedPolymer.Frozen.PolymerChaos.PC4_1`  
  [`DirectedPolymer.referenceWalkVisitWeight_support_and_bound`](../DirectedPolymer/Frozen/PolymerChaos/PC4_1.lean)

- [Theorem 18.21 · Visit coefficients from transition probabilities and the expected value of an endpoint function](guide/results/DirectedPolymer.referenceWalkVisitWeight_eq_prod_transition.md)  
  `import DirectedPolymer.Frozen.PolymerChaos.PC4_2`  
  [`DirectedPolymer.referenceWalkVisitWeight_eq_prod_transition`](../DirectedPolymer/Frozen/PolymerChaos/PC4_2.lean)

- [Theorem 18.22 · Independence and moments of centered site weights](guide/results/DirectedPolymer.normalizedDisorderWeight_sub_one_independent_moments.md)  
  `import DirectedPolymer.Frozen.PolymerChaos.PC4_3`  
  [`DirectedPolymer.normalizedDisorderWeight_sub_one_independent_moments`](../DirectedPolymer/Frozen/PolymerChaos/PC4_3.lean)

- [Theorem 18.2 · Polynomial chaos expansion of the normalized partition function](guide/results/DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md)  
  `import DirectedPolymer.Frozen.PolymerChaos.PC4_4`  
  [`DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos`](../DirectedPolymer/Frozen/PolymerChaos/PC4_4.lean)

- [Theorem 18.3 · Second moment at a fixed degree of the polymer expansion](guide/results/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md)  
  `import DirectedPolymer.Frozen.PolymerChaos.PC6_3`  
  [`DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment`](../DirectedPolymer/Frozen/PolymerChaos/PC6_3.lean)

<a id="negative-free-energy"></a>

## Changes of measure and negative free energy

[Topic guide](guide/topics/strong.md)

### A tilt along a path

- [Theorem 19.4 · Pathwise representation of size bias](guide/results/DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_eq_tsum_pathTiltedDisorderMeasure.md)  
  `import DirectedPolymer.Frozen.PathTiltAndSingleCell.PathAverage`  
  [`DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_eq_tsum_pathTiltedDisorderMeasure`](../DirectedPolymer/Frozen/PathTiltAndSingleCell/PathAverage.lean)

- [Theorem 19.5 · Restricting a path tilt to a finite block](guide/results/DirectedPolymer.lintegral_pathTiltedDisorderMeasure_eq_lintegral_block_tilt.md)  
  `import DirectedPolymer.Frozen.PathTiltAndSingleCell.BlockRestriction`  
  [`DirectedPolymer.lintegral_pathTiltedDisorderMeasure_eq_lintegral_block_tilt`](../DirectedPolymer/Frozen/PathTiltAndSingleCell/BlockRestriction.lean)

- [Theorem 19.6 · Separating good and exceptional paths under a tilt](guide/results/DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_le_of_good_paths.md)  
  `import DirectedPolymer.Frozen.PathTiltAndSingleCell.GoodPaths`  
  [`DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_le_of_good_paths`](../DirectedPolymer/Frozen/PathTiltAndSingleCell/GoodPaths.lean)

- [Theorem 19.7 · Weighted criterion for negative free energy on one starting cell](guide/results/DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction_one_cell.md)  
  `import DirectedPolymer.Frozen.PathTiltAndSingleCell.WeightedCriterion`  
  [`DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction_one_cell`](../DirectedPolymer/Frozen/PathTiltAndSingleCell/WeightedCriterion.lean)

- [Theorem 19.1 · Single-event criterion for negative normalized free energy](guide/results/DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell.md)  
  `import DirectedPolymer.Frozen.PathTiltAndSingleCell.EventCriterion`  
  [`DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell`](../DirectedPolymer/Frozen/PathTiltAndSingleCell/EventCriterion.lean)

- [Theorem 19.8 · Single-event criterion at exponent one half for negative normalized free energy](guide/results/DirectedPolymer.normalizedFreeEnergy_le_neg_two_mul_log_two_div_of_sizeBiasedDisorderMeasure_event.md)  
  `import DirectedPolymer.Frozen.PathTiltAndSingleCell.HalfMomentCriterion`  
  [`DirectedPolymer.normalizedFreeEnergy_le_neg_two_mul_log_two_div_of_sizeBiasedDisorderMeasure_event`](../DirectedPolymer/Frozen/PathTiltAndSingleCell/HalfMomentCriterion.lean)

### Exceedances and fractional moments

- [Theorem 19.9 · Lower bound on event mass under a change of measure](guide/results/DirectedPolymer.mul_measure_le_withDensity_of_le_on.md)  
  `import DirectedPolymer.Frozen.ShortBlockTails.WeightedMeasureLowerBound`  
  [`DirectedPolymer.mul_measure_le_withDensity_of_le_on`](../DirectedPolymer/Frozen/ShortBlockTails/WeightedMeasureLowerBound.lean)

- [Theorem 19.10 · Tail probabilities under size bias](guide/results/DirectedPolymer.mul_probability_lt_normalizedPointToPlanePartitionFunction_le_sizeBiasedDisorderMeasure.md)  
  `import DirectedPolymer.Frozen.ShortBlockTails.SizeBiasedTail`  
  [`DirectedPolymer.mul_probability_lt_normalizedPointToPlanePartitionFunction_le_sizeBiasedDisorderMeasure`](../DirectedPolymer/Frozen/ShortBlockTails/SizeBiasedTail.lean)

- [Theorem 19.11 · Union bound for a block exceedance](guide/results/DirectedPolymer.probability_blockPartitionFunctionExceedanceEvent_le.md)  
  `import DirectedPolymer.Frozen.ShortBlockTails.ExceedanceProbability`  
  [`DirectedPolymer.probability_blockPartitionFunctionExceedanceEvent_le`](../DirectedPolymer/Frozen/ShortBlockTails/ExceedanceProbability.lean)

- [Theorem 19.12 · Probability of no block exceedance under size bias](guide/results/DirectedPolymer.sizeBiasedDisorderMeasure_compl_blockPartitionFunctionExceedanceEvent_le.md)  
  `import DirectedPolymer.Frozen.ShortBlockTails.SizeBiasedComplement`  
  [`DirectedPolymer.sizeBiasedDisorderMeasure_compl_blockPartitionFunctionExceedanceEvent_le`](../DirectedPolymer/Frozen/ShortBlockTails/SizeBiasedComplement.lean)

- [Theorem 19.13 · Fractional moment bound from a block event](guide/results/DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_block_tail.md)  
  `import DirectedPolymer.Frozen.ShortBlockTails.FractionalMomentBound`  
  [`DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_block_tail`](../DirectedPolymer/Frozen/ShortBlockTails/FractionalMomentBound.lean)

- [Theorem 19.14 · Decay of fractional moments from a short-block tail bound](guide/results/DirectedPolymer.tendsto_mul_integral_rpow_of_logarithmic_short_block_tail.md)  
  `import DirectedPolymer.Frozen.ShortBlockTails.FractionalMomentDecay`  
  [`DirectedPolymer.tendsto_mul_integral_rpow_of_logarithmic_short_block_tail`](../DirectedPolymer/Frozen/ShortBlockTails/FractionalMomentDecay.lean)

- [Theorem 19.15 · Short-block criterion for negative normalized free energy](guide/results/DirectedPolymer.normalizedFreeEnergy_neg_of_logarithmic_short_block_tail.md)  
  `import DirectedPolymer.Frozen.ShortBlockTails.NegativeFreeEnergy`  
  [`DirectedPolymer.normalizedFreeEnergy_neg_of_logarithmic_short_block_tail`](../DirectedPolymer/Frozen/ShortBlockTails/NegativeFreeEnergy.lean)

### Suprema of point-to-point partition functions and the restart argument

- [Definition 19.16 · Supremum of the normalized point-to-plane partition function up to a fixed time](guide/results/DirectedPolymer.normalizedPointToPlanePartitionFunctionSupremum.md)  
  `import DirectedPolymer.Frozen.StrongDisorderGap.A1`  
  [`DirectedPolymer.normalizedPointToPlanePartitionFunctionSupremum`](../DirectedPolymer/StrongDisorderGap/NormalizedPointToPlanePartitionFunctionSupremum.lean)

- [Definition 19.17 · Supremum of the normalized point-to-point partition function over times and endpoints](guide/results/DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum.md)  
  `import DirectedPolymer.Frozen.StrongDisorderGap.A1`  
  [`DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum`](../DirectedPolymer/StrongDisorderGap/NormalizedPointToPointPartitionFunctionSupremum.lean)

- [Theorem 19.18 · Almost everywhere measurability and mean bounds for suprema of normalized partition functions](guide/results/DirectedPolymer.normalizedPartitionFunctionSuprema_first_moment_bounds.md)  
  `import DirectedPolymer.Frozen.StrongDisorderGap.A1`  
  [`DirectedPolymer.normalizedPartitionFunctionSuprema_first_moment_bounds`](../DirectedPolymer/Frozen/StrongDisorderGap/A1.lean)

- [Theorem 19.19 · Restarting when a normalized point-to-point partition function exceeds a threshold](guide/results/DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum_restart.md)  
  `import DirectedPolymer.Frozen.StrongDisorderGap.A2`  
  [`DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum_restart`](../DirectedPolymer/Frozen/StrongDisorderGap/A2.lean)

- [Theorem 19.20 · Iteration of the restart bound for normalized point-to-point partition functions](guide/results/DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum_restart_pow.md)  
  `import DirectedPolymer.Frozen.StrongDisorderGap.A3`  
  [`DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum_restart_pow`](../DirectedPolymer/Frozen/StrongDisorderGap/A3.lean)

- [Theorem 19.21 · Short-block tail bounds from large values of point-to-point partition functions](guide/results/DirectedPolymer.logarithmic_short_block_tail_of_arbitrarily_large_endpoint_exceedances.md)  
  `import DirectedPolymer.Frozen.StrongDisorderGap.A4`  
  [`DirectedPolymer.logarithmic_short_block_tail_of_arbitrarily_large_endpoint_exceedances`](../DirectedPolymer/Frozen/StrongDisorderGap/A4.lean)

### Comparing the two maxima

- [Definition 19.22 · Truncated collision Green function](guide/results/DirectedPolymer.truncatedCollisionGreenFunction.md)  
  `import DirectedPolymer.AlmostSureInvariance`  
  [`DirectedPolymer.truncatedCollisionGreenFunction`](../DirectedPolymer/StrongDisorderGap/TruncatedCollisionGreenFunction.lean)

- [Theorem 19.23 · Identities for the truncated collision Green function](guide/results/DirectedPolymer.truncatedCollisionGreenFunction_identities.md)  
  `import DirectedPolymer.AlmostSureInvariance`  
  [`DirectedPolymer.truncatedCollisionGreenFunction_identities`](../DirectedPolymer/Frozen/StrongDisorderGap/B1.lean)

- [Theorem 19.24 · Uniform comparison of expected point-to-plane and point-to-point suprema](guide/results/DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison_uniform.md)  
  `import DirectedPolymer.Frozen.StrongDisorderGap.B4`  
  [`DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison_uniform`](../DirectedPolymer/Frozen/StrongDisorderGap/B4.lean)

- [Theorem 19.25 · Comparison of expected partition function suprema for a fixed walk](guide/results/DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison.md)  
  `import DirectedPolymer.Frozen.StrongDisorderGap.B5`  
  [`DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison`](../DirectedPolymer/Frozen/StrongDisorderGap/B5.lean)

- [Theorem 19.26 · Infinite expectation of the supremum of normalized point-to-point partition functions](guide/results/DirectedPolymer.expected_normalizedPointToPointPartitionFunctionSupremum_eq_top.md)  
  `import DirectedPolymer.Frozen.StrongDisorderGap.B6`  
  [`DirectedPolymer.expected_normalizedPointToPointPartitionFunctionSupremum_eq_top`](../DirectedPolymer/Frozen/StrongDisorderGap/B6.lean)

- [Theorem 19.27 · Lower bounds for the tail of the point-to-point supremum at arbitrarily high levels](guide/results/DirectedPolymer.arbitrarily_large_endpoint_exceedances_of_strongDisorder.md)  
  `import DirectedPolymer.Frozen.StrongDisorderGap.B7`  
  [`DirectedPolymer.arbitrarily_large_endpoint_exceedances_of_strongDisorder`](../DirectedPolymer/Frozen/StrongDisorderGap/B7.lean)

- [Theorem 19.28 · Short-block tails in strong disorder](guide/results/DirectedPolymer.logarithmic_short_block_tail_of_strongDisorder.md)  
  `import DirectedPolymer.Frozen.StrongDisorderGap.C1`  
  [`DirectedPolymer.logarithmic_short_block_tail_of_strongDisorder`](../DirectedPolymer/Frozen/StrongDisorderGap/C1.lean)

### Criticality and the disorder phases

- [Theorem 19.29 · Negative normalized free energy in strong disorder when σ(β)² G > 1](guide/results/DirectedPolymer.normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green.md)  
  `import DirectedPolymer.Frozen.StrongDisorderGap.C2`  
  [`DirectedPolymer.normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green`](../DirectedPolymer/Frozen/StrongDisorderGap/C2.lean)

- [Theorem 19.30 · Equivalence of strong and very strong disorder above the second-moment threshold](guide/results/DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt.md)  
  `import DirectedPolymer.Frozen.StrongDisorderGap.C3`  
  [`DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt`](../DirectedPolymer/Frozen/StrongDisorderGap/C3.lean)

- [Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold](guide/results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md)  
  `import DirectedPolymer.Frozen.StrongDisorderGap.C4`  
  [`DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt`](../DirectedPolymer/Frozen/StrongDisorderGap/C4.lean)

- [Theorem 19.31 · Weak disorder at criticality above the second-moment threshold](guide/results/DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt.md)  
  `import DirectedPolymer.Frozen.StrongDisorderGap.C5`  
  [`DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt`](../DirectedPolymer/Frozen/StrongDisorderGap/C5.lean)

- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](guide/results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md)  
  `import DirectedPolymer.Frozen.StrongDisorderGap.C6`  
  [`DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg`](../DirectedPolymer/Frozen/StrongDisorderGap/C6.lean)

- [Theorem 19.32 · Weak disorder at the critical inverse temperature for simple symmetric walk](guide/results/DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature.md)  
  `import DirectedPolymer.Frozen.StrongDisorderGap.C7`  
  [`DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature`](../DirectedPolymer/Frozen/StrongDisorderGap/C7.lean)
