# Directed Polymer, SHF and KPZ · index of results

This edition focuses on directed polymers in random environments. We plan to add results on the stochastic heat flow (SHF) and the Kardar–Parisi–Zhang (KPZ) equation in future editions.

[Compare all theorems](comparisons.html) · [Structured comparisons](comparisons.json)

[Search the bibliography](bibliography.html) · [Browse the reading list](bibliography.md) · [BibTeX for 74 works](bibliography.bib) · [Library BibTeX](citations/library.bib) · [Structured bibliography](bibliography.json)

## Compare a result with the literature

Use the number as a string. In comparisons.json select entries by categories, topic or work in citations. Look up work identifiers in bibliography.json. The same record appears under comparison_review in each theorem JSON. For example, search for “weaker moment assumptions” or “uniformity over terminal times”. Read the exact statement, assumptions and qualifications on the linked page before using a result. Never infer novelty. Compare each direction of an equivalence separately. Keep open questions and the version actually read with the source. A comparison in a related topic is not evidence for this theorem.

Resolve cite_this_result.bibliography and pages from the guide root. Resolve dependency_map links in the individual result JSON relative to the result directory. Use cite_this_result for the numbered library citation. For featured comparisons it also supplies suggested prose, LaTeX and a combined bibliography. Attribute the mathematics to the cited authors and the software to the versioned library title. Cite only what you actually use. The DOI for library version 0.1.0 is 10.5281/zenodo.25719403. Use cite_this_result.release_doi for this version and cite_this_result.public_url for the result page. The guide does not track whether the DOI link is active.


[Numbered index](numbers.html) · [Numbers and exact names](numbers.json) · [Library BibTeX](citations/library.bib)

Give the library reference in the form [DP, Theorem 12.1]. Match the complete number as a string, including the kind when supplied. Use the exact Lean name in code. Distinguish references to DP from those to the manuscript and the literature. If the source is unclear, ask which the reader means.

[Dependency maps](maps.html) · [All 518 names and links](dependencies.json)

Each result record links to an individual map with type and body references, later uses and separate shared proof steps. Use the public imports and names in your Lean project.

Reader’s guide · Source checks of 25 December 2026 · 518 entries · Lean 4.35.0

[Agent guide](AGENT-GUIDE.md) · [Search by title](index.html) · [Examples](examples.html) · [Catalogue](catalogue.json)

Start with mathematical titles. Filenames use exact Lean names. Each topic index lists imports, lookup commands and links to individual Markdown pages and structured records.

## [Paths and partition functions](topics/paths.md)

Choose the terminal condition, normalize a path weight or find the law of the endpoint.

- [Abbreviation 1.4 · Site in the integer lattice](results/DirectedPolymer.LatticeSite.md) · `DirectedPolymer.LatticeSite`

- [Abbreviation 1.5 · Finite sequence of walk increments](results/DirectedPolymer.PathIncrements.md) · `DirectedPolymer.PathIncrements`

- [Definition 1.6 · Walk position at a given time](results/DirectedPolymer.pathPosition.md) · `DirectedPolymer.pathPosition`

- [Definition 1.7 · Reference probability of an increment sequence](results/DirectedPolymer.referencePathProbability.md) · `DirectedPolymer.referencePathProbability`

- [Definition 1.8 · Product of site weights along a path](results/DirectedPolymer.pathWeight.md) · `DirectedPolymer.pathWeight`

- [Definition 1.9 · Unnormalized mass of a path](results/DirectedPolymer.unnormalizedPolymerWeight.md) · `DirectedPolymer.unnormalizedPolymerWeight`

- [Definition 1.10 · Partition function with a fixed endpoint](results/DirectedPolymer.pointToPointPartitionFunction.md) · `DirectedPolymer.pointToPointPartitionFunction`

- [Definition 1.1 · Partition function with a free endpoint](results/DirectedPolymer.pointToPlanePartitionFunction.md) · `DirectedPolymer.pointToPlanePartitionFunction`

- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum`

- [Theorem 1.12 · Positivity of the point-to-plane partition function](results/DirectedPolymer.pointToPlanePartitionFunction_pos.md) · `DirectedPolymer.pointToPlanePartitionFunction_pos`

- [Definition 1.13 · Polymer measure on paths](results/DirectedPolymer.polymerMeasure.md) · `DirectedPolymer.polymerMeasure`

- [Definition 1.14 · Gibbs weight at a single site](results/DirectedPolymer.gibbsFactor.md) · `DirectedPolymer.gibbsFactor`

- [Definition 1.15 · Simple symmetric increment law](results/DirectedPolymer.simpleSymmetricStepDistribution.md) · `DirectedPolymer.simpleSymmetricStepDistribution`

- [Theorem 1.16 · Finiteness of the point-to-plane partition function for finitely supported steps](results/DirectedPolymer.pointToPlanePartitionFunction_ne_top_of_finite_support.md) · `DirectedPolymer.pointToPlanePartitionFunction_ne_top_of_finite_support`

- [Theorem 1.17 · Finiteness of the point-to-point partition function for finitely supported steps](results/DirectedPolymer.pointToPointPartitionFunction_ne_top_of_finite_support.md) · `DirectedPolymer.pointToPointPartitionFunction_ne_top_of_finite_support`

- [Theorem 1.18 · Point-to-point partition function at zero duration](results/DirectedPolymer.pointToPointPartitionFunction_zero_duration.md) · `DirectedPolymer.pointToPointPartitionFunction_zero_duration`

- [Theorem 1.19 · Point-to-plane partition function at zero duration](results/DirectedPolymer.pointToPlanePartitionFunction_zero_duration.md) · `DirectedPolymer.pointToPlanePartitionFunction_zero_duration`

- [Theorem 1.20 · Concatenation with fixed endpoints](results/DirectedPolymer.pointToPointPartitionFunction_concatenation.md) · `DirectedPolymer.pointToPointPartitionFunction_concatenation`

- [Theorem 1.21 · Concatenation with a free endpoint](results/DirectedPolymer.pointToPlanePartitionFunction_concatenation.md) · `DirectedPolymer.pointToPlanePartitionFunction_concatenation`

- [Theorem 1.2 · Endpoint distribution of a finite polymer](results/DirectedPolymer.polymerMeasure_endpoint_probability.md) · `DirectedPolymer.polymerMeasure_endpoint_probability`

- [Definition 1.22 · Partition function with a terminal condition](results/DirectedPolymer.partitionFunctionWithTerminalCondition.md) · `DirectedPolymer.partitionFunctionWithTerminalCondition`

- [Definition 1.23 · Polymer law with a terminal condition](results/DirectedPolymer.polymerMeasureWithTerminalCondition.md) · `DirectedPolymer.polymerMeasureWithTerminalCondition`

- [Theorem 1.24 · Effect of one site weight on the partition function](results/DirectedPolymer.partitionFunction_mul_site_weight.md) · `DirectedPolymer.partitionFunction_mul_site_weight`

- [Theorem 1.25 · Effect of one site weight on a polymer expectation](results/DirectedPolymer.polymerExpectation_mul_site_weight.md) · `DirectedPolymer.polymerExpectation_mul_site_weight`

- [Theorem 1.26 · Visit probability after changing the disorder at one site](results/DirectedPolymer.polymerVisitProbability_update_site_from_zero.md) · `DirectedPolymer.polymerVisitProbability_update_site_from_zero`

- [Theorem 1.27 · Single-site derivative of the log partition function](results/DirectedPolymer.hasDerivAt_log_partitionFunction_update_site.md) · `DirectedPolymer.hasDerivAt_log_partitionFunction_update_site`

- [Theorem 1.28 · Single-site derivative of a polymer expectation](results/DirectedPolymer.hasDerivAt_polymerExpectation_update_site.md) · `DirectedPolymer.hasDerivAt_polymerExpectation_update_site`

- [Theorem 1.29 · Squared derivatives of the log partition function and visit probabilities](results/DirectedPolymer.sum_sq_deriv_log_partitionFunction_eq_sum_sq_visit.md) · `DirectedPolymer.sum_sq_deriv_log_partitionFunction_eq_sum_sq_visit`

- [Theorem 1.30 · Squared derivatives of the log partition function and expected interval overlap](results/DirectedPolymer.sum_sq_deriv_log_pointToPlane_eq_expectedIntervalOverlap.md) · `DirectedPolymer.sum_sq_deriv_log_pointToPlane_eq_expectedIntervalOverlap`

- [Definition 1.31 · Forward polymer transition probabilities](results/DirectedPolymer.forwardPolymerTransitionProbability.md) · `DirectedPolymer.forwardPolymerTransitionProbability`

- [Definition 1.32 · Backward polymer transition probabilities](results/DirectedPolymer.backwardPolymerTransitionProbability.md) · `DirectedPolymer.backwardPolymerTransitionProbability`

- [Theorem 1.33 · Forward Markov property of the polymer](results/DirectedPolymer.polymerMeasure_future_given_past.md) · `DirectedPolymer.polymerMeasure_future_given_past`

- [Theorem 1.34 · Backward Markov property of the polymer](results/DirectedPolymer.polymerMeasure_past_given_future.md) · `DirectedPolymer.polymerMeasure_past_given_future`

- [Theorem 1.35 · Forward transitions from partition functions](results/DirectedPolymer.forwardPolymerTransitionProbability_eq_partition_function_ratio.md) · `DirectedPolymer.forwardPolymerTransitionProbability_eq_partition_function_ratio`

- [Theorem 1.36 · One-step forward polymer transition](results/DirectedPolymer.forwardPolymerTransitionProbability_one_step.md) · `DirectedPolymer.forwardPolymerTransitionProbability_one_step`

- [Theorem 1.37 · One-step backward polymer transition](results/DirectedPolymer.backwardPolymerTransitionProbability_one_step.md) · `DirectedPolymer.backwardPolymerTransitionProbability_one_step`

- [Theorem 1.38 · Composition of forward polymer transitions](results/DirectedPolymer.forwardPolymerTransitionProbability_chapmanKolmogorov.md) · `DirectedPolymer.forwardPolymerTransitionProbability_chapmanKolmogorov`

- [Theorem 1.39 · Composition of backward polymer transitions](results/DirectedPolymer.backwardPolymerTransitionProbability_chapmanKolmogorov.md) · `DirectedPolymer.backwardPolymerTransitionProbability_chapmanKolmogorov`

- [Definition 1.40 · First return probability at a fixed time](results/DirectedPolymer.referenceWalkFirstReturnProbability.md) · `DirectedPolymer.referenceWalkFirstReturnProbability`

- [Definition 1.41 · Probability of return to the origin](results/DirectedPolymer.referenceWalkReturnProbability.md) · `DirectedPolymer.referenceWalkReturnProbability`

- [Definition 1.42 · Probability that two walks meet again](results/DirectedPolymer.referenceWalkMeetingProbability.md) · `DirectedPolymer.referenceWalkMeetingProbability`

- [Theorem 1.43 · First return decomposition](results/DirectedPolymer.referenceWalk_first_return_renewal.md) · `DirectedPolymer.referenceWalk_first_return_renewal`

- [Theorem 1.44 · First meeting and first return of the difference walk](results/DirectedPolymer.referenceWalkFirstReturnProbability_differenceStepDistribution.md) · `DirectedPolymer.referenceWalkFirstReturnProbability_differenceStepDistribution`

- [Theorem 1.45 · Meeting probability via the difference walk](results/DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability.md) · `DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability`

- [Theorem 1.46 · Meeting probability for simple symmetric walks](results/DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability.md) · `DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability`

- [Theorem 1.47 · Limiting tail probabilities for the number of meetings](results/DirectedPolymer.tendsto_referenceWalk_collision_probabilities.md) · `DirectedPolymer.tendsto_referenceWalk_collision_probabilities`

- [Theorem 1.48 · Distribution of the total number of meetings](results/DirectedPolymer.referenceWalk_total_collisions_geometric.md) · `DirectedPolymer.referenceWalk_total_collisions_geometric`

- [Theorem 1.49 · Expected number of meetings from the probability of meeting again](results/DirectedPolymer.referenceWalkCollisionGreenFunction_eq_meeting_probability_div.md) · `DirectedPolymer.referenceWalkCollisionGreenFunction_eq_meeting_probability_div`

- [Theorem 1.50 · Second-moment criterion via the meeting probability](results/DirectedPolymer.normalizedPointToPlane_second_moment_iff_meeting_probability.md) · `DirectedPolymer.normalizedPointToPlane_second_moment_iff_meeting_probability`

- [Theorem 1.51 · Second-moment criterion via exponential moments](results/DirectedPolymer.normalizedPointToPlane_second_moment_iff_exp_mul_meeting_probability.md) · `DirectedPolymer.normalizedPointToPlane_second_moment_iff_exp_mul_meeting_probability`

- [Definition 1.52 · Annealed free energy](results/DirectedPolymer.annealedFreeEnergy.md) · `DirectedPolymer.annealedFreeEnergy`

- [Definition 1.53 · Normalized site weight](results/DirectedPolymer.normalizedDisorderWeight.md) · `DirectedPolymer.normalizedDisorderWeight`

- [Definition 1.54 · Field of normalized site weights](results/DirectedPolymer.normalizedGibbsFactor.md) · `DirectedPolymer.normalizedGibbsFactor`

- [Definition 1.55 · Normalized partition function with a fixed endpoint](results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · `DirectedPolymer.normalizedPointToPointPartitionFunction`

- [Definition 1.3 · Normalized partition function with a free endpoint](results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · `DirectedPolymer.normalizedPointToPlanePartitionFunction`

- [Definition 1.56 · Transition probability of the reference walk](results/DirectedPolymer.referenceWalkTransitionProbability.md) · `DirectedPolymer.referenceWalkTransitionProbability`

- [Definition 1.57 · Disorder filtration](results/DirectedPolymer.disorderFiltration.md) · `DirectedPolymer.disorderFiltration`

- [Theorem 1.58 · Mean of a normalized site weight](results/DirectedPolymer.normalizedDisorderWeight_mean_one.md) · `DirectedPolymer.normalizedDisorderWeight_mean_one`

- [Theorem 1.59 · Partition functions with normalized site weights](results/DirectedPolymer.normalizedPartitionFunctions_eq_partitionFunctions_with_normalized_weights.md) · `DirectedPolymer.normalizedPartitionFunctions_eq_partitionFunctions_with_normalized_weights`

- [Theorem 1.60 · Mean normalized point-to-plane partition function](results/DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md) · `DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment`

- [Theorem 1.61 · Mean normalized point-to-point partition function](results/DirectedPolymer.normalizedPointToPointPartitionFunction_first_moment.md) · `DirectedPolymer.normalizedPointToPointPartitionFunction_first_moment`

- [Theorem 1.62 · Martingale property of the normalized partition function](results/DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property.md) · `DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property`

- [Theorem 1.63 · Real-valued martingale version of the normalized partition function](results/DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction.md) · `DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction`

## [Random walks and collisions](topics/walks.md)

Find meeting probabilities, summability thresholds and bounds on the displacement of a walk.

- [Definition 2.4 · Increment law of the difference walk](results/DirectedPolymer.differenceStepDistribution.md) · `DirectedPolymer.differenceStepDistribution`

- [Definition 2.1 · Affine dimension of the step support](results/DirectedPolymer.stepDistributionSupportAffineDimension.md) · `DirectedPolymer.stepDistributionSupportAffineDimension`

- [Theorem 2.5 · Composition of reference walk transitions](results/DirectedPolymer.referenceWalkTransitionProbability_concatenation.md) · `DirectedPolymer.referenceWalkTransitionProbability_concatenation`

- [Theorem 2.6 · Meeting probability via return at a fixed time](results/DirectedPolymer.referenceWalkCollisionProbability_eq_difference_return_probability.md) · `DirectedPolymer.referenceWalkCollisionProbability_eq_difference_return_probability`

- [Theorem 2.7 · Meeting probability via even-time return for symmetric increments](results/DirectedPolymer.referenceWalkCollisionProbability_eq_return_probability_of_symmetric.md) · `DirectedPolymer.referenceWalkCollisionProbability_eq_return_probability_of_symmetric`

- [Theorem 2.8 · Transition bound in terms of affine dimension](results/DirectedPolymer.referenceWalkTransitionProbability_upper.md) · `DirectedPolymer.referenceWalkTransitionProbability_upper`

- [Theorem 2.9 · Sufficient condition for summability of weighted collision probabilities](results/DirectedPolymer.referenceWalkCollisionProbability_rpow_summable.md) · `DirectedPolymer.referenceWalkCollisionProbability_rpow_summable`

- [Theorem 2.10 · Positivity of the collision sum](results/DirectedPolymer.referenceWalkCollisionGreenFunction_pos.md) · `DirectedPolymer.referenceWalkCollisionGreenFunction_pos`

- [Theorem 2.11 · Finite collision sum in affine dimension at least three](results/DirectedPolymer.referenceWalkCollisionGreenFunction_lt_top.md) · `DirectedPolymer.referenceWalkCollisionGreenFunction_lt_top`

- [Theorem 2.12 · Finite time-weighted collision sum in affine dimension at least five](results/DirectedPolymer.referenceWalkCollisionProbability_first_moment_summable.md) · `DirectedPolymer.referenceWalkCollisionProbability_first_moment_summable`

- [Theorem 2.13 · Affine dimension for simple symmetric walk](results/DirectedPolymer.stepDistributionSupportAffineDimension_simpleSymmetric.md) · `DirectedPolymer.stepDistributionSupportAffineDimension_simpleSymmetric`

- [Theorem 2.14 · Meeting and even-time return for simple symmetric walk](results/DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_eq_return_probability.md) · `DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_eq_return_probability`

- [Theorem 2.15 · Transition bound for simple symmetric walk](results/DirectedPolymer.referenceWalkTransitionProbability_simpleSymmetric_upper.md) · `DirectedPolymer.referenceWalkTransitionProbability_simpleSymmetric_upper`

- [Theorem 2.16 · Weighted collision sum for simple symmetric walk](results/DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_rpow_summable.md) · `DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_rpow_summable`

- [Theorem 2.2 · Finite collision sum for simple symmetric walks in dimension at least three](results/DirectedPolymer.referenceWalkCollisionGreenFunction_simpleSymmetric_lt_top.md) · `DirectedPolymer.referenceWalkCollisionGreenFunction_simpleSymmetric_lt_top`

- [Theorem 2.17 · Finite time-weighted collision sum for simple symmetric walks in d ≥ 5](results/DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_first_moment_summable.md) · `DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_first_moment_summable`

- [Theorem 2.18 · Two-sided bounds on the probability of meeting at a fixed time](results/DirectedPolymer.referenceWalkCollisionProbability_two_sided_of_memLp.md) · `DirectedPolymer.referenceWalkCollisionProbability_two_sided_of_memLp`

- [Theorem 2.19 · Gaussian upper bound for transition probabilities](results/DirectedPolymer.referenceWalkTransitionProbability_gaussian_upper.md) · `DirectedPolymer.referenceWalkTransitionProbability_gaussian_upper`

- [Theorem 2.20 · Exponential bound for the maximum displacement](results/DirectedPolymer.referenceWalk_maximal_displacement_le_of_subgaussian.md) · `DirectedPolymer.referenceWalk_maximal_displacement_le_of_subgaussian`

- [Definition 2.21 · Half-open lattice cells](results/DirectedPolymer.coarseLatticeCell.md) · `DirectedPolymer.coarseLatticeCell`

- [Theorem 2.22 · Kolmogorov’s maximal inequality for vectors](results/DirectedPolymer.kolmogorov_maximal_inequality.md) · `DirectedPolymer.kolmogorov_maximal_inequality`

- [Theorem 2.23 · Tail bound for the maximum displacement of a centered walk with finite step variance](results/DirectedPolymer.referenceWalk_maximal_displacement_le.md) · `DirectedPolymer.referenceWalk_maximal_displacement_le`

- [Theorem 2.24 · Tail bound for displacement between two times for a centered walk with finite step variance](results/DirectedPolymer.referenceWalk_displacement_le.md) · `DirectedPolymer.referenceWalk_displacement_le`

- [Theorem 2.25 · First and second moments of a simple symmetric step](results/DirectedPolymer.simpleSymmetricStepDistribution_mean_and_second_moment.md) · `DirectedPolymer.simpleSymmetricStepDistribution_mean_and_second_moment`

- [Theorem 2.26 · Tail bound for the maximum displacement of a simple symmetric walk](results/DirectedPolymer.referenceWalk_maximal_displacement_simpleSymmetric_le.md) · `DirectedPolymer.referenceWalk_maximal_displacement_simpleSymmetric_le`

- [Theorem 2.27 · Tail bound for displacement between two times for a simple symmetric walk](results/DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le.md) · `DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le`

- [Theorem 2.28 · Exponential bound for displacement between two times](results/DirectedPolymer.referenceWalk_displacement_le_of_subgaussian.md) · `DirectedPolymer.referenceWalk_displacement_le_of_subgaussian`

- [Theorem 2.29 · Subgaussian bound for a simple symmetric step](results/DirectedPolymer.simpleSymmetricStepDistribution_hasSubgaussianMGF.md) · `DirectedPolymer.simpleSymmetricStepDistribution_hasSubgaussianMGF`

- [Theorem 2.30 · Exponential displacement bound for simple symmetric walk](results/DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le_exp.md) · `DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le_exp`

- [Theorem 2.31 · Bound on the probability of ending in a specified cell](results/DirectedPolymer.referenceWalk_probability_coarseLatticeCell_le.md) · `DirectedPolymer.referenceWalk_probability_coarseLatticeCell_le`

- [Theorem 2.32 · Uniform tail bound for powers of endpoint probabilities of distant cells](results/DirectedPolymer.referenceWalk_coarseLatticeCell_fractional_moment_tail.md) · `DirectedPolymer.referenceWalk_coarseLatticeCell_fractional_moment_tail`

- [Theorem 2.3 · Summability of weighted collision probabilities](results/DirectedPolymer.referenceWalkCollisionProbability_rpow_summable_iff_of_memLp.md) · `DirectedPolymer.referenceWalkCollisionProbability_rpow_summable_iff_of_memLp`

## [Martingales and disorder phases](topics/phases.md)

Relate the normalized partition function to its limit, uniform integrability and the disorder phase.

- [Definition 3.4 · Critical inverse temperature for weak disorder](results/DirectedPolymer.criticalInverseTemperature.md) · `DirectedPolymer.criticalInverseTemperature`

- [Theorem 3.5 · Monotonicity of truncated means in inverse temperature](results/DirectedPolymer.lintegral_min_normalizedPointToPlanePartitionFunction_le_of_inverseTemperature_le.md) · `DirectedPolymer.lintegral_min_normalizedPointToPlanePartitionFunction_le_of_inverseTemperature_le`

- [Theorem 3.6 · Truncated mean criterion for strong disorder](results/DirectedPolymer.strongDisorder_iff_tendsto_lintegral_min_one_zero.md) · `DirectedPolymer.strongDisorder_iff_tendsto_lintegral_min_one_zero`

- [Theorem 3.7 · Reduction of both disorder phases to the origin in the product environment](results/DirectedPolymer.disorderPhases_iff_canonical.md) · `DirectedPolymer.disorderPhases_iff_canonical`

- [Theorem 3.8 · Weak disorder at zero inverse temperature](results/DirectedPolymer.weakDisorder_zero.md) · `DirectedPolymer.weakDisorder_zero`

- [Theorem 3.9 · Weak disorder at lower inverse temperatures](results/DirectedPolymer.weakDisorder_of_inverseTemperature_le.md) · `DirectedPolymer.weakDisorder_of_inverseTemperature_le`

- [Theorem 3.10 · Strong disorder at higher inverse temperatures](results/DirectedPolymer.strongDisorder_of_inverseTemperature_le.md) · `DirectedPolymer.strongDisorder_of_inverseTemperature_le`

- [Theorem 3.3 · Weak disorder below the critical point](results/DirectedPolymer.weakDisorder_of_lt_criticalInverseTemperature.md) · `DirectedPolymer.weakDisorder_of_lt_criticalInverseTemperature`

- [Theorem 3.11 · Strong disorder above the critical point](results/DirectedPolymer.strongDisorder_of_criticalInverseTemperature_lt.md) · `DirectedPolymer.strongDisorder_of_criticalInverseTemperature_lt`

- [Definition 3.12 · Space and time shifts of the environment](results/DirectedPolymer.environmentShift.md) · `DirectedPolymer.environmentShift`

- [Definition 3.1 · Weak disorder](results/DirectedPolymer.WeakDisorder.md) · `DirectedPolymer.WeakDisorder`

- [Definition 3.13 · Strong disorder](results/DirectedPolymer.StrongDisorder.md) · `DirectedPolymer.StrongDisorder`

- [Theorem 3.14 · Composition of environment shifts](results/DirectedPolymer.environmentShift_zero_and_comp.md) · `DirectedPolymer.environmentShift_zero_and_comp`

- [Theorem 3.15 · Translation of partition functions](results/DirectedPolymer.partitionFunctions_environmentShift.md) · `DirectedPolymer.partitionFunctions_environmentShift`

- [Theorem 3.16 · Translation of normalized partition functions](results/DirectedPolymer.normalizedPartitionFunctions_environmentShift.md) · `DirectedPolymer.normalizedPartitionFunctions_environmentShift`

- [Theorem 3.17 · Shift invariance of the disorder law](results/DirectedPolymer.environmentShift_preserves_iid_law.md) · `DirectedPolymer.environmentShift_preserves_iid_law`

- [Theorem 3.18 · Disorder phases from the lower limit of the normalized partition function](results/DirectedPolymer.disorderPhases_iff_lowerLimit.md) · `DirectedPolymer.disorderPhases_iff_lowerLimit`

- [Theorem 3.19 · Zero-one law for weak disorder](results/DirectedPolymer.disorder_zero_one_law.md) · `DirectedPolymer.disorder_zero_one_law`

- [Theorem 3.2 · Uniform integrability criterion for weak disorder](results/DirectedPolymer.disorderPhases_iff_uniformIntegrable.md) · `DirectedPolymer.disorderPhases_iff_uniformIntegrable`

- [Theorem 3.20 · Invariance of the phase under shifts](results/DirectedPolymer.disorderPhases_environmentShift.md) · `DirectedPolymer.disorderPhases_environmentShift`

- [Definition 3.21 · Lower limit of the normalized partition functions](results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit.md) · `DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit`

- [Theorem 3.22 · Almost sure convergence of the normalized partition function](results/DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit.md) · `DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit`

- [Theorem 3.23 · Uniform integrability and preservation of the mean](results/DirectedPolymer.normalizedPointToPlanePartitionFunction_uniformIntegrable_iff.md) · `DirectedPolymer.normalizedPointToPlanePartitionFunction_uniformIntegrable_iff`

- [Theorem 3.24 · Convergence of fractional moments of the normalized partition function](results/DirectedPolymer.normalizedPointToPlanePartitionFunction_fractional_moments_tendsto.md) · `DirectedPolymer.normalizedPointToPlanePartitionFunction_fractional_moments_tendsto`

- [Theorem 3.25 · Maximal and fractional moments in strong disorder](results/DirectedPolymer.normalizedPointToPlanePartitionFunction_strong_disorder_consequences.md) · `DirectedPolymer.normalizedPointToPlanePartitionFunction_strong_disorder_consequences`

## [Second moments and convergence](topics/second-moments.md)

Check the sharp criterion, estimate the error in mean square or study a predicted endpoint.

- [Definition 4.4 · Collision count at positive times](results/DirectedPolymer.pathCollisionLocalTime.md) · `DirectedPolymer.pathCollisionLocalTime`

- [Definition 4.5 · Meeting probability at a fixed time](results/DirectedPolymer.referenceWalkCollisionProbability.md) · `DirectedPolymer.referenceWalkCollisionProbability`

- [Definition 4.6 · Collision Green function](results/DirectedPolymer.referenceWalkCollisionGreenFunction.md) · `DirectedPolymer.referenceWalkCollisionGreenFunction`

- [Definition 4.7 · Variance of a normalized site weight](results/DirectedPolymer.normalizedDisorderWeightVariance.md) · `DirectedPolymer.normalizedDisorderWeightVariance`

- [Theorem 4.8 · Meeting probability from transition probabilities](results/DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.md) · `DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq`

- [Theorem 4.9 · Finiteness of the variance of a normalized site weight](results/DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance.md) · `DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance`

- [Theorem 4.10 · Second moment from the collision count](results/DirectedPolymer.normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment.md) · `DirectedPolymer.normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment`

- [Theorem 4.11 · Geometric bound on exponential moments of the collision count](results/DirectedPolymer.referenceWalk_collision_moment_le_of_variance_mul_green_lt_one.md) · `DirectedPolymer.referenceWalk_collision_moment_le_of_variance_mul_green_lt_one`

- [Theorem 4.12 · Exact limit of the collision generating function](results/DirectedPolymer.referenceWalk_collision_moment_monotone_and_iSup.md) · `DirectedPolymer.referenceWalk_collision_moment_monotone_and_iSup`

- [Theorem 4.1 · Sharp second-moment criterion](results/DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.md) · `DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion`

- [Theorem 4.13 · Weak disorder under the second-moment condition](results/DirectedPolymer.normalizedPointToPlane_second_moment_bound_and_weakDisorder.md) · `DirectedPolymer.normalizedPointToPlane_second_moment_bound_and_weakDisorder`

- [Theorem 4.14 · Collision criterion for convergence in L²](results/DirectedPolymer.normalizedPointToPlane_tendsto_L2_iff_variance_mul_green_lt_one.md) · `DirectedPolymer.normalizedPointToPlane_tendsto_L2_iff_variance_mul_green_lt_one`

- [Theorem 4.15 · Second moment of the limit in the L² regime](results/DirectedPolymer.normalizedPointToPlane_limit_second_moment_of_variance_mul_green_lt_one.md) · `DirectedPolymer.normalizedPointToPlane_limit_second_moment_of_variance_mul_green_lt_one`

- [Theorem 4.16 · Infinite second moment of the limit outside the L² regime in weak disorder](results/DirectedPolymer.normalizedPointToPlane_limit_second_moment_eq_top_of_weakDisorder.md) · `DirectedPolymer.normalizedPointToPlane_limit_second_moment_eq_top_of_weakDisorder`

- [Theorem 4.17 · Supremum of the mean squared deviation of Wₙ from one](results/DirectedPolymer.normalizedPointToPlane_iSup_mean_square_deviation_from_one.md) · `DirectedPolymer.normalizedPointToPlane_iSup_mean_square_deviation_from_one`

- [Theorem 4.3 · Uniform second-moment bounds at small inverse temperature](results/DirectedPolymer.normalizedPointToPlane_uniform_small_beta_and_weakDisorder.md) · `DirectedPolymer.normalizedPointToPlane_uniform_small_beta_and_weakDisorder`

- [Theorem 4.2 · Bounded second moments and convergence in L²](results/DirectedPolymer.normalizedPointToPlanePartitionFunction_bounded_second_moments_iff_tendsto_L2.md) · `DirectedPolymer.normalizedPointToPlanePartitionFunction_bounded_second_moments_iff_tendsto_L2`

- [Theorem 4.18 · Mean squared error from the second moment of the limit](results/DirectedPolymer.normalizedPointToPlanePartitionFunction_limit_second_moment_and_mean_square_error.md) · `DirectedPolymer.normalizedPointToPlanePartitionFunction_limit_second_moment_and_mean_square_error`

- [Theorem 4.19 · L² convergence under the second-moment condition](results/DirectedPolymer.normalizedPointToPlanePartitionFunction_tendsto_L2_of_variance_mul_green_lt_one.md) · `DirectedPolymer.normalizedPointToPlanePartitionFunction_tendsto_L2_of_variance_mul_green_lt_one`

- [Theorem 4.20 · Tail of a defective renewal measure](results/DirectedPolymer.tendsto_renewalMassFunction_tail_div_gap_tail.md) · `DirectedPolymer.tendsto_renewalMassFunction_tail_div_gap_tail`

- [Theorem 4.21 · Asymptotic ratio of the mean squared error to the tail sum of collision probabilities](results/DirectedPolymer.normalizedPointToPlane_tendsto_mean_square_error_div_collision_tail.md) · `DirectedPolymer.normalizedPointToPlane_tendsto_mean_square_error_div_collision_tail`

- [Theorem 4.22 · Two-sided power bounds for the mean squared error](results/DirectedPolymer.normalizedPointToPlane_mean_square_error_two_sided_of_memLp.md) · `DirectedPolymer.normalizedPointToPlane_mean_square_error_two_sided_of_memLp`

- [Theorem 4.23 · Centered log partition function under normalization](results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_eq_normalized.md) · `DirectedPolymer.log_pointToPlanePartitionFunction_centered_eq_normalized`

- [Theorem 4.24 · Exponential moment bound near zero for the centered log partition function](results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le.md) · `DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le`

- [Theorem 4.25 · Two-sided deviations of the log partition function](results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_tail_le.md) · `DirectedPolymer.log_pointToPlanePartitionFunction_centered_tail_le`

- [Theorem 4.26 · Expected maximum of absolute centered log partition functions](results/DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le.md) · `DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le`

- [Definition 4.27 · Predictive endpoint distribution](results/DirectedPolymer.predictiveEndpointProbability.md) · `DirectedPolymer.predictiveEndpointProbability`

- [Definition 4.28 · Predictive endpoint overlap](results/DirectedPolymer.predictiveEndpointOverlap.md) · `DirectedPolymer.predictiveEndpointOverlap`

- [Theorem 4.29 · Normalization of the predictive endpoint distribution](results/DirectedPolymer.predictiveEndpointProbability_normalization_and_overlap_bounds.md) · `DirectedPolymer.predictiveEndpointProbability_normalization_and_overlap_bounds`

- [Theorem 4.30 · Partition function ratio after adding one layer](results/DirectedPolymer.normalizedPointToPlane_ratio_eq_predictive_weighted_mean.md) · `DirectedPolymer.normalizedPointToPlane_ratio_eq_predictive_weighted_mean`

- [Theorem 4.31 · Bounds on the first two moments of minus the logarithm of a weighted mean](results/DirectedPolymer.weightedMean_log_expectation_and_second_moment_le.md) · `DirectedPolymer.weightedMean_log_expectation_and_second_moment_le`

- [Theorem 4.32 · Lower bound on minus the expected logarithm of a weighted mean](results/DirectedPolymer.weightedMean_neg_log_expectation_ge.md) · `DirectedPolymer.weightedMean_neg_log_expectation_ge`

- [Theorem 4.33 · Finite-volume free energy and predictive overlap](results/DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds.md) · `DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds`

- [Theorem 4.34 · Uniform bounds on free energy via predictive overlap](results/DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc.md) · `DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc`

## [Free energy and critical points](topics/free-energy.md)

Find the two critical inverse temperatures, results on free energy and fixed-interval overlap identities.

- [Definition 5.4 · Density for a finite exponential tilt](results/DirectedPolymer.finiteEnvironmentTiltDensity.md) · `DirectedPolymer.finiteEnvironmentTiltDensity`

- [Theorem 5.5 · Mean of the product density for exponential tilting](results/DirectedPolymer.integrable_finiteEnvironmentTiltDensity_and_integral_eq_one.md) · `DirectedPolymer.integrable_finiteEnvironmentTiltDensity_and_integral_eq_one`

- [Theorem 5.6 · Probability measure under a finite exponential tilt](results/DirectedPolymer.finite_environment_tilt_eq_withDensity_and_isProbabilityMeasure.md) · `DirectedPolymer.finite_environment_tilt_eq_withDensity_and_isProbabilityMeasure`

- [Theorem 5.7 · Independence and one-site laws after tilting](results/DirectedPolymer.iIndepFun_and_identDistrib_finite_environment_tilt.md) · `DirectedPolymer.iIndepFun_and_identDistrib_finite_environment_tilt`

- [Theorem 5.8 · Moments of the product density for exponential tilting](results/DirectedPolymer.integrable_finiteEnvironmentTiltDensity_rpow_and_integral_eq.md) · `DirectedPolymer.integrable_finiteEnvironmentTiltDensity_rpow_and_integral_eq`

- [Theorem 5.9 · Exponential bound on the cost of small tilts](results/DirectedPolymer.exists_uniform_finite_environment_tilt_cost_bound.md) · `DirectedPolymer.exists_uniform_finite_environment_tilt_cost_bound`

- [Theorem 5.10 · Bounding a fractional moment under the original law by a change of measure](results/DirectedPolymer.integrable_rpow_and_integral_rpow_le_finite_environment_tilt.md) · `DirectedPolymer.integrable_rpow_and_integral_rpow_le_finite_environment_tilt`

- [Definition 5.11 · Polymer visit probability](results/DirectedPolymer.polymerVisitProbability.md) · `DirectedPolymer.polymerVisitProbability`

- [Definition 5.12 · Overlap with a fixed path](results/DirectedPolymer.conditionalOverlap.md) · `DirectedPolymer.conditionalOverlap`

- [Definition 5.13 · Expected overlap on a time interval](results/DirectedPolymer.expectedIntervalOverlap.md) · `DirectedPolymer.expectedIntervalOverlap`

- [Theorem 5.14 · Normalization of visit probabilities](results/DirectedPolymer.polymerVisitProbability_normalization_and_bounds.md) · `DirectedPolymer.polymerVisitProbability_normalization_and_bounds`

- [Theorem 5.15 · Visit probability from two partition functions](results/DirectedPolymer.polymerVisitProbability_eq_partition_function_ratio.md) · `DirectedPolymer.polymerVisitProbability_eq_partition_function_ratio`

- [Theorem 5.16 · Bounds on conditional and expected interval overlap](results/DirectedPolymer.conditionalOverlap_and_expectedIntervalOverlap_bounds.md) · `DirectedPolymer.conditionalOverlap_and_expectedIntervalOverlap_bounds`

- [Theorem 5.17 · Conditional overlap as an expected fraction of meetings](results/DirectedPolymer.conditionalOverlap_eq_polymer_expectation_of_path_overlap.md) · `DirectedPolymer.conditionalOverlap_eq_polymer_expectation_of_path_overlap`

- [Theorem 5.18 · Averaging the conditional overlap](results/DirectedPolymer.tsum_polymerMeasure_mul_conditionalOverlap_eq_expectedIntervalOverlap.md) · `DirectedPolymer.tsum_polymerMeasure_mul_conditionalOverlap_eq_expectedIntervalOverlap`

- [Theorem 5.19 · Interval overlap of two independent polymer paths](results/DirectedPolymer.expectedIntervalOverlap_eq_two_independent_polymer_paths.md) · `DirectedPolymer.expectedIntervalOverlap_eq_two_independent_polymer_paths`

- [Definition 5.20 · Normalized finite-volume free energy](results/DirectedPolymer.normalizedFiniteFreeEnergy.md) · `DirectedPolymer.normalizedFiniteFreeEnergy`

- [Definition 5.21 · Sum of moments of normalized point-to-point partition functions over endpoints](results/DirectedPolymer.normalizedPointToPointPartitionFunctionMomentSum.md) · `DirectedPolymer.normalizedPointToPointPartitionFunctionMomentSum`

- [Theorem 5.22 · Positivity and log integrability of the partition function](results/DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log.md) · `DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log`

- [Theorem 5.23 · Bounds on normalized finite-volume free energy](results/DirectedPolymer.normalizedFiniteFreeEnergy_bounds.md) · `DirectedPolymer.normalizedFiniteFreeEnergy_bounds`

- [Theorem 5.24 · Superadditivity of the expected log partition function](results/DirectedPolymer.expected_log_normalizedPointToPlanePartitionFunction_superadditive.md) · `DirectedPolymer.expected_log_normalizedPointToPlanePartitionFunction_superadditive`

- [Theorem 5.25 · Common limit of the expected logarithm of Wₙ per step](results/DirectedPolymer.exists_unique_normalized_free_energy_limit.md) · `DirectedPolymer.exists_unique_normalized_free_energy_limit`

- [Theorem 5.26 · Deterministic limit of the logarithm of Wₙ per step](results/DirectedPolymer.exists_unique_normalized_free_energy_ae_L1_limit.md) · `DirectedPolymer.exists_unique_normalized_free_energy_ae_L1_limit`

- [Theorem 5.27 · Negative normalized free energy from fractional moments of point-to-point partition functions](results/DirectedPolymer.normalized_free_energy_neg_of_endpoint_fractional_moment_sum_lt_one.md) · `DirectedPolymer.normalized_free_energy_neg_of_endpoint_fractional_moment_sum_lt_one`

- [Definition 5.1 · Normalized limiting free energy](results/DirectedPolymer.normalizedFreeEnergy.md) · `DirectedPolymer.normalizedFreeEnergy`

- [Theorem 5.28 · Limit, supremum and bounds for normalized free energy](results/DirectedPolymer.normalizedFreeEnergy_characterization.md) · `DirectedPolymer.normalizedFreeEnergy_characterization`

- [Theorem 5.29 · Finite-volume free energy independent of starting site and probability space](results/DirectedPolymer.normalizedFiniteFreeEnergy_eq_of_iid_laws.md) · `DirectedPolymer.normalizedFiniteFreeEnergy_eq_of_iid_laws`

- [Theorem 5.30 · Almost sure and mean convergence to normalized free energy](results/DirectedPolymer.normalizedFreeEnergy_ae_L1_limit.md) · `DirectedPolymer.normalizedFreeEnergy_ae_L1_limit`

- [Theorem 5.31 · Free energy at inverse temperature zero](results/DirectedPolymer.normalizedFreeEnergy_zero.md) · `DirectedPolymer.normalizedFreeEnergy_zero`

- [Theorem 5.32 · Monotonicity of normalized free energy](results/DirectedPolymer.normalizedFreeEnergy_le_of_temperature_le.md) · `DirectedPolymer.normalizedFreeEnergy_le_of_temperature_le`

- [Theorem 5.33 · Limit of the unnormalized free energy](results/DirectedPolymer.original_expected_log_partition_function_tendsto.md) · `DirectedPolymer.original_expected_log_partition_function_tendsto`

- [Definition 5.34 · Critical inverse temperature for bounded second moments](results/DirectedPolymer.l2CriticalInverseTemperature.md) · `DirectedPolymer.l2CriticalInverseTemperature`

- [Theorem 5.35 · Convexity of finite-volume free energy before normalization](results/DirectedPolymer.finiteFreeEnergy_convex.md) · `DirectedPolymer.finiteFreeEnergy_convex`

- [Theorem 5.36 · Convexity of limiting free energy before normalization](results/DirectedPolymer.freeEnergy_convex.md) · `DirectedPolymer.freeEnergy_convex`

- [Theorem 5.37 · Variation of finite-volume normalized free energy](results/DirectedPolymer.normalizedFiniteFreeEnergy_sub_bounds.md) · `DirectedPolymer.normalizedFiniteFreeEnergy_sub_bounds`

- [Theorem 5.38 · Variation of limiting normalized free energy](results/DirectedPolymer.normalizedFreeEnergy_sub_bounds.md) · `DirectedPolymer.normalizedFreeEnergy_sub_bounds`

- [Theorem 5.39 · Continuity and uniform convergence of free energies](results/DirectedPolymer.freeEnergy_continuous_and_tendstoUniformly.md) · `DirectedPolymer.freeEnergy_continuous_and_tendstoUniformly`

- [Theorem 5.2 · Zero normalized free energy up to the critical point](results/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature.md) · `DirectedPolymer.normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature`

- [Theorem 5.40 · Monotonicity of the variance of a normalized weight](results/DirectedPolymer.normalizedDisorderWeightVariance_mono_and_strictMono_of_finite.md) · `DirectedPolymer.normalizedDisorderWeightVariance_mono_and_strictMono_of_finite`

- [Theorem 5.41 · Strict collision bound below the second-moment threshold](results/DirectedPolymer.variance_mul_collisionGreenFunction_lt_one_of_lt_l2CriticalInverseTemperature.md) · `DirectedPolymer.variance_mul_collisionGreenFunction_lt_one_of_lt_l2CriticalInverseTemperature`

- [Theorem 5.42 · Reverse collision bound above the second-moment threshold](results/DirectedPolymer.one_lt_variance_mul_collisionGreenFunction_of_l2CriticalInverseTemperature_lt.md) · `DirectedPolymer.one_lt_variance_mul_collisionGreenFunction_of_l2CriticalInverseTemperature_lt`

- [Theorem 5.43 · Second-moment threshold via uniform moment bounds](results/DirectedPolymer.l2CriticalInverseTemperature_eq_sSup_of_bounded_second_moments.md) · `DirectedPolymer.l2CriticalInverseTemperature_eq_sSup_of_bounded_second_moments`

- [Theorem 5.44 · The second-moment threshold is at most the weak-disorder threshold](results/DirectedPolymer.l2CriticalInverseTemperature_le_criticalInverseTemperature.md) · `DirectedPolymer.l2CriticalInverseTemperature_le_criticalInverseTemperature`

- [Theorem 5.45 · Positivity criterion for the second-moment threshold](results/DirectedPolymer.l2CriticalInverseTemperature_pos_iff.md) · `DirectedPolymer.l2CriticalInverseTemperature_pos_iff`

- [Theorem 5.46 · Positive thresholds in affine dimension at least three](results/DirectedPolymer.criticalInverseTemperatures_pos_of_three_le_supportAffineDimension.md) · `DirectedPolymer.criticalInverseTemperatures_pos_of_three_le_supportAffineDimension`

- [Theorem 5.3 · Collision bound at the second-moment threshold](results/DirectedPolymer.l2CriticalInverseTemperature_endpoint.md) · `DirectedPolymer.l2CriticalInverseTemperature_endpoint`

## [Visits and overlap](topics/overlap.md)

Compare endpoint and predictive overlap, choose a path of high overlap or condition on a bridge.

- [Theorem 6.1 · Predictive and endpoint overlap at successive times](results/DirectedPolymer.predictiveEndpointOverlap_comparison_with_endpointOverlap.md) · `DirectedPolymer.predictiveEndpointOverlap_comparison_with_endpointOverlap`

- [Theorem 6.4 · Almost sure summability of endpoint and predictive overlaps on the event W∞ > 0](results/DirectedPolymer.summable_endpointOverlap_of_positive_partitionFunction_limit_ae.md) · `DirectedPolymer.summable_endpointOverlap_of_positive_partitionFunction_limit_ae`

- [Theorem 6.5 · Strong disorder and almost sure divergence of the endpoint overlap series](results/DirectedPolymer.strongDisorder_iff_not_summable_endpointOverlap.md) · `DirectedPolymer.strongDisorder_iff_not_summable_endpointOverlap`

- [Theorem 6.6 · Cumulative predictive overlap and the negative logarithm of Wₙ](results/DirectedPolymer.neg_log_normalizedPointToPlane_eventually_comparable_to_predictiveEndpointOverlap.md) · `DirectedPolymer.neg_log_normalizedPointToPlane_eventually_comparable_to_predictiveEndpointOverlap`

- [Definition 6.7 · Polymer bridge between two specified sites](results/DirectedPolymer.pointToPointPolymerMeasure.md) · `DirectedPolymer.pointToPointPolymerMeasure`

- [Definition 6.8 · Increments of a path segment](results/DirectedPolymer.pathSegmentIncrements.md) · `DirectedPolymer.pathSegmentIncrements`

- [Theorem 6.9 · Maximal overlap for a countable path law](results/DirectedPolymer.expected_overlap_bounds_for_path_law.md) · `DirectedPolymer.expected_overlap_bounds_for_path_law`

- [Theorem 6.10 · Conditional overlap bound for a fixed path](results/DirectedPolymer.conditionalOverlap_sq_le_expectedIntervalOverlap.md) · `DirectedPolymer.conditionalOverlap_sq_le_expectedIntervalOverlap`

- [Theorem 6.2 · Existence of a path with at least average overlap](results/DirectedPolymer.exists_mem_support_expectedIntervalOverlap_le_conditionalOverlap.md) · `DirectedPolymer.exists_mem_support_expectedIntervalOverlap_le_conditionalOverlap`

- [Theorem 6.11 · Expected interval overlap via maximal conditional overlap](results/DirectedPolymer.expectedIntervalOverlap_bounds_by_iSup_conditionalOverlap.md) · `DirectedPolymer.expectedIntervalOverlap_bounds_by_iSup_conditionalOverlap`

- [Theorem 6.12 · Reachable endpoints and positivity of the partition function](results/DirectedPolymer.pointToPointPartitionFunction_pos_iff.md) · `DirectedPolymer.pointToPointPartitionFunction_pos_iff`

- [Theorem 6.13 · Probability of a path under a polymer bridge](results/DirectedPolymer.pointToPointPolymerMeasure_apply.md) · `DirectedPolymer.pointToPointPolymerMeasure_apply`

- [Theorem 6.3 · Polymer bridge by conditioning on the endpoint](results/DirectedPolymer.polymerMeasure_filter_endpoint_eq_pointToPointPolymerMeasure.md) · `DirectedPolymer.polymerMeasure_filter_endpoint_eq_pointToPointPolymerMeasure`

- [Theorem 6.14 · One-time marginal of a polymer bridge](results/DirectedPolymer.pointToPointPolymerMeasure_position.md) · `DirectedPolymer.pointToPointPolymerMeasure_position`

- [Theorem 6.15 · Two-time marginal of a polymer with a free endpoint](results/DirectedPolymer.polymerMeasure_two_positions.md) · `DirectedPolymer.polymerMeasure_two_positions`

- [Theorem 6.16 · Conditional independence of three polymer segments](results/DirectedPolymer.polymerMeasure_filter_two_positions.md) · `DirectedPolymer.polymerMeasure_filter_two_positions`

- [Theorem 6.17 · Conditional independence of three bridge segments](results/DirectedPolymer.pointToPointPolymerMeasure_filter_two_positions.md) · `DirectedPolymer.pointToPointPolymerMeasure_filter_two_positions`

- [Theorem 6.18 · Bridge law of a segment given the exterior](results/DirectedPolymer.pathSegmentIncrements_given_exterior.md) · `DirectedPolymer.pathSegmentIncrements_given_exterior`

- [Definition 6.19 · Removal of one time layer](results/DirectedPolymer.weightWithoutTimeLayer.md) · `DirectedPolymer.weightWithoutTimeLayer`

## [Changes of measure and coarse graining](topics/changes-of-measure.md)

Estimate fractional moments, bias the field by a partition function or use a block estimate.

- [Theorem 7.4 · Normalized free energy bound from geometric bounds on moments](results/DirectedPolymer.normalizedFreeEnergy_le_of_geometric_moment_bound.md) · `DirectedPolymer.normalizedFreeEnergy_le_of_geometric_moment_bound`

- [Theorem 7.5 · Fractional moment iteration over a partition into cells](results/DirectedPolymer.fractional_moment_bound_of_coarse_graining.md) · `DirectedPolymer.fractional_moment_bound_of_coarse_graining`

- [Theorem 7.6 · Weighted block criterion for negative normalized free energy](results/DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction.md) · `DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction`

- [Theorem 7.1 · Fractional power of a finite sum](results/DirectedPolymer.rpow_sum_abs_le_sum_rpow_abs.md) · `DirectedPolymer.rpow_sum_abs_le_sum_rpow_abs`

- [Theorem 7.7 · Fractional power of a nonnegative infinite sum](results/DirectedPolymer.rpow_tsum_le_tsum_rpow.md) · `DirectedPolymer.rpow_tsum_le_tsum_rpow`

- [Theorem 7.8 · Hölder’s inequality with a change of measure](results/DirectedPolymer.integrable_rpow_and_integral_rpow_le_change_of_measure.md) · `DirectedPolymer.integrable_rpow_and_integral_rpow_le_change_of_measure`

- [Theorem 7.9 · Jensen’s inequality for fractional moments](results/DirectedPolymer.integrable_rpow_and_integral_rpow_le.md) · `DirectedPolymer.integrable_rpow_and_integral_rpow_le`

- [Theorem 7.10 · Uniform bound for a convolution inequality](results/DirectedPolymer.le_div_one_sub_tsum_of_renewal_convolution_inequality.md) · `DirectedPolymer.le_div_one_sub_tsum_of_renewal_convolution_inequality`

- [Theorem 7.11 · Uniform bound for a delayed recursion](results/DirectedPolymer.le_div_one_sub_of_finite_block_recursion.md) · `DirectedPolymer.le_div_one_sub_of_finite_block_recursion`

- [Theorem 7.12 · Square-root moment bound from a short-block tail](results/DirectedPolymer.exists_small_sqrt_moment_simpleSymmetric_of_logarithmic_short_block_tail.md) · `DirectedPolymer.exists_small_sqrt_moment_simpleSymmetric_of_logarithmic_short_block_tail`

- [Definition 7.13 · Exceedance event over successive blocks](results/DirectedPolymer.blockPartitionFunctionExceedanceEvent.md) · `DirectedPolymer.blockPartitionFunctionExceedanceEvent`

- [Definition 7.14 · Logarithmic short-block tail condition](results/DirectedPolymer.HasLogarithmicShortBlockTail.md) · `DirectedPolymer.HasLogarithmicShortBlockTail`

- [Definition 7.2 · Size bias by the normalized partition function](results/DirectedPolymer.sizeBiasedDisorderMeasure.md) · `DirectedPolymer.sizeBiasedDisorderMeasure`

- [Theorem 7.15 · Event probabilities under size bias](results/DirectedPolymer.sizeBiasedDisorderMeasure_spec.md) · `DirectedPolymer.sizeBiasedDisorderMeasure_spec`

- [Theorem 7.16 · Size bias over an empty interval](results/DirectedPolymer.sizeBiasedDisorderMeasure_self.md) · `DirectedPolymer.sizeBiasedDisorderMeasure_self`

- [Theorem 7.17 · Nonnegative integrals under size bias](results/DirectedPolymer.lintegral_sizeBiasedDisorderMeasure.md) · `DirectedPolymer.lintegral_sizeBiasedDisorderMeasure`

- [Theorem 7.18 · Integrability under size bias](results/DirectedPolymer.integrable_sizeBiasedDisorderMeasure_iff.md) · `DirectedPolymer.integrable_sizeBiasedDisorderMeasure_iff`

- [Theorem 7.19 · Real expectations under size bias](results/DirectedPolymer.integral_sizeBiasedDisorderMeasure.md) · `DirectedPolymer.integral_sizeBiasedDisorderMeasure`

- [Theorem 7.20 · Fractional moment of a density via an event](results/DirectedPolymer.lintegral_rpow_le_of_withDensity_event.md) · `DirectedPolymer.lintegral_rpow_le_of_withDensity_event`

- [Theorem 7.21 · Fractional moment bound for the normalized partition function via an event](results/DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_sizeBiasedDisorderMeasure_event.md) · `DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_sizeBiasedDisorderMeasure_event`

- [Definition 7.22 · Joint measure of the path and environment under size bias](results/DirectedPolymer.sizeBiasedPathDisorderMeasure.md) · `DirectedPolymer.sizeBiasedPathDisorderMeasure`

- [Theorem 7.23 · Environment marginal under size bias](results/DirectedPolymer.sizeBiasedPathDisorderMeasure_map_snd.md) · `DirectedPolymer.sizeBiasedPathDisorderMeasure_map_snd`

- [Theorem 7.24 · Path marginal under size bias](results/DirectedPolymer.sizeBiasedPathDisorderMeasure_spec.md) · `DirectedPolymer.sizeBiasedPathDisorderMeasure_spec`

- [Definition 7.25 · Sites visited by the distinguished path](results/DirectedPolymer.spineSites.md) · `DirectedPolymer.spineSites`

- [Definition 7.26 · Tilting the field along a fixed path](results/DirectedPolymer.pathTiltedDisorderMeasure.md) · `DirectedPolymer.pathTiltedDisorderMeasure`

- [Definition 7.27 · Replacing the field along the distinguished path](results/DirectedPolymer.spineEnvironment.md) · `DirectedPolymer.spineEnvironment`

- [Definition 7.28 · A block viewed from the current path position](results/DirectedPolymer.spineBlock.md) · `DirectedPolymer.spineBlock`

- [Theorem 7.29 · Joint mass of a path and a disorder event under size bias](results/DirectedPolymer.sizeBiasedPathDisorderMeasure_apply_singleton_prod.md) · `DirectedPolymer.sizeBiasedPathDisorderMeasure_apply_singleton_prod`

- [Theorem 7.30 · Independence of site variables under a path tilt](results/DirectedPolymer.pathTiltedDisorderMeasure_spec.md) · `DirectedPolymer.pathTiltedDisorderMeasure_spec`

- [Theorem 7.31 · Joint law by replacement along the path](results/DirectedPolymer.sizeBiasedPathDisorderMeasure_spine_representation.md) · `DirectedPolymer.sizeBiasedPathDisorderMeasure_spine_representation`

- [Theorem 7.32 · Size-biased field by replacement along the path](results/DirectedPolymer.sizeBiasedDisorderMeasure_spine_representation.md) · `DirectedPolymer.sizeBiasedDisorderMeasure_spine_representation`

- [Theorem 7.33 · Independence of disjoint blocks along the path](results/DirectedPolymer.iIndepFun_and_identDistrib_spineBlock.md) · `DirectedPolymer.iIndepFun_and_identDistrib_spineBlock`

- [Theorem 7.34 · Independence of block partition functions along a path](results/DirectedPolymer.iIndepFun_and_identDistrib_partitionFunction_along_spine.md) · `DirectedPolymer.iIndepFun_and_identDistrib_partitionFunction_along_spine`

- [Theorem 7.35 · Probability that no block partition function exceeds a threshold along the distinguished path](results/DirectedPolymer.probability_all_partitionFunctions_along_spine_le.md) · `DirectedPolymer.probability_all_partitionFunctions_along_spine_le`

- [Theorem 7.36 · Probability of no success in independent trials](results/DirectedPolymer.probability_no_success_eq_prod.md) · `DirectedPolymer.probability_no_success_eq_prod`

- [Theorem 7.37 · Exponential bound for failure of all trials](results/DirectedPolymer.probability_no_success_le_exp_neg_sum.md) · `DirectedPolymer.probability_no_success_le_exp_neg_sum`

- [Theorem 7.38 · Failure bound under a common lower bound on success](results/DirectedPolymer.probability_no_success_le_pow_and_exp.md) · `DirectedPolymer.probability_no_success_le_pow_and_exp`

- [Theorem 7.39 · Bound on the probability of missing a target](results/DirectedPolymer.probability_some_target_missed_le_card_mul_exp.md) · `DirectedPolymer.probability_some_target_missed_le_card_mul_exp`

- [Theorem 7.40 · Probability of missing at least one target with a common set of independent samples](results/DirectedPolymer.probability_some_target_missed_by_independent_samples.md) · `DirectedPolymer.probability_some_target_missed_by_independent_samples`

- [Theorem 7.41 · Marginal law of a tilted environment](results/DirectedPolymer.identDistrib_restrict_finite_environment_tilt.md) · `DirectedPolymer.identDistrib_restrict_finite_environment_tilt`

- [Theorem 7.42 · Marginal law under a tilt along a path](results/DirectedPolymer.identDistrib_block_pathTiltedDisorderMeasure.md) · `DirectedPolymer.identDistrib_block_pathTiltedDisorderMeasure`

- [Theorem 7.43 · Independence for disjoint coordinate sets](results/DirectedPolymer.iIndepFun_of_disjoint_coordinate_sets.md) · `DirectedPolymer.iIndepFun_of_disjoint_coordinate_sets`

- [Theorem 7.44 · Weak disorder implies zero normalized free energy](results/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_weakDisorder.md) · `DirectedPolymer.normalizedFreeEnergy_eq_zero_of_weakDisorder`

- [Theorem 7.3 · Negative normalized free energy implies strong disorder](results/DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg.md) · `DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg`

## [Gaussian disorder and logarithms](topics/logarithms.md)

This version includes one definition, the logarithmic moment ratio, with its convention at zero.

- [Definition 8.1 · Ratio of the log moment generating function to its argument](results/Critical2DKPZ.logMGFRatio.md) · `Critical2DKPZ.logMGFRatio`

## [Renewal equations and second moments](topics/renewals.md)

Work with positive gaps, renewal masses, counts, Laplace transforms and renewal inequalities.

- [Definition 9.4 · Convolution with a prescribed number of gaps](results/DirectedPolymer.renewalKernelConvolution.md) · `DirectedPolymer.renewalKernelConvolution`

- [Theorem 9.5 · Effect of exponential tilting on convolution](results/DirectedPolymer.renewalKernelConvolution_exp_tilt.md) · `DirectedPolymer.renewalKernelConvolution_exp_tilt`

- [Definition 9.1 · Renewal mass between two times](results/DirectedPolymer.renewalMassFunction.md) · `DirectedPolymer.renewalMassFunction`

- [Definition 9.6 · Normalization of exponentially tilted gap weights](results/DirectedPolymer.exponentiallyTiltedRenewalKernel.md) · `DirectedPolymer.exponentiallyTiltedRenewalKernel`

- [Theorem 9.7 · Nonnegative convolution powers](results/DirectedPolymer.renewalKernelConvolution_nonneg.md) · `DirectedPolymer.renewalKernelConvolution_nonneg`

- [Theorem 9.8 · Comparison of convolution powers](results/DirectedPolymer.renewalKernelConvolution_mono.md) · `DirectedPolymer.renewalKernelConvolution_mono`

- [Theorem 9.9 · Total mass of a convolution power](results/DirectedPolymer.renewalKernelConvolution_summable_and_tsum.md) · `DirectedPolymer.renewalKernelConvolution_summable_and_tsum`

- [Theorem 9.10 · Summability under a nonpositive tilt](results/DirectedPolymer.summable_and_pos_exponentiallyTiltedRenewalWeights_of_nonpos.md) · `DirectedPolymer.summable_and_pos_exponentiallyTiltedRenewalWeights_of_nonpos`

- [Theorem 9.11 · Total mass of the normalized tilted kernel](results/DirectedPolymer.exponentiallyTiltedRenewalKernel_nonneg_summable_and_tsum.md) · `DirectedPolymer.exponentiallyTiltedRenewalKernel_nonneg_summable_and_tsum`

- [Theorem 9.12 · Renewal mass bounds for kernels with row sums at most one](results/DirectedPolymer.renewalMassFunction_nonneg_and_le_one.md) · `DirectedPolymer.renewalMassFunction_nonneg_and_le_one`

- [Theorem 9.2 · Total renewal mass for a defective renewal law](results/DirectedPolymer.renewalMassFunction_summable_and_tsum_of_tsum_lt_one.md) · `DirectedPolymer.renewalMassFunction_summable_and_tsum_of_tsum_lt_one`

- [Definition 9.13 · Number of positive renewal times](results/DirectedPolymer.renewalCount.md) · `DirectedPolymer.renewalCount`

- [Definition 9.3 · Laplace transform of the renewal count](results/DirectedPolymer.renewalCountLaplaceTransform.md) · `DirectedPolymer.renewalCountLaplaceTransform`

- [Theorem 9.14 · Renewal count bounded by the time horizon](results/DirectedPolymer.renewalCount_le_horizon.md) · `DirectedPolymer.renewalCount_le_horizon`

- [Theorem 9.15 · Renewal count transform at zero time or zero penalty](results/DirectedPolymer.renewalCountLaplaceTransform_initial_values.md) · `DirectedPolymer.renewalCountLaplaceTransform_initial_values`

- [Theorem 9.16 · Bounds on the renewal count transform](results/DirectedPolymer.renewalCountLaplaceTransform_pos_and_le_one.md) · `DirectedPolymer.renewalCountLaplaceTransform_pos_and_le_one`

- [Theorem 9.17 · Monotonicity of the renewal count transform in time](results/DirectedPolymer.renewalCountLaplaceTransform_antitone_horizon.md) · `DirectedPolymer.renewalCountLaplaceTransform_antitone_horizon`

- [Theorem 9.18 · Monotonicity of the renewal count transform in the penalty](results/DirectedPolymer.renewalCountLaplaceTransform_antitone_penalty.md) · `DirectedPolymer.renewalCountLaplaceTransform_antitone_penalty`

- [Theorem 9.19 · First-gap decomposition of the renewal count transform](results/DirectedPolymer.renewalCountLaplaceTransform_eq_first_gap.md) · `DirectedPolymer.renewalCountLaplaceTransform_eq_first_gap`

- [Theorem 9.20 · Comparison of renewal count transforms by gap tails](results/DirectedPolymer.renewalCountLaplaceTransform_le_of_survival_le.md) · `DirectedPolymer.renewalCountLaplaceTransform_le_of_survival_le`

- [Theorem 9.21 · Transform bound from a fractional gap moment](results/DirectedPolymer.renewalCountLaplaceTransform_le_of_finite_gap_moment.md) · `DirectedPolymer.renewalCountLaplaceTransform_le_of_finite_gap_moment`

- [Theorem 9.22 · Transform bound from a truncated gap mean](results/DirectedPolymer.renewalCountLaplaceTransform_le_exp_add_truncated_gap_mean.md) · `DirectedPolymer.renewalCountLaplaceTransform_le_exp_add_truncated_gap_mean`

- [Theorem 9.23 · Transform decay under an inverse-square bound on gap probabilities](results/DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_quadratic_gap_bound.md) · `DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_quadratic_gap_bound`

- [Theorem 9.24 · Transform decay under power-law gap asymptotics](results/DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_gap_asymptotics.md) · `DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_gap_asymptotics`

- [Theorem 9.25 · Renewal mass at the starting time](results/DirectedPolymer.renewalMassFunction_self.md) · `DirectedPolymer.renewalMassFunction_self`

- [Theorem 9.26 · Renewal equation at the first gap](results/DirectedPolymer.renewalMassFunction_eq_sum_first_gap.md) · `DirectedPolymer.renewalMassFunction_eq_sum_first_gap`

- [Theorem 9.27 · Renewal equation at the last gap](results/DirectedPolymer.renewalMassFunction_eq_sum_last_gap.md) · `DirectedPolymer.renewalMassFunction_eq_sum_last_gap`

- [Theorem 9.28 · Comparison of renewal masses](results/DirectedPolymer.renewalMassFunction_mono.md) · `DirectedPolymer.renewalMassFunction_mono`

- [Theorem 9.29 · Comparing two renewal inequalities](results/DirectedPolymer.le_of_renewal_convolution_inequalities.md) · `DirectedPolymer.le_of_renewal_convolution_inequalities`

- [Theorem 9.30 · Bound on partial sums of a renewal inequality](results/DirectedPolymer.sum_range_le_of_renewal_convolution_inequality.md) · `DirectedPolymer.sum_range_le_of_renewal_convolution_inequality`

- [Theorem 9.31 · Summability from a renewal inequality](results/DirectedPolymer.summable_and_tsum_le_of_renewal_convolution_inequality.md) · `DirectedPolymer.summable_and_tsum_le_of_renewal_convolution_inequality`

## [Collision and entropy criteria](topics/phases-more.md)

Distinguish the second-moment threshold from the critical inverse temperature for weak disorder. Check whether collisions are recurrent, compare entropies and examine the boundary for simple symmetric walk.

- [Definition 10.4 · Total variation under the one-site tilt](results/DirectedPolymer.disorderTiltTotalVariationDistance.md) · `DirectedPolymer.disorderTiltTotalVariationDistance`

- [Definition 10.5 · Laplace transform of the collision count](results/DirectedPolymer.referenceWalkCollisionLocalTimeLaplaceTransform.md) · `DirectedPolymer.referenceWalkCollisionLocalTimeLaplaceTransform`

- [Theorem 10.1 · Recurrent collisions imply strong disorder for nonconstant disorder and admissible β ≠ 0](results/DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.md) · `DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top`

- [Theorem 10.6 · Simultaneous vanishing of the two critical inverse temperatures](results/DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero.md) · `DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero`

- [Theorem 10.7 · Collision criterion for vanishing critical inverse temperatures](results/DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.md) · `DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top`

- [Theorem 10.8 · Affine dimension criterion for recurrent collisions with finite step variance](results/DirectedPolymer.referenceWalkCollisionGreenFunction_eq_top_iff_of_memLp.md) · `DirectedPolymer.referenceWalkCollisionGreenFunction_eq_top_iff_of_memLp`

- [Definition 10.9 · Disorder mass at its essential supremum](results/DirectedPolymer.disorderMassAtEssentialSupremum.md) · `DirectedPolymer.disorderMassAtEssentialSupremum`

- [Definition 10.10 · Entropy of the increment distribution](results/DirectedPolymer.referenceWalkIncrementEntropy.md) · `DirectedPolymer.referenceWalkIncrementEntropy`

- [Theorem 10.11 · Strong disorder and divergence in probability of Wₙ under size bias](results/DirectedPolymer.strongDisorder_iff_sizeBiased_tail_tendsto_one.md) · `DirectedPolymer.strongDisorder_iff_sizeBiased_tail_tendsto_one`

- [Theorem 10.2 · Entropy criterion for strong disorder](results/DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv.md) · `DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv`

- [Theorem 10.12 · Weak disorder from a uniform moment bound of order greater than one](results/DirectedPolymer.weakDisorder_of_uniform_rpow_moment_bound.md) · `DirectedPolymer.weakDisorder_of_uniform_rpow_moment_bound`

- [Theorem 10.13 · A uniform moment bound of some order above one up to the L² boundary for simple symmetric walk](results/DirectedPolymer.simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one.md) · `DirectedPolymer.simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one`

- [Theorem 10.14 · Necessary condition for strong disorder of simple symmetric walk](results/DirectedPolymer.simpleSymmetric_one_lt_variance_mul_green_of_strongDisorder.md) · `DirectedPolymer.simpleSymmetric_one_lt_variance_mul_green_of_strongDisorder`

- [Theorem 10.3 · Weak disorder up to the second-moment boundary for simple symmetric walk](results/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md) · `DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one`

## [Convex order and disorder phases](topics/comparisons.md)

Compare two laws using expectations of convex functions. Follow a change of inverse temperature, site weights or increments through to the phase and the free energy.

- [Definition 11.4 · Convex order of probability measures](results/DirectedPolymer.ConvexOrder.md) · `DirectedPolymer.ConvexOrder`

- [Theorem 11.1 · Convex order by excess above a threshold](results/DirectedPolymer.convexOrder_iff_integral_posPart_le.md) · `DirectedPolymer.convexOrder_iff_integral_posPart_le`

- [Theorem 11.5 · Convex order by truncated means](results/DirectedPolymer.convexOrder_iff_integral_min_ge_of_nonneg.md) · `DirectedPolymer.convexOrder_iff_integral_min_ge_of_nonneg`

- [Theorem 11.6 · Conditional expectation decreases variability in convex order](results/DirectedPolymer.convexOrder_condExp.md) · `DirectedPolymer.convexOrder_condExp`

- [Theorem 11.7 · Convex order for functions convex on the positive half-line](results/DirectedPolymer.ConvexOrder.integral_le_of_convexOn_Ioi.md) · `DirectedPolymer.ConvexOrder.integral_le_of_convexOn_Ioi`

- [Theorem 11.8 · Convex order and moments of order at least one](results/DirectedPolymer.ConvexOrder.lintegral_rpow_le_of_nonneg.md) · `DirectedPolymer.ConvexOrder.lintegral_rpow_le_of_nonneg`

- [Theorem 11.9 · Fractional moments under convex order](results/DirectedPolymer.ConvexOrder.lintegral_rpow_ge_of_nonneg.md) · `DirectedPolymer.ConvexOrder.lintegral_rpow_ge_of_nonneg`

- [Definition 11.10 · Law of the normalized partition function](results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw.md) · `DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw`

- [Theorem 11.11 · Independence of the partition function law from the starting point](results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw_eq_map_and_mean.md) · `DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw_eq_map_and_mean`

- [Theorem 11.2 · Convex order of normalized partition functions as inverse temperature varies](results/DirectedPolymer.convexOrder_of_inverseTemperature_le.md) · `DirectedPolymer.convexOrder_of_inverseTemperature_le`

- [Theorem 11.12 · Convex order from normalized site weights to normalized partition functions](results/DirectedPolymer.convexOrder_of_normalizedDisorderWeight.md) · `DirectedPolymer.convexOrder_of_normalizedDisorderWeight`

- [Theorem 11.13 · Convex order of normalized partition functions under convolution of step laws](results/DirectedPolymer.convexOrder_of_convolution.md) · `DirectedPolymer.convexOrder_of_convolution`

- [Theorem 11.14 · Conditional expectation of a convex function of the partition function ratio](results/DirectedPolymer.condExp_convex_ratio_le.md) · `DirectedPolymer.condExp_convex_ratio_le`

- [Theorem 11.3 · Transfer of disorder phases by convex order](results/DirectedPolymer.disorderPhases_of_convexOrder.md) · `DirectedPolymer.disorderPhases_of_convexOrder`

- [Theorem 11.15 · Comparison of normalized free energies by convex order](results/DirectedPolymer.normalizedFreeEnergy_le_of_convexOrder.md) · `DirectedPolymer.normalizedFreeEnergy_le_of_convexOrder`

- [Theorem 11.16 · Weak disorder and integrability of the all-time supremum of Wₙ](results/DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top.md) · `DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top`

- [Definition 11.17 · Integrability exponent of the normalized partition function](results/DirectedPolymer.partitionFunctionIntegrabilityExponent.md) · `DirectedPolymer.partitionFunctionIntegrabilityExponent`

- [Theorem 11.18 · Comparison of integrability exponents by convex order](results/DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_convexOrder.md) · `DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_convexOrder`

- [Theorem 11.19 · Integrability exponent as a function of inverse temperature](results/DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_inverseTemperature_le.md) · `DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_inverseTemperature_le`

## [Crossings and moments in weak disorder](topics/crossings.md)

Check whether a bound is uniform over durations or for a fixed horizon. Compare positive moments, negative moments and logarithms.

- [Definition 12.4 · First crossing time after time zero](results/DirectedPolymer.firstCrossingTime.md) · `DirectedPolymer.firstCrossingTime`

- [Definition 12.5 · Value at the first crossing](results/DirectedPolymer.valueAtFirstCrossing.md) · `DirectedPolymer.valueAtFirstCrossing`

- [Theorem 12.6 · Characterization of the first crossing time](results/DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing.md) · `DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing`

- [Theorem 12.7 · The first crossing is a stopping time](results/DirectedPolymer.isStoppingTime_firstCrossingTime_normalizedPointToPlane.md) · `DirectedPolymer.isStoppingTime_firstCrossingTime_normalizedPointToPlane`

- [Theorem 12.8 · Decomposition of the mean at the first crossing](results/DirectedPolymer.normalizedPointToPlane_first_crossing_decomposition.md) · `DirectedPolymer.normalizedPointToPlane_first_crossing_decomposition`

- [Theorem 12.9 · Limiting mean identity and crossing probability bound](results/DirectedPolymer.normalizedPointToPlane_first_crossing_identity_and_probability_le.md) · `DirectedPolymer.normalizedPointToPlane_first_crossing_identity_and_probability_le`

- [Theorem 12.10 · Disorder phases from the mean at the first crossing](results/DirectedPolymer.disorderPhases_iff_first_crossing_mean.md) · `DirectedPolymer.disorderPhases_iff_first_crossing_mean`

- [Theorem 12.11 · Finite-time moment bound from a single site](results/DirectedPolymer.normalizedPointToPlane_moment_le_single_site_moment_pow.md) · `DirectedPolymer.normalizedPointToPlane_moment_le_single_site_moment_pow`

- [Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2](results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md) · `DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound`

- [Theorem 12.2 · Weak disorder criterion via a uniform negative moment bound](results/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md) · `DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound`

- [Theorem 12.3 · First downward crossing criterion for a fixed negative moment](results/DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment.md) · `DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment`

- [Theorem 12.12 · Monotone convergence of negative moments](results/DirectedPolymer.normalizedPointToPlane_negative_moment_limit_and_supremum.md) · `DirectedPolymer.normalizedPointToPlane_negative_moment_limit_and_supremum`

- [Theorem 12.13 · Lower tail of the all-time infimum of the normalized partition function](results/DirectedPolymer.measure_inf_normalizedPointToPlane_le.md) · `DirectedPolymer.measure_inf_normalizedPointToPlane_le`

- [Theorem 12.14 · Positive moments of the supremum of |log Wₙ|](results/DirectedPolymer.normalizedPointToPlane_log_maximal_moment_lt_top.md) · `DirectedPolymer.normalizedPointToPlane_log_maximal_moment_lt_top`

- [Theorem 12.15 · Almost sure and Lᵖ convergence of log Wₙ for every p > 0](results/DirectedPolymer.normalizedPointToPlane_log_tendsto_Lp.md) · `DirectedPolymer.normalizedPointToPlane_log_tendsto_Lp`

## [Spatial covariance and meetings of two paths](topics/mixed.md)

Compare different starting sites and durations. Count only meetings after the starting time and separate the count from the fraction of meeting times.

- [Definition 13.4 · Meeting probability at a fixed time from two starting sites](results/DirectedPolymer.referenceWalkCollisionProbabilityFromSites.md) · `DirectedPolymer.referenceWalkCollisionProbabilityFromSites`

- [Definition 13.5 · Collision Green function for two starting sites](results/DirectedPolymer.referenceWalkCollisionGreenFunctionFromSites.md) · `DirectedPolymer.referenceWalkCollisionGreenFunctionFromSites`

- [Definition 13.6 · Meeting count for paths of different lengths](results/DirectedPolymer.pathCollisionLocalTimeFromSites.md) · `DirectedPolymer.pathCollisionLocalTimeFromSites`

- [Definition 13.7 · Expectation under two independent polymer laws](results/DirectedPolymer.polymerPairExpectation.md) · `DirectedPolymer.polymerPairExpectation`

- [Theorem 13.8 · Meeting probability via the transition law of the difference walk](results/DirectedPolymer.referenceWalkCollisionProbabilityFromSites_identities_and_bound.md) · `DirectedPolymer.referenceWalkCollisionProbabilityFromSites_identities_and_bound`

- [Theorem 13.9 · Averaging a weighted expectation over a pair of polymer paths](results/DirectedPolymer.normalizedPointToPlane_mul_polymerPairExpectation_lintegral.md) · `DirectedPolymer.normalizedPointToPlane_mul_polymerPairExpectation_lintegral`

- [Theorem 13.1 · Mixed second moment for unequal durations](results/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md) · `DirectedPolymer.normalizedPointToPlane_mixed_second_moment`

- [Theorem 13.10 · Spatial covariance of normalized partition functions at finite durations](results/DirectedPolymer.normalizedPointToPlane_covariance.md) · `DirectedPolymer.normalizedPointToPlane_covariance`

- [Theorem 13.11 · Limiting spatial covariance and a finite-time error bound](results/DirectedPolymer.normalizedPointToPlane_covariance_limit_and_error.md) · `DirectedPolymer.normalizedPointToPlane_covariance_limit_and_error`

- [Theorem 13.2 · Spatial covariance decay uniform over both durations](results/DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly.md) · `DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly`

- [Theorem 13.12 · Mixed second moment for two starting distributions](results/DirectedPolymer.normalizedPointToPlane_averaged_mixed_second_moment.md) · `DirectedPolymer.normalizedPointToPlane_averaged_mixed_second_moment`

- [Theorem 13.13 · Renewal representation of the second moment](results/DirectedPolymer.normalizedPointToPlane_second_moments_eq_renewal_sums.md) · `DirectedPolymer.normalizedPointToPlane_second_moments_eq_renewal_sums`

- [Theorem 13.14 · Transition-averaged mixed second moments and covariance](results/DirectedPolymer.normalizedPointToPlane_transition_averaged_mixed_second_moment_and_covariance.md) · `DirectedPolymer.normalizedPointToPlane_transition_averaged_mixed_second_moment_and_covariance`

- [Theorem 13.15 · Criterion for a positive collision tilt](results/DirectedPolymer.exists_positive_collision_tilt_iff.md) · `DirectedPolymer.exists_positive_collision_tilt_iff`

- [Theorem 13.16 · Weighted exponential moments of the meeting count](results/DirectedPolymer.normalizedPointToPlane_weighted_collision_exponential_moment_iSup.md) · `DirectedPolymer.normalizedPointToPlane_weighted_collision_exponential_moment_iSup`

- [Theorem 13.17 · Exponential collision bound from a negative moment](results/DirectedPolymer.polymer_collision_exponential_moment_le_of_inverse_moment.md) · `DirectedPolymer.polymer_collision_exponential_moment_le_of_inverse_moment`

- [Theorem 13.18 · Mean overlap bound from a logarithmic moment](results/DirectedPolymer.expected_full_path_overlap_le_of_log_moment.md) · `DirectedPolymer.expected_full_path_overlap_le_of_log_moment`

- [Theorem 13.19 · Lower bound on the expected full-path overlap](results/DirectedPolymer.expected_full_path_overlap_ge_of_finite_second_moment.md) · `DirectedPolymer.expected_full_path_overlap_ge_of_finite_second_moment`

- [Theorem 13.20 · Exponential collision and overlap bounds for Gaussian disorder](results/DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md) · `DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian`

- [Theorem 13.21 · Uniform bound on minus the expected logarithm of the normalized partition function](results/DirectedPolymer.neg_expected_log_normalizedPointToPlane_le_of_variance_mul_green_lt_one.md) · `DirectedPolymer.neg_expected_log_normalizedPointToPlane_le_of_variance_mul_green_lt_one`

- [Theorem 13.22 · Explicit two-sided bounds on mean full-path overlap](results/DirectedPolymer.expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one.md) · `DirectedPolymer.expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one`

- [Theorem 13.3 · Expected full-path overlap of order 1/N for a polymer of length N](results/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md) · `DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds`

- [Theorem 13.23 · Uniform exponential moments of the meeting count and its conditional mean](results/DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap.md) · `DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap`

- [Theorem 13.24 · Logarithmic bound on the conditional mean meeting count over all durations](results/DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le.md) · `DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le`

- [Theorem 13.25 · Almost sure convergence of the conditional mean meeting count](results/DirectedPolymer.ae_tendsto_expected_collision_count_of_variance_mul_green_lt_one.md) · `DirectedPolymer.ae_tendsto_expected_collision_count_of_variance_mul_green_lt_one`

- [Theorem 13.26 · Almost sure boundedness of the conditional mean meeting counts](results/DirectedPolymer.ae_iSup_expected_collision_count_lt_top_of_variance_mul_green_lt_one.md) · `DirectedPolymer.ae_iSup_expected_collision_count_lt_top_of_variance_mul_green_lt_one`

- [Theorem 13.27 · Exponential tail of the maximal conditional mean meeting count](results/DirectedPolymer.measure_iSup_expected_collision_count_ge_le.md) · `DirectedPolymer.measure_iSup_expected_collision_count_ge_le`

- [Theorem 13.28 · Convergence in Lʳ of the conditional mean meeting count for every r > 0](results/DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.md) · `DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one`

## [Delocalization and removal of a layer](topics/delocalization.md)

Compare the predictive endpoint, the endpoint of a polymer and a visit at an intermediate time. Track which supremum is taken before averaging over the disorder.

- [Theorem 14.3 · Average endpoint overlap criterion for negative normalized free energy](results/DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.md) · `DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap`

- [Theorem 14.4 · Weighted bound on the largest visit probability](results/DirectedPolymer.integral_normalizedPointToPlane_mul_sup_polymerVisitProbability_le.md) · `DirectedPolymer.integral_normalizedPointToPlane_mul_sup_polymerVisitProbability_le`

- [Theorem 14.1 · Delocalization in weak disorder via the expected supremum of visit probabilities](results/DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder.md) · `DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder`

- [Theorem 14.5 · Vanishing expected supremum of single-time overlap over terminal times in weak disorder with nonconstant normalized weights](results/DirectedPolymer.tendsto_expected_sup_single_time_overlap_zero_of_weakDisorder.md) · `DirectedPolymer.tendsto_expected_sup_single_time_overlap_zero_of_weakDisorder`

- [Theorem 14.6 · Vanishing expected full-path overlap in weak disorder](results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_weakDisorder.md) · `DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_weakDisorder`

- [Theorem 14.2 · Vanishing mean maximal overlap on macroscopic intervals in weak disorder](results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_weakDisorder.md) · `DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_weakDisorder`

- [Theorem 14.7 · Vanishing mean overlap below the critical inverse temperature](results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_lt_criticalInverseTemperature.md) · `DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_lt_criticalInverseTemperature`

- [Theorem 14.8 · Vanishing mean maximal overlap on macroscopic intervals for 0 < β < β_c](results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature.md) · `DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature`

- [Theorem 14.9 · Visit probabilities after restoring a time layer](results/DirectedPolymer.partitionFunction_ratio_and_polymerVisitProbability_restore_time_layer.md) · `DirectedPolymer.partitionFunction_ratio_and_polymerVisitProbability_restore_time_layer`

- [Theorem 14.10 · Predictive endpoint law after removing the last layer](results/DirectedPolymer.polymerVisitProbability_without_terminal_layer_eq_predictiveEndpointProbability.md) · `DirectedPolymer.polymerVisitProbability_without_terminal_layer_eq_predictiveEndpointProbability`

- [Theorem 14.11 · Expected log of the normalized partition function after removing one layer](results/DirectedPolymer.expected_log_partitionFunction_without_time_layer_ge.md) · `DirectedPolymer.expected_log_partitionFunction_without_time_layer_ge`

- [Theorem 14.12 · Overlap after reweighting a countable probability vector](results/DirectedPolymer.expected_overlap_after_reweighting_ge.md) · `DirectedPolymer.expected_overlap_after_reweighting_ge`

- [Theorem 14.13 · Logarithmic loss of a weighted mean](results/DirectedPolymer.weightedMean_neg_log_expectation_le_expected_overlap_on_Icc.md) · `DirectedPolymer.weightedMean_neg_log_expectation_le_expected_overlap_on_Icc`

- [Theorem 14.14 · One-layer loss and the overlap at that time](results/DirectedPolymer.expected_log_partitionFunction_increment_le_expected_overlap_on_Icc.md) · `DirectedPolymer.expected_log_partitionFunction_increment_le_expected_overlap_on_Icc`

- [Theorem 14.15 · Finite-volume free energy bound via overlaps at successive durations](results/DirectedPolymer.neg_normalizedFiniteFreeEnergy_le_average_expected_full_path_overlap_on_Icc.md) · `DirectedPolymer.neg_normalizedFiniteFreeEnergy_le_average_expected_full_path_overlap_on_Icc`

## [Site weights, Gaussian disorder and concentration](topics/weights.md)

Start from the law at a single site. The free energy formulas for Gaussian disorder and the concentration bounds for general disorder use different hypotheses.

- [Theorem 15.1 · Real moments of a normalized site weight](results/DirectedPolymer.normalizedDisorderWeight_real_moment.md) · `DirectedPolymer.normalizedDisorderWeight_real_moment`

- [Theorem 15.4 · Mixed centered moments at different inverse temperatures](results/DirectedPolymer.normalizedDisorderWeight_mixed_centered_moment.md) · `DirectedPolymer.normalizedDisorderWeight_mixed_centered_moment`

- [Theorem 15.5 · Right derivative of the normalized weight at zero](results/DirectedPolymer.normalizedDisorderWeight_sub_one_tendsto_Lp.md) · `DirectedPolymer.normalizedDisorderWeight_sub_one_tendsto_Lp`

- [Theorem 15.6 · Site weight variance as inverse temperature tends to zero](results/DirectedPolymer.normalizedDisorderWeightVariance_tendsto_div_sq.md) · `DirectedPolymer.normalizedDisorderWeightVariance_tendsto_div_sq`

- [Definition 15.7 · Real probability laws of Ehrhard type](results/Critical2DKPZ.IsEhrhardType.md) · `Critical2DKPZ.IsEhrhardType`

- [Theorem 15.8 · Laws of convex functions of Gaussian vectors](results/DirectedPolymer.isEhrhardType_map_of_convex_gaussian.md) · `DirectedPolymer.isEhrhardType_map_of_convex_gaussian`

- [Theorem 15.9 · Gaussian representation of laws of Ehrhard type](results/DirectedPolymer.isEhrhardType_iff_exists_monotone_convex.md) · `DirectedPolymer.isEhrhardType_iff_exists_monotone_convex`

- [Theorem 15.10 · Weak limits of laws of Ehrhard type](results/DirectedPolymer.isEhrhardType_of_tendsto.md) · `DirectedPolymer.isEhrhardType_of_tendsto`

- [Theorem 15.11 · Negative exponential moments of laws of Ehrhard type](results/DirectedPolymer.integrable_exp_mul_of_isEhrhardType.md) · `DirectedPolymer.integrable_exp_mul_of_isEhrhardType`

- [Theorem 15.12 · Moments of exponentially normalized laws of Ehrhard type](results/DirectedPolymer.isEhrhardType_normalized_moment_bounds.md) · `DirectedPolymer.isEhrhardType_normalized_moment_bounds`

- [Theorem 15.13 · Moment bounds for partition functions averaged over starting sites in Gaussian disorder](results/DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian.md) · `DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian`

- [Theorem 15.2 · Derivative of normalized finite-volume free energy in Gaussian disorder](results/DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian.md) · `DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian`

- [Theorem 15.14 · Normalized finite-volume free energy as an overlap integral for Gaussian disorder](results/DirectedPolymer.neg_normalizedFiniteFreeEnergy_eq_integral_overlap_gaussian.md) · `DirectedPolymer.neg_normalizedFiniteFreeEnergy_eq_integral_overlap_gaussian`

- [Theorem 15.15 · Limiting mean overlap for Gaussian disorder when the normalized free energy is differentiable](results/DirectedPolymer.tendsto_expected_full_path_overlap_of_differentiable_gaussian.md) · `DirectedPolymer.tendsto_expected_full_path_overlap_of_differentiable_gaussian`

- [Theorem 15.16 · Quadratic lower bound on −F_N in terms of mean overlap for Gaussian disorder](results/DirectedPolymer.expected_full_path_overlap_sq_le_neg_normalizedFiniteFreeEnergy_gaussian.md) · `DirectedPolymer.expected_full_path_overlap_sq_le_neg_normalizedFiniteFreeEnergy_gaussian`

- [Theorem 15.17 · Vanishing mean overlap at zero normalized free energy for Gaussian disorder of positive variance and β ≠ 0](results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.md) · `DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian`

- [Theorem 15.18 · Vanishing mean maximal overlap on macroscopic intervals at zero normalized free energy for Gaussian disorder of positive variance and β ≠ 0](results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.md) · `DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian`

- [Theorem 15.3 · Explicit exponential moment bound for the centered log partition function](results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le_explicit.md) · `DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le_explicit`

- [Theorem 15.19 · Explicit tail estimates for the centered log partition function](results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_tail_le_explicit.md) · `DirectedPolymer.log_pointToPlanePartitionFunction_centered_tail_le_explicit`

- [Theorem 15.20 · Explicit bound on the expected maximum of absolute centered log partition functions](results/DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le_explicit.md) · `DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le_explicit`

## [Infinite-volume polymer measures](topics/infinite.md)

Construct an infinite path from consistent probabilities of finite initial segments. Distinguish fixing the segment from fixing the length of its continuation.

- [Definition 16.4 · Lower limit of the normalized partition function from a general start](results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom.md) · `DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom`

- [Definition 16.5 · Infinite-volume initial segment probabilities](results/DirectedPolymer.infiniteVolumePolymerPrefixProbability.md) · `DirectedPolymer.infiniteVolumePolymerPrefixProbability`

- [Definition 16.6 · Infinite-volume transition probabilities](results/DirectedPolymer.infiniteVolumePolymerTransitionProbability.md) · `DirectedPolymer.infiniteVolumePolymerTransitionProbability`

- [Definition 16.7 · Finite-volume initial segment probabilities](results/DirectedPolymer.polymerPrefixProbability.md) · `DirectedPolymer.polymerPrefixProbability`

- [Theorem 16.8 · Decomposition of the limiting partition function at an intermediate time](results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom_restart.md) · `DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom_restart`

- [Theorem 16.9 · One-step transitions in infinite volume](results/DirectedPolymer.infiniteVolumePolymerTransitionProbability_one_step_and_sum.md) · `DirectedPolymer.infiniteVolumePolymerTransitionProbability_one_step_and_sum`

- [Theorem 16.10 · Composition of infinite-volume transitions](results/DirectedPolymer.infiniteVolumePolymerTransitionProbability_chapmanKolmogorov.md) · `DirectedPolymer.infiniteVolumePolymerTransitionProbability_chapmanKolmogorov`

- [Theorem 16.11 · Consistency of infinite-volume initial segment probabilities](results/DirectedPolymer.infiniteVolumePolymerPrefixProbability_consistent.md) · `DirectedPolymer.infiniteVolumePolymerPrefixProbability_consistent`

- [Theorem 16.12 · Finite-volume initial segment probability as a partition function ratio](results/DirectedPolymer.polymerPrefixProbability_eq_partition_function_ratio.md) · `DirectedPolymer.polymerPrefixProbability_eq_partition_function_ratio`

- [Theorem 16.1 · Existence of the infinite-volume polymer measure](results/DirectedPolymer.exists_infiniteVolumePolymerMeasure.md) · `DirectedPolymer.exists_infiniteVolumePolymerMeasure`

- [Theorem 16.2 · Almost sure convergence in total variation on each fixed initial segment](results/DirectedPolymer.ae_tendsto_polymerPrefixProbability_totalVariation.md) · `DirectedPolymer.ae_tendsto_polymerPrefixProbability_totalVariation`

- [Theorem 16.3 · Convergence in mean in total variation, uniformly over initial segment lengths](results/DirectedPolymer.polymerPrefixProbability_totalVariation_uniform.md) · `DirectedPolymer.polymerPrefixProbability_totalVariation_uniform`

- [Theorem 16.13 · Almost sure convergence of visit probabilities at a fixed time](results/DirectedPolymer.ae_tendsto_polymerVisitProbability_totalVariation.md) · `DirectedPolymer.ae_tendsto_polymerVisitProbability_totalVariation`

- [Theorem 16.14 · Almost sure convergence to the infinite-volume conditional mean meeting count](results/DirectedPolymer.ae_tendsto_expected_collision_count_infiniteVolume.md) · `DirectedPolymer.ae_tendsto_expected_collision_count_infiniteVolume`

- [Theorem 16.15 · Uniform weighted bound on late meetings](results/DirectedPolymer.weighted_expected_collision_count_tail_iSup.md) · `DirectedPolymer.weighted_expected_collision_count_tail_iSup`

- [Theorem 16.16 · Weighted mean number of meetings in infinite volume](results/DirectedPolymer.weighted_expected_collision_count_infiniteVolume.md) · `DirectedPolymer.weighted_expected_collision_count_infiniteVolume`

- [Theorem 16.17 · Tail bound on the maximal conditional mean number of late meetings](results/DirectedPolymer.measure_iSup_expected_collision_count_tail_ge_le.md) · `DirectedPolymer.measure_iSup_expected_collision_count_tail_ge_le`

- [Theorem 16.18 · Vanishing conditional mean of late meetings uniformly over terminal times](results/DirectedPolymer.ae_tendsto_iSup_expected_collision_count_tail_zero.md) · `DirectedPolymer.ae_tendsto_iSup_expected_collision_count_tail_zero`

- [Theorem 16.19 · Almost sure convergence of visit probabilities in ℓ² over times and sites](results/DirectedPolymer.ae_tendsto_polymerVisitProbability_sum_squared_error_zero.md) · `DirectedPolymer.ae_tendsto_polymerVisitProbability_sum_squared_error_zero`

## [Invariance principles and Brownian motion](topics/paths-limit.md)

Choose finite or infinite volume. Compare convergence in probability over the environment with almost sure convergence. Check the centering, scale and topology.

- [Definition 17.4 · Reference law on infinite sequences of increments](results/DirectedPolymer.referenceWalkIncrementLaw.md) · `DirectedPolymer.referenceWalkIncrementLaw`

- [Definition 17.5 · Centered and rescaled path with linear interpolation](results/DirectedPolymer.rescaledWalkPath.md) · `DirectedPolymer.rescaledWalkPath`

- [Definition 17.6 · Weighted expectation of a function of the full increment sequence](results/DirectedPolymer.weightedPathExpectation.md) · `DirectedPolymer.weightedPathExpectation`

- [Definition 17.7 · Normalized weighted expectation of a function of the increments](results/DirectedPolymer.polymerExpectation.md) · `DirectedPolymer.polymerExpectation`

- [Theorem 17.8 · Harris inequality on a countable product](results/DirectedPolymer.integral_mul_ge_of_monotone_infinitePi.md) · `DirectedPolymer.integral_mul_ge_of_monotone_infinitePi`

- [Theorem 17.9 · Averaging a weighted path expectation over disorder](results/DirectedPolymer.integrable_weightedPathExpectation_and_integral.md) · `DirectedPolymer.integrable_weightedPathExpectation_and_integral`

- [Theorem 17.10 · Monotonicity of the mean absolute change in weighted path expectations](results/DirectedPolymer.weightedPathExpectation_increment_mono.md) · `DirectedPolymer.weightedPathExpectation_increment_mono`

- [Theorem 17.11 · Probabilities of initial segments under the finite-volume polymer law](results/DirectedPolymer.weightedPathExpectation_one_and_polymerExpectation_cylinder.md) · `DirectedPolymer.weightedPathExpectation_one_and_polymerExpectation_cylinder`

- [Theorem 17.12 · Error bound for replacing the first increments](results/DirectedPolymer.abs_weightedPathExpectation_sub_mean_le.md) · `DirectedPolymer.abs_weightedPathExpectation_sub_mean_le`

- [Theorem 17.13 · Uniform comparison with the reference walk for future increments](results/DirectedPolymer.polymerExpectation_future_increments_uniform.md) · `DirectedPolymer.polymerExpectation_future_increments_uniform`

- [Theorem 17.14 · Comparison of polymer and random walk expectations for functions insensitive to changes in the initial increments](results/DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_uniform.md) · `DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_uniform`

- [Theorem 17.15 · Transfer of convergence in law from the walk to finite-volume polymer measures](results/DirectedPolymer.polymerExpectation_tendsto_of_referenceWalk.md) · `DirectedPolymer.polymerExpectation_tendsto_of_referenceWalk`

- [Theorem 17.16 · Transfer of convergence in law from the walk to infinite-volume polymer measures](results/DirectedPolymer.infiniteVolumePolymerExpectation_tendsto_of_referenceWalk.md) · `DirectedPolymer.infiniteVolumePolymerExpectation_tendsto_of_referenceWalk`

- [Theorem 17.17 · Finite-volume path limit at a general spatial scale](results/DirectedPolymer.polymerExpectation_rescaledWalkPath_tendsto.md) · `DirectedPolymer.polymerExpectation_rescaledWalkPath_tendsto`

- [Theorem 17.18 · Infinite-volume path limit at a general spatial scale](results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_tendsto.md) · `DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_tendsto`

- [Definition 17.19 · Covariance matrix of a single increment](results/DirectedPolymer.referenceWalkCovariance.md) · `DirectedPolymer.referenceWalkCovariance`

- [Definition 17.20 · Brownian motion with a prescribed covariance matrix](results/DirectedPolymer.IsBrownianMotionLaw.md) · `DirectedPolymer.IsBrownianMotionLaw`

- [Theorem 17.21 · Variance of a linear functional of one increment](results/DirectedPolymer.referenceWalkCovariance_posSemidef_and_variance.md) · `DirectedPolymer.referenceWalkCovariance_posSemidef_and_variance`

- [Theorem 17.22 · Finite-dimensional convergence of the rescaled walk](results/DirectedPolymer.rescaledWalkPath_finiteDimensional_tendsto.md) · `DirectedPolymer.rescaledWalkPath_finiteDimensional_tendsto`

- [Theorem 17.23 · Tightness of the rescaled walk on continuous paths](results/DirectedPolymer.rescaledWalkPath_isTightMeasureSet.md) · `DirectedPolymer.rescaledWalkPath_isTightMeasureSet`

- [Theorem 17.24 · Existence and uniqueness of the Brownian limit law](results/DirectedPolymer.existsUnique_brownianMotionLaw_referenceWalkCovariance.md) · `DirectedPolymer.existsUnique_brownianMotionLaw_referenceWalkCovariance`

- [Theorem 17.25 · Donsker’s theorem for the centered reference walk](results/DirectedPolymer.rescaledWalkPath_tendstoInDistribution.md) · `DirectedPolymer.rescaledWalkPath_tendstoInDistribution`

- [Theorem 17.26 · Covariance for simple symmetric walk](results/DirectedPolymer.simpleSymmetricStepDistribution_referenceWalkCovariance.md) · `DirectedPolymer.simpleSymmetricStepDistribution_referenceWalkCovariance`

- [Theorem 17.27 · Donsker’s theorem for simple symmetric walk](results/DirectedPolymer.simpleSymmetric_rescaledWalkPath_tendstoInDistribution.md) · `DirectedPolymer.simpleSymmetric_rescaledWalkPath_tendstoInDistribution`

- [Theorem 17.1 · Finite-volume invariance principle in mean under weak disorder](results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md) · `DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit`

- [Theorem 17.2 · Infinite-volume invariance principle in mean under weak disorder](results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · `DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit`

- [Theorem 17.28 · Brownian limit of finite-volume polymer laws for simple symmetric walk](results/DirectedPolymer.simpleSymmetric_polymerExpectation_rescaledWalkPath_brownian_limit.md) · `DirectedPolymer.simpleSymmetric_polymerExpectation_rescaledWalkPath_brownian_limit`

- [Theorem 17.29 · Brownian limit of infinite-volume polymer laws for simple symmetric walk](results/DirectedPolymer.simpleSymmetric_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · `DirectedPolymer.simpleSymmetric_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit`

- [Theorem 17.30 · Maximal inequality for weighted expectations of a centered function of the increments](results/DirectedPolymer.weightedPathExpectation_maximal_ineq.md) · `DirectedPolymer.weightedPathExpectation_maximal_ineq`

- [Theorem 17.31 · Vanishing expected supremum of the error in polymer expectations under weak disorder for bounded functions asymptotically insensitive in mean to initial increments](results/DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_mean_sup.md) · `DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_mean_sup`

- [Theorem 17.32 · Brownian limit with vanishing mean of the maximal error over terminal times](results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup.md) · `DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup`

- [Theorem 17.33 · Almost sure decay of the error in polymer expectations under summability assumptions](results/DirectedPolymer.ae_polymerExpectation_sub_referenceWalk_of_summable.md) · `DirectedPolymer.ae_polymerExpectation_sub_referenceWalk_of_summable`

- [Theorem 17.34 · Almost sure Brownian limit of finite-volume polymer laws under a polynomial L¹ rate for Wₙ](results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md) · `DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate`

- [Theorem 17.35 · Almost sure Brownian limit of infinite-volume polymer laws under a polynomial L¹ rate for Wₙ](results/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md) · `DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_rate`

- [Theorem 17.36 · Rate of convergence in mean of Wₙ in the L² regime](results/DirectedPolymer.normalizedPointToPlane_mean_abs_error_le_of_second_moment.md) · `DirectedPolymer.normalizedPointToPlane_mean_abs_error_le_of_second_moment`

- [Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · `DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment`

- [Theorem 17.37 · Almost sure Brownian limit of infinite-volume polymer laws in the L² regime](results/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · `DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment`

- [Theorem 17.38 · Almost sure Brownian limit of finite-volume polymer laws for simple symmetric walk](results/DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · `DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment`

- [Theorem 17.39 · Almost sure Brownian limit of infinite-volume polymer laws for simple symmetric walk](results/DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · `DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment`

## [Polynomial chaos and the polymer expansion](topics/polynomial.md)

Expand a square-integrable function in products of independent centered variables. For the polymer, read the coefficients as probabilities of visiting specified sites.

- [Definition 18.4 · Monomial indexed by a finite set](results/DirectedPolymer.chaosMonomial.md) · `DirectedPolymer.chaosMonomial`

- [Definition 18.1 · Polynomial chaos in mean square](results/DirectedPolymer.HasPolynomialChaos.md) · `DirectedPolymer.HasPolynomialChaos`

- [Theorem 18.5 · Orthogonality of monomials on different sets](results/DirectedPolymer.integral_chaosMonomial_mul.md) · `DirectedPolymer.integral_chaosMonomial_mul`

- [Theorem 18.6 · Weighted square-summability criterion for polynomial chaos](results/DirectedPolymer.exists_hasPolynomialChaos_iff.md) · `DirectedPolymer.exists_hasPolynomialChaos_iff`

- [Theorem 18.7 · Mean and second moment from the coefficients](results/DirectedPolymer.HasPolynomialChaos.moments.md) · `DirectedPolymer.HasPolynomialChaos.moments`

- [Theorem 18.8 · Covariance for two fields coupled at each site](results/DirectedPolymer.HasPolynomialChaos.integral_mul.md) · `DirectedPolymer.HasPolynomialChaos.integral_mul`

- [Theorem 18.9 · Uniqueness of coefficients for monomials with positive second moment](results/DirectedPolymer.HasPolynomialChaos.ae_eq_iff.md) · `DirectedPolymer.HasPolynomialChaos.ae_eq_iff`

- [Theorem 18.10 · Approximation by finite sets of coordinates](results/DirectedPolymer.HasPolynomialChaos.tendsto_powerset.md) · `DirectedPolymer.HasPolynomialChaos.tendsto_powerset`

- [Theorem 18.11 · Projection onto a family of monomials](results/DirectedPolymer.HasPolynomialChaos.restrict.md) · `DirectedPolymer.HasPolynomialChaos.restrict`

- [Theorem 18.12 · Conditional expectation given selected coordinates](results/DirectedPolymer.HasPolynomialChaos.condExp.md) · `DirectedPolymer.HasPolynomialChaos.condExp`

- [Theorem 18.13 · Decomposition into homogeneous components](results/DirectedPolymer.HasPolynomialChaos.exists_homogeneous.md) · `DirectedPolymer.HasPolynomialChaos.exists_homogeneous`

- [Theorem 18.14 · Covariance after independent resampling](results/DirectedPolymer.HasPolynomialChaos.resample.md) · `DirectedPolymer.HasPolynomialChaos.resample`

- [Theorem 18.15 · Expansion of weighted sums of products](results/DirectedPolymer.hasPolynomialChaos_sum_prod_one_add.md) · `DirectedPolymer.hasPolynomialChaos_sum_prod_one_add`

- [Theorem 18.16 · Weighted intersection identity for inclusion coefficients](results/DirectedPolymer.sum_inclusion_mul_eq_sum_inter.md) · `DirectedPolymer.sum_inclusion_mul_eq_sum_inter`

- [Theorem 18.17 · Expansion for a random set of bounded size](results/DirectedPolymer.randomSet_partitionFunction_chaos.md) · `DirectedPolymer.randomSet_partitionFunction_chaos`

- [Definition 18.18 · Arrival times and sites of a path](results/DirectedPolymer.pathArrivalSites.md) · `DirectedPolymer.pathArrivalSites`

- [Definition 18.19 · Weighted sum over paths with prescribed arrivals](results/DirectedPolymer.referenceWalkVisitWeight.md) · `DirectedPolymer.referenceWalkVisitWeight`

- [Theorem 18.20 · Support and bound for a visit coefficient](results/DirectedPolymer.referenceWalkVisitWeight_support_and_bound.md) · `DirectedPolymer.referenceWalkVisitWeight_support_and_bound`

- [Theorem 18.21 · Visit coefficients from transition probabilities and the expected value of an endpoint function](results/DirectedPolymer.referenceWalkVisitWeight_eq_prod_transition.md) · `DirectedPolymer.referenceWalkVisitWeight_eq_prod_transition`

- [Theorem 18.22 · Independence and moments of centered site weights](results/DirectedPolymer.normalizedDisorderWeight_sub_one_independent_moments.md) · `DirectedPolymer.normalizedDisorderWeight_sub_one_independent_moments`

- [Theorem 18.2 · Polynomial chaos expansion of the normalized partition function](results/DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md) · `DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos`

- [Theorem 18.3 · Second moment at a fixed degree of the polymer expansion](results/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md) · `DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment`

## [Changes of measure and negative free energy](topics/strong.md)

Pass from a change of measure to a fractional moment bound. Check the extra conditions before identifying strong disorder with negative free energy.

- [Theorem 19.4 · Pathwise representation of size bias](results/DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_eq_tsum_pathTiltedDisorderMeasure.md) · `DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_eq_tsum_pathTiltedDisorderMeasure`

- [Theorem 19.5 · Restricting a path tilt to a finite block](results/DirectedPolymer.lintegral_pathTiltedDisorderMeasure_eq_lintegral_block_tilt.md) · `DirectedPolymer.lintegral_pathTiltedDisorderMeasure_eq_lintegral_block_tilt`

- [Theorem 19.6 · Separating good and exceptional paths under a tilt](results/DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_le_of_good_paths.md) · `DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_le_of_good_paths`

- [Theorem 19.7 · Weighted criterion for negative free energy on one starting cell](results/DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction_one_cell.md) · `DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction_one_cell`

- [Theorem 19.1 · Single-event criterion for negative normalized free energy](results/DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell.md) · `DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell`

- [Theorem 19.8 · Single-event criterion at exponent one half for negative normalized free energy](results/DirectedPolymer.normalizedFreeEnergy_le_neg_two_mul_log_two_div_of_sizeBiasedDisorderMeasure_event.md) · `DirectedPolymer.normalizedFreeEnergy_le_neg_two_mul_log_two_div_of_sizeBiasedDisorderMeasure_event`

- [Theorem 19.9 · Lower bound on event mass under a change of measure](results/DirectedPolymer.mul_measure_le_withDensity_of_le_on.md) · `DirectedPolymer.mul_measure_le_withDensity_of_le_on`

- [Theorem 19.10 · Tail probabilities under size bias](results/DirectedPolymer.mul_probability_lt_normalizedPointToPlanePartitionFunction_le_sizeBiasedDisorderMeasure.md) · `DirectedPolymer.mul_probability_lt_normalizedPointToPlanePartitionFunction_le_sizeBiasedDisorderMeasure`

- [Theorem 19.11 · Union bound for a block exceedance](results/DirectedPolymer.probability_blockPartitionFunctionExceedanceEvent_le.md) · `DirectedPolymer.probability_blockPartitionFunctionExceedanceEvent_le`

- [Theorem 19.12 · Probability of no block exceedance under size bias](results/DirectedPolymer.sizeBiasedDisorderMeasure_compl_blockPartitionFunctionExceedanceEvent_le.md) · `DirectedPolymer.sizeBiasedDisorderMeasure_compl_blockPartitionFunctionExceedanceEvent_le`

- [Theorem 19.13 · Fractional moment bound from a block event](results/DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_block_tail.md) · `DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_block_tail`

- [Theorem 19.14 · Decay of fractional moments from a short-block tail bound](results/DirectedPolymer.tendsto_mul_integral_rpow_of_logarithmic_short_block_tail.md) · `DirectedPolymer.tendsto_mul_integral_rpow_of_logarithmic_short_block_tail`

- [Theorem 19.15 · Short-block criterion for negative normalized free energy](results/DirectedPolymer.normalizedFreeEnergy_neg_of_logarithmic_short_block_tail.md) · `DirectedPolymer.normalizedFreeEnergy_neg_of_logarithmic_short_block_tail`

- [Definition 19.16 · Supremum of the normalized point-to-plane partition function up to a fixed time](results/DirectedPolymer.normalizedPointToPlanePartitionFunctionSupremum.md) · `DirectedPolymer.normalizedPointToPlanePartitionFunctionSupremum`

- [Definition 19.17 · Supremum of the normalized point-to-point partition function over times and endpoints](results/DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum.md) · `DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum`

- [Theorem 19.18 · Almost everywhere measurability and mean bounds for suprema of normalized partition functions](results/DirectedPolymer.normalizedPartitionFunctionSuprema_first_moment_bounds.md) · `DirectedPolymer.normalizedPartitionFunctionSuprema_first_moment_bounds`

- [Theorem 19.19 · Restarting when a normalized point-to-point partition function exceeds a threshold](results/DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum_restart.md) · `DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum_restart`

- [Theorem 19.20 · Iteration of the restart bound for normalized point-to-point partition functions](results/DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum_restart_pow.md) · `DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum_restart_pow`

- [Theorem 19.21 · Short-block tail bounds from large values of point-to-point partition functions](results/DirectedPolymer.logarithmic_short_block_tail_of_arbitrarily_large_endpoint_exceedances.md) · `DirectedPolymer.logarithmic_short_block_tail_of_arbitrarily_large_endpoint_exceedances`

- [Definition 19.22 · Truncated collision Green function](results/DirectedPolymer.truncatedCollisionGreenFunction.md) · `DirectedPolymer.truncatedCollisionGreenFunction`

- [Theorem 19.23 · Identities for the truncated collision Green function](results/DirectedPolymer.truncatedCollisionGreenFunction_identities.md) · `DirectedPolymer.truncatedCollisionGreenFunction_identities`

- [Theorem 19.24 · Uniform comparison of expected point-to-plane and point-to-point suprema](results/DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison_uniform.md) · `DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison_uniform`

- [Theorem 19.25 · Comparison of expected partition function suprema for a fixed walk](results/DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison.md) · `DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison`

- [Theorem 19.26 · Infinite expectation of the supremum of normalized point-to-point partition functions](results/DirectedPolymer.expected_normalizedPointToPointPartitionFunctionSupremum_eq_top.md) · `DirectedPolymer.expected_normalizedPointToPointPartitionFunctionSupremum_eq_top`

- [Theorem 19.27 · Lower bounds for the tail of the point-to-point supremum at arbitrarily high levels](results/DirectedPolymer.arbitrarily_large_endpoint_exceedances_of_strongDisorder.md) · `DirectedPolymer.arbitrarily_large_endpoint_exceedances_of_strongDisorder`

- [Theorem 19.28 · Short-block tails in strong disorder](results/DirectedPolymer.logarithmic_short_block_tail_of_strongDisorder.md) · `DirectedPolymer.logarithmic_short_block_tail_of_strongDisorder`

- [Theorem 19.29 · Negative normalized free energy in strong disorder when σ(β)² G > 1](results/DirectedPolymer.normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green.md) · `DirectedPolymer.normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green`

- [Theorem 19.30 · Equivalence of strong and very strong disorder above the second-moment threshold](results/DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt.md) · `DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt`

- [Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold](results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md) · `DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt`

- [Theorem 19.31 · Weak disorder at criticality above the second-moment threshold](results/DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt.md) · `DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt`

- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md) · `DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg`

- [Theorem 19.32 · Weak disorder at the critical inverse temperature for simple symmetric walk](results/DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature.md) · `DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature`

[Licence, artwork and credits](licensing.html) · [Apache License 2.0](LICENSE.txt)
