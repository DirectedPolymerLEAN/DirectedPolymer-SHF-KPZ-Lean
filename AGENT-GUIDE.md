# Directed Polymer, SHF and KPZ · guide for AI assistants

This edition focuses on directed polymers in random environments. We plan to add results on the stochastic heat flow (SHF) and the Kardar–Parisi–Zhang (KPZ) equation in future editions.

[Compare all theorems](comparisons.html) · [Structured comparisons](comparisons.json)

[Search the bibliography](bibliography.html) · [Browse the reading list](bibliography.md) · [BibTeX for 74 works](bibliography.bib) · [Library BibTeX](citations/library.bib) · [Structured bibliography](bibliography.json)

Resolve the links in bibliography_passages from the root of the guide. In bibliography.json use the work identifier in works, or the submission record for ms. The results list under submission includes every comparison with the submission. The manuscript_only list contains the subset with no other cited work. A result can use several passages of a single paper. In each work record, bibtex_key gives the LaTeX citation key and key gives the displayed label. Read the relevant passage and check how the library uses it before assigning credit.

## Compare a result with the literature

Use the number as a string. In comparisons.json select entries by categories, topic or work in citations. Look up work identifiers in bibliography.json. The same record appears under comparison_review in each theorem JSON. For example, search for “weaker moment assumptions” or “uniformity over terminal times”. Read the exact statement, assumptions and qualifications on the linked page before using a result. Never infer novelty. Compare each direction of an equivalence separately. Keep open questions and the version actually read with the source. A comparison in a related topic is not evidence for this theorem.

Resolve cite_this_result.bibliography and pages from the guide root. Resolve dependency_map links in the individual result JSON relative to the result directory. Use cite_this_result for the numbered library citation. For featured comparisons it also supplies suggested prose, LaTeX and a combined bibliography. Attribute the mathematics to the cited authors and the software to the versioned library title. Cite only what you actually use. The DOI for library version 0.1.0 is 10.5281/zenodo.25719403. Use cite_this_result.release_doi for this version and cite_this_result.public_url for the result page. The guide does not track whether the DOI link is active.


[Numbered index](numbers.html) · [Numbers and exact names](numbers.json) · [Library BibTeX](citations/library.bib)

Give the library reference in the form [DP, Theorem 12.1]. Match the complete number as a string, including the kind when supplied. Use the exact Lean name in code. Distinguish library numbers from labels in the cited papers. If the source is unclear, ask which the reader means.

[Dependency maps](maps.html) · [All 518 names and links](dependencies.json)

Each result record links to an individual map with type and body references, later uses and separate shared proof steps. Use the public imports and names in your Lean project.

Reader’s guide · 518 declarations · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`

[Search](index.html) · [Mathematical titles and names](INDEX.md) · [Catalogue](catalogue.json) · [Examples](examples.html)

## Search by the question

Try a few words such as “power bounds”, “phase transition”, “interval overlap” or “renewal count”. A mathematical title is often easier to find than a filename. A full Lean name, a short name or a topic import also works. Use the topic lists if a phrase fails.

## Keep assumptions with the conclusion

Read the assumptions and conclusion together. For a theorem in a paper, check the paper’s title and edition before using its numbering. For a bibliographic reference, search by author or arXiv identifier.

## Check the model

Read the setting, assumptions and scope together. Check endpoints, the first weighted time, moment conditions, measurability and the order of quantifiers in the exact declaration. A comparison in the literature may have narrower hypotheses.

## Use the library notation

Write σ(β)² for the variance of a normalized weight and G for the expected number of positive-time meetings. Write their product as σ(β)² G. In the Lean rate theorems χ is the variance. In the walk calculation it is an arbitrary reward t. Keep original identifiers when quoting code.

## Match the Lean goal

Use the import at the top of each result page. The import plan lists only 12 names under the root import DirectedPolymer. For other results choose one of the imports listed on the result page. Search for import followed by a module name to find its documented results. A lookup checks availability. Use a complete worked example for an application. Put module before imports for module mode. For an equivalence use .mp from left to right or .mpr in the other direction.

```lean
import DirectedPolymer.SharpSecondMoments
#check DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion
```

## Check what the application proves

When authorized, check the exact application under the consuming project’s pins and inspect its axioms. State any remaining hypothesis, the precise import and name, and what actually ran. Keep mathematical sources, proof ideas and implementation credit separate.

## Read structured records

Use catalogue.json to find titles, search terms and exact names. Follow the relative paths under pages. For a short answer quote reading_with_assumptions. Check the setting, scope, quantifiers and exact declaration before applying a result.

## Read the verification status

The installation check on 25 December 2026 covered all 518 library names in module mode and in ordinary files. Each of the 194 imports was tested separately in module mode for the names listed in the guide. The declared types, definition bodies and axiom sets matched the recorded versions. The kernel replay covered all library modules. The 31 earlier examples were tested on the 295-entry version. Check your own application with its exact hypotheses.

## Which names should I use?

Use the exact name and recommended import on the result page. For a new Lean file, put module on its own line before the imports. Ordinary files can resolve many supporting declarations, including generated names. A name under DirectedPolymer.Internal is an implementation detail even when Lean accepts it. The documented imports are a selection of tested routes. Other routes can exist.

## Choose the mode of convergence

For the Brownian limit, decide whether the polymer horizon is finite or infinite. In finite volume check the order of expectation and supremum. For pathwise convergence look for a rate assumption or the strict second-moment condition.

## Searching by a condition

Search includes assumptions. For the second-moment condition you can enter σ(β)² G followed by a comparison and 1. Check the direction, equality case and other hypotheses on the result page. Search finds text, so it does not infer all consequences of an inequality.

## Choosing a moment criterion

Fix a step law, disorder law and starting site. To deduce a uniform positive moment from weak disorder, check exponential integrability at twice the inverse temperature. The resulting order lies strictly between one and two. For a negative moment, start with an admissible inverse temperature and a finite positive moment of the reciprocal of one normalized site weight. The order obtained for the reciprocal of the normalized partition function is positive and strictly smaller than the given order. In each case one order must work for all durations.

## Which Brownian estimate controls a random horizon?

Fix one bounded continuous function. A bound on the mean absolute error, uniform in deterministic horizons, allows the horizon to vary with the observation length. To allow the horizon also to depend on the environment, use the estimate that first takes the supremum over all admissible horizons and then averages over disorder. The error at any measurable choice of horizon is bounded by that supremum.

## Follow a question across topics

Check the assumptions before combining results.

### Finite paths and visits

- [Theorem 1.16 · Finiteness of the point-to-plane partition function for finitely supported steps](results/DirectedPolymer.pointToPlanePartitionFunction_ne_top_of_finite_support.md)
- [Theorem 1.2 · Endpoint distribution of a finite polymer](results/DirectedPolymer.polymerMeasure_endpoint_probability.md)
- [Theorem 5.15 · Visit probability from two partition functions](results/DirectedPolymer.polymerVisitProbability_eq_partition_function_ratio.md)
- [Theorem 5.19 · Interval overlap of two independent polymer paths](results/DirectedPolymer.expectedIntervalOverlap_eq_two_independent_polymer_paths.md)
- [Theorem 6.2 · Existence of a path with at least average overlap](results/DirectedPolymer.exists_mem_support_expectedIntervalOverlap_le_conditionalOverlap.md)

### From a walk estimate to weak disorder

- [Theorem 2.2 · Finite collision sum for simple symmetric walks in dimension at least three](results/DirectedPolymer.referenceWalkCollisionGreenFunction_simpleSymmetric_lt_top.md)
- [Theorem 4.3 · Uniform second-moment bounds at small inverse temperature](results/DirectedPolymer.normalizedPointToPlane_uniform_small_beta_and_weakDisorder.md)
- [Definition 3.1 · Weak disorder](results/DirectedPolymer.WeakDisorder.md)
- [Theorem 7.44 · Weak disorder implies zero normalized free energy](results/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_weakDisorder.md)

### A bound already proved

- [Theorem 4.2 · Bounded second moments and convergence in L²](results/DirectedPolymer.normalizedPointToPlanePartitionFunction_bounded_second_moments_iff_tendsto_L2.md)
- [Theorem 4.1 · Sharp second-moment criterion](results/DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.md)
- [Theorem 4.15 · Second moment of the limit in the L² regime](results/DirectedPolymer.normalizedPointToPlane_limit_second_moment_of_variance_mul_green_lt_one.md)

### The two critical inverse temperatures

- [Definition 3.4 · Critical inverse temperature for weak disorder](results/DirectedPolymer.criticalInverseTemperature.md)
- [Definition 5.34 · Critical inverse temperature for bounded second moments](results/DirectedPolymer.l2CriticalInverseTemperature.md)
- [Theorem 5.44 · The second-moment threshold is at most the weak-disorder threshold](results/DirectedPolymer.l2CriticalInverseTemperature_le_criticalInverseTemperature.md)
- [Theorem 5.2 · Zero normalized free energy up to the critical point](results/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature.md)
- [Theorem 5.3 · Collision bound at the second-moment threshold](results/DirectedPolymer.l2CriticalInverseTemperature_endpoint.md)

### Predictions and endpoint overlap

- [Definition 4.27 · Predictive endpoint distribution](results/DirectedPolymer.predictiveEndpointProbability.md)
- [Definition 4.28 · Predictive endpoint overlap](results/DirectedPolymer.predictiveEndpointOverlap.md)
- [Theorem 6.1 · Predictive and endpoint overlap at successive times](results/DirectedPolymer.predictiveEndpointOverlap_comparison_with_endpointOverlap.md)
- [Theorem 6.5 · Strong disorder and almost sure divergence of the endpoint overlap series](results/DirectedPolymer.strongDisorder_iff_not_summable_endpointOverlap.md)

### Changes of law and free energy

- [Theorem 5.10 · Bounding a fractional moment under the original law by a change of measure](results/DirectedPolymer.integrable_rpow_and_integral_rpow_le_finite_environment_tilt.md)
- [Theorem 7.8 · Hölder’s inequality with a change of measure](results/DirectedPolymer.integrable_rpow_and_integral_rpow_le_change_of_measure.md)
- [Theorem 7.4 · Normalized free energy bound from geometric bounds on moments](results/DirectedPolymer.normalizedFreeEnergy_le_of_geometric_moment_bound.md)
- [Theorem 7.3 · Negative normalized free energy implies strong disorder](results/DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg.md)

### The logarithmic moment convention

- [Definition 8.1 · Ratio of the log moment generating function to its argument](results/Critical2DKPZ.logMGFRatio.md)
- [Definition 1.52 · Annealed free energy](results/DirectedPolymer.annealedFreeEnergy.md)
- [Theorem 5.8 · Moments of the product density for exponential tilting](results/DirectedPolymer.integrable_finiteEnvironmentTiltDensity_rpow_and_integral_eq.md)

### Defective renewals and error estimates

- [Theorem 9.2 · Total renewal mass for a defective renewal law](results/DirectedPolymer.renewalMassFunction_summable_and_tsum_of_tsum_lt_one.md)
- [Theorem 4.20 · Tail of a defective renewal measure](results/DirectedPolymer.tendsto_renewalMassFunction_tail_div_gap_tail.md)
- [Theorem 4.21 · Asymptotic ratio of the mean squared error to the tail sum of collision probabilities](results/DirectedPolymer.normalizedPointToPlane_tendsto_mean_square_error_div_collision_tail.md)
- [Theorem 4.22 · Two-sided power bounds for the mean squared error](results/DirectedPolymer.normalizedPointToPlane_mean_square_error_two_sided_of_memLp.md)

### When does recurrence force strong disorder?

- [Theorem 10.8 · Affine dimension criterion for recurrent collisions with finite step variance](results/DirectedPolymer.referenceWalkCollisionGreenFunction_eq_top_iff_of_memLp.md)
- [Theorem 10.1 · Recurrent collisions imply strong disorder for nonconstant disorder and admissible β ≠ 0](results/DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.md)
- [Theorem 10.7 · Collision criterion for vanishing critical inverse temperatures](results/DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.md)
- [Theorem 10.6 · Simultaneous vanishing of the two critical inverse temperatures](results/DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero.md)

### Which moments characterize weak disorder?

- [Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2](results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md)
- [Theorem 12.2 · Weak disorder criterion via a uniform negative moment bound](results/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md)
- [Theorem 12.3 · First downward crossing criterion for a fixed negative moment](results/DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment.md)
- [Theorem 11.16 · Weak disorder and integrability of the all-time supremum of Wₙ](results/DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top.md)

### What does a change in the walk law imply?

- [Theorem 11.1 · Convex order by excess above a threshold](results/DirectedPolymer.convexOrder_iff_integral_posPart_le.md)
- [Theorem 11.13 · Convex order of normalized partition functions under convolution of step laws](results/DirectedPolymer.convexOrder_of_convolution.md)
- [Theorem 11.3 · Transfer of disorder phases by convex order](results/DirectedPolymer.disorderPhases_of_convexOrder.md)
- [Theorem 11.15 · Comparison of normalized free energies by convex order](results/DirectedPolymer.normalizedFreeEnergy_le_of_convexOrder.md)
- [Theorem 11.18 · Comparison of integrability exponents by convex order](results/DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_convexOrder.md)

### Which Brownian limit can I use?

- [Theorem 17.25 · Donsker’s theorem for the centered reference walk](results/DirectedPolymer.rescaledWalkPath_tendstoInDistribution.md)
- [Theorem 17.1 · Finite-volume invariance principle in mean under weak disorder](results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md)
- [Theorem 17.2 · Infinite-volume invariance principle in mean under weak disorder](results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md)
- [Theorem 17.32 · Brownian limit with vanishing mean of the maximal error over terminal times](results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup.md)
- [Theorem 17.34 · Almost sure Brownian limit of finite-volume polymer laws under a polynomial L¹ rate for Wₙ](results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md)
- [Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)
- [Theorem 17.37 · Almost sure Brownian limit of infinite-volume polymer laws in the L² regime](results/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)

### How does an infinite polymer describe a long finite polymer?

- [Theorem 16.1 · Existence of the infinite-volume polymer measure](results/DirectedPolymer.exists_infiniteVolumePolymerMeasure.md)
- [Theorem 16.2 · Almost sure convergence in total variation on each fixed initial segment](results/DirectedPolymer.ae_tendsto_polymerPrefixProbability_totalVariation.md)
- [Theorem 16.3 · Convergence in mean in total variation, uniformly over initial segment lengths](results/DirectedPolymer.polymerPrefixProbability_totalVariation_uniform.md)
- [Theorem 16.13 · Almost sure convergence of visit probabilities at a fixed time](results/DirectedPolymer.ae_tendsto_polymerVisitProbability_totalVariation.md)
- [Theorem 16.14 · Almost sure convergence to the infinite-volume conditional mean meeting count](results/DirectedPolymer.ae_tendsto_expected_collision_count_infiniteVolume.md)

### How do spatial covariances control meetings?

- [Theorem 13.1 · Mixed second moment for unequal durations](results/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md)
- [Theorem 13.11 · Limiting spatial covariance and a finite-time error bound](results/DirectedPolymer.normalizedPointToPlane_covariance_limit_and_error.md)
- [Theorem 13.2 · Spatial covariance decay uniform over both durations](results/DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly.md)
- [Theorem 13.16 · Weighted exponential moments of the meeting count](results/DirectedPolymer.normalizedPointToPlane_weighted_collision_exponential_moment_iSup.md)
- [Theorem 13.23 · Uniform exponential moments of the meeting count and its conditional mean](results/DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap.md)
- [Theorem 13.28 · Convergence in Lʳ of the conditional mean meeting count for every r > 0](results/DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.md)

### How small is the expected full-path overlap?

- [Theorem 14.1 · Delocalization in weak disorder via the expected supremum of visit probabilities](results/DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder.md)
- [Theorem 14.6 · Vanishing expected full-path overlap in weak disorder](results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_weakDisorder.md)
- [Theorem 14.2 · Vanishing mean maximal overlap on macroscopic intervals in weak disorder](results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_weakDisorder.md)
- [Theorem 13.3 · Expected full-path overlap of order 1/N for a polymer of length N](results/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md)
- [Theorem 13.24 · Logarithmic bound on the conditional mean meeting count over all durations](results/DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le.md)

### How does Gaussian disorder link free energy to overlap?

- [Theorem 15.2 · Derivative of normalized finite-volume free energy in Gaussian disorder](results/DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian.md)
- [Theorem 15.14 · Normalized finite-volume free energy as an overlap integral for Gaussian disorder](results/DirectedPolymer.neg_normalizedFiniteFreeEnergy_eq_integral_overlap_gaussian.md)
- [Theorem 15.15 · Limiting mean overlap for Gaussian disorder when the normalized free energy is differentiable](results/DirectedPolymer.tendsto_expected_full_path_overlap_of_differentiable_gaussian.md)
- [Theorem 15.16 · Quadratic lower bound on −F_N in terms of mean overlap for Gaussian disorder](results/DirectedPolymer.expected_full_path_overlap_sq_le_neg_normalizedFiniteFreeEnergy_gaussian.md)
- [Theorem 15.17 · Vanishing mean overlap at zero normalized free energy for Gaussian disorder of positive variance and β ≠ 0](results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.md)

### How do I obtain the chaos expansion and its error?

- [Definition 18.1 · Polynomial chaos in mean square](results/DirectedPolymer.HasPolynomialChaos.md)
- [Theorem 18.13 · Decomposition into homogeneous components](results/DirectedPolymer.HasPolynomialChaos.exists_homogeneous.md)
- [Theorem 18.2 · Polynomial chaos expansion of the normalized partition function](results/DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md)
- [Theorem 18.3 · Second moment at a fixed degree of the polymer expansion](results/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md)

### When do strong disorder and negative free energy coincide?

- [Theorem 19.29 · Negative normalized free energy in strong disorder when σ(β)² G > 1](results/DirectedPolymer.normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green.md)
- [Theorem 19.30 · Equivalence of strong and very strong disorder above the second-moment threshold](results/DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt.md)
- [Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold](results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md)
- [Theorem 19.31 · Weak disorder at criticality above the second-moment threshold](results/DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt.md)
- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md)
- [Theorem 19.32 · Weak disorder at the critical inverse temperature for simple symmetric walk](results/DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature.md)

### Positive and negative moments in weak disorder

- [Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2](results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md)
- [Theorem 12.2 · Weak disorder criterion via a uniform negative moment bound](results/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md)

### A uniform mean bound or a bound on the mean supremum?

- [Theorem 17.1 · Finite-volume invariance principle in mean under weak disorder](results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md)
- [Theorem 17.32 · Brownian limit with vanishing mean of the maximal error over terminal times](results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup.md)
- [Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)

## Reading a source record

A journal or book link identifies the publication. Use the edition named beside each passage for its page or theorem number. An indirect reference reports an attribution by another author. Follow the named account to check its scope. Use the Sources link on a search result to see the comparison. Search by full title, author list, DOI or arXiv identifier. A preprint search lists entries citing the work first. “Topic comparison only” means that the paper appears in the wider discussion of the topic.

For a numbered result in the literature, include the authors. Try Birkner and Sun Proposition A.1 or Comets and Yoshida (2.4). A number alone searches the library. With the result JSON, join attribution.citations[].work to works in bibliography.json. Read version, locator, scope and version_note together. For an indirect reference look up via in the same entry. Never transfer a preprint locator to the published edition.

## Attribution

See [the bibliography](bibliography.md) and [reference data](bibliography.json). Read attribution.citations in a result JSON file with the corresponding works. Use the cited edition for numbering and preserve indirect credit, open questions, assumptions, proof and implementation credits.

## Browse by subject

[Table of contents](index.html#topics) · [Catalogue](catalogue.json)

The subject index in catalogue.json gives the reading order, questions and additional listings. In subject_index.also_listed, the key is the topic a reader is browsing. Look up each result number as a string in entries. Use its original reference and import wherever you find it. Count each result once. For the dependencies of a proof, use its dependency map.

[Licence, artwork and credits](licensing.html) · [Apache License 2.0](LICENSE.txt)
