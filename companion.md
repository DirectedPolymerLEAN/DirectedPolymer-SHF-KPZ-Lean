# Path Overlap companion

For the Lean formalization, cite the companion, version 1.0.0 (DOI 10.5281/zenodo.25719596). Cite the manuscript separately for its mathematical results.

Full-path overlap for directed polymers in strong disorder by Zi’an Li, Rongfeng Sun, Ran Wei and Hang Zhang. The 36-page copy prepared for arXiv submission on 29 December 2026 contains 16 numbered results and four numbered remarks. These correspond to 23 Lean declarations in Full-Path-Overlap-Lean, separate from the 518 library entries. Check page numbers again in the posted version.

### Proposition 1.1

Submission copy, p. 3.

```lean
import PathOverlap
#check LeanPractice.PathOverlap.strong_disorder_iff_normalized_free_energy_neg
```

### Theorem 1.2

Submission copy, p. 4.

```lean
import PathOverlap
#check LeanPractice.PathOverlap.full_path_overlap
```

### Theorem 1.3

Submission copy, p. 5. For a given sampled path, one favorite path must work on all eligible intervals.

```lean
import PathOverlap
#check LeanPractice.PathOverlap.exists_favorite_paths
```

### Remark 1.4

Submission copy, p. 5. The subsequence is deterministic. Convergence of the random path laws is in distribution.

```lean
import PathOverlap
#check LeanPractice.PathOverlap.scaling_limit_has_atomic_marginals
```

### Proposition 2.1

Submission copy, p. 8.

```lean
import PathOverlap
#check LeanPractice.PathOverlap.small_conditional_overlap_probability_tendsto_zero
```

### Lemma 2.2

Submission copy, p. 8.

```lean
import PathOverlap
#check LeanPractice.PathOverlap.small_visit_probability_disorder_bound
```

### Lemma 2.3

Submission copy, p. 8.

```lean
import PathOverlap
#check LeanPractice.PathOverlap.large_disorder_path_fraction_tendsto_zero
```

### Proposition 3.1

Submission copy, p. 10. The claim concerns the right derivative at an interior inverse temperature. It does not assert differentiability everywhere.

```lean
import PathOverlap
#check LeanPractice.PathOverlap.strict_free_energy_derivative_gap
```

### Lemma 3.2

Submission copy, p. 11.

```lean
import PathOverlap
#check LeanPractice.PathOverlap.expected_full_path_overlap_le_neg_normalized_free_energy_deriv
```

### Lemma 3.3

Submission copy, p. 12.

```lean
import PathOverlap
#check LeanPractice.PathOverlap.neg_normalized_free_energy_le_expected_overlap_average
```

### Remark 3.4

Submission copy, p. 13.

```lean
import PathOverlap
#check LeanPractice.PathOverlap.neg_normalized_free_energy_le_overlap_average_of_double_moment
#check LeanPractice.PathOverlap.neg_normalized_free_energy_le_overlap_average_of_neg
```

### Lemma 3.5

Submission copy, p. 14.

```lean
import PathOverlap
#check LeanPractice.PathOverlap.weighted_sum_log_defect_countable
#check LeanPractice.PathOverlap.weighted_sum_log_integrable_countable
#check LeanPractice.PathOverlap.weighted_sum_normalization_countable
```

### Remark 3.6

Submission copy, p. 16.

```lean
import PathOverlap
#check LeanPractice.PathOverlap.bounded_disorder_free_energy_comparison_and_right_derivative
```

### Lemma 4.1

Submission copy, p. 18.

```lean
import PathOverlap
#check LeanPractice.PathOverlap.interval_partition_log_ratio_tendsto_free_energy_difference
```

### Lemma 4.2

Submission copy, p. 20.

```lean
import PathOverlap
#check LeanPractice.PathOverlap.path_interval_disorder_upper_and_concentration
```

### Proposition 4.3

Submission copy, p. 20.

```lean
import PathOverlap
#check LeanPractice.PathOverlap.small_conditional_overlap_probability_polynomial_bound
```

### Lemma 4.4

Submission copy, p. 23.

```lean
import PathOverlap
#check LeanPractice.PathOverlap.one_variable_weighted_disorder_bound
```

### Corollary 4.5

Submission copy, p. 24. The observable on paths is Borel measurable.

```lean
import PathOverlap
#check LeanPractice.PathOverlap.small_conditional_overlap_probability_polynomial_bound_of_integrable_path_observable
```

### Lemma A.1

Submission copy, p. 29. The dimension is fixed and at least three. The constant may depend on the dimension. The lemma requires a finite exponential moment at the chosen inverse temperature and the strict collision condition. The normalized weight may have infinite variance. The extra assumptions in (1.6) apply to Proposition 1.1.

```lean
import PathOverlap
#check LeanPractice.PathOverlap.expected_normalized_partition_function_max_le_point_to_point_max
```

### Remark A.2

Submission copy, p. 30. If the critical inverse temperature is zero, the normalized partition function at that temperature is identically one.

```lean
import PathOverlap
#check LeanPractice.PathOverlap.weak_disorder_at_critical_inverse_temperature
```

## Supplementary comparisons

These three additional checks compare the two sets of definitions. They are separate from the numbered statements.

### Visit probability

```lean
import PathOverlap
#check LeanPractice.PathOverlap.Internal.LibraryComparison.library_polymerVisitProbability_eq
```

### Expected interval overlap

```lean
import PathOverlap
#check LeanPractice.PathOverlap.Internal.LibraryComparison.library_expectedIntervalOverlap_eq
```

### Conditional overlap

```lean
import PathOverlap
#check LeanPractice.PathOverlap.Internal.LibraryComparison.library_conditionalOverlap_eq
```
