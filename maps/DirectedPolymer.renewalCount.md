# Definition 9.13 · Number of positive renewal times — dependency map

[Interactive map](DirectedPolymer.renewalCount.html) · [Dependency data](DirectedPolymer.renewalCount.json) · [Definition 9.13 · Number of positive renewal times](../results/DirectedPolymer.renewalCount.md)

## Using the definition

```lean
import DirectedPolymer.Renewal.Counts
#check DirectedPolymer.renewalCount
```

One import loads the prerequisites. Let the gaps be independent with a common law K on the positive integers. The count excludes the initial time and includes renewals exactly at the horizon.

Count the positive partial sums of the gap sequence that do not exceed the horizon.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Laplace transform of the renewal count” uses “Number of positive renewal times”.

“The count is bounded by the horizon” uses “Number of positive renewal times”.

## All indexed dependencies (0)

No earlier indexed library dependency.

## Used by (12)

### Renewal equations and second moments

- [Theorem 9.16 · Bounds on the renewal count transform](../results/DirectedPolymer.renewalCountLaplaceTransform_pos_and_le_one.md) · theorem · `DirectedPolymer.renewalCountLaplaceTransform_pos_and_le_one` · [map](DirectedPolymer.renewalCountLaplaceTransform_pos_and_le_one.md)
- [Theorem 9.20 · Comparison of renewal count transforms by gap tails](../results/DirectedPolymer.renewalCountLaplaceTransform_le_of_survival_le.md) · theorem · `DirectedPolymer.renewalCountLaplaceTransform_le_of_survival_le` · [map](DirectedPolymer.renewalCountLaplaceTransform_le_of_survival_le.md)
- [Theorem 9.23 · Transform decay under an inverse-square bound on gap probabilities](../results/DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_quadratic_gap_bound.md) · theorem · `DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_quadratic_gap_bound` · [map](DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_quadratic_gap_bound.md)
- [Theorem 9.24 · Transform decay under power-law gap asymptotics](../results/DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_gap_asymptotics.md) · theorem · `DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_gap_asymptotics` · [map](DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_gap_asymptotics.md)
- [Definition 9.3 · Laplace transform of the renewal count](../results/DirectedPolymer.renewalCountLaplaceTransform.md) · definition · `DirectedPolymer.renewalCountLaplaceTransform` · [map](DirectedPolymer.renewalCountLaplaceTransform.md)
- [Theorem 9.17 · Monotonicity of the renewal count transform in time](../results/DirectedPolymer.renewalCountLaplaceTransform_antitone_horizon.md) · theorem · `DirectedPolymer.renewalCountLaplaceTransform_antitone_horizon` · [map](DirectedPolymer.renewalCountLaplaceTransform_antitone_horizon.md)
- [Theorem 9.18 · Monotonicity of the renewal count transform in the penalty](../results/DirectedPolymer.renewalCountLaplaceTransform_antitone_penalty.md) · theorem · `DirectedPolymer.renewalCountLaplaceTransform_antitone_penalty` · [map](DirectedPolymer.renewalCountLaplaceTransform_antitone_penalty.md)
- [Theorem 9.19 · First-gap decomposition of the renewal count transform](../results/DirectedPolymer.renewalCountLaplaceTransform_eq_first_gap.md) · theorem · `DirectedPolymer.renewalCountLaplaceTransform_eq_first_gap` · [map](DirectedPolymer.renewalCountLaplaceTransform_eq_first_gap.md)
- [Theorem 9.14 · Renewal count bounded by the time horizon](../results/DirectedPolymer.renewalCount_le_horizon.md) · theorem · `DirectedPolymer.renewalCount_le_horizon` · [map](DirectedPolymer.renewalCount_le_horizon.md)
- [Theorem 9.21 · Transform bound from a fractional gap moment](../results/DirectedPolymer.renewalCountLaplaceTransform_le_of_finite_gap_moment.md) · theorem · `DirectedPolymer.renewalCountLaplaceTransform_le_of_finite_gap_moment` · [map](DirectedPolymer.renewalCountLaplaceTransform_le_of_finite_gap_moment.md)
- [Theorem 9.22 · Transform bound from a truncated gap mean](../results/DirectedPolymer.renewalCountLaplaceTransform_le_exp_add_truncated_gap_mean.md) · theorem · `DirectedPolymer.renewalCountLaplaceTransform_le_exp_add_truncated_gap_mean` · [map](DirectedPolymer.renewalCountLaplaceTransform_le_exp_add_truncated_gap_mean.md)
- [Theorem 9.15 · Renewal count transform at zero time or zero penalty](../results/DirectedPolymer.renewalCountLaplaceTransform_initial_values.md) · theorem · `DirectedPolymer.renewalCountLaplaceTransform_initial_values` · [map](DirectedPolymer.renewalCountLaplaceTransform_initial_values.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
