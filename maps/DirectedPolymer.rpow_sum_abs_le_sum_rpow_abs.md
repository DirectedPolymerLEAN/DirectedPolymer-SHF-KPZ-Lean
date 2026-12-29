# Theorem 7.1 · Fractional power of a finite sum — dependency map

[Interactive map](DirectedPolymer.rpow_sum_abs_le_sum_rpow_abs.html) · [Dependency data](DirectedPolymer.rpow_sum_abs_le_sum_rpow_abs.json) · [Theorem 7.1 · Fractional power of a finite sum](../results/DirectedPolymer.rpow_sum_abs_le_sum_rpow_abs.md)

## Using the theorem

```lean
import DirectedPolymer.FractionalMoments
#check DirectedPolymer.rpow_sum_abs_le_sum_rpow_abs
```

One import loads the prerequisites. The power inequalities allow exponent one. The change-of-measure estimate needs an exponent strictly between zero and one.

For finitely many real numbers and 0 < γ ≤ 1, first sum their absolute values and then raise the sum to the power γ. The result is at most the sum obtained by raising each absolute value to the power γ before adding.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Transform bound from a fractional gap moment” uses “Fractional power of a finite sum”.

“Decay under a quadratic upper bound on gap probabilities” uses “Fractional power of a finite sum”.

“Decay under power-law gap asymptotics” uses “Fractional power of a finite sum”.

## All indexed dependencies (0)

No earlier indexed library dependency.

## Used by (3)

### Renewal equations and second moments

- [Theorem 9.23 · Transform decay under an inverse-square bound on gap probabilities](../results/DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_quadratic_gap_bound.md) · theorem · `DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_quadratic_gap_bound` · [map](DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_quadratic_gap_bound.md)
- [Theorem 9.24 · Transform decay under power-law gap asymptotics](../results/DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_gap_asymptotics.md) · theorem · `DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_gap_asymptotics` · [map](DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_gap_asymptotics.md)
- [Theorem 9.21 · Transform bound from a fractional gap moment](../results/DirectedPolymer.renewalCountLaplaceTransform_le_of_finite_gap_moment.md) · theorem · `DirectedPolymer.renewalCountLaplaceTransform_le_of_finite_gap_moment` · [map](DirectedPolymer.renewalCountLaplaceTransform_le_of_finite_gap_moment.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
