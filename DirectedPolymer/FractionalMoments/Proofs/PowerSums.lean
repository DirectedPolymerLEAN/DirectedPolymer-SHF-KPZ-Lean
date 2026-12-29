module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import DirectedPolymer.FreeEnergy.Proofs.FractionalMoments.PowerSums

/-! Basic fractional-power inequalities. The extended sum result reuses the existing
arbitrary-index proof; the finite real result applies Mathlib's two-term inequality. -/

set_option autoImplicit false
open scoped BigOperators ENNReal
namespace DirectedPolymer.Internal.FractionalMoments
public section

/-- Fractional powers of finite sums of absolute values, including the empty sum. -/
theorem finite_sum_rpow_abs : (
∀ {ι : Type*} (s : Finset ι) (f : ι → ℝ) (γ : ℝ),
  0 < γ → γ ≤ 1 →
  Real.rpow (∑ i ∈ s, |f i|) γ ≤ ∑ i ∈ s, Real.rpow |f i| γ
) := by
  intro ι s f γ hγ hγ1
  change (∑ i ∈ s, |f i|) ^ γ ≤ ∑ i ∈ s, |f i| ^ γ
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Real.zero_rpow hγ.ne', le_refl]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Real.rpow_add_le_add_rpow (abs_nonneg _) (Finset.sum_nonneg (fun j _ => abs_nonneg (f j)))
      hγ.le hγ1).trans (add_le_add le_rfl ih)

/-- The sum may be infinite and the indexing type need not be countable. -/
theorem tsum_rpow_bound : (
∀ {ι : Type*} (f : ι → ℝ≥0∞) (γ : ℝ),
  0 < γ → γ ≤ 1 →
  (∑' i, f i) ^ γ ≤ ∑' i, (f i) ^ γ
) := @DirectedPolymer.Internal.FreeEnergy.rpow_tsum_le

end
end DirectedPolymer.Internal.FractionalMoments
