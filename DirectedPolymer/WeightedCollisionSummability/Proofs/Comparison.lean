module

public import DirectedPolymer.ReferenceWalk.Estimates
public import DirectedPolymer.ReferenceWalkExtensions
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
namespace DirectedPolymer.Internal.WeightedCollisionSummability.Proofs
public section

/-- Use the lower collision bound for necessity and the moment-free theorem for sufficiency. -/
theorem referenceWalkCollisionProbability_rpow_summable_iff_of_memLp : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (q : ℝ)
  (hL2 : ∀ b : Fin d.val,
    MemLp (fun z : LatticeSite d => (z b : ℝ)) 2 p.toMeasure),
  let d' := stepDistributionSupportAffineDimension p
  Summable (fun n : ℕ+ =>
    Real.rpow (n : ℝ) q *
      (referenceWalkCollisionProbability p (n : ℕ)).toReal) ↔
    q < (d' : ℝ) / 2 - 1
) := by
  intro d p q hL2 d'
  constructor
  · intro hsum
    obtain ⟨_, _, bounds⟩ := referenceWalkCollisionProbability_two_sided_of_memLp p hL2
    let M := ∫ z, ∑ b : Fin d.val, (z b : ℝ) ^ 2 ∂p.toMeasure
    let a : ℝ := 9 / (16 * (4 * Real.sqrt M + 1) ^ d')
    have ha : 0 < a := by unfold a; positivity
    -- Rescale the summable sequence by the reciprocal of the lower constant.
    have hp : Summable (fun n : ℕ+ => (n : ℝ) ^ (q + (-(d' : ℝ) / 2))) := by
      refine Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (by positivity) _)
        ?_ (hsum.mul_left a⁻¹)
      intro n
      have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
      have hf : referenceWalkCollisionProbability p (n : ℕ) ≠ ∞ :=
        ne_of_lt ((bounds n).2.trans_lt ENNReal.ofReal_lt_top)
      have hl : a * Real.rpow (n : ℝ) (-(d' : ℝ) / 2) ≤
          (referenceWalkCollisionProbability p (n : ℕ)).toReal :=
        (ENNReal.ofReal_le_iff_le_toReal hf).mp (bounds n).1
      rw [le_inv_mul_iff₀ ha, Real.rpow_add hn, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hn.le q)
    have hn : Summable (fun n : ℕ => (n : ℝ) ^ (q + (-(d' : ℝ) / 2))) :=
      (summable_pnat_iff_summable_nat
        (f := fun n : ℕ => (n : ℝ) ^ (q + (-(d' : ℝ) / 2)))).mp hp
    linarith only [Real.summable_nat_rpow.mp hn]
  · exact referenceWalkCollisionProbability_rpow_summable p d' q le_rfl

end
end DirectedPolymer.Internal.WeightedCollisionSummability.Proofs
