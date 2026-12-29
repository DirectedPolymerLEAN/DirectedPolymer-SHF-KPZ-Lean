module

public import DirectedPolymer.L2AndConcentration.Proofs.ConcentrationCore
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.L2AndConcentration.Proofs
public section

/-- The deterministic normalization cancels after centering. The factorization
in FreeEnergy/LimitProofs/OriginalExpectedLimit is used here on an arbitrary interval. -/
theorem log_pointToPlanePartitionFunction_centered_eq_normalized : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hInt : Integrable (fun r : ℝ => β * r) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d),
  let Z : Ω → ℝ≥0∞ := fun η =>
    pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η)) m n hmn x
  let W : Ω → ℝ≥0∞ := fun η =>
    normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η) m n hmn x
  let F : Ω → ℝ := fun η => Real.log (Z η).toReal
  let H : Ω → ℝ := fun η => Real.log (W η).toReal
  (∀ᵐ η ∂P, 0 < Z η ∧ Z η < ⊤ ∧ 0 < W η ∧ W η < ⊤) ∧
  Integrable F P ∧ Integrable H P ∧
  (∀ᵐ η ∂P, F η = H η + ((n - m : ℕ) : ℝ) * cgf id ν β) ∧
  (∀ᵐ η ∂P, F η - (∫ ξ, F ξ ∂P) = H η - (∫ ξ, H ξ ∂P))
) := by
  intro d Ω instΩ p ν instν β hExp hInt P instP ω hIndep hLaw m n hmn x Z W F H
  obtain ⟨hw, hH⟩ :=
    normalized_interval_log_integrable p ν β hExp hInt P ω hIndep hLaw m n hmn x
  let c := ((n - m : ℕ) : ℝ) * cgf id ν β
  have he (η : Ω) : (W η).toReal = Real.exp (-c) * (Z η).toReal := by
    simp only [W, Z, c, normalizedPointToPlanePartitionFunction,
      normalizedPointToPointPartitionFunction, pointToPlanePartitionFunction, neg_mul]
    rw [ENNReal.tsum_mul_left, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have hz : ∀ᵐ η ∂P, (Z η).toReal ≠ 0 := by
    filter_upwards [hw] with η hη
    have hpos : 0 < (W η).toReal := ENNReal.toReal_pos hη.1.ne' hη.2.ne
    intro hn
    rw [he, hn, mul_zero] at hpos
    exact (lt_irrefl 0) hpos
  have hlog : F =ᵐ[P] fun η => H η + c := by
    filter_upwards [hz] with η hη
    dsimp only [F, H]
    rw [he, Real.log_mul (Real.exp_pos _).ne' hη, Real.log_exp]
    ring
  have hF : Integrable F P := (hH.add (integrable_const c)).congr hlog.symm
  refine ⟨?_, hF, hH, hlog, ?_⟩
  · filter_upwards [hz, hw] with η hn hη
    refine ⟨pos_iff_ne_zero.mpr ?_, lt_top_iff_ne_top.mpr ?_, hη⟩
    · intro h
      exact hn (by rw [h, ENNReal.toReal_zero])
    · intro h
      exact hn (by rw [h, ENNReal.toReal_top])
  · have hint : (∫ η, F η ∂P) = (∫ η, H η ∂P) + c := by
      rw [integral_congr_ae hlog, integral_add hH (integrable_const _),
        integral_const, probReal_univ, one_smul]
    filter_upwards [hlog] with η hη
    rw [hη, hint, add_sub_add_right_eq_sub]

end
end DirectedPolymer.Internal.L2AndConcentration.Proofs
