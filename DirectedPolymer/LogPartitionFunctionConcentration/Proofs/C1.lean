module

public import DirectedPolymer.LogPartitionFunctionConcentration.Proofs.Countable
public import DirectedPolymer.L2AndConcentration.Proofs.ConcentrationMoment
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import DirectedPolymer.Frozen.FiniteVolumeIdentities.PointToPlanePartitionFunctionZeroDuration
import DirectedPolymer.RandomEnvironment.Proofs.PathNormalization
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.LogPartitionFunctionConcentration.Proofs
open DirectedPolymer.Internal.L2AndConcentration.Proofs
public section

theorem log_pointToPlanePartitionFunction_centered_exponential_moment_le_explicit : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β ρ : ℝ)
  (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hOpp : Integrable (fun r : ℝ => Real.exp ((-ρ * β) * r)) ν),
  let Y : ℝ → ℝ := fun r => (normalizedDisorderWeight ν β hExp r).val
  let A : ℝ := ∫ r, (Y r) ^ (-ρ) ∂ν
  Integrable (fun r => (Y r) ^ (-ρ)) ν ∧ 1 ≤ A ∧
  ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d),
  let F : Ω → ℝ := fun η => Real.log
    (pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η)) m n hmn x).toReal
  let X : Ω → ℝ := fun η => F η - (∫ ξ, F ξ ∂P)
  Integrable F P ∧
  ∀ u : ℝ, |u| ≤ ρ →
    Integrable (fun η => Real.exp (u * X η)) P ∧
    (∫ η, Real.exp (u * X η) ∂P) ≤
      Real.exp (((n - m : ℕ) : ℝ) * (A - 1) * (u / ρ) ^ 2)
) := by
  intro ν instν β ρ hρ hρ1 hExp hOpp Y A
  have hInt := scaled_disorder_integrable ν β ρ hρ hExp hOpp
  have hpow : (fun r => (Y r) ^ (-ρ)) =
      fun r => Real.exp (cgf id ν β * ρ) * Real.exp ((-ρ * β) * r) := by
    funext r
    change (Real.exp (β * r - cgf id ν β)) ^ (-ρ) = _
    rw [← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  have he : A = Real.exp (cgf id ν β * ρ) * (∫ r, Real.exp ((-ρ * β) * r) ∂ν) := by
    dsimp only [A]
    rw [hpow, integral_const_mul]
  have hA : 1 ≤ A := by
    have hu : (∫ r, β * r ∂ν) ≤ cgf id ν β := by
      apply Real.exp_le_exp.mp
      rw [exp_cgf (X := id) hExp]
      exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (Eventually.of_forall fun _ => Set.mem_univ _) hInt hExp
    have hn : Integrable (fun r => (-ρ * β) * r) ν := by
      simpa only [mul_assoc] using hInt.const_mul (-ρ)
    have hl := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (Eventually.of_forall fun _ => Set.mem_univ _) hn hOpp
    rw [he]
    apply le_trans _ (mul_le_mul_of_nonneg_left hl (Real.exp_nonneg _))
    rw [← Real.exp_add, integral_const_mul]
    rw [integral_const_mul] at hu
    exact Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_right hu hρ.le])
  refine ⟨hpow.symm ▸ hOpp.const_mul (Real.exp (cgf id ν β * ρ)), hA, ?_⟩
  let C := layerCoefficient ν β ρ
  have hCeq : C = (A - 1) / ρ ^ 2 := by
    have hm : (∫ r, Real.exp (β * r) ∂ν) ^ ρ = Real.exp (cgf id ν β * ρ) := by
      exact Real.rpow_def_of_pos (mgf_pos (X := id) hExp) _
    dsimp only [C, layerCoefficient]
    rw [he, hm]
  have hC : 0 ≤ C := hCeq.symm ▸ div_nonneg (sub_nonneg.mpr hA) (sq_nonneg ρ)
  intro d Ω instΩ p P instP ω hIndep hLaw m n hmn x F X
  obtain ⟨_, hF, _, _, hFH⟩ := log_pointToPlanePartitionFunction_centered_eq_normalized
    p ν β hExp hInt P ω hIndep hLaw m n hmn x
  refine ⟨hF, ?_⟩
  intro a ha
  rw [show ((n - m : ℕ) : ℝ) * (A - 1) * (a / ρ) ^ 2 =
      ((n - m : ℕ) : ℝ) * C * a ^ 2 by rw [hCeq]; ring]
  obtain ⟨f, hf, hi, hl, he⟩ :=
    normalized_interval_measurable_version p ν β hExp P ω hIndep hLaw m n hmn x
  let H : Ω → ℝ := fun η => Real.log (normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) m n hmn x).toReal
  let G : Ω → ℝ := fun η => Real.log (normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => f j η) 0 (n - m) (Nat.zero_le _) x).toReal
  have hHG : H =ᵐ[P] G := by
    filter_upwards [he] with η hη
    exact congrArg (fun w : ℝ≥0∞ => Real.log w.toReal) hη
  have hX : (fun η => Real.exp (a * X η)) =ᵐ[P]
      fun η => Real.exp (a * (G η - ∫ ξ, G ξ ∂P)) := by
    filter_upwards [hFH, hHG] with η hη hg
    change X η = H η - (∫ ξ, H ξ ∂P) at hη
    rw [hη, hg, integral_congr_ae hHG]
  suffices hm : Integrable (fun η => Real.exp (a * (G η - ∫ ξ, G ξ ∂P))) P ∧
      (∫ η, Real.exp (a * (G η - ∫ ξ, G ξ ∂P)) ∂P) ≤ Real.exp (((n - m : ℕ) : ℝ) * C * a ^ 2) by
    exact ⟨hm.1.congr hX.symm, (integral_congr_ae hX).trans_le hm.2⟩
  by_cases hz : β = 0 ∨ n - m = 0
  · have hG : ∀ η, G η = 0 := by
      intro η
      rcases hz with hβ | hlen
      · subst β
        simp only [G, normalized_zero_beta, ENNReal.toReal_one, Real.log_one]
      · simp only [G, hlen, normalized_pointToPlane_eq,
          pointToPlanePartitionFunction_zero_duration, ENNReal.toReal_one, Real.log_one]
    simp only [hG, integral_zero, sub_zero, mul_zero, Real.exp_zero, integrable_const,
      integral_const, probReal_univ, one_smul, true_and]
    exact Real.one_le_exp (by positivity)
  · obtain ⟨hβ, hlen⟩ := not_or.mp hz
    have habs : Integrable (fun r : ℝ => |r|) ν :=
      ((integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hβ) id).mp hInt).abs
    exact full_polymer_centered_mgf p ν β hExp habs P f hf hl hi x
      (n - m) (Nat.one_le_iff_ne_zero.mpr hlen) ρ hρ hρ1 hOpp a ha


end
end DirectedPolymer.Internal.LogPartitionFunctionConcentration.Proofs
