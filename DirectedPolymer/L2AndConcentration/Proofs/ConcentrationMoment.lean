module

public import DirectedPolymer.L2AndConcentration.Proofs.ConcentrationCentering
import DirectedPolymer.FreeEnergy.Proofs.Concentration.PolymerMgf
import DirectedPolymer.FreeEnergy.Proofs.Concentration.Constants
import DirectedPolymer.Frozen.FiniteVolumeIdentities.PointToPlanePartitionFunctionZeroDuration
import DirectedPolymer.RandomEnvironment.Proofs.PathNormalization
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.L2AndConcentration.Proofs
public section

/-- The opposite exponential controls the negative part even when its parameter is smaller. -/
theorem scaled_disorder_integrable (ν : Measure ℝ) (β ρ : ℝ) (hρ : 0 < ρ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (hOpp : Integrable (fun r : ℝ => Real.exp ((-ρ * β) * r)) ν) :
    Integrable (fun r : ℝ => β * r) ν := by
  refine (hExp.add (hOpp.div_const ρ)).mono' (by fun_prop) (Eventually.of_forall ?_)
  intro r
  rw [Real.norm_eq_abs]
  have hp : β * r ≤ Real.exp (β * r) := by linarith only [Real.add_one_le_exp (β * r)]
  have hn : -(β * r) ≤ Real.exp ((-ρ * β) * r) / ρ := by
    rw [le_div_iff₀ hρ, show -(β * r) * ρ = -ρ * β * r by ring]
    linarith only [Real.add_one_le_exp (-ρ * β * r)]
  apply abs_le.mpr
  exact ⟨neg_le.mp (hn.trans (le_add_of_nonneg_left (Real.exp_nonneg _))),
    hp.trans (le_add_of_nonneg_right (div_nonneg (Real.exp_nonneg _) hρ.le))⟩

/-- Transfer the countable-path estimate to the original log partition function
by subtracting the deterministic normalization and shifting the iid field. -/
theorem log_pointToPlanePartitionFunction_centered_exponential_moment_le : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β ρ : ℝ)
  (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hOpp : Integrable (fun r : ℝ => Real.exp ((-ρ * β) * r)) ν),
  ∃ C : ℝ, 0 < C ∧
  ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d),
  let F : Ω → ℝ := fun η => Real.log
    (pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η)) m n hmn x).toReal
  let X : Ω → ℝ := fun η => F η - (∫ ξ, F ξ ∂P)
  Integrable F P ∧
  ∀ a : ℝ, |a| ≤ ρ / 2 →
    Integrable (fun η => Real.exp (a * X η)) P ∧
    (∫ η, Real.exp (a * X η) ∂P) ≤ Real.exp (((n - m : ℕ) : ℝ) * C * a ^ 2)
) := by
  intro ν instν β ρ hρ hρ1 hExp hOpp
  let C := FreeEnergy.Concentration.liuWatbledSubgaussianConstAt ν β ρ
  have hC : 0 < C := FreeEnergy.Concentration.liuWatbledSubgaussianConstAt_pos ν β hρ
  have hInt := scaled_disorder_integrable ν β ρ hρ hExp hOpp
  refine ⟨C, hC, ?_⟩
  intro d Ω instΩ p P instP ω hIndep hLaw m n hmn x F X
  obtain ⟨_, hF, _, _, hFH⟩ := log_pointToPlanePartitionFunction_centered_eq_normalized
    p ν β hExp hInt P ω hIndep hLaw m n hmn x
  refine ⟨hF, ?_⟩
  intro a ha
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
    exact FreeEnergy.polymer_centered_mgf p ν β hExp habs P f hf hl hi x
      (n - m) (Nat.one_le_iff_ne_zero.mpr hlen) ρ hρ hρ1 hOpp a ha

end
end DirectedPolymer.Internal.L2AndConcentration.Proofs
