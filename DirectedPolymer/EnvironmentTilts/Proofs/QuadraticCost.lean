module

public import DirectedPolymer.EnvironmentTilts.Proofs.LocalCumulants.Cost
public import DirectedPolymer.EnvironmentTilts.Proofs.Normalization
import Mathlib.Tactic.Ring

/-! A uniform quadratic cost for finite independent environment tilts.
The law and the fractional exponent determine the constants; the finite set,
its size, the realization and all selected tilt parameters are introduced only
later. The nonzero linear cumulant term cancels at the negative density power. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
universe u v
namespace DirectedPolymer.Internal.EnvironmentTilts
public section

theorem quadratic_tilt_cost : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hAbsExp : ∃ a : ℝ, 0 < a ∧
    Integrable (fun x : ℝ => Real.exp (a * |x|)) ν)
  (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1),
  ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
  ∀ {ι : Type u} {Ω : Type v} [MeasurableSpace Ω]
    (A : Finset ι) (t : ι → ℝ) (ht : ∀ j ∈ A, |t j| ≤ r)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : ι → Ω → ℝ) (hIndep : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν),
    (∀ j ∈ A,
      Integrable (fun x : ℝ => Real.exp (t j * x)) ν ∧
      Integrable (fun x : ℝ => Real.exp (((-γ / (1 - γ)) * t j) * x)) ν) ∧
    ∀ hExp : ∀ j ∈ A, Integrable (fun x : ℝ => Real.exp (t j * x)) ν,
      Integrable (fun η =>
        Real.rpow (finiteEnvironmentTiltDensity (fun _ : ι => ν) A t hExp
          (fun j => ω j η)) (-γ / (1 - γ))) P ∧
      Real.rpow (∫ η,
        Real.rpow (finiteEnvironmentTiltDensity (fun _ : ι => ν) A t hExp
          (fun j => ω j η)) (-γ / (1 - γ)) ∂P) (1 - γ) ≤
        Real.exp (C * ∑ j ∈ A, (t j) ^ 2)
) := by
  intro ν _ hAbsExp γ hγ hγ1
  let q : ℝ := -γ / (1 - γ)
  have hden : 0 < 1 - γ := sub_pos.mpr hγ1
  have hq : q < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hγ) hden
  obtain ⟨r, K, hr, hK, hlocal⟩ :=
    LocalCumulants.exists_small_negative_power_cost_bound ν hAbsExp q hq
  refine ⟨r, (1 - γ) * K, hr, mul_pos hden hK, ?_⟩
  intro ι Ω _ A t ht P _ ω hIndep hLaw
  have hsite (j : ι) (hj : j ∈ A) := hlocal (t j) (ht j hj)
  refine ⟨fun j hj => ⟨(hsite j hj).1, (hsite j hj).2.1⟩, ?_⟩
  intro hExp
  obtain ⟨hint, heq⟩ := density_moments (fun _ : ι => ν) A t hExp
    P ω hIndep hLaw q (fun j hj => (hsite j hj).2.1)
  refine ⟨hint, ?_⟩
  change Real.rpow (∫ η, Real.rpow
    (finiteEnvironmentTiltDensity (fun _ : ι => ν) A t hExp
      (fun j => ω j η)) q ∂P) (1 - γ) ≤
      Real.exp (((1 - γ) * K) * ∑ j ∈ A, (t j) ^ 2)
  rw [heq, Real.rpow_eq_pow, ← Real.exp_mul]
  apply Real.exp_le_exp.mpr
  have hs : (∑ j ∈ A, (cgf id ν (q * t j) - q * cgf id ν (t j))) ≤
      K * ∑ j ∈ A, (t j) ^ 2 := by
    calc
      _ ≤ ∑ j ∈ A, K * (t j) ^ 2 :=
        Finset.sum_le_sum (fun j hj => (hsite j hj).2.2)
      _ = K * ∑ j ∈ A, (t j) ^ 2 := by rw [Finset.mul_sum]
  calc
    _ ≤ (K * ∑ j ∈ A, (t j) ^ 2) * (1 - γ) :=
      mul_le_mul_of_nonneg_right hs hden.le
    _ = ((1 - γ) * K) * ∑ j ∈ A, (t j) ^ 2 := by ring

end
end DirectedPolymer.Internal.EnvironmentTilts
