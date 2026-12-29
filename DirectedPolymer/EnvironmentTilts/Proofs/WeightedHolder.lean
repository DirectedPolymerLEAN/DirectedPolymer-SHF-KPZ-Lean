module

public import DirectedPolymer.EnvironmentTilts.Proofs.Normalization
public import DirectedPolymer.FractionalMoments
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
universe u v
namespace DirectedPolymer.Internal.EnvironmentTilts
public section

theorem fractional_moment_estimate : (
∀ {ι : Type u} {Ω : Type v} [MeasurableSpace Ω]
  (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
  (A : Finset ι) (t : ι → ℝ)
  (hExp : ∀ j ∈ A, Integrable (fun x : ℝ => Real.exp (t j * x)) (ν j))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : ι → Ω → ℝ) (hIndep : iIndepFun ω P)
  (hLaw : ∀ j, IdentDistrib (ω j) id P (ν j)),
  ∀ (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hCostExp : ∀ j ∈ A,
      Integrable (fun x : ℝ => Real.exp (((-γ / (1 - γ)) * t j) * x)) (ν j))
    (X : Ω → ℝ) (hXnonneg : ∀ᵐ η ∂P, 0 ≤ X η)
    (hX : Integrable X (P.tilted (fun η => ∑ j ∈ A, t j * ω j η))),
  Integrable (fun η => Real.rpow (X η) γ) P ∧
  (∫ η, Real.rpow (X η) γ ∂P) ≤
    Real.exp ((1 - γ) * ∑ j ∈ A,
      (cgf id (ν j) ((-γ / (1 - γ)) * t j) +
        (γ / (1 - γ)) * cgf id (ν j) (t j))) *
    Real.rpow (∫ η, X η ∂(P.tilted (fun η => ∑ j ∈ A, t j * ω j η))) γ
) := by
  intro ι Ω _ ν _ A t hExp P _ ω hIndep hLaw γ hγ hγ1 hCostExp X hXnonneg hX
  let g (z : Ω) := finiteEnvironmentTiltDensity ν A t hExp (fun j => ω j z)
  have ht := tilted_measure ν A t hExp P ω hIndep hLaw
  have hn := exponential_sum_normalization ν A t hExp P ω hIndep hLaw
  have hcost := density_moments ν A t hExp P ω hIndep hLaw
    (-γ / (1 - γ)) hCostExp
  have hg (z : Ω) : g z = Real.exp (∑ j ∈ A, t j * ω j z) /
      Real.exp (∑ j ∈ A, cgf id (ν j) (t j)) := by
    dsimp only [g]
    rw [density_eq_exp_sum, Finset.sum_sub_distrib, Real.exp_sub]
  have hi : Integrable (fun z => g z * X z) P := by
    have h := ((integrable_tilted_iff ht.1 X).mp hX).div_const
      (Real.exp (∑ j ∈ A, cgf id (ν j) (t j)))
    convert h using 1
    ext z
    rw [hg, smul_eq_mul]
    ring
  have heq : (∫ z, g z * X z ∂P) =
      ∫ z, X z ∂(P.tilted (fun z => ∑ j ∈ A, t j * ω j z)) := by
    rw [integral_tilted]
    congr 1
    funext z
    rw [hg, hn.2, smul_eq_mul]
  have h := integrable_rpow_and_integral_rpow_le_change_of_measure P X g γ hγ hγ1
    hXnonneg (Filter.Eventually.of_forall fun z => density_pos ν A t hExp (fun j => ω j z))
    hcost.1 hi
  rw [hcost.2, heq] at h
  refine ⟨h.1, h.2.trans_eq ?_⟩
  congr 1
  rw [Real.rpow_eq_pow, ← Real.exp_mul]
  congr 1
  rw [mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

end
end DirectedPolymer.Internal.EnvironmentTilts
