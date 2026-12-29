module

public import DirectedPolymer.GaussianPartitionFunction.Providers.Support.Transfer
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open Critical2DKPZ (IsEhrhardType)
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.GaussianPartitionFunction.Providers
public section

-- Verify the scaled-site law condition for any Gaussian and either sign of β.
theorem gaussian_site (μ : ℝ) (v : ℝ≥0) (β : ℝ) :
    IsEhrhardType ((gaussianReal μ v).map (fun r => β * r)) := by
  rw [gaussianReal_map_const_mul]
  suffices ∀ (a : ℝ) (b : ℝ≥0), IsEhrhardType (gaussianReal a b) from this _ _
  intro a b
  apply (isEhrhardType_iff_exists_monotone_convex _).mpr
  refine ⟨fun z : ℝ => Real.sqrt (b : ℝ) * z + a, ?_, ?_, ?_⟩
  · exact fun _ _ h => add_le_add (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)) le_rfl
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ c e _ _ h
    simp only [smul_eq_mul]
    apply le_of_eq
    linear_combination -a * h
  · have hmul : (gaussianReal 0 1).map (fun z : ℝ => Real.sqrt (b : ℝ) * z) =
         gaussianReal 0 b := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      exact NNReal.eq (Real.sq_sqrt (NNReal.coe_nonneg b))
    rw [show (fun z : ℝ => Real.sqrt (b : ℝ) * z + a) =
      (fun z : ℝ => z + a) ∘ (fun z : ℝ => Real.sqrt (b : ℝ) * z) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), hmul, gaussianReal_map_add_const, zero_add]

-- Gaussian normalization and the second-moment exponent.
theorem gaussian_exponent (μ : ℝ) (v : ℝ≥0) (β : ℝ) :
    cgf id (gaussianReal μ v) (2 * β) - 2 * cgf id (gaussianReal μ v) β =
      (v : ℝ) * β ^ 2 := by
  have h : HasLaw id (gaussianReal μ v) (gaussianReal μ v) := by simp
  rw [cgf_gaussianReal h, cgf_gaussianReal h]
  ring

theorem normalizedPointToPlanePartitionFunction_averaged_gaussian : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p π : PMF (LatticeSite d)) (μ : ℝ) (v : ℝ≥0) (β : ℝ)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P (gaussianReal μ v))
  (m n : ℕ) (hmn : m ≤ n),
  let W : Ω → ℝ≥0∞ := fun η =>
    ∑' x : LatticeSite d, π x * normalizedPointToPlanePartitionFunction p
      (gaussianReal μ v) β (integrable_exp_mul_gaussianReal β)
      (fun j => ω j η) m n hmn x
  let F : Ω → ℝ := fun η => Real.log (W η).toReal
  AEMeasurable W P ∧ (∀ᵐ η ∂P, 0 < W η ∧ W η < ⊤) ∧
  Integrable (fun η => (W η).toReal) P ∧ (∫ η, (W η).toReal ∂P) = 1 ∧
  IsEhrhardType (P.map F) ∧
  Integrable (fun η => (F η) ^ 2) P ∧
  Var[F; P] ≤ -2 * (∫ η, F η ∂P) ∧
  (∀ q : ℝ, 0 ≤ q →
    Integrable (fun η => (W η).toReal ^ (-q)) P ∧
    Real.log (∫ η, (W η).toReal ^ (-q) ∂P) ≤
      -q * (∫ η, F η ∂P) + q ^ 2 / 2 * Var[F; P]) ∧
  Integrable (fun η => (W η).toReal ^ 2) P ∧
  (∫ η, (W η).toReal ^ 2 ∂P) ≤ Real.exp (((n - m : ℕ) : ℝ) * (v : ℝ) * β ^ 2) ∧
  -2 * (∫ η, F η ∂P) ≤ Real.log (∫ η, (W η).toReal ^ 2 ∂P) ∧
  ∀ q : ℝ, 0 ≤ q → (∫ η, (W η).toReal ^ (-q) ∂P) ≤
    (∫ η, (W η).toReal ^ 2 ∂P) ^ (q * (q + 1) / 2)
) := by
  intro d Ω _ p π μ v β P _ ω hIndep hLaw m n hmn
  let ν := gaussianReal μ v
  have hExp : Integrable (fun r => Real.exp (β * r)) ν := integrable_exp_mul_gaussianReal β
  have ht : Integrable (fun r => Real.exp ((2 * β) * r)) ν :=
    integrable_exp_mul_gaussianReal (2 * β)
  have hs := gaussian_site μ v β
  obtain ⟨ha, hp, hw, h1, hl⟩ :=
    averaged_law
      p π ν β hExp hs P ω hIndep hLaw m n hmn
  obtain ⟨hf, hv, hinv, htwo⟩ :=
    averaged_moments
      p π ν β hExp hs P ω hIndep hLaw m n hmn
  obtain ⟨hsq, hlog, hq⟩ := htwo (Or.inr ht)
  refine ⟨ha, hp, hw, h1, hl, hf, hv, hinv, hsq, ?_, hlog, hq⟩
  apply (averaged_square p π ν β hExp P ω hIndep hLaw m n hmn (Or.inr ht)).2.trans
  have hχ := (normalizedDisorderWeight_second_moment_and_variance ν β hExp).2.2 ht
  have hge : 1 ≤ Real.exp ((v : ℝ) * β ^ 2) :=
    Real.one_le_exp_iff.mpr (by positivity)
  rw [hχ, gaussian_exponent, ENNReal.toReal_pow, ENNReal.toReal_add ENNReal.one_ne_top
    ENNReal.ofReal_ne_top, ENNReal.toReal_one, ENNReal.toReal_ofReal (sub_nonneg.mpr hge),
    add_sub_cancel, mul_assoc, Real.exp_nat_mul]

end
end DirectedPolymer.Internal.GaussianPartitionFunction.Providers
