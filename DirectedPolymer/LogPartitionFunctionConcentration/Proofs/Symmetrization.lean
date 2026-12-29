module

public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Classical
namespace DirectedPolymer.Internal.LogPartitionFunctionConcentration.Proofs
public section

/-- The term of degree zero cancels. Every remaining even degree is at least two. -/
lemma cosh_scale (z q : ℝ) (hq : |q| ≤ 1) :
    Real.cosh (q * z) - 1 ≤ q ^ 2 * (Real.cosh z - 1) := by
  have series (x : ℝ) : HasSum (fun n : ℕ => x ^ (2 * (n+1)) / ↑(2 * (n+1)).factorial)
      (Real.cosh x - 1) := by
    simpa using (hasSum_nat_add_iff' 1).mpr (Real.hasSum_cosh x)
  refine hasSum_le (fun i => ?_) (series (q*z)) ((series z).mul_left (q^2))
  rw [mul_pow, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by rw [pow_mul]; positivity)
  rw [pow_mul]
  exact pow_le_of_le_one (sq_nonneg q) (by nlinarith [abs_le.mp hq]) (Nat.succ_ne_zero i)

/-- The even exponential of the difference of two independent copies integrates
to the product of the two signed exponential moments. -/
theorem cosh_difference {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : Ω → ℝ) (s : ℝ)
    (hp : Integrable (fun x => Real.exp (s * X x)) P)
    (hn : Integrable (fun x => Real.exp (-s * X x)) P) :
    let g := fun y : Ω × Ω => Real.cosh (s * (X y.1 - X y.2))
    Integrable g (P.prod P) ∧
      (∫ y, g y ∂P.prod P) =
        (∫ x, Real.exp (s * X x) ∂P) * (∫ x, Real.exp (-s * X x) ∂P) := by
  intro g
  let f := fun x => Real.exp (s * X x)
  let h := fun x => Real.exp (-s * X x)
  have he : g = fun y : Ω × Ω => (f y.1 * h y.2 + h y.1 * f y.2) / 2 := by
    funext y
    dsimp only [g, f, h]
    rw [Real.cosh_eq, ← Real.exp_add, ← Real.exp_add]
    congr 3 <;> ring
  rw [he]
  refine ⟨((hp.mul_prod hn).add (hn.mul_prod hp)).div_const _, ?_⟩
  rw [integral_div, integral_add (hp.mul_prod hn) (hn.mul_prod hp),
    integral_prod_mul f h, integral_prod_mul h f]
  dsimp only [f,h]
  ring

/-- Compare the centered exponential with an independent-copy difference,
then interpolate that difference through the full closed interval. -/
theorem centered_exp_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : Integrable X P)
    {ρ : ℝ} (hρ : 0 < ρ) (hp : Integrable (fun x => Real.exp (ρ * X x)) P)
    (hn : Integrable (fun x => Real.exp (-ρ * X x)) P)
    {A : ℝ} (hA : (∫ x, Real.exp (ρ * X x) ∂P) * (∫ x, Real.exp (-ρ * X x) ∂P) ≤ A)
    (u : ℝ) (hu : |u| ≤ ρ) :
    Integrable (fun x => Real.exp (u * (X x - ∫ y, X y ∂P))) P ∧
    (∫ x, Real.exp (u * (X x - ∫ y, X y ∂P)) ∂P) ≤ Real.exp ((A-1) / ρ^2 * u^2) := by
  let q := u / ρ
  have hq : |q| ≤ 1 := by
    dsimp only [q]
    rw [abs_div, abs_of_pos hρ, div_le_iff₀ hρ, one_mul]
    exact hu
  have h1 := integrable_exp_mul_of_le_of_le hn hp (abs_le.mp hu).1 (abs_le.mp hu).2
  have h2 := integrable_exp_mul_of_le_of_le hn hp (show -ρ ≤ -u by linarith [abs_le.mp hu])
    (by linarith [abs_le.mp hu])
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => Set.mem_univ _) (hX.const_mul (-u)) h2
  rw [integral_const_mul] at hj
  let c := Real.exp (-u * ∫ y, X y ∂P)
  have shift : (fun x => Real.exp (u * (X x - ∫ y, X y ∂P))) =
      fun x => Real.exp (u * X x) * c := by
    funext x
    dsimp only [c]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [shift]
  refine ⟨h1.mul_const _, ?_⟩
  rw [integral_mul_const]
  apply (mul_le_mul_of_nonneg_left hj (integral_nonneg fun _ => Real.exp_nonneg _)).trans
  obtain ⟨hi, he⟩ := cosh_difference X u h1 h2
  obtain ⟨hiρ, heρ⟩ := cosh_difference X ρ hp hn
  rw [← he]
  let G (s : ℝ) (y : Ω × Ω) := Real.cosh (s * (X y.1 - X y.2))
  have hc : (∫ y, G u y ∂P.prod P) ≤
      ∫ y, 1 + q^2 * (G ρ y - 1) ∂P.prod P := by
    refine integral_mono hi ((integrable_const _).add
        ((hiρ.sub (integrable_const _)).const_mul _)) (fun y => ?_)
    dsimp only [G]
    have h := cosh_scale (ρ * (X y.1 - X y.2)) q hq
    rw [← mul_assoc, show q * ρ = u from div_mul_cancel₀ _ hρ.ne'] at h
    linarith
  apply hc.trans
  have hdiff : Integrable (fun y => q^2 * (G ρ y - 1)) (P.prod P) :=
    (hiρ.sub (integrable_const _)).const_mul _
  change Integrable (G ρ) _ at hiρ
  change (∫ y, G ρ y ∂P.prod P) = _ at heρ
  rw [integral_add (integrable_const _) hdiff,
    integral_const_mul, integral_sub hiρ (integrable_const _), integral_const,
    probReal_univ, one_smul, heρ]
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (sub_le_sub hA (le_refl 1)) (sq_nonneg q)) 1) ?_
  dsimp only [q]
  convert Real.add_one_le_exp ((A-1) / ρ^2 * u^2) using 1
  ring

end
end DirectedPolymer.Internal.LogPartitionFunctionConcentration.Proofs
