module

public import DirectedPolymer.ReferenceWalkExtensions.Proofs.EndpointTails
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
namespace DirectedPolymer.Internal.ReferenceWalkExtensions.Proofs
public section

open DirectedPolymer.Internal.ReferenceWalkEstimates
variable {d : ℕ+}

private theorem three_quarters {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → ℝ} {L : ℝ}
    (hi : Integrable F μ) (hp : 0 ≤ F) (h : (∫ a, F a ∂μ) ≤ L)
    (B : Set Ω) (hm : MeasurableSet B) (hout : ∀ a ∉ B, 4 * L < F a) :
    3 / 4 ≤ μ.real B := by
  have hL := (integral_nonneg hp).trans h
  suffices μ.real Bᶜ ≤ 1 / 4 by
    rw [measureReal_compl hm, probReal_univ] at this
    linarith only [this]
  rcases hL.eq_or_lt with h0|hpos
  · have hz := (integral_eq_zero_iff_of_nonneg hp hi).mp
      (le_antisymm (h.trans_eq h0.symm) (integral_nonneg hp))
    have ht : ∀ᵐ a ∂μ, a ∈ B := by
      filter_upwards [hz] with a ha
      by_contra hn
      have ho := hout a hn
      change F a = 0 at ha
      linarith only [ho,ha,h0]
    have hzero : μ Bᶜ = 0 := ae_iff.mp ht
    rw [(measureReal_eq_zero_iff).mpr hzero]
    norm_num
  · have hb : Bᶜ ⊆ {a | 4 * L ≤ F a} := fun a ha => (hout a ha).le
    have hm' := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hp) hi (4 * L)
    have hprod := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hb)
      (show 0 ≤ 4 * L by positivity)).trans (hm'.trans h)
    apply le_of_mul_le_mul_left _ hpos
    linarith only [hprod]

/-- Center the sum of each coordinate at its own mean. Independence over
time gives its variance without assumptions on different coordinates. -/
theorem centered_cube (p : PMF (LatticeSite d))
    (hL2 : ∀ b : Fin d.val, MemLp (fun z : LatticeSite d => (z b : ℝ)) 2 p.toMeasure)
    (n : ℕ) :
    let M := ∫ z, ∑ b : Fin d.val, (z b : ℝ) ^ 2 ∂p.toMeasure
    ∃ u : Fin d.val → ℝ,
      let B := {z : LatticeSite d | ∀ b, |(z b : ℝ) - u b| ≤ 2 * Real.sqrt (n * M)}
      3 / 4 ≤ (∑' z : ↥B, endpointProbability p n z.val).toReal := by
  intro M
  let μ := Measure.pi (fun _ : Fin n => p.toMeasure)
  let S (b : Fin d.val) : PathIncrements d n → ℝ :=
    ∑ i : Fin n, fun a : PathIncrements d n => (a i b : ℝ)
  let u (b : Fin d.val) := ∫ a, S b a ∂μ
  let F (a : PathIncrements d n) := ∑ b : Fin d.val, (S b a - u b)^2
  have hS (b : Fin d.val) : MemLp (S b) 2 μ := by
    apply memLp_finsetSum'
    intro i _
    exact (hL2 b).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n => p.toMeasure) i)
  have hi (b : Fin d.val) : Integrable (fun a => (S b a - u b)^2) μ :=
    ((hS b).sub (memLp_const (u b))).integrable_sq
  have var_bound (b : Fin d.val) :
      (∫ a, (S b a - u b)^2 ∂μ) ≤ n * ∫ z, (z b : ℝ)^2 ∂p.toMeasure := by
    change (∫ a, (S b a - ∫ a, S b a ∂μ)^2 ∂μ) ≤ _
    rw [← variance_eq_integral (hS b).aemeasurable]
    have he : variance (S b) μ =
        ∑ _ : Fin n, variance (fun z : LatticeSite d => (z b : ℝ)) p.toMeasure :=
      variance_sum_pi (μ := fun _ : Fin n => p.toMeasure)
        (X := fun _ => fun z : LatticeSite d => (z b : ℝ)) (fun _ => hL2 b)
    rw [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      variance_eq_sub (hL2 b)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (Nat.cast_nonneg _)
  have hp : 0 ≤ F := fun a => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hF : Integrable F μ := integrable_finsetSum _ fun b _ => hi b
  have hm : (∫ a, F a ∂μ) ≤ n * M := by
    unfold F M
    rw [integral_finsetSum _ (fun b _ => hi b),
      integral_finsetSum _ (fun b _ => (hL2 b).integrable_sq), Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => var_bound b
  have hL := (integral_nonneg hp).trans hm
  refine ⟨u, ?_⟩
  dsimp only
  rw [mass_on_set]
  apply three_quarters hF hp hm _ (Set.to_countable _).measurableSet
  intro a ha
  change ¬∀ b : Fin d.val, |((∑ i : Fin n, a i) b : ℝ) - u b| ≤
      2 * Real.sqrt (n * M) at ha
  push Not at ha
  obtain ⟨b,hb⟩ := ha
  have hsb : ((∑ i : Fin n, a i) b : ℝ) = S b a := by
    simp only [S, Finset.sum_apply, Int.cast_sum]
  rw [hsb] at hb
  have ht := pow_lt_pow_left₀ hb (by positivity) (show (2 : ℕ) ≠ 0 by decide)
  rw [mul_pow,Real.sq_sqrt hL,sq_abs] at ht
  apply lt_of_lt_of_le _ (Finset.single_le_sum
    (f := fun j => (S j a - u j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b))
  linarith only [ht]

end
end DirectedPolymer.Internal.ReferenceWalkExtensions.Proofs
