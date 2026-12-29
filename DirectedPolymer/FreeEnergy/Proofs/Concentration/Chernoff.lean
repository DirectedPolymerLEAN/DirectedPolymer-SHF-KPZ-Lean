/-
Adapted from google-deepmind/formal-papers, commit
91adefe6461210c45db016e24d90cbff62062886,
PaperLib/Probability/StatisticalMechanics/DirectedPolymer/Concentration.lean,
through this project's Proofs/Concentration/FinitePaths.lean.
Apache-2.0; see docs/SOURCES.md for the license and
source record. Mathematical argument: Liu–Watbled (2009).
Changes: replace the finite-path partition function by an arbitrary real
random variable, probability measure, and fixed small-parameter MGF constants.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

set_option autoImplicit false
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace DirectedPolymer.Internal.FreeEnergy.Concentration
public section

/-- A two-sided Chernoff bound from a quadratic MGF estimate on a fixed interval. -/
theorem measureReal_abs_ge_le_of_mgf {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ)
    (n : ℕ) (hn : 1 ≤ n) (δ C : ℝ) (hδ : 0 < δ) (hC : 0 < C)
    (hMGF : ∀ t : ℝ, |t| ≤ δ / 2 →
      Integrable (fun η => Real.exp (t * X η)) P ∧
        (∫ η, Real.exp (t * X η) ∂P) ≤ Real.exp ((n : ℝ) * C * t ^ 2))
    (ε : ℝ) (hε : 0 < ε) :
    P.real {η | (n : ℝ) * ε ≤ |X η|} ≤
      2 * Real.exp (-(n : ℝ) * min (1 / (4 * C)) (δ / 4) * min (ε ^ 2) ε) := by
  let c : ℝ := min (1 / (4 * C)) (δ / 4)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  let t : ℝ := min (δ / 2) (ε / (2 * C))
  have ht_pos : 0 < t := lt_min (by positivity) (div_pos hε (by positivity))
  have ht_abs : |t| ≤ δ / 2 := by rw [abs_of_pos ht_pos]; exact min_le_left _ _
  have hrate : c * min (ε ^ 2) ε ≤ t * ε - C * t ^ 2 := by
    by_cases hcase : ε / (2 * C) ≤ δ / 2
    · have hquad : t * ε - C * t ^ 2 = ε ^ 2 / (4 * C) := by
        rw [show t = ε / (2 * C) from min_eq_right hcase]
        field_simp [hC.ne']
        ring
      rw [hquad]
      calc c * min (ε ^ 2) ε ≤ (1 / (4 * C)) * ε ^ 2 :=
            mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min (sq_nonneg ε) hε.le)
              (by positivity)
        _ = ε ^ 2 / (4 * C) := by ring
    · push Not at hcase
      have hC_lt : δ * C < ε := by
        have h1 := (lt_div_iff₀ (show 0 < 2 * C by positivity)).mp hcase
        linarith only [h1]
      calc c * min (ε ^ 2) ε ≤ (δ / 4) * ε :=
            mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min (sq_nonneg ε) hε.le)
              (by positivity)
        _ ≤ t * ε - C * t ^ 2 := by
            rw [show t = δ / 2 from min_eq_left hcase.le]
            nlinarith only [hC_lt, hδ]
  have hone_side : ∀ s : ℝ, |s| ≤ δ / 2 → s ^ 2 = t ^ 2 →
      P.real {η | (n : ℝ) * (t * ε) ≤ s * X η} ≤
        Real.exp (-(n : ℝ) * c * min (ε ^ 2) ε) := by
    intro s hs hs_sq
    obtain ⟨hint_s, hle_s⟩ := hMGF s hs
    have hmono : Real.exp ((n : ℝ) * (t * ε)) *
        P.real {η | (n : ℝ) * (t * ε) ≤ s * X η} ≤
        Real.exp ((n : ℝ) * C * s ^ 2) :=
      (mul_le_mul_of_nonneg_left
        (measureReal_mono (fun _ hη => Real.exp_le_exp.mpr hη) (measure_ne_top _ _))
        (Real.exp_nonneg _)).trans
        ((mul_meas_ge_le_integral_of_nonneg (μ := P)
          (Eventually.of_forall fun _ => Real.exp_nonneg _) hint_s _).trans hle_s)
    have hdiv : P.real {η | (n : ℝ) * (t * ε) ≤ s * X η} ≤
        Real.exp ((n : ℝ) * C * s ^ 2 - (n : ℝ) * (t * ε)) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact hmono
    refine hdiv.trans (Real.exp_le_exp.mpr ?_)
    rw [hs_sq]
    linarith only [mul_le_mul_of_nonneg_left hrate hn_pos.le]
  have hunion : {η | (n : ℝ) * ε ≤ |X η|} ⊆
      {η | (n : ℝ) * (t * ε) ≤ t * X η} ∪
      {η | (n : ℝ) * (t * ε) ≤ (-t) * X η} := by
    intro η hη
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hη ⊢
    rcases le_abs.mp hη with h1 | h2
    · exact Or.inl (by linarith only [mul_le_mul_of_nonneg_left h1 ht_pos.le])
    · exact Or.inr (by linarith only [mul_le_mul_of_nonneg_left h2 ht_pos.le])
  calc P.real {η | (n : ℝ) * ε ≤ |X η|}
      ≤ P.real ({η | (n : ℝ) * (t * ε) ≤ t * X η} ∪
          {η | (n : ℝ) * (t * ε) ≤ (-t) * X η}) :=
        measureReal_mono hunion (measure_ne_top _ _)
    _ ≤ P.real {η | (n : ℝ) * (t * ε) ≤ t * X η} +
        P.real {η | (n : ℝ) * (t * ε) ≤ (-t) * X η} := measureReal_union_le _ _
    _ ≤ Real.exp (-(n : ℝ) * c * min (ε ^ 2) ε) +
        Real.exp (-(n : ℝ) * c * min (ε ^ 2) ε) :=
      add_le_add (hone_side t ht_abs rfl) (hone_side (-t) (by rwa [abs_neg]) (neg_sq t))
    _ = 2 * Real.exp (-(n : ℝ) * c * min (ε ^ 2) ε) := by ring

end
end DirectedPolymer.Internal.FreeEnergy.Concentration
