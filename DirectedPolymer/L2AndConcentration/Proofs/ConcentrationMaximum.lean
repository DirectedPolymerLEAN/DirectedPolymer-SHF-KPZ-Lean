module

public import DirectedPolymer.L2AndConcentration.Proofs.ConcentrationMoment
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.L2AndConcentration.Proofs
public section

/-- Jensen applied to the maximum, with the two signed exponential moments
summed over the family. No independence between intervals is used. -/
theorem integral_max_abs_centered_log_pointToPlanePartitionFunction_le : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β ρ : ℝ)
  (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hOpp : Integrable (fun r : ℝ => Real.exp ((-ρ * β) * r)) ν),
  ∃ C : ℝ, 0 < C ∧
  ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  {ι : Type v} [Fintype ι] [Nonempty ι]
  (m n : ι → ℕ) (hmn : ∀ i, m i ≤ n i) (x : ι → LatticeSite d)
  (L : ℕ) (hL : ∀ i, n i - m i ≤ L),
  let F : ι → Ω → ℝ := fun i η => Real.log
    (pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η))
      (m i) (n i) (hmn i) (x i)).toReal
  let D : Ω → ℝ := fun η => Finset.univ.sup' Finset.univ_nonempty
    (fun i => |F i η - (∫ ξ, F i ξ ∂P)|)
  (∀ i, Integrable (F i) P) ∧ Integrable D P ∧
  ∀ a : ℝ, 0 < a → a ≤ ρ / 2 →
    (∫ η, D η ∂P) ≤
      Real.log (2 * (Fintype.card ι : ℝ)) / a + C * (L : ℝ) * a
) := by
  intro ν instν β ρ hρ hρ1 hExp hOpp
  obtain ⟨C, hC, hm⟩ := log_pointToPlanePartitionFunction_centered_exponential_moment_le.{u}
    ν β ρ hρ hρ1 hExp hOpp
  refine ⟨C, hC, ?_⟩
  intro d Ω instΩ p P instP ω hIndep hLaw ι instι hι m n hmn x L hL F D
  have hf (i : ι) := hm p P ω hIndep hLaw (m i) (n i) (hmn i) (x i)
  have hF (i : ι) : Integrable (F i) P := (hf i).1
  let X : ι → Ω → ℝ := fun i η => F i η - (∫ ξ, F i ξ ∂P)
  have hD : Integrable D P := by
    have he : Finset.univ.sup' Finset.univ_nonempty (fun i η => |X i η|) = D :=
      funext (Finset.sup'_apply Finset.univ_nonempty (fun i η => |X i η|))
    rw [← he]
    exact Finset.sup'_induction Finset.univ_nonempty (fun i η => |X i η|)
      (p := fun f : Ω → ℝ => Integrable f P)
      (fun _ hu _ hv => hu.sup hv) (fun i _ => ((hF i).sub (integrable_const (∫ ξ, F i ξ ∂P))).abs)
  refine ⟨hF, hD, ?_⟩
  intro a ha haρ
  let U := C * (L : ℝ) * a ^ 2
  have hs (i : ι) (b : ℝ) (hb : |b| = a) :
      Integrable (fun η => Real.exp (b * X i η)) P ∧
      (∫ η, Real.exp (b * X i η) ∂P) ≤ Real.exp U := by
    obtain ⟨hi, hle⟩ := (hf i).2 b (hb.trans_le haρ)
    refine ⟨hi, hle.trans (Real.exp_le_exp.mpr ?_)⟩
    have hsq : b ^ 2 = a ^ 2 := (sq_abs b).symm.trans (congrArg (· ^ 2) hb)
    dsimp only [U]
    rw [hsq, mul_comm C]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hL i)) hC.le) (sq_nonneg a)
  let Y : ι → Ω → ℝ := fun i η => Real.exp (a * X i η) + Real.exp (-a * X i η)
  have hy (i : ι) : Integrable (Y i) P ∧ (∫ η, Y i η ∂P) ≤ 2 * Real.exp U := by
    obtain ⟨hp, hp'⟩ := hs i a (abs_of_pos ha)
    obtain ⟨hn, hn'⟩ := hs i (-a) ((abs_neg a).trans (abs_of_pos ha))
    refine ⟨hp.add hn, ?_⟩
    dsimp only [Y]
    rw [integral_add hp hn, two_mul]
    exact add_le_add hp' hn'
  have hsum := integrable_finsetSum Finset.univ (fun i _ => (hy i).1)
  have hdom (η : Ω) : Real.exp (a * D η) ≤ ∑ i, Y i η := by
    obtain ⟨i, hi, hd⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i => |X i η|)
    have hy0 (j : ι) (_ : j ∈ Finset.univ) : 0 ≤ Y j η :=
      add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
    refine le_trans ?_ (Finset.single_le_sum hy0 hi)
    change D η = |X i η| at hd
    rw [hd]
    dsimp only [Y]
    rcases le_or_gt 0 (X i η) with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_neg h, mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have hi : Integrable (fun η => Real.exp (a * D η)) P := by
    refine hsum.mono' (hD.const_mul a).aestronglyMeasurable.aemeasurable.exp.aestronglyMeasurable
      (Eventually.of_forall fun η => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hdom η
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => Set.mem_univ _) (hD.const_mul a) hi
  have hbound : Real.exp (a * ∫ η, D η ∂P) ≤ 2 * (Fintype.card ι : ℝ) * Real.exp U := by
    rw [← integral_const_mul]
    refine hj.trans ((integral_mono hi hsum hdom).trans ?_)
    rw [integral_finsetSum Finset.univ (fun i _ => (hy i).1)]
    refine (Finset.sum_le_sum (fun i _ => (hy i).2)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have hcard : 0 < 2 * (Fintype.card ι : ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)
  rw [← Real.exp_log hcard, ← Real.exp_add, Real.exp_le_exp] at hbound
  calc
    (∫ η, D η ∂P) ≤ (Real.log (2 * (Fintype.card ι : ℝ)) + U) / a :=
      (le_div_iff₀ ha).mpr ((mul_comm _ _).trans_le hbound)
    _ = _ := by
      rw [add_div, show U = C * (L : ℝ) * a * a by unfold U; ring,
        mul_div_cancel_right₀ _ ha.ne']

end
end DirectedPolymer.Internal.L2AndConcentration.Proofs
