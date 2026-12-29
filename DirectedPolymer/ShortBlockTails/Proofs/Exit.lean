module

public import DirectedPolymer.RandomEnvironment.HasLogarithmicShortBlockTail
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
universe u
namespace DirectedPolymer.Internal.ShortBlockTails.Proofs
public section

/-- An integer cube contains every partial sum of increments of norm at most T. -/
theorem exists_cube_for_paths {d : ℕ+} (N : ℕ) (T : ℝ)
    (hN : 5 ≤ (N : ℝ)) (hT : 1 ≤ T) :
    ∃ Λ : Finset (LatticeSite d),
      (Λ.card : ℝ) ≤ ((N : ℝ) * (N * T)) ^ (d : ℕ) ∧
      ∀ a : PathIncrements d (N - 0), (∀ i, ‖a i‖ ≤ T) →
        ∀ j : Set.Icc 0 N, pathPosition 0 N 0 a j ∈ Λ := by
  let R := ⌈(N : ℝ) * T⌉₊
  let I : Finset ℤ := Finset.Icc (-(R : ℤ)) R
  refine ⟨Fintype.piFinset (fun _ : Fin (d : ℕ) => I), ?_, ?_⟩
  · have hc : I.card = 2 * R + 1 := by
      dsimp [I]
      rw [Int.card_Icc]
      omega
    have hz : 1 ≤ (N : ℝ) * T := one_le_mul_of_one_le_of_one_le (by linarith) hT
    have hr : (R : ℝ) < N * T + 1 := Nat.ceil_lt_add_one (by linarith)
    have hb : 2 * (R : ℝ) + 1 ≤ N * (N * T) := by
      nlinarith [mul_le_mul_of_nonneg_right hN (show 0 ≤ (N : ℝ) * T by linarith)]
    rw [Fintype.card_piFinset]
    simp only [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    exact pow_le_pow_left₀ (by positivity) hb _
  · intro a ha j
    have ht : 0 ≤ T := by linarith
    have hnorm : ‖pathPosition 0 N 0 a j‖ ≤ N * T := by
      unfold pathPosition
      rw [zero_add]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => T) (fun i _ => ?_)).trans ?_
      · split
        · exact ha i
        · simpa only [norm_zero] using ht
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.sub_zero,
          nsmul_eq_mul, le_refl]
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
    have h := (norm_le_pi_norm (pathPosition 0 N 0 a j) i).trans
      (hnorm.trans (show (N : ℝ) * T ≤ (R : ℝ) from Nat.le_ceil _))
    rw [Int.norm_eq_abs] at h
    exact_mod_cast abs_le.mp h

/-- The bound uses only the one-step moment and the product-law marginals. -/
theorem walk_exit_bound {d : ℕ+} (p : PMF (LatticeSite d))
    (δ : ℝ) (hd : 0 < δ)
    (hδ : Integrable (fun z : LatticeSite d => Real.rpow ‖z‖ δ) p.toMeasure)
    (N : ℕ) (T : ℝ) (hT : 0 < T) (E : Set (PathIncrements d (N - 0)))
    (hexit : ∀ a ∈ E, ¬ ∀ i, ‖a i‖ ≤ T) :
    (Measure.pi (fun _ : Fin (N - 0) => p.toMeasure)).real E ≤
    (N : ℝ) * ((∫ z, ‖z‖ ^ δ ∂p.toMeasure) / T ^ δ) := by
  let B := {z : LatticeSite d | T ^ δ ≤ ‖z‖ ^ δ}
  let μ := fun _ : Fin (N - 0) => p.toMeasure
  have hB : p.toMeasure.real B ≤ (∫ z, ‖z‖ ^ δ ∂p.toMeasure) / T ^ δ := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun z => Real.rpow_nonneg (norm_nonneg z) δ) hδ _
  have sub : E ⊆ ⋃ i, (Function.eval i) ⁻¹' B := by
    intro a ha
    obtain ⟨i, hi⟩ := not_forall.mp (hexit a ha)
    exact Set.mem_iUnion.mpr ⟨i, Real.rpow_le_rpow hT.le (le_of_not_ge hi) hd.le⟩
  refine (measureReal_mono (μ := Measure.pi μ) sub).trans
    ((measureReal_iUnion_fintype_le _).trans ?_)
  have hh : ∀ i, (Measure.pi μ).real (Function.eval i ⁻¹' B) ≤
      (∫ z, ‖z‖ ^ δ ∂p.toMeasure) / T ^ δ := by
    intro i
    rw [(measurePreserving_eval μ i).measureReal_preimage
      (Set.to_countable B).measurableSet.nullMeasurableSet]
    exact hB
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.sub_zero,
    nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)

end
end DirectedPolymer.Internal.ShortBlockTails.Proofs
