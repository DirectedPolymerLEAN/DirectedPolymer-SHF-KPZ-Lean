module

public import DirectedPolymer.Donsker
public import DirectedPolymer.InvariancePrinciple
public import DirectedPolymer.InfiniteVolume
public import DirectedPolymer.MeanSquareConvergenceRate
public import DirectedPolymer.Frozen.RecurrentCollisions.C1
public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Measure.Portmanteau

import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer.Internal.AlmostSureInvariance.Proofs
@[expose] public section

variable {d : ℕ+}

noncomputable def meshTime (r : ℝ) (t : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨t.val * min 1 (max 0 r),
    mul_nonneg t.property.1 (le_min zero_le_one (le_max_left _ _)),
    (mul_le_of_le_one_right t.property.1 (min_le_left _ _)).trans t.property.2⟩

@[fun_prop]
lemma meshTime_continuous {Y : Type} [TopologicalSpace Y] {r : Y → ℝ}
    {t : Y → Set.Icc (0 : ℝ) 1} (hr : Continuous r) (ht : Continuous t) :
    Continuous (fun y => meshTime (r y) (t y)) := by
  unfold meshTime
  fun_prop

/-- The cutoff at one half merely extends this map continuously to all ratios. -/
noncomputable def meshScale (r : ℝ) (y : C(Set.Icc (0 : ℝ) 1,Fin d.val → ℝ)) :
    C(Set.Icc (0 : ℝ) 1, Fin d.val → ℝ) :=
  ⟨fun t i => y (meshTime r t) i / Real.sqrt (max (1/2 : ℝ) r), by
    have h : 0 < max (1/2 : ℝ) r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    fun_prop (disch := positivity)⟩

lemma meshScale_continuous : Continuous
    (fun z : C(Set.Icc (0 : ℝ) 1,Fin d.val → ℝ) × ℝ => meshScale (d := d) z.2 z.1) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  simp only [meshScale, ContinuousMap.coe_mk]
  fun_prop (disch := intros; exact (Real.sqrt_pos.mpr <|
     lt_of_lt_of_le (by norm_num) (le_max_left _ _)).ne')

lemma meshScale_one (y : C(Set.Icc (0 : ℝ) 1,Fin d.val → ℝ)) :
    meshScale (d := d) 1 y = y := by
  ext t i
  norm_num [meshScale,meshTime]

lemma meshScale_path (c : Fin d.val → ℝ) {n l : ℕ} (hn : 0 < n)
    (hl : n ≤ l) (h : (1/2 : ℝ) ≤ (n : ℝ) / l)
    (b : ℕ → LatticeSite d) :
    meshScale (d := d) ((n : ℝ) / l)
      (rescaledWalkPath c (fun j => Real.sqrt j) l b) =
      rescaledWalkPath c (fun j => Real.sqrt j) n b := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hn.trans_le hl
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlow : (0 : ℝ) ≤ (n : ℝ) / l := by positivity
  have hupp : (n : ℝ) / l ≤ 1 := (div_le_one hl').mpr (by exact_mod_cast hl)
  ext t i
  have eq : (meshTime (n / (l : ℝ)) t).val * l = t.val * n := by
    simp only [meshTime, max_eq_right hlow, min_eq_right hupp, mul_assoc,
      div_mul_cancel₀ _ hl'.ne']
  simp only [meshScale, ContinuousMap.coe_mk, rescaledWalkPath,eq,
    max_eq_right h, Real.sqrt_div hn'.le]
  rw [div_div_eq_mul_div,div_mul_cancel₀ _ (Real.sqrt_pos.mpr hl').ne']
  congr 1
  symm
  refine Finset.sum_subset (Finset.range_mono hl) fun k _ hk => ?_
  have hnk : (n : ℝ) ≤ k := by exact_mod_cast not_lt.mp (mt Finset.mem_range.mpr hk)
  have hzero : t.val * n - k ≤ 0 := sub_nonpos.mpr
    ((mul_le_of_le_one_left hn'.le t.property.2).trans hnk)
  simp only [max_eq_left hzero,min_eq_right zero_le_one,zero_mul]

end
end DirectedPolymer.Internal.AlmostSureInvariance.Proofs
