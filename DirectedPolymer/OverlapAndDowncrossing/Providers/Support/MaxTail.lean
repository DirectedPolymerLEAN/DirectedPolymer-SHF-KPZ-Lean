module
public import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.OverlapAndDowncrossing.Proofs
public section

theorem tail_of_max {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℕ m} {H : ℕ → Ω → ℝ} (hs : Submartingale H F P) (hn : 0 ≤ H)
    {B : ℝ} (hB : ∀ n, (∫ z, H n z ∂P) ≤ B) {v : ℝ} (hv : 0 < v) :
    P {z | ∃ n, v ≤ H n z} ≤ ENNReal.ofReal (B / v) := by
  let E (n : ℕ) := {z | ∃ i ≤ n, v ≤ H i z}
  have hm : Monotone E := by
    intro n k h z hz
    obtain ⟨i,hi,hi'⟩ := hz
    exact ⟨i,hi.trans h,hi'⟩
  have he : {z | ∃ n, v ≤ H n z} = ⋃ n, E n := by
    ext z
    simp only [E, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨i,h⟩ => ⟨i,i,le_rfl,h⟩, fun ⟨_,i,_,h⟩ => ⟨i,h⟩⟩
  rw [he]
  refine le_of_tendsto (tendsto_measure_iUnion_atTop (μ := P) hm)
    (Eventually.of_forall fun n => ?_)
  change P (E n) ≤ _
  let w : ℝ≥0 := ⟨v,hv.le⟩
  rw [ENNReal.ofReal_div_of_pos hv,ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.mpr hv).ne') (Or.inl ENNReal.ofReal_ne_top),mul_comm]
  have h := (maximal_ineq hs hn (ε := w) n).trans (ENNReal.ofReal_le_ofReal
    ((setIntegral_le_integral (hs.integrable n) (ae_of_all P (hn n))).trans (hB n)))
  refine le_trans ?_ h
  have hw : ENNReal.ofReal v = (w : ℝ≥0∞) := by rw [ENNReal.ofReal, Real.toNNReal_of_nonneg hv.le]; rfl
  rw [hw]
  refine mul_le_mul_right (measure_mono ?_) _
  rintro z ⟨i,hi,hz⟩
  exact hz.trans (Finset.le_sup' (fun j => H j z) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

theorem uniform_count_tail {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℕ m} {H : ℕ → Ω → ℝ} {W : ℕ → Ω → ℝ≥0∞} {X : ℕ+ → Ω → ℝ}
    {a r D B : ℝ} (ha : 0 < a) (hr : 0 < r) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hs : Submartingale H F P) (hn : 0 ≤ H) (hmean : ∀ n, (∫ z, H n z ∂P) ≤ B)
    (hlow : ∀ t : ℝ, 0 < t → P {z | (⨅ n, W n z) ≤ ENNReal.ofReal t} ≤ ENNReal.ofReal (D*t^r))
    (hpair : ∀ᵐ z ∂P, ∀ i : ℕ+, W i z ≠ ∞ ∧
       (W i z).toReal ^ 2 * Real.exp (a * X i z) ≤ H i z)
    (v : ℝ) (hv : 0 ≤ v) :
    P {z | ENNReal.ofReal v ≤ (⨆ i, ENNReal.ofReal (X i z))} ≤
      ENNReal.ofReal (max 1 (D+B) * Real.exp (-(a*r/(r+2)/2) * v)) := by
  rcases hv.eq_or_lt with h|h
  · subst v
    rw [mul_zero,Real.exp_zero,mul_one]
    exact prob_le_one.trans (ENNReal.one_le_ofReal.mpr (le_max_left _ _))
  let c := a*r/(r+2)/2
  let t := Real.exp (-(a*(v/2))/(r+2))
  let k := Real.exp (c*v)
  have he : t^2 * Real.exp (a*(v/2)) = k := by
    unfold t k c
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hin : t ^ r = Real.exp (-c*v) := by
    unfold t c
    rw [← Real.exp_mul]
    congr 1
    ring
  let E := {z | (⨅ n, W n z) ≤ ENNReal.ofReal t}
  let T := {z | ∃ n, k ≤ H n z}
  have hevent : {z | ENNReal.ofReal v ≤ (⨆ i, ENNReal.ofReal (X i z))} ≤ᵐ[P] E ∪ T := by
    filter_upwards [hpair] with z hz
    intro hsup
    by_cases hzE : z ∈ E
    · exact Or.inl hzE
    refine Or.inr ?_
    have hnot : ¬ ∀ i, X i z ≤ v/2 := fun hle =>
      (ENNReal.ofReal_lt_ofReal_iff h |>.mpr (half_lt_self h)).not_ge
        (le_trans hsup (iSup_le fun i => ENNReal.ofReal_le_ofReal (hle i)))
    obtain ⟨i,hi⟩ := not_forall.mp hnot
    have hw : ENNReal.ofReal t ≤ W i z :=
      (lt_of_not_ge hzE).le.trans (iInf_le (fun n => W n z) i)
    have hwt := ENNReal.toReal_mono (hz i).1 hw
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hwt
    refine ⟨i, he.symm.trans_le (le_trans ?_ (hz i).2)⟩
    exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le hwt _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_not_ge hi) ha.le))
      (Real.exp_pos _).le (sq_nonneg _)
  refine (measure_mono_ae hevent).trans ((measure_union_le E T).trans
    ((add_le_add (hlow t (Real.exp_pos _)) (tail_of_max hs hn hmean (Real.exp_pos (c*v)))).trans ?_))
  rw [hin,div_eq_mul_inv, ← Real.exp_neg, ← neg_mul, ← ENNReal.ofReal_add
    (mul_nonneg hD (Real.exp_pos _).le) (mul_nonneg hB (Real.exp_pos _).le), ← add_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

end
end DirectedPolymer.Internal.OverlapAndDowncrossing.Proofs
