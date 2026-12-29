module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal RealInnerProductSpace
universe u
namespace DirectedPolymer.Internal.WalkBounds.Proofs
public section

variable {d n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private noncomputable def pref (z : Fin n → E) (k : ℕ) : E :=
  ∑ i : Fin n, if i.val < k then z i else 0

private def below (z : Fin n → E) (r : ℝ) (k : ℕ) : Prop :=
  ∀ j : ℕ, j ≤ k → ‖pref z j‖ < r

/-- The partial sum just before step i, switched off after the first crossing. -/
private noncomputable def beforeStep (r : ℝ) (i : Fin n) (z : Fin n → E) : E :=
  if below z r i.val then pref z i.val else 0

private theorem beforeStep_measurable (r : ℝ) (i : Fin n) :
    Measurable (beforeStep (d := d) r i) := by
  have hm (j : ℕ) : Measurable (fun z : Fin n → E => pref z j) := by
    unfold pref
    apply Finset.measurable_sum
    intro t _
    by_cases h : t.val < j
    · simpa only [ite_eq_left h] using (measurable_pi_apply (X := fun _ : Fin n => E) t)
    · simp only [ite_eq_right h]
      exact measurable_const
  refine Measurable.ite ?_ (hm _) measurable_const
  simp only [below, Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (hm j).norm measurable_const

private theorem beforeStep_indep {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → E} (h : iIndepFun X P) (hm : ∀ i, AEMeasurable (X i) P)
    (r : ℝ) (i : Fin n) :
    IndepFun (fun ω => beforeStep r i (fun j => X j ω)) (X i) P := by
  let I := Finset.univ.filter (fun j : Fin n => j.val < i.val)
  let past (y : ↥I → E) (j : Fin n) := if hj : j ∈ I then y ⟨j,hj⟩ else 0
  have mp : Measurable past := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j ∈ I
    · simp only [past, dite_eq_left hj]
      exact measurable_pi_apply _
    · simp only [past, dite_eq_right hj]
      exact measurable_const
  have hg := h.indepFun_finset₀ I {i} (by simp [I]) hm
  have hind := hg.comp ((beforeStep_measurable r i).comp mp)
    (measurable_pi_apply ⟨i,Finset.mem_singleton_self i⟩)
  have he (z : Fin n → E) :
      beforeStep r i (past (fun j => z j.val)) = beforeStep r i z := by
    have eq (k : ℕ) (hk : k ≤ i.val) : pref (past (fun j => z j.val)) k = pref z k := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hlt : j.val < k
      · have hj : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.trans_le hk⟩
        simp only [past, hlt, ite_true, dite_eq_left hj]
      · simp only [hlt, ite_false]
    have hb : below (past (fun j => z j.val)) r i.val ↔ below z r i.val := by
      unfold below
      exact forall_congr' fun j => forall_congr' fun hj => by rw [eq j hj]
    simp only [beforeStep, hb, eq _ le_rfl]
  have ef : (fun ω => beforeStep r i (fun j => X j ω)) =
      (beforeStep r i ∘ past) ∘ (fun ω (j : ↥I) => X j.val ω) :=
    funext fun ω => (he (fun j => X j ω)).symm
  rw [ef]
  exact hind

private theorem pref_step {F : Type} [AddCommMonoid F] (z : Fin n → F) (k : ℕ)
    (h : k < n) :
    (∑ i : Fin n, if i.val < k+1 then z i else 0) =
      (∑ i : Fin n, if i.val < k then z i else 0) + z ⟨k,h⟩ := by
  have eq (i : Fin n) : (if i.val < k+1 then z i else 0) =
      (if i.val < k then z i else 0) + (if i = ⟨k,h⟩ then z i else 0) := by
    by_cases e : i = ⟨k,h⟩
    · subst i
      simp
    · have hn : i.val ≠ k := fun he => e (Fin.ext he)
      simp only [e, ite_false, add_zero, show i.val < k+1 ↔ i.val < k by omega]
  simp only [eq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Keep the cross term only until the first crossing. Later squared increments
increase the upper bound and no longer change the crossing decision. -/
private theorem first_crossing (z : Fin n → E) (r : ℝ) (hr : 0 < r) :
    let V := ∑ i : Fin n, (2 * ⟪beforeStep r i z, z i⟫ + ‖z i‖ ^ 2)
    0 ≤ V ∧ ((∃ j ≤ n, r ≤ ‖pref z j‖) → r^2 ≤ V) := by
  let f (i : Fin n) := 2 * ⟪beforeStep r i z, z i⟫ + ‖z i‖ ^ 2
  let v (k : ℕ) := ∑ i : Fin n, if i.val < k then f i else 0
  have step (k : ℕ) (hk : k ≤ n) :
      (below z r k → v k = ‖pref z k‖ ^ 2) ∧ (¬below z r k → r^2 ≤ v k) := by
    induction k with
    | zero =>
      have h : below z r 0 := by simpa [below, pref] using hr
      simp [h, v, pref]
    | succ k ih =>
      have hkn : k < n := hk
      have hv : v (k+1) = v k + f ⟨k,hkn⟩ := pref_step f k hkn
      by_cases h : below z r k
      · have he : v (k+1) = ‖pref z (k+1)‖ ^ 2 := by
          rw [hv, (ih hkn.le).1 h, show pref z (k+1) = pref z k + z ⟨k,hkn⟩ from
            pref_step z k hkn, norm_add_sq_real]
          simp only [f, beforeStep, h, ite_true, add_assoc]
        refine ⟨fun _ => he, fun hfail => ?_⟩
        have hge : r ≤ ‖pref z (k+1)‖ := by
          by_contra! hlt
          apply hfail
          intro j hj
          rcases Nat.eq_or_lt_of_le hj with e|l
          · rwa [e]
          · exact h j (by omega)
        rw [he]
        exact pow_le_pow_left₀ hr.le hge _
      · refine ⟨fun hc => (h fun j hj => hc j (by omega)).elim, fun _ => ?_⟩
        rw [hv]
        apply (ih hkn.le).2 h |>.trans
        apply le_add_of_nonneg_right
        simp only [f, beforeStep, h, ite_false, inner_zero_left, mul_zero, zero_add]
        exact sq_nonneg _
  have h := step n le_rfl
  have hv : v n = ∑ i, f i := by simp only [v, Fin.isLt, ite_true]
  rw [hv] at h
  constructor
  · by_cases hb : below z r n
    · exact (h.1 hb).symm ▸ sq_nonneg _
    · exact (sq_nonneg r).trans (h.2 hb)
  · rintro ⟨j,hj,hj'⟩
    exact h.2 fun hb => hj'.not_gt (hb j hj)

theorem kolmogorov_maximal_inequality : (
∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  {d n : ℕ} (X : Fin n → Ω → EuclideanSpace ℝ (Fin d))
  (hIndep : iIndepFun X P) (hL2 : ∀ i, MemLp (X i) 2 P)
  (hMean : ∀ i, (∫ η, X i η ∂P) = 0) (r : ℝ) (hr : 0 < r),
  P.real {η | ∃ k : ℕ, k ≤ n ∧
    r ≤ ‖∑ i : Fin n, if i.val < k then X i η else 0‖} ≤
    (∑ i : Fin n, ∫ η, ‖X i η‖ ^ 2 ∂P) / r ^ 2
) := by
  intro Ω _ P _ d n X hIndep hL2 hMean r hr
  let Z (ω : Ω) := fun i => X i ω
  let Y (i : Fin n) := beforeStep r i ∘ Z
  let V (i : Fin n) (ω : Ω) := 2 * ⟪Y i ω, X i ω⟫ + ‖X i ω‖ ^ 2
  have hm (i : Fin n) := (hL2 i).aestronglyMeasurable.aemeasurable
  have hz : AEMeasurable Z P := AEMeasurable.of_eval hm
  have one (i : Fin n) : Integrable (V i) P ∧
      (∫ ω, V i ω ∂P) = ∫ ω, ‖X i ω‖ ^ 2 ∂P := by
    have hy : Integrable (Y i) P := by
      apply Integrable.of_bound
        (((beforeStep_measurable r i).comp_aemeasurable hz).aestronglyMeasurable) r
      refine ae_of_all _ fun ω => ?_
      by_cases h : below (Z ω) r i.val
      · simpa only [Y, Function.comp_apply, beforeStep, h, ite_true] using (h _ le_rfl).le
      · simpa only [Y, Function.comp_apply, beforeStep, h, ite_false, norm_zero] using hr.le
    have hind : IndepFun (Y i) (X i) P := beforeStep_indep hIndep hm r i
    have hi := (hL2 i).integrable (by norm_num)
    have hi2 := (memLp_two_iff_integrable_sq_norm (hL2 i).aestronglyMeasurable).mp (hL2 i)
    have hc : Integrable (fun ω => ⟪Y i ω, X i ω⟫) P :=
      hind.integrable_bilin hy hi (innerSL ℝ)
    have he : (∫ ω, ⟪Y i ω, X i ω⟫ ∂P) = 0 := by
      have ht := hind.integral_bilin hy hi (innerSL ℝ)
      rw [hMean i, map_zero] at ht
      exact ht
    refine ⟨(hc.const_mul 2).add hi2, ?_⟩
    unfold V
    rw [integral_add (hc.const_mul 2) hi2, integral_const_mul, he, mul_zero, zero_add]
  have hf := integrable_finsetSum Finset.univ (fun i _ => (one i).1)
  have hp : 0 ≤ᵐ[P] (fun ω => ∑ i, V i ω) :=
    ae_of_all _ fun ω => (first_crossing (Z ω) r hr).1
  have hmark := mul_meas_ge_le_integral_of_nonneg hp hf (r^2)
  rw [integral_finsetSum Finset.univ (fun i _ => (one i).1)] at hmark
  simp only [fun i => (one i).2] at hmark
  rw [le_div_iff₀ (sq_pos_of_pos hr), mul_comm]
  apply le_trans _ hmark
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg r)
  exact fun ω h => (first_crossing (Z ω) r hr).2 h

end
end DirectedPolymer.Internal.WalkBounds.Proofs
