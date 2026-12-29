module

public import DirectedPolymer.WalkBounds.Proofs.Displacement
public import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
universe u
namespace DirectedPolymer.Internal.ReferenceWalkExtensions.Proofs
public section

/- The past-coordinate argument adapts WalkBounds.Proofs.Maximal to a signed
   coordinate. The stopped exponential uses the finite first-crossing argument
   for Ville's inequality. See the source comparison for this unit. -/

variable {n : ℕ}

private noncomputable def pref (z : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, if i.val < k then z i else 0

private def below (z : Fin n → ℝ) (r : ℝ) (k : ℕ) : Prop :=
  ∀ j : ℕ, j ≤ k → pref z j < r

/-- The exponential weight just before step i, switched off after the first crossing. -/
private noncomputable def beforeStep (r t b : ℝ) (i : Fin n) (z : Fin n → ℝ) : ℝ :=
  if below z r i.val then Real.exp (t * pref z i.val - b * i.val) else 0

private theorem beforeStep_measurable (r t b : ℝ) (i : Fin n) :
    Measurable (beforeStep r t b i) := by
  have hm (j : ℕ) : Measurable (fun z : Fin n → ℝ => pref z j) := by
    unfold pref
    apply Finset.measurable_sum
    intro t _
    by_cases h : t.val < j
    · simpa only [ite_eq_left h] using (measurable_pi_apply (X := fun _ : Fin n => ℝ) t)
    · simp only [ite_eq_right h]
      exact measurable_const
  refine Measurable.ite ?_ ((measurable_const.mul (hm i.val)).sub measurable_const).exp measurable_const
  simp only [below, Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (hm j) measurable_const

private theorem beforeStep_indep {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → ℝ} (h : iIndepFun X P) (hm : ∀ i, AEMeasurable (X i) P)
    (r t b : ℝ) (i : Fin n) :
    IndepFun (fun ω => beforeStep r t b i (fun j => X j ω)) (X i) P := by
  let I := Finset.univ.filter (fun j : Fin n => j.val < i.val)
  let past (y : ↥I → ℝ) (j : Fin n) := if hj : j ∈ I then y ⟨j,hj⟩ else 0
  have mp : Measurable past := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j ∈ I
    · simp only [past, dite_eq_left hj]
      exact measurable_pi_apply _
    · simp only [past, dite_eq_right hj]
      exact measurable_const
  have hg := h.indepFun_finset₀ I {i} (by simp [I]) hm
  have hind := hg.comp ((beforeStep_measurable r t b i).comp mp)
    (measurable_pi_apply ⟨i,Finset.mem_singleton_self i⟩)
  have he (z : Fin n → ℝ) :
      beforeStep r t b i (past (fun j => z j.val)) = beforeStep r t b i z := by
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
  have ef : (fun ω => beforeStep r t b i (fun j => X j ω)) =
      (beforeStep r t b i ∘ past) ∘ (fun ω (j : ↥I) => X j.val ω) :=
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


/-- Starting with one unit, add only exponential increments before the first hit. -/
private theorem stopped (z : Fin n → ℝ) (r t b : ℝ) (hr : 0 < r)
    (ht : 0 ≤ t) (hb : 0 ≤ b) :
    let V := 1 + ∑ i : Fin n, beforeStep r t b i z * (Real.exp (t * z i - b) - 1)
    0 ≤ V ∧ ((∃ k ≤ n, r ≤ pref z k) → Real.exp (t * r - b * n) ≤ V) := by
  let f (i : Fin n) := beforeStep r t b i z * (Real.exp (t * z i - b) - 1)
  let v (k : ℕ) := 1 + ∑ i : Fin n, if i.val < k then f i else 0
  have step (k : ℕ) (hk : k ≤ n) :
      (below z r k → v k = Real.exp (t * pref z k - b * k)) ∧
      (¬below z r k → Real.exp (t * r - b * n) ≤ v k) := by
    induction k with
    | zero =>
      have h : below z r 0 := by simpa [below, pref] using hr
      simp [h, v, pref]
    | succ k ih =>
      have hkn : k < n := hk
      have hv : v (k+1) = v k + f ⟨k,hkn⟩ := by
        unfold v
        rw [pref_step f k hkn, add_assoc]
      by_cases h : below z r k
      · have he : v (k+1) = Real.exp (t * pref z (k+1) - b * ((k+1 : ℕ) : ℝ)) := by
          rw [hv, (ih hkn.le).1 h, show pref z (k+1) = pref z k + z ⟨k,hkn⟩ from
            pref_step z k hkn]
          simp only [f, beforeStep, h, ite_true, Nat.cast_add, Nat.cast_one]
          rw [show t * (pref z k + z ⟨k,hkn⟩) - b * ((k : ℝ) + 1) =
            (t * pref z k - b * k) + (t * z ⟨k,hkn⟩ - b) by ring, Real.exp_add]
          ring
        refine ⟨fun _ => he, fun hfail => ?_⟩
        have hge : r ≤ pref z (k+1) := by
          by_contra! hlt
          apply hfail
          intro j hj
          rcases Nat.eq_or_lt_of_le hj with e|l
          · rwa [e]
          · exact h j (by omega)
        rw [he]
        exact Real.exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_left hge ht)
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hb))
      · refine ⟨fun hc => (h fun j hj => hc j (by omega)).elim, fun _ => ?_⟩
        rw [hv]
        simpa only [f, beforeStep, h, ite_false, zero_mul, add_zero] using (ih hkn.le).2 h
  have h := step n le_rfl
  have hv : v n = 1 + ∑ i, f i := by simp only [v, Fin.isLt, ite_true]
  rw [hv] at h
  constructor
  · by_cases h' : below z r n
    · exact (h.1 h').symm ▸ (Real.exp_pos _).le
    · exact (Real.exp_pos _).le.trans (h.2 h')
  · rintro ⟨j,hj,hj'⟩
    exact h.2 fun hh => hj'.not_gt (hh j hj)

private theorem multiplier {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {c : ℝ≥0} (sg : HasSubgaussianMGF X c P) (t : ℝ) :
    let Y := fun ω => Real.exp (t * X ω - c * t^2 / 2) - 1
    Integrable Y P ∧ (∫ ω, Y ω ∂P) ≤ 0 := by
  let b := (c : ℝ) * t^2 / 2
  let f := fun ω => Real.exp (t * X ω)
  have hi : Integrable f P := sg.integrable_exp_mul t
  have hm : (∫ ω, f ω ∂P) ≤ Real.exp b := sg.mgf_le t
  have he : (fun ω => Real.exp (t * X ω - b) - 1) =
      fun ω => f ω * (Real.exp b)⁻¹ - 1 := by
    funext ω
    rw [Real.exp_sub, div_eq_mul_inv]
  change Integrable (fun ω => Real.exp (t * X ω - b) - 1) P ∧
    (∫ ω, Real.exp (t * X ω - b) - 1 ∂P) ≤ 0
  rw [he]
  refine ⟨(hi.mul_const _).sub (integrable_const _), ?_⟩
  rw [integral_sub (hi.mul_const _) (integrable_const _), integral_mul_const,
    integral_const, probReal_univ, one_smul, sub_nonpos, ← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos _)).mpr hm

private theorem exponential_max {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Fin n → Ω → ℝ) (hind : iIndepFun X P)
    (c : ℝ≥0) (sg : ∀ i, HasSubgaussianMGF (X i) c P)
    (r t : ℝ) (hr : 0 < r) (ht : 0 ≤ t) :
    P.real {ω | ∃ k ≤ n, r ≤ pref (fun i => X i ω) k} ≤
      Real.exp (-(t * r - (c : ℝ) * t^2 / 2 * n)) := by
  let b := (c : ℝ) * t^2 / 2
  have hb : 0 ≤ b := by unfold b; positivity
  let Z (ω : Ω) := fun i => X i ω
  let Y (i : Fin n) := beforeStep r t b i ∘ Z
  let D (x : ℝ) := Real.exp (t * x - b) - 1
  let V (i : Fin n) := Y i * (D ∘ X i)
  have hm (i : Fin n) := (sg i).aemeasurable
  have hz : AEMeasurable Z P := AEMeasurable.of_eval hm
  have one (i : Fin n) : Integrable (V i) P ∧ (∫ ω, V i ω ∂P) ≤ 0 := by
    have hy : Integrable (Y i) P := by
      apply Integrable.of_bound
        (((beforeStep_measurable r t b i).comp_aemeasurable hz).aestronglyMeasurable)
        (Real.exp (t * r))
      refine ae_of_all _ fun ω => ?_
      by_cases h : below (Z ω) r i.val
      · simp only [Function.comp_apply, beforeStep, h, ite_true,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((sub_le_self _ (mul_nonneg hb (Nat.cast_nonneg _))).trans
          (mul_le_mul_of_nonneg_left (h _ le_rfl).le ht))
      · simp only [Function.comp_apply, beforeStep, h, ite_false, norm_zero]
        exact (Real.exp_pos _).le
    have hY : 0 ≤ Y i := by
      intro ω
      change 0 ≤ beforeStep r t b i (Z ω)
      unfold beforeStep
      split
      · exact (Real.exp_pos _).le
      · exact le_rfl
    have hd : Measurable D := by unfold D; fun_prop
    have indep : IndepFun (Y i) (D ∘ X i) P :=
      (beforeStep_indep hind hm r t b i).comp measurable_id hd
    have hi : Integrable (D ∘ X i) P := (multiplier (sg i) t).1
    refine ⟨indep.integrable_mul hy hi, ?_⟩
    unfold V
    rw [indep.integral_mul_eq_mul_integral hy.aestronglyMeasurable hi.aestronglyMeasurable]
    exact mul_nonpos_of_nonneg_of_nonpos (integral_nonneg hY) (multiplier (sg i) t).2
  let H := fun ω => 1 + ∑ i, V i ω
  have hf := integrable_finsetSum Finset.univ (fun i _ => (one i).1)
  have hi : Integrable H P := (integrable_const (1 : ℝ)).add hf
  have hH : (∫ ω, H ω ∂P) ≤ 1 := by
    unfold H
    rw [integral_add (integrable_const _) hf, integral_finsetSum _ (fun i _ => (one i).1),
      integral_const, probReal_univ, one_smul]
    exact add_le_of_nonpos_right (Finset.sum_nonpos fun i _ => (one i).2)
  have hp : 0 ≤ᵐ[P] H := ae_of_all _ fun ω => (stopped (Z ω) r t b hr ht hb).1
  let a := t * r - b * n
  have hmark := mul_meas_ge_le_integral_of_nonneg hp hi (Real.exp a)
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _), mul_comm]
  apply le_trans _ (hmark.trans hH)
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos _).le
  exact fun ω h => (stopped (Z ω) r t b hr ht hb).2 h

theorem signed_max {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Fin n → Ω → ℝ) (hind : iIndepFun X P)
    (c : ℝ≥0) (hc : 0 < c) (sg : ∀ i, HasSubgaussianMGF (X i) c P)
    (hn : 0 < n) (r : ℝ) (hr : 0 ≤ r) :
    P.real {ω | ∃ k ≤ n, r ≤ ∑ i : Fin n, if i.val < k then X i ω else 0} ≤
      Real.exp (-(r^2) / (2 * (c : ℝ) * n)) := by
  rcases hr.eq_or_lt with hr|hr
  · subst r
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero, zero_div, Real.exp_zero]
    exact measureReal_le_one
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  let t := r / ((c : ℝ) * n)
  have he : -(t * r - (c : ℝ) * t^2 / 2 * n) = -(r^2) / (2 * (c : ℝ) * n) := by
    unfold t
    field_simp
    ring
  rw [← he]
  exact exponential_max P X hind c sg r t hr (by unfold t; positivity)

end
end DirectedPolymer.Internal.ReferenceWalkExtensions.Proofs
