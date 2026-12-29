module

public import DirectedPolymer.FreeEnergy.LimitProofs.Monotonicity.ScalarOrder
public import DirectedPolymer.FreeEnergy.Proofs.Concentration.SingleSlice
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Finite-coordinate comparison for weighted sums of square-free monomials.
The coordinate-resampling calculation is adapted from the already certified
Concentration.FiniteProduct module, originally adapted from DeepMind's
Apache-2.0 directed-polymer concentration development (91adefe6461210c45db016e24d90cbff62062886).
Here the finite coordinate type is arbitrary and the scalar comparison uses
only first disorder moments and the two specified exponential moments. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace DirectedPolymer.Internal.FreeEnergyLimits
@[expose] public section

noncomputable def coordinateProduct {J : Type*} (ν : Measure ℝ)
    (b r : J → ℝ) (A : Finset J) : ℝ :=
  ∏ j ∈ A, Real.exp (b j * r j - cgf id ν (b j))

noncomputable def finiteCoordinateLogSum {α J : Type*} [Fintype α]
    (ν : Measure ℝ) (w : α → ℝ) (A : α → Finset J) (b r : J → ℝ) : ℝ :=
  Real.log (∑ a, w a * coordinateProduct ν b r (A a))

lemma coordinateProduct_eq_exp {J : Type*} (ν : Measure ℝ)
    (b r : J → ℝ) (A : Finset J) :
    coordinateProduct ν b r A = Real.exp (∑ j ∈ A, (b j * r j - cgf id ν (b j))) := by
  rw [coordinateProduct, Real.exp_sum]

lemma coordinateProduct_pos {J : Type*} (ν : Measure ℝ)
    (b r : J → ℝ) (A : Finset J) : 0 < coordinateProduct ν b r A :=
  Finset.prod_pos (fun _ _ => Real.exp_pos _)

lemma finiteCoordinate_sum_pos {α J : Type*} [Fintype α]
    (ν : Measure ℝ) (w : α → ℝ) (A : α → Finset J)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (b r : J → ℝ) :
    0 < ∑ a, w a * coordinateProduct ν b r (A a) := by
  simp_rw [coordinateProduct_eq_exp]
  exact DirectedPolymer.Internal.FreeEnergy.Concentration.sum_mul_exp_pos Finset.univ
    (fun a _ => hw a) hs _

@[fun_prop] lemma measurable_finiteCoordinateLogSum {α J : Type*} [Fintype α]
    (ν : Measure ℝ) (w : α → ℝ) (A : α → Finset J) (b : J → ℝ) :
    Measurable (finiteCoordinateLogSum ν w A b) := by
  unfold finiteCoordinateLogSum coordinateProduct
  fun_prop

lemma integrable_finiteCoordinateLogSum {α J : Type*} [Fintype α] [Fintype J]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hAbs : Integrable (fun r : ℝ => |r|) ν)
    (w : α → ℝ) (A : α → Finset J)
    (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (b : J → ℝ) :
    Integrable (finiteCoordinateLogSum ν w A b) (Measure.pi (fun _ : J => ν)) := by
  have hId : Integrable id ν := hAbs.mono' measurable_id.aestronglyMeasurable
    (Eventually.of_forall fun r => (Real.norm_eq_abs r).le)
  have hcoord (j : J) : Integrable (fun r : J → ℝ => r j) (Measure.pi (fun _ : J => ν)) :=
    (measurePreserving_eval (fun _ : J => ν) j).integrable_comp_of_integrable hId
  have hdom : Integrable (fun r : J → ℝ => ∑ a : α,
      |∑ j ∈ A a, (b j * r j - cgf id ν (b j))|) (Measure.pi (fun _ : J => ν)) :=
    integrable_finsetSum _ (fun a _ => (integrable_finsetSum _
      (fun j _ => ((hcoord j).const_mul (b j)).sub (integrable_const _))).abs)
  apply hdom.mono' (measurable_finiteCoordinateLogSum ν w A b).aestronglyMeasurable
  apply Eventually.of_forall
  intro r
  rw [Real.norm_eq_abs]
  simp only [finiteCoordinateLogSum, coordinateProduct_eq_exp]
  exact DirectedPolymer.Internal.FreeEnergy.Concentration.abs_log_sum_exp_le Finset.univ
    (fun a _ => hw a) hs _

lemma measurePreserving_coordinate_update {J : Type*} [Fintype J]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (j : J) :
    MeasurePreserving (fun p : ℝ × (J → ℝ) => Function.update p.2 j p.1)
      (ν.prod (Measure.pi (fun _ : J => ν))) (Measure.pi (fun _ : J => ν)) := by
  classical
  have hm : Measurable (fun p : ℝ × (J → ℝ) => Function.update p.2 j p.1) := by
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases hij : i = j
    · subst hij; simpa only [Function.update_self] using measurable_fst
    · simp only [Function.update_of_ne hij]; exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : ℝ × (J → ℝ) => Function.update p.2 j p.1) ⁻¹' (Set.univ.pi s) =
      s j ×ˢ Set.univ.pi (Function.update s j Set.univ) := by
    ext ⟨a, x⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa only [Function.update_self] using h j, ?_⟩
      intro i
      by_cases hij : i = j
      · subst hij; simp only [Function.update_self, Set.mem_univ]
      · simpa only [Function.update_of_ne hij] using h i
    · rintro ⟨ha, hx⟩ i
      by_cases hij : i = j
      · subst hij; simpa only [Function.update_self] using ha
      · simpa only [Function.update_of_ne hij] using hx i
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hprod : ∏ i : J, ν (Function.update s j Set.univ i) =
      ∏ i ∈ Finset.univ.erase j, ν (s i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [Function.update_self, measure_univ, one_mul]
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hprod]
  exact Finset.mul_prod_erase Finset.univ (fun i => ν (s i)) (Finset.mem_univ j)

lemma coordinateProduct_update {J : Type*} [DecidableEq J]
    (ν : Measure ℝ) (b r : J → ℝ) (A : Finset J) (j : J) (t s : ℝ) :
    coordinateProduct ν (Function.update b j t) (Function.update r j s) A =
      if j ∈ A then Real.exp (t * s - cgf id ν t) * coordinateProduct ν b r (A.erase j)
      else coordinateProduct ν b r A := by
  by_cases hj : j ∈ A
  · rw [ite_eq_left hj]
    unfold coordinateProduct
    rw [← Finset.mul_prod_erase A _ hj]
    simp only [Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
        Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  · rw [ite_eq_right hj]
    unfold coordinateProduct
    exact Finset.prod_congr rfl fun i hi => by
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [Function.update_of_ne hij, Function.update_of_ne hij]

lemma finiteCoordinate_affine {α J : Type*} [Fintype α] [DecidableEq J]
    (ν : Measure ℝ) (w : α → ℝ) (A : α → Finset J) (b r : J → ℝ) (j : J) (t s : ℝ) :
    (∑ a, w a * coordinateProduct ν (Function.update b j t) (Function.update r j s) (A a)) =
      (∑ a, if j ∈ A a then 0 else w a * coordinateProduct ν b r (A a)) +
      (∑ a, if j ∈ A a then w a * coordinateProduct ν b r ((A a).erase j) else 0) *
        Real.exp (t * s - cgf id ν t) := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [coordinateProduct_update]
  by_cases hj : j ∈ A a
  · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left hj]
    ring
  · rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right hj, zero_mul, add_zero]

lemma integral_finiteCoordinate_update_le {α J : Type*} [Fintype α] [Fintype J]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hAbs : Integrable (fun r : ℝ => |r|) ν)
    (w : α → ℝ) (A : α → Finset J) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (b : J → ℝ) (j : J) (β₁ β₂ : ℝ) (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂)
    (hExp₁ : Integrable (fun r : ℝ => Real.exp (β₁ * r)) ν)
    (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν) :
    (∫ r, finiteCoordinateLogSum ν w A (Function.update b j β₂) r ∂(Measure.pi (fun _ : J => ν))) ≤
      ∫ r, finiteCoordinateLogSum ν w A (Function.update b j β₁) r ∂(Measure.pi (fun _ : J => ν)) := by
  classical
  let P : Measure (J → ℝ) := Measure.pi (fun _ => ν)
  let F (t : ℝ) := finiteCoordinateLogSum ν w A (Function.update b j t)
  have hI (t : ℝ) : Integrable (F t) P := integrable_finiteCoordinateLogSum ν hAbs w A hw hs _
  have hmp := measurePreserving_coordinate_update ν j
  have hcomp (t : ℝ) : Integrable (fun p : ℝ × (J → ℝ) => F t (Function.update p.2 j p.1)) (ν.prod P) :=
    hmp.integrable_comp_of_integrable (hI t)
  have heq (t : ℝ) : (∫ r, F t r ∂P) = ∫ r, (∫ s, F t (Function.update r j s) ∂ν) ∂P := by
    have hm : AEStronglyMeasurable (F t)
        ((ν.prod P).map (fun p : ℝ × (J → ℝ) => Function.update p.2 j p.1)) := by
      rw [hmp.map_eq]
      exact (hI t).aestronglyMeasurable
    have h := integral_map hmp.measurable.aemeasurable hm
    rw [hmp.map_eq] at h
    exact h.trans (integral_prod_symm _ (hcomp t))
  change (∫ r, F β₂ r ∂P) ≤ ∫ r, F β₁ r ∂P
  rw [heq β₂, heq β₁]
  apply integral_mono (hcomp β₂).integral_prod_right (hcomp β₁).integral_prod_right
  intro r
  let C := ∑ a, if j ∈ A a then 0 else w a * coordinateProduct ν b r (A a)
  let D := ∑ a, if j ∈ A a then w a * coordinateProduct ν b r ((A a).erase j) else 0
  have hC : 0 ≤ C := Finset.sum_nonneg fun a _ => by
    split_ifs <;> [exact le_rfl; exact mul_nonneg (hw a) (coordinateProduct_pos ν b r _).le]
  have hD : 0 ≤ D := Finset.sum_nonneg fun a _ => by
    split_ifs <;> [exact mul_nonneg (hw a) (coordinateProduct_pos ν b r _).le; exact le_rfl]
  have hCD : 0 < C + D := by
    have hpos := finiteCoordinate_sum_pos ν w A hw hs (Function.update b j 0) (Function.update r j 0)
    rw [finiteCoordinate_affine, zero_mul, cgf_zero, sub_zero, Real.exp_zero, mul_one] at hpos
    exact hpos
  have hpoint (t s : ℝ) : F t (Function.update r j s) =
      Real.log (C + D * Real.exp (t * s - cgf id ν t)) :=
    congrArg Real.log (finiteCoordinate_affine ν w A b r j t s)
  simp_rw [hpoint]
  exact integral_affine_normalized_exp_antitone ν hAbs β₁ β₂ hβ₁ hβ hExp₁ hExp₂ C D hC hD hCD

lemma integral_finiteCoordinate_constant_le {α J : Type*} [Fintype α] [Fintype J]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hAbs : Integrable (fun r : ℝ => |r|) ν)
    (w : α → ℝ) (A : α → Finset J) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (β₁ β₂ : ℝ) (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂)
    (hExp₁ : Integrable (fun r : ℝ => Real.exp (β₁ * r)) ν)
    (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν) :
    (∫ r, finiteCoordinateLogSum ν w A (fun _ => β₂) r ∂(Measure.pi (fun _ : J => ν))) ≤
      ∫ r, finiteCoordinateLogSum ν w A (fun _ => β₁) r ∂(Measure.pi (fun _ : J => ν)) := by
  classical
  let b (S : Finset J) (j : J) := if j ∈ S then β₂ else β₁
  have hstep (S : Finset J) :
      (∫ r, finiteCoordinateLogSum ν w A (b S) r ∂(Measure.pi (fun _ : J => ν))) ≤
        ∫ r, finiteCoordinateLogSum ν w A (fun _ => β₁) r ∂(Measure.pi (fun _ : J => ν)) := by
    induction S using Finset.induction_on with
    | empty => exact le_rfl
    | @insert j S hj ih =>
      have heq₁ : Function.update (b S) j β₁ = b S := by
        funext i
        by_cases hij : i = j
        · subst hij; simp only [Function.update_self, b, ite_eq_right hj]
        · rw [Function.update_of_ne hij]
      have heq₂ : Function.update (b S) j β₂ = b (insert j S) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp only [Function.update_self, b, Finset.mem_insert_self, ite_eq_left]
        · simp only [Function.update_of_ne hij, b, Finset.mem_insert, hij, false_or]
      have h := integral_finiteCoordinate_update_le ν hAbs w A hw hs (b S) j β₁ β₂ hβ₁ hβ hExp₁ hExp₂
      rw [heq₁, heq₂] at h
      exact h.trans ih
  simpa only [b, Finset.mem_univ, ite_eq_left] using hstep Finset.univ

end
end DirectedPolymer.Internal.FreeEnergyLimits
