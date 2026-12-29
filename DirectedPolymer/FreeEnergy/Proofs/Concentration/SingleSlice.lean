/-
Adapted from google-deepmind/formal-papers, commit
91adefe6461210c45db016e24d90cbff62062886,
PaperLib/Probability/StatisticalMechanics/DirectedPolymer/Concentration.lean.
Apache-2.0; see docs/SOURCES.md for the license and
source record. Mathematical argument: Liu–Watbled (2009).
Changes: split into four modules; internal local namespace; expose proof
helpers across those modules; retain the smaller opposite-parameter theorem.
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

public import DirectedPolymer.FreeEnergy.Proofs.Concentration.Constants

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace DirectedPolymer.Internal.FreeEnergy.Concentration
@[expose] public section

section SingleSlice

noncomputable abbrev sliceLaw (V : Type*) (ν : Measure ℝ) :
    Measure (V → ℝ) :=
  Measure.infinitePi (fun _ : V ↦ ν)

noncomputable abbrev finEnvLaw (V : Type*) (n : ℕ) (ν : Measure ℝ) :
    Measure (Fin n → V → ℝ) :=
  Measure.pi (fun _ : Fin n ↦ sliceLaw V ν)

noncomputable abbrev fullEnvLaw (V : Type*) (ν : Measure ℝ) :
    Measure (ℕ → V → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ sliceLaw V ν)

/-- Elementary bound `exp u ≤ 1 + u + (u ^ 2 / 2) * exp |u|` valid for all `u : ℝ`. -/
lemma exp_le_one_add_add_half_sq_mul_exp_abs (u : ℝ) :
    Real.exp u ≤ 1 + u + (u ^ 2 / 2) * Real.exp |u| := by
  have mono0 : ∀ {f f' : ℝ → ℝ}, (∀ s, HasDerivAt f (f' s) s) →
      (∀ s ≥ 0, 0 ≤ f' s) → f 0 = 0 → ∀ x ≥ 0, 0 ≤ f x := fun hd hnn h0 x hx ↦ by
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hd s).deriv]; exact hnn s (interior_subset hs))
    exact h0 ▸ hm (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  have hsq : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s := fun s ↦ by
    simpa [pow_one] using (hasDerivAt_pow 2 s).div_const (2 : ℝ)
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    let g : ℝ → ℝ := fun s ↦ 1 + (s + s ^ 2 / 2 - 1) * Real.exp s
    have hg : ∀ s ≥ 0, 0 ≤ g s := mono0 (f' := fun s ↦ (s ^ 2 / 2 + 2 * s) * Real.exp s)
      (fun s ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ x + x ^ 2 / 2 - 1) (1 + s) s := by
          simpa using ((hasDerivAt_id s).add (hsq s)).sub_const (1 : ℝ)
        have h2 := (h1.mul (Real.hasDerivAt_exp s)).const_add (1 : ℝ)
        rwa [show (1 + s) * Real.exp s + (s + s ^ 2 / 2 - 1) * Real.exp s =
          (s ^ 2 / 2 + 2 * s) * Real.exp s by ring] at h2)
      (fun s hs ↦ by positivity) (by simp [g])
    have hf := mono0 (f := fun s ↦ 1 + s + (s ^ 2 / 2) * Real.exp s - Real.exp s) (f' := g)
      (fun s ↦ by
        have h1 := (((hasDerivAt_id s).const_add (1 : ℝ)).add
          ((hsq s).mul (Real.hasDerivAt_exp s))).sub (Real.hasDerivAt_exp s)
        rwa [show 1 + (s * Real.exp s + s ^ 2 / 2 * Real.exp s) - Real.exp s = g s by
          dsimp [g]; ring] at h1)
      hg (by simp) u hu
    linarith
  · rw [abs_of_nonpos hu]
    have hv : 0 ≤ -u := neg_nonneg.mpr hu
    have hh := mono0 (f := fun s ↦ 1 - s + s ^ 2 / 2 - Real.exp (-s))
      (f' := fun s ↦ -1 + s + Real.exp (-s))
      (fun s ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2) (-1 + s) s := by
          simpa [zero_sub] using ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).fun_add
            (hsq s)
        have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s := by
          simpa [Function.comp_def] using (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
        simpa [sub_neg_eq_add] using h1.fun_sub h2)
      (fun s _ ↦ by linarith [Real.add_one_le_exp (-s)]) (by simp) (-u) hv
    have hexp : 1 ≤ Real.exp (-u) := Real.one_le_exp hv
    have hsq' : u ^ 2 / 2 ≤ (u ^ 2 / 2) * Real.exp (-u) := by nlinarith [sq_nonneg u]
    simp only [neg_neg, neg_sq] at hh
    linarith

lemma exp_mul_le_linear_add_quad_exp_delta {δ t y : ℝ} (hδ : 0 < δ) (ht : |t| ≤ δ / 2) :
    Real.exp (t * y) ≤
      1 + t * y + (8 / δ ^ 2) * t ^ 2 * (Real.exp (δ * y) + Real.exp (-(δ * y))) := by
  have h1 := exp_le_one_add_add_half_sq_mul_exp_abs (t * y)
  have h_abs : |t * y| ≤ (δ / 2) * |y| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right ht (abs_nonneg y)
  have h_y2 : y ^ 2 ≤ (16 / δ ^ 2) * Real.exp ((δ / 2) * |y|) := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (δ / 4) * |y|)
      (by linarith [Real.add_one_le_exp ((δ / 4) * |y|)] :
        (δ / 4) * |y| ≤ Real.exp ((δ / 4) * |y|)) 2
    rw [← Real.exp_nat_mul, show (2 : ℕ) * ((δ / 4) * |y|) = (δ / 2) * |y| by ring, mul_pow,
      div_pow, sq_abs] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 16 / δ ^ 2)
    have hsimp : (16 / δ ^ 2) * (δ ^ 2 / 4 ^ 2 * y ^ 2) = y ^ 2 := by
      field_simp [hδ.ne']; ring
    linarith [hsimp]
  have he_delta : Real.exp (δ * |y|) ≤ Real.exp (δ * y) + Real.exp (-(δ * y)) := by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]; linarith [Real.exp_nonneg (-(δ * y))]
    · rw [abs_of_nonpos hy, mul_neg]; linarith [Real.exp_nonneg (δ * y)]
  have h_prod : y ^ 2 * Real.exp |t * y| ≤
      (16 / δ ^ 2) * (Real.exp (δ * y) + Real.exp (-(δ * y))) := by
    calc y ^ 2 * Real.exp |t * y|
        ≤ ((16 / δ ^ 2) * Real.exp ((δ / 2) * |y|)) * Real.exp ((δ / 2) * |y|) :=
          mul_le_mul h_y2 (Real.exp_le_exp.mpr h_abs) (Real.exp_nonneg _) (by positivity)
      _ = (16 / δ ^ 2) * Real.exp (δ * |y|) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (16 / δ ^ 2) * (Real.exp (δ * y) + Real.exp (-(δ * y))) :=
          mul_le_mul_of_nonneg_left he_delta (by positivity)
  have h_bound := mul_le_mul_of_nonneg_left h_prod (by positivity : 0 ≤ t ^ 2 / 2)
  have h_mid : ((t * y) ^ 2 / 2) * Real.exp |t * y| = (t ^ 2 / 2) * (y ^ 2 * Real.exp |t * y|) := by
    ring
  have h_rhs : (t ^ 2 / 2) * ((16 / δ ^ 2) * (Real.exp (δ * y) + Real.exp (-(δ * y)))) =
      (8 / δ ^ 2) * t ^ 2 * (Real.exp (δ * y) + Real.exp (-(δ * y))) := by ring
  linarith

lemma rpow_le_one_add {x δ : ℝ} (hx : 0 ≤ x) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    x ^ δ ≤ 1 + x := by
  rcases le_total x 1 with hx1 | hx1
  · exact (Real.rpow_le_one hx hx1 hδ0).trans (by linarith)
  · exact (Real.rpow_le_rpow_of_exponent_le hx1 hδ1).trans (by rw [Real.rpow_one]; linarith)

lemma integrable_abs_of_two_sided_exp {ν : Measure ℝ} {a : ℝ} (ha : 0 < a)
    (hp : Integrable (fun r : ℝ ↦ Real.exp (a * r)) ν)
    (hn : Integrable (fun r : ℝ ↦ Real.exp ((-a) * r)) ν) :
    Integrable (fun r : ℝ ↦ |r|) ν := by
  refine ((hp.add hn).div_const a).mono' (by fun_prop) (Eventually.of_forall fun r ↦ ?_)
  simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply, neg_mul]
  rw [le_div_iff₀ ha]
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]; linarith [Real.add_one_le_exp (a * r), Real.exp_nonneg (-(a * r))]
  · rw [abs_of_nonpos hr]; linarith [Real.add_one_le_exp (-(a * r)), Real.exp_nonneg (a * r)]

noncomputable def sliceLogSumExp {V : Type*} (T : Finset V) (p : V → ℝ) (β : ℝ)
    (ξ : V → ℝ) : ℝ :=
  Real.log (∑ v ∈ T, p v * Real.exp (β * ξ v))

lemma measurable_sliceLogSumExp {V : Type*} (T : Finset V) (p : V → ℝ) (β : ℝ) :
    Measurable (sliceLogSumExp T p β) :=
  Real.measurable_log.comp (Finset.measurable_sum T fun v _ ↦ measurable_const.mul
    (Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply v))))

lemma sum_mul_exp_pos {ι : Type*} (T : Finset ι) {p : ι → ℝ}
    (hp_nn : ∀ v ∈ T, 0 ≤ p v) (hp_sum : ∑ v ∈ T, p v = 1) (f : ι → ℝ) :
    0 < ∑ v ∈ T, p v * Real.exp (f v) := by
  have hne : ∃ v ∈ T, 0 < p v := by
    by_contra h; push Not at h
    linarith [Finset.sum_eq_zero fun v hv ↦ le_antisymm (h v hv) (hp_nn v hv)]
  obtain ⟨v₀, hv₀, hpos⟩ := hne
  exact lt_of_lt_of_le (mul_pos hpos (Real.exp_pos (f v₀)))
    (Finset.single_le_sum (fun v hv ↦ mul_nonneg (hp_nn v hv) (Real.exp_nonneg _)) hv₀)

lemma log_sum_exp_bounds {ι : Type*} (T : Finset ι) {p : ι → ℝ}
    (hp_nn : ∀ v ∈ T, 0 ≤ p v) (hp_sum : ∑ v ∈ T, p v = 1) (f : ι → ℝ) :
    ∑ v ∈ T, p v * f v ≤ Real.log (∑ v ∈ T, p v * Real.exp (f v)) ∧
      Real.log (∑ v ∈ T, p v * Real.exp (f v)) ≤ ∑ v ∈ T, |f v| := by
  have hZpos := sum_mul_exp_pos T hp_nn hp_sum f
  constructor
  · have hj := convexOn_exp.map_sum_le hp_nn hp_sum (fun v _ ↦ Set.mem_univ (f v))
    simp only [smul_eq_mul] at hj
    exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hj)
  · have hup : ∑ v ∈ T, p v * Real.exp (f v) ≤ Real.exp (∑ u ∈ T, |f u|) :=
      (Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ((le_abs_self (f v)).trans
          (Finset.single_le_sum (fun u _ ↦ abs_nonneg (f u)) hv))) (hp_nn v hv)).trans_eq
        (by rw [← Finset.sum_mul, hp_sum, one_mul])
    exact (Real.log_le_log hZpos hup).trans_eq (Real.log_exp _)

lemma abs_log_sum_exp_le {ι : Type*} (T : Finset ι) {p : ι → ℝ}
    (hp_nn : ∀ v ∈ T, 0 ≤ p v) (hp_sum : ∑ v ∈ T, p v = 1) (f : ι → ℝ) :
    |Real.log (∑ v ∈ T, p v * Real.exp (f v))| ≤ ∑ v ∈ T, |f v| := by
  obtain ⟨hlow, hup⟩ := log_sum_exp_bounds T hp_nn hp_sum f
  refine abs_le.mpr ⟨?_, hup⟩
  have h1 : -∑ v ∈ T, |f v| ≤ ∑ v ∈ T, p v * f v := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun v hv ↦ (abs_le.mp ?_).1
    rw [abs_mul, abs_of_nonneg (hp_nn v hv)]
    exact mul_le_of_le_one_left (abs_nonneg _) ((Finset.single_le_sum hp_nn hv).trans_eq hp_sum)
  linarith

lemma integrable_and_integral_eval_sliceLaw {V : Type*} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {f : ℝ → ℝ} (hf : Integrable f ν) (v : V) :
    Integrable (fun ξ : V → ℝ ↦ f (ξ v)) (sliceLaw V ν) ∧
      ∫ ξ, f (ξ v) ∂(sliceLaw V ν) = ∫ r, f r ∂ν := by
  have hmap : (sliceLaw V ν).map (fun ξ : V → ℝ ↦ ξ v) = ν := Measure.infinitePi_map_eval _ v
  have hf' : Integrable f ((sliceLaw V ν).map (fun ξ : V → ℝ ↦ ξ v)) := hmap.symm ▸ hf
  refine ⟨(integrable_map_measure hf'.1 (measurable_pi_apply v).aemeasurable).mp hf', ?_⟩
  have heq := integral_map (μ := sliceLaw V ν) (measurable_pi_apply v).aemeasurable hf'.1
  rw [hmap] at heq; exact heq.symm

lemma integrable_and_integral_sum_sliceLaw {V : Type*} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {f : ℝ → ℝ} (hf : Integrable f ν) (T : Finset V) {p : V → ℝ}
    (hp_sum : ∑ v ∈ T, p v = 1) :
    Integrable (fun ξ : V → ℝ ↦ ∑ v ∈ T, p v * f (ξ v)) (sliceLaw V ν) ∧
      ∫ ξ, (∑ v ∈ T, p v * f (ξ v)) ∂(sliceLaw V ν) = ∫ r, f r ∂ν := by
  have ht : ∀ v ∈ T, Integrable (fun ξ : V → ℝ ↦ p v * f (ξ v)) (sliceLaw V ν) := fun v _ ↦
    (integrable_and_integral_eval_sliceLaw hf v).1.const_mul (p v)
  refine ⟨integrable_finsetSum T ht, ?_⟩
  rw [integral_finsetSum T ht,
    Finset.sum_congr rfl fun v _ ↦ by
      rw [integral_const_mul, (integrable_and_integral_eval_sliceLaw hf v).2],
    ← Finset.sum_mul, hp_sum, one_mul]

lemma integrable_and_abs_integral_sliceLogSumExp {V : Type*} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (habs_int : Integrable (fun r : ℝ ↦ |r|) ν)
    {β : ℝ} (hνβ : Integrable (fun r : ℝ ↦ Real.exp (β * r)) ν)
    (T : Finset V) {p : V → ℝ} (hp_nn : ∀ v ∈ T, 0 ≤ p v) (hp_sum : ∑ v ∈ T, p v = 1) :
    Integrable (sliceLogSumExp T p β) (sliceLaw V ν) ∧
      |∫ ξ, sliceLogSumExp T p β ξ ∂(sliceLaw V ν)| ≤ liuWatbledMeanBound ν β := by
  have hid_int : Integrable (fun r : ℝ ↦ r) ν :=
    habs_int.mono' (by fun_prop) (Eventually.of_forall fun _ ↦ by simp)
  have hdom : Integrable (fun ξ : V → ℝ ↦ ∑ v ∈ T, |β * ξ v|) (sliceLaw V ν) :=
    integrable_finsetSum T fun v _ ↦ by
      simpa [abs_mul] using (integrable_and_integral_eval_sliceLaw habs_int v).1.const_mul |β|
  have hint : Integrable (sliceLogSumExp T p β) (sliceLaw V ν) :=
    hdom.mono' (measurable_sliceLogSumExp T p β).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs]; exact abs_log_sum_exp_le T hp_nn hp_sum fun v ↦ β * ξ v)
  refine ⟨hint, ?_⟩
  obtain ⟨hlow_int, hlow_eq⟩ := integrable_and_integral_sum_sliceLaw (hid_int.const_mul β) T hp_sum
  have hlow : β * ∫ r, r ∂ν ≤ ∫ ξ, sliceLogSumExp T p β ξ ∂(sliceLaw V ν) := by
    have h1 := integral_mono hlow_int hint fun ξ ↦
      (log_sum_exp_bounds T hp_nn hp_sum fun v ↦ β * ξ v).1
    rwa [hlow_eq, integral_const_mul] at h1
  obtain ⟨hZ_int, hZ_mean⟩ := integrable_and_integral_sum_sliceLaw hνβ T hp_sum
  have hup : ∫ ξ, sliceLogSumExp T p β ξ ∂(sliceLaw V ν) ≤ Real.log (∫ r, Real.exp (β * r) ∂ν) := by
    have hjen := ConvexOn.map_integral_le convexOn_exp continuous_exp.continuousOn
      isClosed_univ (Eventually.of_forall fun _ ↦ Set.mem_univ _) hint
      (hZ_int.congr (Eventually.of_forall fun ξ ↦
        (Real.exp_log (sum_mul_exp_pos T hp_nn hp_sum fun v ↦ β * ξ v)).symm))
    have hexp_eq : ∫ ξ, Real.exp (sliceLogSumExp T p β ξ) ∂(sliceLaw V ν) =
        ∫ r, Real.exp (β * r) ∂ν := by
      rw [← hZ_mean]
      exact integral_congr_ae (Eventually.of_forall fun ξ ↦
        Real.exp_log (sum_mul_exp_pos T hp_nn hp_sum fun v ↦ β * ξ v))
    rw [hexp_eq] at hjen
    exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hjen)
  refine abs_le.mpr ⟨?_, hup.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have h_abs : |β * ∫ r, r ∂ν| ≤ |β| * ∫ r, |r| ∂ν := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (abs_nonneg β)
  linarith [(abs_le.mp h_abs).1,
    le_max_left (|β| * ∫ r, |r| ∂ν) |Real.log (∫ r, Real.exp (β * r) ∂ν)|,
    liuWatbledMeanBound_def ν β]

lemma integral_exp_mul_sub_sliceLogSumExp_le_at {V : Type*} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (habs_int : Integrable (fun r : ℝ ↦ |r|) ν)
    {β δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hνβ : Integrable (fun r : ℝ ↦ Real.exp (β * r)) ν)
    (hνneg : Integrable (fun r : ℝ ↦ Real.exp ((-δ * β) * r)) ν)
    (T : Finset V) {p : V → ℝ} (hp_nn : ∀ v ∈ T, 0 ≤ p v) (hp_sum : ∑ v ∈ T, p v = 1)
    (t : ℝ) (ht : |t| ≤ δ / 2) :
    Integrable (fun ξ : V → ℝ ↦
      Real.exp (t * (sliceLogSumExp T p β ξ - ∫ ξ', sliceLogSumExp T p β ξ' ∂(sliceLaw V ν))))
      (sliceLaw V ν) ∧
    ∫ ξ, Real.exp (t * (sliceLogSumExp T p β ξ -
      ∫ ξ', sliceLogSumExp T p β ξ' ∂(sliceLaw V ν))) ∂(sliceLaw V ν) ≤
      Real.exp (liuWatbledSubgaussianConstAt ν β δ * t ^ 2) := by
  obtain ⟨hV_int, hV_mean_abs⟩ :=
    integrable_and_abs_integral_sliceLogSumExp habs_int hνβ T hp_nn hp_sum
  let m : ℝ := ∫ ξ', sliceLogSumExp T p β ξ' ∂(sliceLaw V ν)
  let B : ℝ := liuWatbledMeanBound ν β
  let Z : (V → ℝ) → ℝ := fun ξ ↦ ∑ v ∈ T, p v * Real.exp (β * ξ v)
  let Zneg : (V → ℝ) → ℝ := fun ξ ↦ ∑ v ∈ T, p v * Real.exp ((-δ * β) * ξ v)
  obtain ⟨hZ_int, hZ_eq⟩ := integrable_and_integral_sum_sliceLaw hνβ T hp_sum
  obtain ⟨hZneg_int, hZneg_eq⟩ := integrable_and_integral_sum_sliceLaw hνneg T hp_sum
  let dom : (V → ℝ) → ℝ := fun ξ ↦
    1 + t * (sliceLogSumExp T p β ξ - m) +
      (8 / δ ^ 2) * t ^ 2 * Real.exp (δ * B) * (1 + Z ξ + Zneg ξ)
  have hsub_int : Integrable (fun ξ ↦ sliceLogSumExp T p β ξ - m) (sliceLaw V ν) :=
    hV_int.sub (integrable_const m)
  have h1Z_int : Integrable (fun ξ ↦ 1 + Z ξ) (sliceLaw V ν) :=
    (integrable_const (1 : ℝ)).add hZ_int
  have hlin_int : Integrable (fun ξ ↦ 1 + t * (sliceLogSumExp T p β ξ - m)) (sliceLaw V ν) :=
    (integrable_const (1 : ℝ)).add (hsub_int.const_mul t)
  have hquad_int : Integrable (fun ξ ↦ 1 + Z ξ + Zneg ξ) (sliceLaw V ν) := h1Z_int.add hZneg_int
  have hdom_int : Integrable dom (sliceLaw V ν) := hlin_int.add (hquad_int.const_mul _)
  have hpt : ∀ ξ : V → ℝ, Real.exp (t * (sliceLogSumExp T p β ξ - m)) ≤ dom ξ := fun ξ ↦ by
    have h1 := exp_mul_le_linear_add_quad_exp_delta (y := sliceLogSumExp T p β ξ - m) hδ0 ht
    have hZpos : 0 < Z ξ := sum_mul_exp_pos T hp_nn hp_sum fun v ↦ β * ξ v
    have he_pos : Real.exp (δ * (sliceLogSumExp T p β ξ - m)) ≤
        Real.exp (δ * B) * (1 + Z ξ) := by
      have hpow : Real.exp (δ * sliceLogSumExp T p β ξ) = (Z ξ) ^ δ := by
        rw [Real.rpow_def_of_pos hZpos, sliceLogSumExp, mul_comm]
      rw [mul_sub, sub_eq_add_neg, Real.exp_add, mul_comm, hpow]
      exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hV_mean_abs).1]))
        (rpow_le_one_add hZpos.le hδ0.le hδ1) (Real.rpow_nonneg hZpos.le δ) (Real.exp_nonneg _)
    have he_neg : Real.exp (-(δ * (sliceLogSumExp T p β ξ - m))) ≤
        Real.exp (δ * B) * Zneg ξ := by
      have hlow : ∑ v ∈ T, p v * (β * ξ v) ≤ sliceLogSumExp T p β ξ :=
        (log_sum_exp_bounds T hp_nn hp_sum fun v ↦ β * ξ v).1
      have hnegV : -(δ * sliceLogSumExp T p β ξ) ≤ ∑ v ∈ T, p v * ((-δ * β) * ξ v) := by
        have hmul := mul_le_mul_of_nonpos_left hlow (show -δ ≤ 0 by linarith)
        rw [Finset.mul_sum] at hmul
        refine (show -(δ * sliceLogSumExp T p β ξ) = (-δ) * sliceLogSumExp T p β ξ by ring).trans_le
          (hmul.trans_eq (Finset.sum_congr rfl fun v _ ↦ by ring))
      have hjen : Real.exp (-(δ * sliceLogSumExp T p β ξ)) ≤ Zneg ξ :=
        (Real.exp_le_exp.mpr hnegV).trans (by
          simpa [Zneg, smul_eq_mul] using
            convexOn_exp.map_sum_le hp_nn hp_sum (fun v _ ↦ Set.mem_univ ((-δ * β) * ξ v)))
      rw [show -(δ * (sliceLogSumExp T p β ξ - m)) = δ * m + -(δ * sliceLogSumExp T p β ξ) by ring,
        Real.exp_add]
      exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hV_mean_abs).2]))
        hjen (Real.exp_nonneg _) (Real.exp_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left (show Real.exp (δ * (sliceLogSumExp T p β ξ - m)) +
      Real.exp (-(δ * (sliceLogSumExp T p β ξ - m))) ≤
        Real.exp (δ * B) * (1 + Z ξ + Zneg ξ) by linarith) (by positivity : 0 ≤ (8 / δ ^ 2) * t ^ 2)
    dsimp [dom]; linarith
  have hexp_int : Integrable (fun ξ ↦ Real.exp (t * (sliceLogSumExp T p β ξ - m)))
      (sliceLaw V ν) :=
    hdom_int.mono' (Real.measurable_exp.comp
      (measurable_const.mul ((measurable_sliceLogSumExp T p β).sub
        measurable_const))).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]; exact hpt ξ)
  refine ⟨hexp_int, ?_⟩
  have hdom_eq : ∫ ξ, dom ξ ∂(sliceLaw V ν) =
      1 + liuWatbledSubgaussianConstAt ν β δ * t ^ 2 := by
    have hlin : ∫ ξ, (1 + t * (sliceLogSumExp T p β ξ - m)) ∂(sliceLaw V ν) = 1 := by
      rw [integral_add (integrable_const (1 : ℝ)) (hsub_int.const_mul t), integral_const,
        probReal_univ, one_smul, integral_const_mul, integral_sub hV_int (integrable_const m),
        integral_const, probReal_univ, one_smul]
      dsimp [m]; ring
    have hquad : ∫ ξ, (1 + Z ξ + Zneg ξ) ∂(sliceLaw V ν) =
        1 + (∫ r, Real.exp (β * r) ∂ν) + ∫ r, Real.exp ((-δ * β) * r) ∂ν := by
      rw [integral_add h1Z_int hZneg_int, integral_add (integrable_const (1 : ℝ)) hZ_int,
        integral_const, probReal_univ, one_smul, hZ_eq, hZneg_eq]
    dsimp [dom]
    rw [integral_add hlin_int (hquad_int.const_mul _), hlin, integral_const_mul, hquad,
      liuWatbledSubgaussianConstAt_def]
    ring
  calc ∫ ξ, Real.exp (t * (sliceLogSumExp T p β ξ - m)) ∂(sliceLaw V ν)
      ≤ 1 + liuWatbledSubgaussianConstAt ν β δ * t ^ 2 :=
        hdom_eq ▸ integral_mono hexp_int hdom_int hpt
    _ ≤ Real.exp (liuWatbledSubgaussianConstAt ν β δ * t ^ 2) := by
        linarith [Real.add_one_le_exp (liuWatbledSubgaussianConstAt ν β δ * t ^ 2)]

end SingleSlice

end
end DirectedPolymer.Internal.FreeEnergy.Concentration
