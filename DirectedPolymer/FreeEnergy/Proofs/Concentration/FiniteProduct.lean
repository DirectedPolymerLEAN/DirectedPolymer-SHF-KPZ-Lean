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

public import DirectedPolymer.FreeEnergy.Proofs.Concentration.SingleSlice

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace DirectedPolymer.Internal.FreeEnergy.Concentration
@[expose] public section

section FiniteProductInduction

lemma measurePreserving_update_pi {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {n : ℕ} (j : Fin n) :
    MeasurePreserving (fun p : α × (Fin n → α) ↦ Function.update p.2 j p.1)
      (μ.prod (Measure.pi (fun _ : Fin n ↦ μ))) (Measure.pi (fun _ : Fin n ↦ μ)) := by
  have hmeas : Measurable (fun p : α × (Fin n → α) ↦ Function.update p.2 j p.1) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    by_cases hij : i = j
    · subst hij; simpa using measurable_fst
    · simp only [Function.update_of_ne hij]; exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨hmeas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : α × (Fin n → α) ↦ Function.update p.2 j p.1) ⁻¹' (Set.univ.pi s) =
      s j ×ˢ Set.univ.pi (Function.update s j Set.univ) := by
    ext ⟨a, x⟩; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    exact ⟨fun h ↦ ⟨by simpa using h j, fun i ↦ by
        by_cases hij : i = j
        · subst hij; simp
        · simpa [Function.update_of_ne hij] using h i⟩,
      fun ⟨ha, hx⟩ i ↦ by
        by_cases hij : i = j
        · subst hij; simpa using ha
        · simpa [Function.update_of_ne hij] using hx i⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hprod : ∏ i : Fin n, μ (Function.update s j Set.univ i) =
      ∏ i ∈ Finset.univ.erase j, μ (s i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [Function.update_self, measure_univ, one_mul]
    exact Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hprod]
  exact Finset.mul_prod_erase Finset.univ (fun i ↦ μ (s i)) (Finset.mem_univ j)

noncomputable def finLogPart {V : Type*} {n : ℕ}
    (S : Finset (Fin n → V)) (w : (Fin n → V) → ℝ) (β : ℝ) (x : Fin n → V → ℝ) : ℝ :=
  Real.log (∑ γ ∈ S, w γ * Real.exp (β * ∑ i : Fin n, x i (γ i)))

def mergeAt {V : Type*} {n : ℕ} (k : ℕ) (x z : Fin n → V → ℝ) : Fin n → V → ℝ :=
  fun i ↦ if i.1 < k then x i else z i

lemma measurable_mergeAt {V : Type*} {n : ℕ} (k : ℕ) :
    Measurable (fun p : (Fin n → V → ℝ) × (Fin n → V → ℝ) ↦ mergeAt k p.1 p.2) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  dsimp [mergeAt]; split_ifs
  · exact (measurable_pi_apply i).comp measurable_fst
  · exact (measurable_pi_apply i).comp measurable_snd

lemma measurable_finLogPart {V : Type*} {n : ℕ}
    (S : Finset (Fin n → V)) (w : (Fin n → V) → ℝ) (β : ℝ) :
    Measurable (finLogPart S w β) :=
  Real.measurable_log.comp (Finset.measurable_sum S fun γ _ ↦ measurable_const.mul
    (Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply (γ i)).comp (measurable_pi_apply i)))))

lemma integrable_finLogPart {V : Type*} {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (habs_int : Integrable (fun r : ℝ ↦ |r|) ν)
    (S : Finset (Fin n → V)) {w : (Fin n → V) → ℝ}
    (hw_nn : ∀ γ ∈ S, 0 ≤ w γ) (hw_sum : ∑ γ ∈ S, w γ = 1) (β : ℝ) :
    Integrable (finLogPart S w β) (finEnvLaw V n ν) := by
  have hcoord : ∀ (i : Fin n) (v : V), Integrable (fun x : Fin n → V → ℝ ↦ |x i v|)
      (finEnvLaw V n ν) := fun i v ↦
    (measurePreserving_eval (fun _ : Fin n ↦ sliceLaw V ν) i).integrable_comp_of_integrable
      (integrable_and_integral_eval_sliceLaw habs_int v).1
  have hdom : Integrable (fun x : Fin n → V → ℝ ↦ ∑ γ ∈ S, ∑ i : Fin n, |β| * |x i (γ i)|)
      (finEnvLaw V n ν) :=
    integrable_finsetSum S fun γ _ ↦ integrable_finsetSum Finset.univ fun i _ ↦
      (hcoord i (γ i)).const_mul |β|
  refine hdom.mono' (measurable_finLogPart S w β).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |finLogPart S w β x|
      ≤ ∑ γ ∈ S, |β * ∑ i : Fin n, x i (γ i)| :=
        abs_log_sum_exp_le S hw_nn hw_sum fun γ ↦ β * ∑ i : Fin n, x i (γ i)
    _ ≤ ∑ γ ∈ S, ∑ i : Fin n, |β| * |x i (γ i)| := Finset.sum_le_sum fun γ _ ↦ by
        rw [abs_mul, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg β)

noncomputable def condLogPart {V : Type*} {n : ℕ} (ν : Measure ℝ)
    (S : Finset (Fin n → V)) (w : (Fin n → V) → ℝ) (β : ℝ) (k : ℕ) (x : Fin n → V → ℝ) : ℝ :=
  ∫ z, finLogPart S w β (mergeAt k x z) ∂(finEnvLaw V n ν)

lemma measurePreserving_mergeAt {V : Type*} {n : ℕ} (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (k : ℕ) :
    MeasurePreserving (fun p : (Fin n → V → ℝ) × (Fin n → V → ℝ) ↦ mergeAt k p.1 p.2)
      ((finEnvLaw V n ν).prod (finEnvLaw V n ν)) (finEnvLaw V n ν) := by
  refine ⟨measurable_mergeAt k, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (measurable_mergeAt k) (MeasurableSet.univ_pi hs)]
  let s1 : Fin n → Set (V → ℝ) := fun i ↦ if i.1 < k then s i else Set.univ
  let s2 : Fin n → Set (V → ℝ) := fun i ↦ if i.1 < k then Set.univ else s i
  have hpre : (fun p : (Fin n → V → ℝ) × (Fin n → V → ℝ) ↦ mergeAt k p.1 p.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi s1) ×ˢ (Set.univ.pi s2) := by
    ext ⟨x, z⟩; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, mergeAt, s1, s2]
    exact ⟨fun h ↦ ⟨fun i ↦ by split_ifs with hi <;> [simpa [hi] using h i; trivial],
        fun i ↦ by split_ifs with hi <;> [trivial; simpa [hi] using h i]⟩,
      fun ⟨hx, hz⟩ i ↦ by split_ifs with hi <;> [simpa [hi] using hx i; simpa [hi] using hz i]⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp [s1, s2]; split_ifs <;> simp

lemma finLogPart_update_eq_add_sliceLogSumExp {V : Type*} {n : ℕ}
    (S : Finset (Fin n → V)) {w : (Fin n → V) → ℝ}
    (hw_nn : ∀ γ ∈ S, 0 ≤ w γ) (hw_sum : ∑ γ ∈ S, w γ = 1) (β : ℝ)
    (j : Fin n) (y : Fin n → V → ℝ) :
    ∃ (c : ℝ) (T : Finset V) (p : V → ℝ),
      (∀ v ∈ T, 0 ≤ p v) ∧ ∑ v ∈ T, p v = 1 ∧
      ∀ ξ : V → ℝ, finLogPart S w β (Function.update y j ξ) = c + sliceLogSumExp T p β ξ := by
  classical
  let a : (Fin n → V) → ℝ := fun γ ↦ w γ * Real.exp (β * ∑ i ∈ Finset.univ.erase j, y i (γ i))
  have ha_nn : ∀ γ ∈ S, 0 ≤ a γ := fun γ hγ ↦ mul_nonneg (hw_nn γ hγ) (Real.exp_nonneg _)
  let A : ℝ := ∑ γ ∈ S, a γ
  have hA_pos : 0 < A := sum_mul_exp_pos S hw_nn hw_sum fun γ ↦
    β * ∑ i ∈ Finset.univ.erase j, y i (γ i)
  let T : Finset V := S.image (fun γ ↦ γ j)
  let p : V → ℝ := fun v ↦ (∑ γ ∈ S.filter (fun γ ↦ γ j = v), a γ) / A
  have hp_nn : ∀ v ∈ T, 0 ≤ p v := fun v _ ↦
    div_nonneg (Finset.sum_nonneg fun γ hγ ↦ ha_nn γ (Finset.mem_filter.mp hγ).1) hA_pos.le
  have hp_sum : ∑ v ∈ T, p v = 1 := by
    dsimp [p]
    rw [← Finset.sum_div, Finset.sum_fiberwise_of_maps_to (s := S) (t := T) (g := fun γ ↦ γ j)
      (fun γ hγ ↦ Finset.mem_image_of_mem _ hγ) a, div_self hA_pos.ne']
  refine ⟨Real.log A, T, p, hp_nn, hp_sum, fun ξ ↦ ?_⟩
  have hsum_eq : ∑ γ ∈ S, w γ * Real.exp (β * ∑ i : Fin n, Function.update y j ξ i (γ i)) =
      A * ∑ v ∈ T, p v * Real.exp (β * ξ v) := by
    have h1 : ∀ γ ∈ S, w γ * Real.exp (β * ∑ i : Fin n, Function.update y j ξ i (γ i)) =
        a γ * Real.exp (β * ξ (γ j)) := fun γ _ ↦ by
      have hsplit : ∑ i : Fin n, Function.update y j ξ i (γ i) =
          ξ (γ j) + ∑ i ∈ Finset.univ.erase j, y i (γ i) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
        exact congrArg (ξ (γ j) + ·) (Finset.sum_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
      rw [hsplit, mul_add, Real.exp_add]; dsimp [a]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_fiberwise_of_maps_to (s := S) (t := T)
      (g := fun γ ↦ γ j) (fun γ hγ ↦ Finset.mem_image_of_mem _ hγ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hinner : ∑ γ ∈ S.filter (fun γ ↦ γ j = v), a γ * Real.exp (β * ξ (γ j)) =
        (∑ γ ∈ S.filter (fun γ ↦ γ j = v), a γ) * Real.exp (β * ξ v) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun γ hγ ↦ by rw [(Finset.mem_filter.mp hγ).2]
    rw [hinner]; dsimp [p]; field_simp [hA_pos.ne']
  rw [finLogPart, sliceLogSumExp, hsum_eq,
    Real.log_mul hA_pos.ne' (sum_mul_exp_pos T hp_nn hp_sum fun v ↦ β * ξ v).ne']

lemma lintegral_exp_mul_condLogPart_diff_le {V : Type*} {n : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (habs_int : Integrable (fun r : ℝ ↦ |r|) ν)
    {β δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hνβ : Integrable (fun r : ℝ ↦ Real.exp (β * r)) ν)
    (hνneg : Integrable (fun r : ℝ ↦ Real.exp ((-δ * β) * r)) ν)
    (S : Finset (Fin n → V)) {w : (Fin n → V) → ℝ}
    (hw_nn : ∀ γ ∈ S, 0 ≤ w γ) (hw_sum : ∑ γ ∈ S, w γ = 1) (t : ℝ) (ht : |t| ≤ δ / 2)
    {k : ℕ} (hk : k < n) (x : Fin n → V → ℝ)
    (h_int_xz : Integrable (fun p : (V → ℝ) × (Fin n → V → ℝ) ↦
      finLogPart S w β (Function.update (mergeAt k x p.2) ⟨k, hk⟩ p.1))
      ((sliceLaw V ν).prod (finEnvLaw V n ν))) :
    ∫⁻ ξ, ENNReal.ofReal (Real.exp (t * (condLogPart ν S w β (k + 1) (Function.update x ⟨k, hk⟩ ξ) -
        condLogPart ν S w β k x))) ∂(sliceLaw V ν) ≤
      ENNReal.ofReal (Real.exp (liuWatbledSubgaussianConstAt ν β δ * t ^ 2)) := by
  let j : Fin n := ⟨k, hk⟩
  let g : (V → ℝ) → (Fin n → V → ℝ) → ℝ := fun ξ z ↦
    finLogPart S w β (Function.update (mergeAt k x z) j ξ)
  have hmp : MeasurePreserving (fun p : (V → ℝ) × (Fin n → V → ℝ) ↦ Function.update p.2 j p.1)
      ((sliceLaw V ν).prod (finEnvLaw V n ν)) (finEnvLaw V n ν) :=
    measurePreserving_update_pi (sliceLaw V ν) j
  have hmerge : ∀ ξ z, mergeAt (k + 1) (Function.update x j ξ) z =
      Function.update (mergeAt k x z) j ξ := fun ξ z ↦ by
    ext i v
    by_cases hij : i = j
    · subst hij; simp [mergeAt, j]
    · have hne : i.1 ≠ k := fun h ↦ hij (Fin.ext h)
      have hiff : i.1 < k + 1 ↔ i.1 < k := by omega
      simp [mergeAt, Function.update_of_ne hij, hiff]
  have hEk1 : ∀ ξ, condLogPart ν S w β (k + 1) (Function.update x j ξ) =
      ∫ z, g ξ z ∂(finEnvLaw V n ν) := fun ξ ↦ by dsimp [condLogPart, g]; simp_rw [hmerge]
  have hEk : condLogPart ν S w β k x = ∫ z, (∫ ξ', g ξ' z ∂(sliceLaw V ν)) ∂(finEnvLaw V n ν) := by
    have hgm : AEStronglyMeasurable (fun z ↦ finLogPart S w β (mergeAt k x z)) (finEnvLaw V n ν) :=
      ((measurable_finLogPart S w β).comp
        ((measurable_mergeAt k).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    have hmap_eq : condLogPart ν S w β k x =
        ∫ p : (V → ℝ) × (Fin n → V → ℝ), finLogPart S w β (mergeAt k x (Function.update p.2 j p.1))
          ∂((sliceLaw V ν).prod (finEnvLaw V n ν)) := by
      dsimp only [condLogPart]
      conv_lhs => rw [← hmp.map_eq]
      exact integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hgm)
    have hcongr : (fun p : (V → ℝ) × (Fin n → V → ℝ) ↦
        finLogPart S w β (mergeAt k x (Function.update p.2 j p.1))) = fun p ↦ g p.1 p.2 := by
      ext ⟨ξ, z⟩; refine congrArg (finLogPart S w β) ?_; ext i v
      by_cases hij : i = j
      · subst hij; simp [mergeAt, j]
      · simp [mergeAt, Function.update_of_ne hij]
    rw [hmap_eq, hcongr, integral_prod_symm _ h_int_xz]
  let h : (V → ℝ) → (Fin n → V → ℝ) → ℝ := fun ξ z ↦ g ξ z - ∫ ξ', g ξ' z ∂(sliceLaw V ν)
  have h_mean_int : Integrable (fun z ↦ ∫ ξ', g ξ' z ∂(sliceLaw V ν)) (finEnvLaw V n ν) :=
    h_int_xz.integral_prod_right
  have h_slice : ∀ z : Fin n → V → ℝ,
      ∫⁻ ξ, ENNReal.ofReal (Real.exp (t * h ξ z)) ∂(sliceLaw V ν) ≤
        ENNReal.ofReal (Real.exp (liuWatbledSubgaussianConstAt ν β δ * t ^ 2)) := fun z ↦ by
    obtain ⟨c, T, p, hp_nn, hp_sum, hdecomp⟩ :=
      finLogPart_update_eq_add_sliceLogSumExp S hw_nn hw_sum β j (mergeAt k x z)
    have hV_int := (integrable_and_abs_integral_sliceLogSumExp habs_int hνβ T hp_nn hp_sum).1
    have hh_eq : ∀ ξ, h ξ z =
        sliceLogSumExp T p β ξ - ∫ ξ', sliceLogSumExp T p β ξ' ∂(sliceLaw V ν) := fun ξ ↦ by
      dsimp [h, g]; rw [hdecomp ξ]
      have h_int_c : ∫ ξ', finLogPart S w β (Function.update (mergeAt k x z) j ξ') ∂(sliceLaw V ν) =
          c + ∫ ξ', sliceLogSumExp T p β ξ' ∂(sliceLaw V ν) := by
        simp_rw [hdecomp]
        rw [integral_add (integrable_const c) hV_int, integral_const, probReal_univ, one_smul]
      rw [h_int_c]; ring
    obtain ⟨hexp_int, hexp_le⟩ :=
      integral_exp_mul_sub_sliceLogSumExp_le_at habs_int hδ0 hδ1 hνβ hνneg T hp_nn hp_sum t ht
    simp_rw [hh_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal hexp_int
      (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hexp_le
  have hmeas_g : Measurable (Function.uncurry g) :=
    (measurable_finLogPart S w β).comp (hmp.measurable.comp
      (measurable_fst.prodMk
        ((measurable_mergeAt k).comp (measurable_const.prodMk measurable_snd))))
  have hmeas_h : Measurable (fun p : (V → ℝ) × (Fin n → V → ℝ) ↦ h p.1 p.2) :=
    hmeas_g.sub ((hmeas_g.stronglyMeasurable.integral_prod_left.measurable).comp measurable_snd)
  have h_ae_le : ∀ᵐ ξ ∂(sliceLaw V ν),
      ENNReal.ofReal (Real.exp (t * (condLogPart ν S w β (k + 1) (Function.update x j ξ) -
        condLogPart ν S w β k x))) ≤
        ∫⁻ z, ENNReal.ofReal (Real.exp (t * h ξ z)) ∂(finEnvLaw V n ν) := by
    filter_upwards [h_int_xz.prod_right_ae] with ξ hξ_int
    rw [hEk1 ξ, hEk, ← integral_sub hξ_int h_mean_int]
    by_cases hint_exp : Integrable (fun z ↦ Real.exp (t * h ξ z)) (finEnvLaw V n ν)
    · rw [← ofReal_integral_eq_lintegral_ofReal hint_exp
        (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hconv : ConvexOn ℝ Set.univ (fun u : ℝ ↦ Real.exp (t * u)) :=
        ⟨convex_univ, fun a _ b _ p q hp hq hpq ↦ by
          simpa [smul_eq_mul, mul_add, mul_left_comm] using
            convexOn_exp.2 (Set.mem_univ (t * a)) (Set.mem_univ (t * b)) hp hq hpq⟩
      exact hconv.map_integral_le
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
        isClosed_univ (Eventually.of_forall fun _ ↦ Set.mem_univ _) (hξ_int.sub h_mean_int) hint_exp
    · suffices ∫⁻ z, ENNReal.ofReal (Real.exp (t * h ξ z)) ∂(finEnvLaw V n ν) = ⊤ by simp [this]
      by_contra hlt
      refine hint_exp ⟨Real.continuous_exp.comp_aestronglyMeasurable
        ((hξ_int.sub h_mean_int).aestronglyMeasurable.const_mul t), ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
      exact lt_top_iff_ne_top.mpr hlt
  calc ∫⁻ ξ, ENNReal.ofReal (Real.exp (t * (condLogPart ν S w β (k + 1) (Function.update x j ξ) -
          condLogPart ν S w β k x))) ∂(sliceLaw V ν)
      ≤ ∫⁻ ξ, ∫⁻ z, ENNReal.ofReal (Real.exp (t * h ξ z)) ∂(finEnvLaw V n ν) ∂(sliceLaw V ν) :=
        lintegral_mono_ae h_ae_le
    _ = ∫⁻ z, ∫⁻ ξ, ENNReal.ofReal (Real.exp (t * h ξ z)) ∂(sliceLaw V ν) ∂(finEnvLaw V n ν) :=
        lintegral_lintegral_swap (ENNReal.measurable_ofReal.comp
          (Real.measurable_exp.comp (measurable_const.mul hmeas_h))).aemeasurable
    _ ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (liuWatbledSubgaussianConstAt ν β δ * t ^ 2))
          ∂(finEnvLaw V n ν) := lintegral_mono h_slice
    _ = ENNReal.ofReal (Real.exp (liuWatbledSubgaussianConstAt ν β δ * t ^ 2)) := by
        rw [lintegral_const, measure_univ, mul_one]

lemma integral_exp_mul_sub_condLogPart_le {V : Type*} {n : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (habs_int : Integrable (fun r : ℝ ↦ |r|) ν)
    {β δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hνβ : Integrable (fun r : ℝ ↦ Real.exp (β * r)) ν)
    (hνneg : Integrable (fun r : ℝ ↦ Real.exp ((-δ * β) * r)) ν)
    (S : Finset (Fin n → V)) {w : (Fin n → V) → ℝ}
    (hw_nn : ∀ γ ∈ S, 0 ≤ w γ) (hw_sum : ∑ γ ∈ S, w γ = 1) (t : ℝ) (ht : |t| ≤ δ / 2) :
    ∀ k : ℕ, k ≤ n →
      Integrable (fun x : Fin n → V → ℝ ↦
        Real.exp (t * (condLogPart ν S w β k x - ∫ z, finLogPart S w β z ∂(finEnvLaw V n ν))))
        (finEnvLaw V n ν) ∧
      ∫ x, Real.exp (t * (condLogPart ν S w β k x -
        ∫ z, finLogPart S w β z ∂(finEnvLaw V n ν))) ∂(finEnvLaw V n ν) ≤
        Real.exp ((k : ℝ) * liuWatbledSubgaussianConstAt ν β δ * t ^ 2) := by
  let m₀ : ℝ := ∫ z, finLogPart S w β z ∂(finEnvLaw V n ν)
  let C : ℝ := liuWatbledSubgaussianConstAt ν β δ
  have hF_int := integrable_finLogPart habs_int S hw_nn hw_sum β
  have hmeas_E : ∀ k : ℕ, Measurable (condLogPart ν S w β k) := fun k ↦ by
    have hm : StronglyMeasurable (Function.uncurry fun x z ↦ finLogPart S w β (mergeAt k x z)) :=
      ((measurable_finLogPart S w β).comp (measurable_mergeAt k)).stronglyMeasurable
    exact hm.integral_prod_right.measurable
  intro k
  induction k with
  | zero =>
    intro _
    have hE0 : ∀ x, condLogPart ν S w β 0 x = m₀ := fun x ↦ by
      have hm0 : ∀ z, mergeAt 0 x z = z := fun z ↦ by ext i v; simp [mergeAt]
      dsimp [condLogPart, m₀]; simp_rw [hm0]
    change Integrable (fun x ↦ Real.exp (t * (condLogPart ν S w β 0 x - m₀))) (finEnvLaw V n ν) ∧
      ∫ x, Real.exp (t * (condLogPart ν S w β 0 x - m₀)) ∂(finEnvLaw V n ν) ≤
        Real.exp (((0 : ℕ) : ℝ) * C * t ^ 2)
    simp_rw [hE0, sub_self, mul_zero, Real.exp_zero, Nat.cast_zero, zero_mul, Real.exp_zero]
    exact ⟨integrable_const 1, by rw [integral_const, probReal_univ, one_smul]⟩
  | succ k ih =>
    intro hk_le
    have hk : k < n := Nat.lt_of_succ_le hk_le
    obtain ⟨hih_int, hih_le⟩ := ih (Nat.le_of_lt hk)
    let j : Fin n := ⟨k, hk⟩
    have hmp_upd : MeasurePreserving
        (fun p : (V → ℝ) × (Fin n → V → ℝ) ↦ Function.update p.2 j p.1)
        ((sliceLaw V ν).prod (finEnvLaw V n ν)) (finEnvLaw V n ν) :=
      measurePreserving_update_pi (sliceLaw V ν) j
    have h_triple : Integrable (fun q : (Fin n → V → ℝ) × ((V → ℝ) × (Fin n → V → ℝ)) ↦
        finLogPart S w β (Function.update (mergeAt k q.1 q.2.2) j q.2.1))
        ((finEnvLaw V n ν).prod ((sliceLaw V ν).prod (finEnvLaw V n ν))) := by
      have hmp := (measurePreserving_mergeAt (V := V) (n := n) ν k).comp
        ((MeasurePreserving.id (finEnvLaw V n ν)).prod hmp_upd)
      refine (hmp.integrable_comp_of_integrable hF_int).congr (Eventually.of_forall fun ⟨x, ξ, z⟩ ↦
        congrArg (finLogPart S w β) ?_)
      ext i v; by_cases hij : i = j
      · subst hij; simp [mergeAt, j]
      · simp [mergeAt, Function.update_of_ne hij]
    let Φ : (Fin n → V → ℝ) → ℝ := fun x ↦ Real.exp (t * (condLogPart ν S w β (k + 1) x - m₀))
    have hmeas_Φ : Measurable Φ :=
      Real.measurable_exp.comp (measurable_const.mul ((hmeas_E (k + 1)).sub measurable_const))
    have h_lin : ∫⁻ x, ENNReal.ofReal (Φ x) ∂(finEnvLaw V n ν) ≤
        ENNReal.ofReal (Real.exp (((k + 1 : ℕ) : ℝ) * C * t ^ 2)) := by
      have h1 : ∫⁻ x, ENNReal.ofReal (Φ x) ∂(finEnvLaw V n ν) =
          ∫⁻ p : (V → ℝ) × (Fin n → V → ℝ), ENNReal.ofReal (Φ (Function.update p.2 j p.1))
            ∂((sliceLaw V ν).prod (finEnvLaw V n ν)) := by
        simpa [Function.comp_apply] using
          (hmp_upd.lintegral_comp (ENNReal.measurable_ofReal.comp hmeas_Φ)).symm
      rw [h1, lintegral_prod_symm (fun p ↦ ENNReal.ofReal (Φ (Function.update p.2 j p.1)))
          ((ENNReal.measurable_ofReal.comp hmeas_Φ).comp hmp_upd.measurable).aemeasurable]
      have h_inner : ∀ᵐ x ∂(finEnvLaw V n ν),
          ∫⁻ ξ, ENNReal.ofReal (Φ (Function.update x j ξ)) ∂(sliceLaw V ν) ≤
            ENNReal.ofReal (Real.exp (t * (condLogPart ν S w β k x - m₀))) *
              ENNReal.ofReal (Real.exp (C * t ^ 2)) := by
        filter_upwards [h_triple.prod_right_ae] with x hx_xz
        have hsplit : ∀ ξ, ENNReal.ofReal (Φ (Function.update x j ξ)) =
            ENNReal.ofReal (Real.exp (t * (condLogPart ν S w β k x - m₀))) *
            ENNReal.ofReal (Real.exp (t * (condLogPart ν S w β (k + 1) (Function.update x j ξ) -
              condLogPart ν S w β k x))) := fun ξ ↦ by
          dsimp [Φ]; rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; congr 2; ring
        simp_rw [hsplit]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact lintegral_exp_mul_condLogPart_diff_le habs_int hδ0 hδ1 hνβ hνneg S hw_nn hw_sum
          t ht hk x hx_xz
      calc ∫⁻ x, ∫⁻ ξ, ENNReal.ofReal (Φ (Function.update x j ξ)) ∂(sliceLaw V ν)
            ∂(finEnvLaw V n ν)
          ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (t * (condLogPart ν S w β k x - m₀))) *
              ENNReal.ofReal (Real.exp (C * t ^ 2)) ∂(finEnvLaw V n ν) := lintegral_mono_ae h_inner
        _ = (∫⁻ x, ENNReal.ofReal (Real.exp (t * (condLogPart ν S w β k x - m₀)))
              ∂(finEnvLaw V n ν)) * ENNReal.ofReal (Real.exp (C * t ^ 2)) :=
            lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (∫ x, Real.exp (t * (condLogPart ν S w β k x - m₀)) ∂(finEnvLaw V n ν)) *
              ENNReal.ofReal (Real.exp (C * t ^ 2)) := by
            rw [ofReal_integral_eq_lintegral_ofReal hih_int
              (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
        _ ≤ ENNReal.ofReal (Real.exp ((k : ℝ) * C * t ^ 2)) *
              ENNReal.ofReal (Real.exp (C * t ^ 2)) := by gcongr
        _ = ENNReal.ofReal (Real.exp (((k + 1 : ℕ) : ℝ) * C * t ^ 2)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; congr 2; push_cast; ring
    have hfin : Integrable Φ (finEnvLaw V n ν) := ⟨hmeas_Φ.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
      exact h_lin.trans_lt ENNReal.ofReal_lt_top⟩
    refine ⟨hfin, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hfin
      (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)] at h_lin
    exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp h_lin

end FiniteProductInduction

end
end DirectedPolymer.Internal.FreeEnergy.Concentration
