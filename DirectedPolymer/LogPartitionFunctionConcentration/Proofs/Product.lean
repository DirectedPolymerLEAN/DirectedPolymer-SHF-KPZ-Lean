/-
Adapted from google-deepmind/formal-papers, commit
91adefe6461210c45db016e24d90cbff62062886,
PaperLib/Probability/StatisticalMechanics/DirectedPolymer/Concentration.lean.
Apache-2.0; see docs/verification/free-energy-v2-reuse/ for the license and
source record. Mathematical argument: Liu–Watbled (2009).
Changes: split into four modules; internal local namespace; expose proof
helpers across those modules; retain the smaller opposite-parameter theorem.
Further adaptation: use the full parameter range and the independent-copy
bound on each layer. The finite product argument follows the cited port.
-/
module

public import DirectedPolymer.LogPartitionFunctionConcentration.Proofs.Layer
public import DirectedPolymer.FreeEnergy.Proofs.Concentration.FinitePaths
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



open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace DirectedPolymer.Internal.LogPartitionFunctionConcentration.Proofs
open DirectedPolymer.Internal.FreeEnergy.Concentration
@[expose] public section

lemma full_lintegral_exp_mul_condLogPart_diff_le {V : Type*} {n : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (habs_int : Integrable (fun r : ℝ ↦ |r|) ν)
    {β δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hνβ : Integrable (fun r : ℝ ↦ Real.exp (β * r)) ν)
    (hνneg : Integrable (fun r : ℝ ↦ Real.exp ((-δ * β) * r)) ν)
    (S : Finset (Fin n → V)) {w : (Fin n → V) → ℝ}
    (hw_nn : ∀ γ ∈ S, 0 ≤ w γ) (hw_sum : ∑ γ ∈ S, w γ = 1) (t : ℝ) (ht : |t| ≤ δ)
    {k : ℕ} (hk : k < n) (x : Fin n → V → ℝ)
    (h_int_xz : Integrable (fun p : (V → ℝ) × (Fin n → V → ℝ) ↦
      finLogPart S w β (Function.update (mergeAt k x p.2) ⟨k, hk⟩ p.1))
      ((sliceLaw V ν).prod (finEnvLaw V n ν))) :
    ∫⁻ ξ, ENNReal.ofReal (Real.exp (t * (condLogPart ν S w β (k + 1) (Function.update x ⟨k, hk⟩ ξ) -
        condLogPart ν S w β k x))) ∂(sliceLaw V ν) ≤
      ENNReal.ofReal (Real.exp (layerCoefficient ν β δ * t ^ 2)) := by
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
        ENNReal.ofReal (Real.exp (layerCoefficient ν β δ * t ^ 2)) := fun z ↦ by
    obtain ⟨c, sites, p, hp_nn, hp_sum, hdecomp⟩ :=
      finLogPart_update_eq_add_sliceLogSumExp S hw_nn hw_sum β j (mergeAt k x z)
    have hV_int := (integrable_and_abs_integral_sliceLogSumExp habs_int hνβ sites hp_nn hp_sum).1
    have hh_eq : ∀ ξ, h ξ z =
        sliceLogSumExp sites p β ξ - ∫ ξ', sliceLogSumExp sites p β ξ' ∂(sliceLaw V ν) := fun ξ ↦ by
      dsimp [h, g]; rw [hdecomp ξ]
      have h_int_c : ∫ ξ', finLogPart S w β (Function.update (mergeAt k x z) j ξ') ∂(sliceLaw V ν) =
          c + ∫ ξ', sliceLogSumExp sites p β ξ' ∂(sliceLaw V ν) := by
        simp_rw [hdecomp]
        rw [integral_add (integrable_const c) hV_int, integral_const, probReal_univ, one_smul]
      rw [h_int_c]; ring
    obtain ⟨hexp_int, hexp_le⟩ :=
      centered_layer_le habs_int hδ0 hδ1 hνβ hνneg sites hp_nn hp_sum t ht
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
    _ ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (layerCoefficient ν β δ * t ^ 2))
          ∂(finEnvLaw V n ν) := lintegral_mono h_slice
    _ = ENNReal.ofReal (Real.exp (layerCoefficient ν β δ * t ^ 2)) := by
        rw [lintegral_const, measure_univ, mul_one]

lemma full_integral_exp_mul_sub_condLogPart_le {V : Type*} {n : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (habs_int : Integrable (fun r : ℝ ↦ |r|) ν)
    {β δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hνβ : Integrable (fun r : ℝ ↦ Real.exp (β * r)) ν)
    (hνneg : Integrable (fun r : ℝ ↦ Real.exp ((-δ * β) * r)) ν)
    (S : Finset (Fin n → V)) {w : (Fin n → V) → ℝ}
    (hw_nn : ∀ γ ∈ S, 0 ≤ w γ) (hw_sum : ∑ γ ∈ S, w γ = 1) (t : ℝ) (ht : |t| ≤ δ) :
    ∀ k : ℕ, k ≤ n →
      Integrable (fun x : Fin n → V → ℝ ↦
        Real.exp (t * (condLogPart ν S w β k x - ∫ z, finLogPart S w β z ∂(finEnvLaw V n ν))))
        (finEnvLaw V n ν) ∧
      ∫ x, Real.exp (t * (condLogPart ν S w β k x -
        ∫ z, finLogPart S w β z ∂(finEnvLaw V n ν))) ∂(finEnvLaw V n ν) ≤
        Real.exp ((k : ℝ) * layerCoefficient ν β δ * t ^ 2) := by
  let m₀ : ℝ := ∫ z, finLogPart S w β z ∂(finEnvLaw V n ν)
  let C : ℝ := layerCoefficient ν β δ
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
        exact full_lintegral_exp_mul_condLogPart_diff_le habs_int hδ0 hδ1 hνβ hνneg S hw_nn hw_sum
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
theorem full_integral_exp_mul_sub_finitePathLogPartition_le_at {V : Type*} {n : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (habs_int : Integrable (fun r : ℝ ↦ |r|) ν)
    {β δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hνβ : Integrable (fun r : ℝ ↦ Real.exp (β * r)) ν)
    (hνneg : Integrable (fun r : ℝ ↦ Real.exp ((-δ * β) * r)) ν)
    (S : Finset (Fin n → V)) {w : (Fin n → V) → ℝ}
    (hw_nn : ∀ γ ∈ S, 0 ≤ w γ) (hw_sum : ∑ γ ∈ S, w γ = 1) (t : ℝ) (ht : |t| ≤ δ) :
    Integrable (fun ω : ℕ → V → ℝ ↦
      Real.exp (t * (finitePathLogPartition S w β ω -
        ∫ ω', finitePathLogPartition S w β ω'
          ∂(Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν))))))
      (Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν))) ∧
    ∫ ω, Real.exp (t * (finitePathLogPartition S w β ω -
      ∫ ω', finitePathLogPartition S w β ω'
        ∂(Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν)))))
      ∂(Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν))) ≤
      Real.exp ((n : ℝ) * layerCoefficient ν β δ * t ^ 2) := by
  have hmp := measurePreserving_restrictTimeFin (V := V) ν n
  have hmean : ∫ ω', finitePathLogPartition S w β ω' ∂(fullEnvLaw V ν) =
      ∫ z, finLogPart S w β z ∂(finEnvLaw V n ν) := by
    have hm : AEStronglyMeasurable (finLogPart S w β) (finEnvLaw V n ν) :=
      (measurable_finLogPart S w β).aestronglyMeasurable
    have heq := integral_map (μ := fullEnvLaw V ν) hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hm)
    rw [hmp.map_eq] at heq; exact heq.symm
  obtain ⟨hint_n, hle_n⟩ :=
    full_integral_exp_mul_sub_condLogPart_le habs_int hδ0 hδ1 hνβ hνneg S hw_nn hw_sum t ht n le_rfl
  have hEn : ∀ x : Fin n → V → ℝ, condLogPart ν S w β n x = finLogPart S w β x := fun x ↦ by
    have hmn : ∀ z, mergeAt n x z = x := fun z ↦ by ext i v; simp [mergeAt, i.2]
    dsimp [condLogPart]; simp_rw [hmn]; rw [integral_const, probReal_univ, one_smul]
  simp_rw [hEn] at hint_n hle_n
  change Integrable (fun ω ↦ Real.exp (t * (finitePathLogPartition S w β ω -
    ∫ ω', finitePathLogPartition S w β ω' ∂(fullEnvLaw V ν)))) (fullEnvLaw V ν) ∧
    ∫ ω, Real.exp (t * (finitePathLogPartition S w β ω -
      ∫ ω', finitePathLogPartition S w β ω' ∂(fullEnvLaw V ν))) ∂(fullEnvLaw V ν) ≤ _
  rw [hmean]
  refine ⟨hmp.integrable_comp_of_integrable hint_n, ?_⟩
  have heq := integral_map (μ := fullEnvLaw V ν) hmp.measurable.aemeasurable
    (hmp.map_eq.symm ▸ hint_n.1)
  rw [hmp.map_eq] at heq; exact heq.symm.trans_le hle_n

end
end DirectedPolymer.Internal.LogPartitionFunctionConcentration.Proofs
