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

public import DirectedPolymer.FreeEnergy.Proofs.Concentration.FiniteProduct

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace DirectedPolymer.Internal.FreeEnergy.Concentration
@[expose] public section

section MainTheorems

lemma measurePreserving_restrictTimeFin {V : Type*} (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (n : ℕ) :
    MeasurePreserving (fun (ω : ℕ → V → ℝ) (i : Fin n) ↦ ω (i.1 + 1))
      (fullEnvLaw V ν) (finEnvLaw V n ν) := by
  refine ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i.1 + 1), ?_⟩
  have hinj : Function.Injective (fun i : Fin n ↦ i.1 + 1) := fun _ _ h ↦ Fin.ext (Nat.succ.inj h)
  rw [Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ sliceLaw V ν) hinj,
    Measure.infinitePi_eq_pi]

lemma liuWatbledSubgaussianConstAt_half_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {β : ℝ} (hνneg : Integrable (fun r : ℝ ↦ Real.exp ((-β) * r)) ν) :
    liuWatbledSubgaussianConstAt ν β (1 / 2) ≤ liuWatbledSubgaussianConst ν β := by
  rw [liuWatbledSubgaussianConstAt_def, liuWatbledSubgaussianConst_def]
  have h8 : (8 : ℝ) / (1 / 2 : ℝ) ^ 2 = 32 := by norm_num
  have hB : (1 / 2 : ℝ) * liuWatbledMeanBound ν β = liuWatbledMeanBound ν β / 2 := by ring
  rw [h8, hB]
  have hdom : Integrable (fun r : ℝ ↦ 1 + Real.exp ((-β) * r)) ν :=
    (integrable_const (1 : ℝ)).add hνneg
  have hpt : ∀ r : ℝ, Real.exp ((-(1 / 2 : ℝ) * β) * r) ≤ 1 + Real.exp ((-β) * r) := fun r ↦ by
    have hpow : Real.exp ((-(1 / 2 : ℝ) * β) * r) = (Real.exp ((-β) * r)) ^ (1 / 2 : ℝ) := by
      rw [← Real.exp_mul]; congr 1; ring
    rw [hpow]
    exact rpow_le_one_add (Real.exp_nonneg _) (by norm_num) (by norm_num)
  have hhalf_int : Integrable (fun r : ℝ ↦ Real.exp ((-(1 / 2 : ℝ) * β) * r)) ν :=
    hdom.mono' (by fun_prop) (Eventually.of_forall fun r ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]; exact hpt r)
  have hint : ∫ r, Real.exp ((-(1 / 2 : ℝ) * β) * r) ∂ν ≤ 1 + ∫ r, Real.exp ((-β) * r) ∂ν := by
    have h1 := integral_mono hhalf_int hdom hpt
    rwa [integral_add (integrable_const (1 : ℝ)) hνneg, integral_const, probReal_univ,
      one_smul] at h1
  have hfac : 0 ≤ 32 * Real.exp (liuWatbledMeanBound ν β / 2) := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) hfac

/-- Integrability of `finitePathLogPartition S w β` under `Integrable (fun r ↦ |r|) ν`. -/
theorem integrable_finitePathLogPartition_of_abs {V : Type*} {n : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (habs_int : Integrable (fun r : ℝ ↦ |r|) ν)
    (S : Finset (Fin n → V)) {w : (Fin n → V) → ℝ}
    (hw_nn : ∀ γ ∈ S, 0 ≤ w γ) (hw_sum : ∑ γ ∈ S, w γ = 1) (β : ℝ) :
    Integrable (finitePathLogPartition S w β)
      (Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν))) :=
  (measurePreserving_restrictTimeFin (V := V) ν n).integrable_comp_of_integrable
    (integrable_finLogPart habs_int S hw_nn hw_sum β)

/-- Integrability of `finitePathLogPartition S w β` under the i.i.d. space-time product measure. -/
theorem integrable_finitePathLogPartition {V : Type*} {n : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ∀ α : ℝ, Integrable (fun r : ℝ ↦ Real.exp (α * r)) ν)
    (S : Finset (Fin n → V)) {w : (Fin n → V) → ℝ}
    (hw_nn : ∀ γ ∈ S, 0 ≤ w γ) (hw_sum : ∑ γ ∈ S, w γ = 1) (β : ℝ) :
    Integrable (finitePathLogPartition S w β)
      (Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν))) :=
  integrable_finitePathLogPartition_of_abs
    (integrable_abs_of_two_sided_exp zero_lt_one (hν 1) (hν (-1))) S hw_nn hw_sum β

/-- **One-sided Liu–Watbled exponential moment bound**: for any `0 < δ ≤ 1` such that `ν` has
finite `|·|`-moment and finite exponential moments at `β` and `-δ * β`, and any `|t| ≤ δ / 2`,
`𝔼[exp (t * (F - 𝔼[F]))] ≤ exp (n * liuWatbledSubgaussianConstAt ν β δ * t ^ 2)`. -/
theorem integral_exp_mul_sub_finitePathLogPartition_le_at {V : Type*} {n : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (habs_int : Integrable (fun r : ℝ ↦ |r|) ν)
    {β δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hνβ : Integrable (fun r : ℝ ↦ Real.exp (β * r)) ν)
    (hνneg : Integrable (fun r : ℝ ↦ Real.exp ((-δ * β) * r)) ν)
    (S : Finset (Fin n → V)) {w : (Fin n → V) → ℝ}
    (hw_nn : ∀ γ ∈ S, 0 ≤ w γ) (hw_sum : ∑ γ ∈ S, w γ = 1) (t : ℝ) (ht : |t| ≤ δ / 2) :
    Integrable (fun ω : ℕ → V → ℝ ↦
      Real.exp (t * (finitePathLogPartition S w β ω -
        ∫ ω', finitePathLogPartition S w β ω'
          ∂(Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν))))))
      (Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν))) ∧
    ∫ ω, Real.exp (t * (finitePathLogPartition S w β ω -
      ∫ ω', finitePathLogPartition S w β ω'
        ∂(Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν)))))
      ∂(Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν))) ≤
      Real.exp ((n : ℝ) * liuWatbledSubgaussianConstAt ν β δ * t ^ 2) := by
  have hmp := measurePreserving_restrictTimeFin (V := V) ν n
  have hmean : ∫ ω', finitePathLogPartition S w β ω' ∂(fullEnvLaw V ν) =
      ∫ z, finLogPart S w β z ∂(finEnvLaw V n ν) := by
    have hm : AEStronglyMeasurable (finLogPart S w β) (finEnvLaw V n ν) :=
      (measurable_finLogPart S w β).aestronglyMeasurable
    have heq := integral_map (μ := fullEnvLaw V ν) hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hm)
    rw [hmp.map_eq] at heq; exact heq.symm
  obtain ⟨hint_n, hle_n⟩ :=
    integral_exp_mul_sub_condLogPart_le habs_int hδ0 hδ1 hνβ hνneg S hw_nn hw_sum t ht n le_rfl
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

/-- **Liu–Watbled exponential moment bound**: for any finite-support path measure `(S, w)` on
`Fin n → V` and any `|t| ≤ 1 / 4`,
`𝔼[exp (t * (F - 𝔼[F]))] ≤ exp (n * liuWatbledSubgaussianConst ν β * t ^ 2)`. -/
theorem integral_exp_mul_sub_finitePathLogPartition_le {V : Type*} {n : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ∀ α : ℝ, Integrable (fun r : ℝ ↦ Real.exp (α * r)) ν)
    (S : Finset (Fin n → V)) {w : (Fin n → V) → ℝ}
    (hw_nn : ∀ γ ∈ S, 0 ≤ w γ) (hw_sum : ∑ γ ∈ S, w γ = 1) (β t : ℝ) (ht : |t| ≤ 1 / 4) :
    Integrable (fun ω : ℕ → V → ℝ ↦
      Real.exp (t * (finitePathLogPartition S w β ω -
        ∫ ω', finitePathLogPartition S w β ω'
          ∂(Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν))))))
      (Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν))) ∧
    ∫ ω, Real.exp (t * (finitePathLogPartition S w β ω -
      ∫ ω', finitePathLogPartition S w β ω'
        ∂(Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν)))))
      ∂(Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν))) ≤
      Real.exp ((n : ℝ) * liuWatbledSubgaussianConst ν β * t ^ 2) := by
  obtain ⟨hint, hle⟩ := integral_exp_mul_sub_finitePathLogPartition_le_at
    (integrable_abs_of_two_sided_exp zero_lt_one (hν 1) (hν (-1)))
    (δ := 1 / 2) (by norm_num) (by norm_num) (hν β) (hν (-(1 / 2) * β))
    S hw_nn hw_sum t (by linarith)
  refine ⟨hint, hle.trans (Real.exp_le_exp.mpr ?_)⟩
  have hC := liuWatbledSubgaussianConstAt_half_le (ν := ν) (β := β) (hν (-β))
  have hnn : 0 ≤ (n : ℝ) * t ^ 2 := by positivity
  nlinarith

/-- **One-sided Liu–Watbled exponential concentration inequality**: for any `0 < δ ≤ 1` with
`Integrable (fun r ↦ |r|) ν`, `Integrable (fun r ↦ exp (β * r)) ν`, and
`Integrable (fun r ↦ exp ((-δ * β) * r)) ν`, every `n ≥ 1`, every finite-support path measure
`(S, w)` on `Fin n → V`, and every `ε > 0`,
`ℙ(|F - 𝔼[F]| ≥ n * ε) ≤ 2 * exp (- n * liuWatbledConstantAt ν β δ * min (ε ^ 2) ε)`. -/
theorem measureReal_abs_sub_finitePathLogPartition_ge_le_at {V : Type*} {n : ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (habs_int : Integrable (fun r : ℝ ↦ |r|) ν)
    {β δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hνβ : Integrable (fun r : ℝ ↦ Real.exp (β * r)) ν)
    (hνneg : Integrable (fun r : ℝ ↦ Real.exp ((-δ * β) * r)) ν)
    (hn : 1 ≤ n) (S : Finset (Fin n → V)) {w : (Fin n → V) → ℝ}
    (hw_nn : ∀ γ ∈ S, 0 ≤ w γ) (hw_sum : ∑ γ ∈ S, w γ = 1) {ε : ℝ} (hε : 0 < ε) :
    (Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν))).real
      {ω | (n : ℝ) * ε ≤ |finitePathLogPartition S w β ω -
        ∫ ω', finitePathLogPartition S w β ω'
          ∂(Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : V ↦ ν)))|} ≤
      2 * Real.exp (-(n : ℝ) * liuWatbledConstantAt ν β δ * min (ε ^ 2) ε) := by
  let m : ℝ := ∫ ω', finitePathLogPartition S w β ω' ∂(fullEnvLaw V ν)
  let C : ℝ := liuWatbledSubgaussianConstAt ν β δ
  let c : ℝ := liuWatbledConstantAt ν β δ
  have hC_pos : 0 < C := liuWatbledSubgaussianConstAt_pos ν β hδ0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  let t : ℝ := min (δ / 2) (ε / (2 * C))
  have ht_pos : 0 < t := lt_min (by positivity) (div_pos hε (by positivity))
  have ht_abs : |t| ≤ δ / 2 := by rw [abs_of_pos ht_pos]; exact min_le_left _ _
  have hrate : c * min (ε ^ 2) ε ≤ t * ε - C * t ^ 2 := by
    by_cases hcase : ε / (2 * C) ≤ δ / 2
    · have hquad : t * ε - C * t ^ 2 = ε ^ 2 / (4 * C) := by
        rw [show t = ε / (2 * C) from min_eq_right hcase]; field_simp [hC_pos.ne']; ring
      rw [hquad]
      calc c * min (ε ^ 2) ε ≤ (1 / (4 * C)) * ε ^ 2 :=
            mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min (sq_nonneg ε) hε.le)
              (by positivity)
        _ = ε ^ 2 / (4 * C) := by ring
    · push Not at hcase
      have hC_lt : δ * C < ε := by
        have h1 := (lt_div_iff₀ (show 0 < 2 * C by positivity)).mp hcase
        linarith
      calc c * min (ε ^ 2) ε ≤ (δ / 4) * ε :=
            mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min (sq_nonneg ε) hε.le)
              (by positivity)
        _ ≤ t * ε - C * t ^ 2 := by
            rw [show t = δ / 2 from min_eq_left hcase.le]
            nlinarith
  have hone_side : ∀ s : ℝ, |s| ≤ δ / 2 → s ^ 2 = t ^ 2 →
      (fullEnvLaw V ν).real {ω | (n : ℝ) * (t * ε) ≤ s * (finitePathLogPartition S w β ω - m)} ≤
        Real.exp (-(n : ℝ) * c * min (ε ^ 2) ε) := fun s hs hs_sq ↦ by
    obtain ⟨hint_s, hle_s⟩ :=
      integral_exp_mul_sub_finitePathLogPartition_le_at habs_int hδ0 hδ1 hνβ hνneg S hw_nn hw_sum
        s hs
    have hmono : Real.exp ((n : ℝ) * (t * ε)) *
        (fullEnvLaw V ν).real {ω | (n : ℝ) * (t * ε) ≤ s * (finitePathLogPartition S w β ω - m)} ≤
        Real.exp ((n : ℝ) * C * s ^ 2) :=
      (mul_le_mul_of_nonneg_left
        (measureReal_mono (fun _ hω ↦ Real.exp_le_exp.mpr hω) (measure_ne_top _ _))
        (Real.exp_nonneg _)).trans
        ((mul_meas_ge_le_integral_of_nonneg (μ := fullEnvLaw V ν)
          (Eventually.of_forall fun _ ↦ Real.exp_nonneg _) hint_s _).trans hle_s)
    have hdiv : (fullEnvLaw V ν).real
        {ω | (n : ℝ) * (t * ε) ≤ s * (finitePathLogPartition S w β ω - m)} ≤
        Real.exp ((n : ℝ) * C * s ^ 2 - (n : ℝ) * (t * ε)) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]; exact hmono
    refine hdiv.trans (Real.exp_le_exp.mpr ?_)
    rw [hs_sq]; linarith [mul_le_mul_of_nonneg_left hrate hn_pos.le]
  have hunion : {ω | (n : ℝ) * ε ≤ |finitePathLogPartition S w β ω - m|} ⊆
      {ω | (n : ℝ) * (t * ε) ≤ t * (finitePathLogPartition S w β ω - m)} ∪
      {ω | (n : ℝ) * (t * ε) ≤ (-t) * (finitePathLogPartition S w β ω - m)} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inl (by linarith [mul_le_mul_of_nonneg_left h1 ht_pos.le])
    · exact Or.inr (by linarith [mul_le_mul_of_nonneg_left h2 ht_pos.le])
  calc (fullEnvLaw V ν).real {ω | (n : ℝ) * ε ≤ |finitePathLogPartition S w β ω - m|}
      ≤ (fullEnvLaw V ν).real ({ω | (n : ℝ) * (t * ε) ≤ t * (finitePathLogPartition S w β ω - m)} ∪
          {ω | (n : ℝ) * (t * ε) ≤ (-t) * (finitePathLogPartition S w β ω - m)}) :=
        measureReal_mono hunion (measure_ne_top _ _)
    _ ≤ (fullEnvLaw V ν).real {ω | (n : ℝ) * (t * ε) ≤ t * (finitePathLogPartition S w β ω - m)} +
        (fullEnvLaw V ν).real
          {ω | (n : ℝ) * (t * ε) ≤ (-t) * (finitePathLogPartition S w β ω - m)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-(n : ℝ) * c * min (ε ^ 2) ε) + Real.exp (-(n : ℝ) * c * min (ε ^ 2) ε) :=
        add_le_add (hone_side t ht_abs rfl) (hone_side (-t) (by rwa [abs_neg]) (neg_sq t))
    _ = 2 * Real.exp (-(n : ℝ) * c * min (ε ^ 2) ε) := by ring


end MainTheorems


end
end DirectedPolymer.Internal.FreeEnergy.Concentration
