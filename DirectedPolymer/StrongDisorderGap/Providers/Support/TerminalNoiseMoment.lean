module
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Prod

section
/- Adapted from the Path Overlap Lean formalization, FiniteNoiseIsometry. See the unit credit record. -/

/-! Finite bounded predictable noise sums and their square isometry. -/
open MeasureTheory
open scoped BigOperators NNReal
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs.Reveal
public section
variable {Ω : Type*}

@[expose] noncomputable def finiteNoiseSum (c η : ℕ → Ω → ℝ) (n : ℕ) (z : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, c i z * η i z

theorem finiteNoiseSum_zero (c η : ℕ → Ω → ℝ) : finiteNoiseSum c η 0 = 0 := by
  funext z
  exact Finset.sum_range_zero _

theorem finiteNoiseSum_succ (c η : ℕ → Ω → ℝ) (n : ℕ) (z : Ω) :
    finiteNoiseSum c η (n + 1) z = finiteNoiseSum c η n z + c n z * η n z :=
  Finset.sum_range_succ _ n

theorem finiteNoiseSum_abs_le (c η : ℕ → Ω → ℝ) (n : ℕ) (C H : ℝ)
    (hC : 0 ≤ C)
    (hc : ∀ i < n, ∀ z, |c i z| ≤ C) (hη : ∀ i < n, ∀ z, |η i z| ≤ H) (z : Ω) :
    |finiteNoiseSum c η n z| ≤ n * (C * H) := by
  calc
    _ ≤ ∑ i ∈ Finset.range n, |c i z * η i z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range n, C * H := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul (hc i (Finset.mem_range.mp hi) z) (hη i (Finset.mem_range.mp hi) z)
        (abs_nonneg _) hC
    _ = n * (C * H) := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

variable [mΩ : MeasurableSpace Ω]

theorem stronglyMeasurable_finiteNoiseSum (ℱ : Filtration ℕ mΩ) (c η : ℕ → Ω → ℝ)
    (n : ℕ) (hc : ∀ i < n, StronglyMeasurable[ℱ i] (c i))
    (hη : ∀ i < n, StronglyMeasurable[ℱ (i + 1)] (η i)) :
    StronglyMeasurable[ℱ n] (finiteNoiseSum c η n) := by
  let : MeasurableSpace Ω := ℱ n
  change StronglyMeasurable (fun z => ∑ i ∈ Finset.range n, c i z * η i z)
  apply Finset.stronglyMeasurable_fun_sum
  intro i hi
  have hin := Finset.mem_range.mp hi
  exact ((hc i hin).mono (ℱ.mono hin.le)).mul
    ((hη i hin).mono (ℱ.mono (Nat.succ_le_of_lt hin)))

theorem integrable_real_pow_of_bound (P : Measure Ω) [IsFiniteMeasure P]
    (f : Ω → ℝ) (hf : StronglyMeasurable f) (C : ℝ)
    (hb : ∀ z, |f z| ≤ C) (k : ℕ) : Integrable (fun z => f z ^ k) P := by
  apply Integrable.of_bound (hf.pow k).aestronglyMeasurable (C ^ k)
  exact Filter.Eventually.of_forall fun z => by
    change ‖f z ^ k‖ ≤ C ^ k
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb z) k

theorem integrable_finiteNoiseSum (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (c η : ℕ → Ω → ℝ) (n : ℕ) (C H : ℝ≥0)
    (hc : ∀ i < n, StronglyMeasurable[ℱ i] (c i))
    (hη : ∀ i < n, StronglyMeasurable[ℱ (i + 1)] (η i))
    (hcb : ∀ i < n, ∀ z, |c i z| ≤ C) (hηb : ∀ i < n, ∀ z, |η i z| ≤ H) :
    Integrable (finiteNoiseSum c η n) P := by
  have hm := (stronglyMeasurable_finiteNoiseSum ℱ c η n hc hη).mono (ℱ.le n)
  apply Integrable.of_bound hm.aestronglyMeasurable (n * ((C : ℝ) * H))
  exact Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs]
    exact finiteNoiseSum_abs_le c η n C H C.property hcb hηb z

theorem integral_past_mul_noise_zero (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (n : ℕ) (a η : Ω → ℝ)
    (ha : StronglyMeasurable[ℱ n] a) (hη : Integrable η P)
    (hprod : Integrable (fun z => a z * η z) P)
    (hcenter : P[η | ℱ n] =ᵐ[P] 0) :
    (∫ z, a z * η z ∂P) = 0 := by
  have h := condExp_mul_of_stronglyMeasurable_left ha hprod hη
  simp only [Pi.mul_def] at h
  have hz : P[(fun z => a z * η z) | ℱ n] =ᵐ[P] 0 := by
    filter_upwards [h, hcenter] with z hcz hηz
    simpa only [hηz, mul_zero, Pi.zero_apply] using hcz
  calc
    _ = ∫ z, P[(fun z => a z * η z) | ℱ n] z ∂P := (integral_condExp (ℱ.le n)).symm
    _ = 0 := by simpa only [Pi.zero_apply, integral_zero] using integral_congr_ae hz

/-- The integrability of a ensures that both displayed integrals are finite
expectations, including when the constant conditional second moment is zero. -/
theorem integral_past_mul_noise_square (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (n : ℕ) (a η : Ω → ℝ) (v : ℝ)
    (ha : StronglyMeasurable[ℱ n] a) (_haInt : Integrable a P)
    (hη : Integrable (fun z => η z ^ 2) P)
    (hprod : Integrable (fun z => a z * η z ^ 2) P)
    (hvar : P[(fun z => η z ^ 2) | ℱ n] =ᵐ[P] fun _ => v) :
    (∫ z, a z * η z ^ 2 ∂P) = v * ∫ z, a z ∂P := by
  have h := condExp_mul_of_stronglyMeasurable_left ha hprod hη
  simp only [Pi.mul_def] at h
  have hz : P[(fun z => a z * η z ^ 2) | ℱ n] =ᵐ[P] fun z => a z * v := by
    filter_upwards [h, hvar] with z hcz hηz
    simpa only [hηz] using hcz
  calc
    _ = ∫ z, P[(fun z => a z * η z ^ 2) | ℱ n] z ∂P := (integral_condExp (ℱ.le n)).symm
    _ = ∫ z, a z * v ∂P := integral_congr_ae hz
    _ = v * ∫ z, a z ∂P := by rw [integral_mul_const, mul_comm]


theorem finiteNoiseSum_square_integral (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (c η : ℕ → Ω → ℝ) (R : ℕ) (C H : ℝ≥0) (v : ℝ)
    (hc : ∀ i < R, StronglyMeasurable[ℱ i] (c i))
    (hη : ∀ i < R, StronglyMeasurable[ℱ (i + 1)] (η i))
    (hcb : ∀ i < R, ∀ z, |c i z| ≤ C) (hηb : ∀ i < R, ∀ z, |η i z| ≤ H)
    (hcenter : ∀ i < R, P[η i | ℱ i] =ᵐ[P] 0)
    (hvar : ∀ i < R, P[(fun z => η i z ^ 2) | ℱ i] =ᵐ[P] fun _ => v) :
    (∫ z, finiteNoiseSum c η R z ^ 2 ∂P) =
      v * ∫ z, ∑ i ∈ Finset.range R, c i z ^ 2 ∂P := by
  have hcm (i : ℕ) (hi : i < R) : StronglyMeasurable (c i) := (hc i hi).mono (ℱ.le i)
  have hηm (i : ℕ) (hi : i < R) : StronglyMeasurable (η i) := (hη i hi).mono (ℱ.le (i + 1))
  have hci (i : ℕ) (hi : i < R) :=
    integrable_real_pow_of_bound P (c i) (hcm i hi) C (hcb i hi) 2
  have hηi (i : ℕ) (hi : i < R) : Integrable (η i) P := by
    apply Integrable.of_bound (hηm i hi).aestronglyMeasurable (H : ℝ)
    exact Filter.Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hηb i hi z
  have hη2i (i : ℕ) (hi : i < R) :=
    integrable_real_pow_of_bound P (η i) (hηm i hi) H (hηb i hi) 2
  have hd2i (i : ℕ) (hi : i < R) : Integrable (fun z => c i z ^ 2 * η i z ^ 2) P := by
    apply (hη2i i hi).bdd_mul ((hcm i hi).pow 2).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      change ‖c i z ^ 2‖ ≤ (C : ℝ) ^ 2
      rw [norm_pow, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcb i hi z) 2
  have hd2 (i : ℕ) (hi : i < R) :
      (∫ z, c i z ^ 2 * η i z ^ 2 ∂P) = v * ∫ z, c i z ^ 2 ∂P :=
    integral_past_mul_noise_square P ℱ i (fun z => c i z ^ 2) (η i) v
      ((hc i hi).pow 2) (hci i hi) (hη2i i hi) (hd2i i hi) (hvar i hi)
  have hSm (n : ℕ) (hn : n ≤ R) : StronglyMeasurable[ℱ n] (finiteNoiseSum c η n) :=
    stronglyMeasurable_finiteNoiseSum ℱ c η n (fun i hi => hc i (hi.trans_le hn))
      (fun i hi => hη i (hi.trans_le hn))
  have hSb (n : ℕ) (hn : n ≤ R) (z : Ω) :
      |finiteNoiseSum c η n z| ≤ n * ((C : ℝ) * H) :=
    finiteNoiseSum_abs_le c η n C H C.property
      (fun i hi => hcb i (hi.trans_le hn)) (fun i hi => hηb i (hi.trans_le hn)) z
  have hS2i (n : ℕ) (hn : n ≤ R) :=
    integrable_real_pow_of_bound P (finiteNoiseSum c η n) ((hSm n hn).mono (ℱ.le n))
      (n * ((C : ℝ) * H)) (hSb n hn) 2
  have hcrossi (i : ℕ) (hi : i < R) :
      Integrable (fun z => (finiteNoiseSum c η i z * c i z) * η i z) P := by
    apply (hηi i hi).bdd_mul
      (((hSm i hi.le).mul (hc i hi)).mono (ℱ.le i)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      change ‖finiteNoiseSum c η i z * c i z‖ ≤ (i * ((C : ℝ) * H)) * C
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hSb i hi.le z) (hcb i hi z) (abs_nonneg _) (by positivity)
  have hcross (i : ℕ) (hi : i < R) :
      (∫ z, (finiteNoiseSum c η i z * c i z) * η i z ∂P) = 0 :=
    integral_past_mul_noise_zero P ℱ i (fun z => finiteNoiseSum c η i z * c i z) (η i)
      ((hSm i hi.le).mul (hc i hi)) (hηi i hi) (hcrossi i hi) (hcenter i hi)
  have hstep (i : ℕ) (hi : i < R) :
      (∫ z, finiteNoiseSum c η (i + 1) z ^ 2 ∂P) =
        (∫ z, finiteNoiseSum c η i z ^ 2 ∂P) + v * ∫ z, c i z ^ 2 ∂P := by
    have heq : (fun z => finiteNoiseSum c η (i + 1) z ^ 2) =
        fun z => (finiteNoiseSum c η i z ^ 2 +
          2 * ((finiteNoiseSum c η i z * c i z) * η i z)) + c i z ^ 2 * η i z ^ 2 := by
      funext z
      rw [finiteNoiseSum_succ]
      ring
    have hA := integral_add (hS2i i hi.le) ((hcrossi i hi).const_mul 2)
    have hB := integral_add ((hS2i i hi.le).add ((hcrossi i hi).const_mul 2)) (hd2i i hi)
    simp only [Pi.add_apply] at hA hB
    rw [heq, hB, hA, integral_const_mul,
      hcross i hi, hd2 i hi, mul_zero, add_zero]
  have hprefix (n : ℕ) (hn : n ≤ R) :
      (∫ z, finiteNoiseSum c η n z ^ 2 ∂P) =
        v * ∑ i ∈ Finset.range n, ∫ z, c i z ^ 2 ∂P := by
    induction n with
    | zero => simp only [finiteNoiseSum_zero, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0),
        integral_zero, Finset.range_zero, Finset.sum_empty, mul_zero]
    | succ n ih =>
      rw [hstep n (Nat.lt_of_succ_le hn), ih (Nat.le_of_succ_le hn), Finset.sum_range_succ]
      ring
  rw [hprefix R le_rfl, integral_finsetSum _ (fun i hi => hci i (Finset.mem_range.mp hi))]

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs.Reveal
end

section
/- Adapted from the Path Overlap Lean formalization, PredictableVarianceCap. See the unit credit record. -/

/-! Deterministic variance caps at a finite reveal horizon. -/
open scoped BigOperators
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs.Reveal
public section

@[expose] noncomputable def finiteVarianceSum (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, b i

@[expose] noncomputable def cappedVarianceSum (b : ℕ → ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, if finiteVarianceSum b (i + 1) ≤ a then b i else 0

theorem finiteVarianceSum_zero (b : ℕ → ℝ) : finiteVarianceSum b 0 = 0 := by
  simp only [finiteVarianceSum, Finset.range_zero, Finset.sum_empty]

theorem finiteVarianceSum_succ (b : ℕ → ℝ) (n : ℕ) :
    finiteVarianceSum b (n + 1) = finiteVarianceSum b n + b n := by
  exact Finset.sum_range_succ b n

theorem finiteVarianceSum_nonneg (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i) (n : ℕ) :
    0 ≤ finiteVarianceSum b n := Finset.sum_nonneg (fun i _ => hb i)

theorem finiteVarianceSum_mono (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i) :
    Monotone (finiteVarianceSum b) := by
  intro m n hmn
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) (fun i _ _ => hb i)

theorem cappedVarianceSum_zero (b : ℕ → ℝ) (a : ℝ) : cappedVarianceSum b a 0 = 0 := by
  simp only [cappedVarianceSum, Finset.range_zero, Finset.sum_empty]

theorem cappedVarianceSum_succ (b : ℕ → ℝ) (a : ℝ) (n : ℕ) :
    cappedVarianceSum b a (n + 1) = cappedVarianceSum b a n +
      if finiteVarianceSum b (n + 1) ≤ a then b n else 0 := by
  exact Finset.sum_range_succ _ n

theorem cappedVarianceSum_nonneg (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i) (a : ℝ) (n : ℕ) :
    0 ≤ cappedVarianceSum b a n := by
  exact Finset.sum_nonneg (fun i _ => by split_ifs; exact hb i; exact le_rfl)

theorem cappedVarianceSum_le (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i)
    (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    cappedVarianceSum b a n ≤ min (finiteVarianceSum b n) a := by
  have hB (k : ℕ) : cappedVarianceSum b a k ≤ finiteVarianceSum b k := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs <;> simp only [le_refl, hb]
  apply le_min (hB n)
  induction n with
  | zero => simpa only [cappedVarianceSum_zero] using ha
  | succ n ih =>
    rw [cappedVarianceSum_succ]
    split_ifs with h
    · exact (add_le_add (hB n) (le_refl (b n))).trans ((finiteVarianceSum_succ b n).symm.le.trans h)
    · simpa only [add_zero] using ih

theorem cappedVarianceSum_eq_of_le (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i)
    (a : ℝ) (n : ℕ) (hn : finiteVarianceSum b n ≤ a) :
    cappedVarianceSum b a n = finiteVarianceSum b n := by
  apply Finset.sum_congr rfl
  intro i hi
  have h := (finiteVarianceSum_mono b hb (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).trans hn
  simp only [h, ↓reduceIte]

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs.Reveal
end

section
/- Adapted from the Path Overlap Lean formalization, FiniteNoiseVarianceCap. See the unit credit record. -/

/-! A predictable cap based on the next conditional variance. -/
open MeasureTheory
open scoped BigOperators NNReal
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs.Reveal
public section
variable {Ω : Type*}

@[expose] noncomputable def finiteNoiseVariance (v : ℝ≥0) (c : ℕ → Ω → ℝ)
    (n : ℕ) (z : Ω) : ℝ := ∑ i ∈ Finset.range n, (v : ℝ) * c i z ^ 2

@[expose] noncomputable def varianceCappedCoefficient (v : ℝ≥0) (c : ℕ → Ω → ℝ)
    (a : ℝ) (i : ℕ) (z : Ω) : ℝ :=
  if finiteNoiseVariance v c (i + 1) z ≤ a then c i z else 0

theorem finiteNoiseVariance_nonneg (v : ℝ≥0) (c : ℕ → Ω → ℝ) (n : ℕ) (z : Ω) :
    0 ≤ finiteNoiseVariance v c n z :=
  Finset.sum_nonneg (fun i _ => mul_nonneg v.property (sq_nonneg (c i z)))

theorem finiteNoiseVariance_mono (v : ℝ≥0) (c : ℕ → Ω → ℝ) (z : Ω) :
    Monotone (fun n => finiteNoiseVariance v c n z) :=
  finiteVarianceSum_mono (fun i => (v : ℝ) * c i z ^ 2)
    (fun i => mul_nonneg v.property (sq_nonneg (c i z)))

theorem varianceCappedCoefficient_abs_le (v : ℝ≥0) (c : ℕ → Ω → ℝ)
    (a : ℝ) (i : ℕ) (z : Ω) : |varianceCappedCoefficient v c a i z| ≤ |c i z| := by
  unfold varianceCappedCoefficient
  split_ifs <;> simp only [le_refl, abs_zero, abs_nonneg]

theorem finiteNoiseVariance_capped (v : ℝ≥0) (c : ℕ → Ω → ℝ) (a : ℝ) (n : ℕ) (z : Ω) :
    finiteNoiseVariance v (varianceCappedCoefficient v c a) n z =
      cappedVarianceSum (fun i => (v : ℝ) * c i z ^ 2) a n := by
  apply Finset.sum_congr rfl
  intro i _
  change (v : ℝ) * (if finiteNoiseVariance v c (i + 1) z ≤ a then c i z else 0) ^ 2 =
    if finiteNoiseVariance v c (i + 1) z ≤ a then (v : ℝ) * c i z ^ 2 else 0
  split_ifs <;> ring

theorem finiteNoiseVariance_capped_le (v : ℝ≥0) (c : ℕ → Ω → ℝ) (a : ℝ)
    (ha : 0 ≤ a) (n : ℕ) (z : Ω) :
    finiteNoiseVariance v (varianceCappedCoefficient v c a) n z ≤ min (finiteNoiseVariance v c n z) a := by
  rw [finiteNoiseVariance_capped]
  exact cappedVarianceSum_le _ (fun i => mul_nonneg v.property (sq_nonneg (c i z))) a ha n

theorem finiteNoiseSum_capped_eq (v : ℝ≥0) (c η : ℕ → Ω → ℝ) (a : ℝ)
    (n : ℕ) (z : Ω) (hn : finiteNoiseVariance v c n z ≤ a) :
    finiteNoiseSum (varianceCappedCoefficient v c a) η n z = finiteNoiseSum c η n z := by
  apply Finset.sum_congr rfl
  intro i hi
  have h := (finiteNoiseVariance_mono v c z (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).trans hn
  simp only [varianceCappedCoefficient, h, ↓reduceIte]

variable [mΩ : MeasurableSpace Ω]

omit mΩ in
theorem stronglyMeasurable_finiteNoiseVariance (m : MeasurableSpace Ω) (v : ℝ≥0)
    (c : ℕ → Ω → ℝ) (n : ℕ) (hc : ∀ i < n, StronglyMeasurable[m] (c i)) :
    StronglyMeasurable[m] (finiteNoiseVariance v c n) := by
  let : MeasurableSpace Ω := m
  apply Finset.stronglyMeasurable_fun_sum
  intro i hi
  exact ((hc i (Finset.mem_range.mp hi)).pow 2).const_mul v

theorem stronglyMeasurable_varianceCappedCoefficient (ℱ : Filtration ℕ mΩ) (v : ℝ≥0)
    (c : ℕ → Ω → ℝ) (R : ℕ) (hc : ∀ i < R, StronglyMeasurable[ℱ i] (c i))
    (a : ℝ) (i : ℕ) (hi : i < R) :
    StronglyMeasurable[ℱ i] (varianceCappedCoefficient v c a i) := by
  have hm : StronglyMeasurable[ℱ i] (finiteNoiseVariance v c (i + 1)) := by
    apply stronglyMeasurable_finiteNoiseVariance
    intro j hj
    have hji : j ≤ i := Nat.le_of_lt_succ hj
    exact (hc j (hji.trans_lt hi)).mono (ℱ.mono hji)
  exact StronglyMeasurable.ite (measurableSet_le hm.measurable measurable_const)
    (hc i hi) stronglyMeasurable_const

theorem finiteNoiseSum_square_integral_eq_variance (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (c η : ℕ → Ω → ℝ) (R : ℕ) (C H v : ℝ≥0)
    (hc : ∀ i < R, StronglyMeasurable[ℱ i] (c i))
    (hη : ∀ i < R, StronglyMeasurable[ℱ (i + 1)] (η i))
    (hcb : ∀ i < R, ∀ z, |c i z| ≤ C) (hηb : ∀ i < R, ∀ z, |η i z| ≤ H)
    (hcenter : ∀ i < R, P[η i | ℱ i] =ᵐ[P] 0)
    (hvar : ∀ i < R, P[(fun z => η i z ^ 2) | ℱ i] =ᵐ[P] fun _ => (v : ℝ)) :
    (∫ z, finiteNoiseSum c η R z ^ 2 ∂P) = ∫ z, finiteNoiseVariance v c R z ∂P := by
  rw [finiteNoiseSum_square_integral P ℱ c η R C H v hc hη hcb hηb hcenter hvar]
  have heq : finiteNoiseVariance v c R = fun z => (v : ℝ) * ∑ i ∈ Finset.range R, c i z ^ 2 := by
    funext z
    exact (Finset.mul_sum _ _ _).symm
  rw [heq, integral_const_mul]

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs.Reveal
end

section
/- Adapted from the Path Overlap Lean formalization, FiniteNoiseTail. See the unit credit record. -/

/-! A finite-horizon terminal tail bound from a predictable variance cap. -/
open MeasureTheory Set
open scoped BigOperators NNReal ENNReal
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs.Reveal
public section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem min_div_level (b a : ℝ) (ha : 0 < a) :
    min (b / a) 1 = min b a / a := by
  by_cases h : b ≤ a
  · rw [min_eq_left h, min_eq_left ((div_le_one ha).mpr h)]
  · have h' : a ≤ b := (lt_of_not_ge h).le
    rw [min_eq_right h', min_eq_right ((one_le_div ha).mpr h'), div_self ha.ne']

theorem finiteNoiseSum_tail_bound (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (c η : ℕ → Ω → ℝ) (R : ℕ) (C H v : ℝ≥0)
    (hc : ∀ i < R, StronglyMeasurable[ℱ i] (c i))
    (hη : ∀ i < R, StronglyMeasurable[ℱ (i + 1)] (η i))
    (hcb : ∀ i < R, ∀ z, |c i z| ≤ C) (hηb : ∀ i < R, ∀ z, |η i z| ≤ H)
    (hcenter : ∀ i < R, P[η i | ℱ i] =ᵐ[P] 0)
    (hvar : ∀ i < R, P[(fun z => η i z ^ 2) | ℱ i] =ᵐ[P] fun _ => (v : ℝ))
    (a : ℝ) (ha : 0 < a) :
    P {z | a < |finiteNoiseSum c η R z|} ≤
      (∫⁻ z, ENNReal.ofReal (min (finiteNoiseVariance v c R z / a ^ 2) 1) ∂P) +
        P {z | a ^ 2 < finiteNoiseVariance v c R z} := by
  let ca := varianceCappedCoefficient v c (a ^ 2)
  let B := finiteNoiseVariance v c R
  let Sa := finiteNoiseSum ca η R
  let Ba := finiteNoiseVariance v ca R
  let K := fun z => min (B z / a ^ 2) 1
  let L := fun z => min (B z) (a ^ 2)
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hcam (i : ℕ) (hi : i < R) : StronglyMeasurable[ℱ i] (ca i) :=
    stronglyMeasurable_varianceCappedCoefficient ℱ v c R hc (a ^ 2) i hi
  have hcab (i : ℕ) (hi : i < R) (z : Ω) : |ca i z| ≤ C :=
    (varianceCappedCoefficient_abs_le v c (a ^ 2) i z).trans (hcb i hi z)
  have hSm : StronglyMeasurable Sa :=
    (stronglyMeasurable_finiteNoiseSum ℱ ca η R hcam hη).mono (ℱ.le R)
  have hSi : Integrable (fun z => Sa z ^ 2) P :=
    integrable_real_pow_of_bound P Sa hSm (R * ((C : ℝ) * H))
      (finiteNoiseSum_abs_le ca η R C H C.property hcab hηb) 2
  have hcm (i : ℕ) (hi : i < R) : StronglyMeasurable (c i) := (hc i hi).mono (ℱ.le i)
  have hB : StronglyMeasurable B := stronglyMeasurable_finiteNoiseVariance mΩ v c R hcm
  have hB0 (z : Ω) : 0 ≤ B z := finiteNoiseVariance_nonneg v c R z
  have hBa : Integrable Ba P := by
    apply integrable_finsetSum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact (integrable_real_pow_of_bound P (ca i) ((hcam i hi').mono (ℱ.le i))
      C (hcab i hi') 2).const_mul v
  have hL : Integrable L P := by
    apply Integrable.of_bound (hB.measurable.min measurable_const).stronglyMeasurable.aestronglyMeasurable (a ^ 2)
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hB0 z) ha2.le)]
      exact min_le_right _ _
  have hK0 (z : Ω) : 0 ≤ K z := le_min (div_nonneg (hB0 z) ha2.le) zero_le_one
  have hK : Integrable K P := by
    apply Integrable.of_bound
      ((hB.measurable.div_const (a ^ 2)).min measurable_const).stronglyMeasurable.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hK0 z)]
      exact min_le_right _ _
  have hiso : (∫ z, Sa z ^ 2 ∂P) = ∫ z, Ba z ∂P :=
    finiteNoiseSum_square_integral_eq_variance P ℱ ca η R C H v hcam hη hcab hηb hcenter hvar
  have hcap : (∫ z, Ba z ∂P) ≤ ∫ z, L z ∂P :=
    integral_mono hBa hL (finiteNoiseVariance_capped_le v c (a ^ 2) ha2.le R)
  have hnorm : (∫ z, L z ∂P) / a ^ 2 = ∫ z, K z ∂P := by
    have heq : K = fun z => L z * (a ^ 2)⁻¹ := by
      funext z
      change min (B z / a ^ 2) 1 = min (B z) (a ^ 2) * (a ^ 2)⁻¹
      rw [min_div_level _ _ ha2, div_eq_mul_inv]
    rw [heq, integral_mul_const, div_eq_mul_inv]
  let A := {z | a ^ 2 ≤ Sa z ^ 2}
  let D := {z | a ^ 2 < B z}
  have hmarkov : P.real A ≤ ∫ z, K z ∂P := by
    have h := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall (fun z => sq_nonneg (Sa z))) hSi (a ^ 2)
    have h' : P.real A ≤ (∫ z, Sa z ^ 2 ∂P) / a ^ 2 := by
      apply (le_div_iff₀ ha2).mpr
      simpa only [mul_comm] using h
    rw [hiso] at h'
    exact h'.trans ((div_le_div_of_nonneg_right hcap ha2.le).trans_eq hnorm)
  have hsubset : {z | a < |finiteNoiseSum c η R z|} ⊆ A ∪ D := by
    intro z hz
    by_cases hv : a ^ 2 < B z
    · exact Or.inr hv
    · apply Or.inl
      change a ^ 2 ≤ Sa z ^ 2
      have heq := finiteNoiseSum_capped_eq v c η (a ^ 2) R z (le_of_not_gt hv)
      change Sa z = finiteNoiseSum c η R z at heq
      rw [heq]
      have hs := sq_abs (finiteNoiseSum c η R z)
      have hs0 := abs_nonneg (finiteNoiseSum c η R z)
      change a < |finiteNoiseSum c η R z| at hz
      nlinarith only [hz, hs, hs0, ha]
  have hreal : P.real {z | a < |finiteNoiseSum c η R z|} ≤
      (∫ z, K z ∂P) + P.real D :=
    (measureReal_mono hsubset).trans ((measureReal_union_le A D).trans (add_le_add hmarkov le_rfl))
  have h := ENNReal.ofReal_le_ofReal hreal
  rw [ofReal_measureReal, ENNReal.ofReal_add (integral_nonneg hK0) measureReal_nonneg,
    ofReal_integral_eq_lintegral_ofReal hK (Filter.Eventually.of_forall hK0), ofReal_measureReal] at h
  exact h

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs.Reveal
end

section
/- Adapted from the Path Overlap Lean formalization, TerminalTailKernel. See the unit credit record. -/

/-! Scalar tail kernels for a terminal square-root moment estimate. -/
open MeasureTheory Set
open scoped ENNReal NNReal
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs.Reveal
public section

theorem terminal_rpow_neg_two (t : ℝ) : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
  change t ^ (-(2 : ℕ) : ℝ) = (t ^ 2)⁻¹
  rw [Real.rpow_neg_natCast, zpow_neg, zpow_natCast]

theorem integral_Ioi_div_square (s r : ℝ) (hr : 0 < r) :
    (∫ t : ℝ in Ioi r, s / t ^ 2) = s / r := by
  have heq : (fun t : ℝ => s / t ^ 2) = fun t => s * t ^ (-2 : ℝ) := by
    funext t
    rw [terminal_rpow_neg_two]
    ring
  rw [heq, integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hr]
  norm_num [Real.rpow_neg_one, div_eq_mul_inv]

theorem integrableOn_Ioi_div_square (s r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => s / t ^ 2) (Ioi r) := by
  have heq : (fun t : ℝ => s / t ^ 2) = fun t => s * t ^ (-2 : ℝ) := by
    funext t
    rw [terminal_rpow_neg_two]
    ring
  rw [heq]
  exact (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hr).const_mul s

theorem lintegral_Ioi_ofReal_div_square (s r : ℝ) (hs : 0 ≤ s) (hr : 0 < r) :
    (∫⁻ t : ℝ in Ioi r, ENNReal.ofReal (s / t ^ 2)) = ENNReal.ofReal (s / r) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_div_square s r hr)
    (Filter.Eventually.of_forall fun t => div_nonneg hs (sq_nonneg t)), integral_Ioi_div_square s r hr]

theorem terminal_tail_kernel_le (b t : ℝ) (hb : 0 ≤ b)
    (ht : Real.sqrt (Real.sqrt b) < t) :
    min (b / t ^ 4) 1 ≤ Real.sqrt b / t ^ 2 := by
  have ht0 : 0 < t := (Real.sqrt_nonneg _).trans_lt ht
  have hst : Real.sqrt b ≤ t ^ 2 := by
    have h := Real.sq_sqrt (Real.sqrt_nonneg b)
    nlinarith only [sq_nonneg (t - Real.sqrt (Real.sqrt b)), h, ht, Real.sqrt_nonneg (Real.sqrt b)]
  have hdiv0 : 0 ≤ Real.sqrt b / t ^ 2 := div_nonneg (Real.sqrt_nonneg b) (sq_nonneg t)
  have hdiv1 : Real.sqrt b / t ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos ht0)).mpr hst
  have heq : b / t ^ 4 = (Real.sqrt b / t ^ 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hb]
    ring
  exact (min_le_left _ _).trans (heq.le.trans (by nlinarith only [hdiv0, hdiv1]))

theorem lintegral_terminal_tail_kernel (b : ℝ) (hb : 0 ≤ b) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (min (b / t ^ 4) 1)) ≤
      2 * ENNReal.ofReal (Real.sqrt (Real.sqrt b)) := by
  by_cases hb0 : b = 0
  · simp only [hb0, zero_div, min_eq_left (zero_le_one), ENNReal.ofReal_zero,
      lintegral_zero, Real.sqrt_zero, mul_zero, le_refl]
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  let r := Real.sqrt (Real.sqrt b)
  have hr : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hbpos)
  rw [← Ioc_union_Ioi_eq_Ioi hr.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  have hsmall : (∫⁻ t : ℝ in Ioc 0 r, ENNReal.ofReal (min (b / t ^ 4) 1)) ≤ ENNReal.ofReal r := by
    calc
      _ ≤ ∫⁻ _t : ℝ in Ioc 0 r, (1 : ℝ≥0∞) :=
        lintegral_mono (fun t => (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq ENNReal.ofReal_one)
      _ = ENNReal.ofReal r := by rw [setLIntegral_one, Real.volume_Ioc, sub_zero]
  have hlarge : (∫⁻ t : ℝ in Ioi r, ENNReal.ofReal (min (b / t ^ 4) 1)) ≤ ENNReal.ofReal r := by
    calc
      _ ≤ ∫⁻ t : ℝ in Ioi r, ENNReal.ofReal (Real.sqrt b / t ^ 2) := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro t ht
        exact ENNReal.ofReal_le_ofReal (terminal_tail_kernel_le b t hb ht)
      _ = ENNReal.ofReal (Real.sqrt b / r) := lintegral_Ioi_ofReal_div_square _ _ (Real.sqrt_nonneg _) hr
      _ = ENNReal.ofReal r := by
        congr 1
        apply (div_eq_iff hr.ne').mpr
        simpa only [r, pow_two] using (Real.sq_sqrt (Real.sqrt_nonneg b)).symm
  calc
    _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := add_le_add hsmall hlarge
    _ = 2 * ENNReal.ofReal r := (two_mul _).symm

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs.Reveal
end

section
/- Adapted from the Path Overlap Lean formalization, TerminalTailMoment. See the unit credit record. -/

/-! From a capped second-moment tail bound to a terminal square-root estimate. -/
open MeasureTheory Set
open scoped ENNReal NNReal
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs.Reveal
public section
variable {Ω : Type*} [MeasurableSpace Ω]

theorem fourth_root_tail_iff (b t : ℝ) (ht : 0 ≤ t) :
    t < Real.sqrt (Real.sqrt b) ↔ t ^ 4 < b := by
  rw [Real.lt_sqrt ht, Real.lt_sqrt (sq_nonneg t)]
  norm_num [← pow_mul]

theorem terminal_sqrt_moment_of_tail_bound (P : Measure Ω) [IsProbabilityMeasure P]
    (X B : Ω → ℝ) (hX : Measurable X) (hB : Measurable B)
    (hB0 : ∀ z, 0 ≤ B z)
    (htail : ∀ a : ℝ, 0 < a →
      P {z | a < X z} ≤ (∫⁻ z, ENNReal.ofReal (min (B z / a ^ 2) 1) ∂P) +
        P {z | a ^ 2 < B z}) :
    (∫⁻ z, ENNReal.ofReal (Real.sqrt (X z)) ∂P) ≤
      3 * (∫⁻ z, ENNReal.ofReal (Real.sqrt (Real.sqrt (B z))) ∂P) := by
  let K := fun (t : ℝ) (z : Ω) => ENNReal.ofReal (min (B z / t ^ 4) 1)
  let Q := fun t : ℝ => P {z | t < Real.sqrt (Real.sqrt (B z))}
  have hm : Measurable (Function.uncurry K) :=
    (((hB.comp measurable_snd).div (measurable_fst.pow_const 4)).min measurable_const).ennreal_ofReal
  have hKm : Measurable (fun t => ∫⁻ z, K t z ∂P) := hm.lintegral_prod_right
  have hQm : Measurable Q := by
    apply Antitone.measurable
    intro s t hst
    exact measure_mono (fun z hz => hst.trans_lt hz)
  have hfirst : (∫⁻ t : ℝ in Ioi 0, ∫⁻ z, K t z ∂P) ≤
      2 * (∫⁻ z, ENNReal.ofReal (Real.sqrt (Real.sqrt (B z))) ∂P) := by
    calc
      _ = ∫⁻ z, (∫⁻ t : ℝ in Ioi 0, K t z) ∂P := lintegral_lintegral_swap hm.aemeasurable
      _ ≤ ∫⁻ z, 2 * ENNReal.ofReal (Real.sqrt (Real.sqrt (B z))) ∂P :=
        lintegral_mono (fun z => lintegral_terminal_tail_kernel (B z) (hB0 z))
      _ = _ := lintegral_const_mul' _ _ (by norm_num)
  have hsecond : (∫⁻ t : ℝ in Ioi 0, Q t) =
      ∫⁻ z, ENNReal.ofReal (Real.sqrt (Real.sqrt (B z))) ∂P :=
    (lintegral_eq_lintegral_meas_lt P (Filter.Eventually.of_forall (fun z => Real.sqrt_nonneg _))
      hB.sqrt.sqrt.aemeasurable).symm
  rw [lintegral_eq_lintegral_meas_lt P
    (Filter.Eventually.of_forall (fun z => Real.sqrt_nonneg _)) hX.sqrt.aemeasurable]
  calc
    _ ≤ ∫⁻ t : ℝ in Ioi 0, ((∫⁻ z, K t z ∂P) + Q t) := by
      apply setLIntegral_mono' measurableSet_Ioi
      intro t ht
      have h := htail (t ^ 2) (sq_pos_of_pos ht)
      have he1 : {z | t < Real.sqrt (X z)} = {z | t ^ 2 < X z} := by
        ext z
        exact Real.lt_sqrt ht.le
      have he2 : {z | (t ^ 2) ^ 2 < B z} = {z | t < Real.sqrt (Real.sqrt (B z))} := by
        ext z
        change (t ^ 2) ^ 2 < B z ↔ t < Real.sqrt (Real.sqrt (B z))
        rw [fourth_root_tail_iff (B z) t ht.le]
        norm_num [← pow_mul]
      rw [he1]
      rw [he2] at h
      simpa only [K, Q, ← pow_mul, show 2 * 2 = 4 from rfl] using h
    _ = (∫⁻ t : ℝ in Ioi 0, ∫⁻ z, K t z ∂P) + ∫⁻ t : ℝ in Ioi 0, Q t :=
      lintegral_add_left hKm _
    _ ≤ 2 * (∫⁻ z, ENNReal.ofReal (Real.sqrt (Real.sqrt (B z))) ∂P) +
        ∫⁻ z, ENNReal.ofReal (Real.sqrt (Real.sqrt (B z))) ∂P := by
      rw [hsecond]
      exact add_le_add hfirst le_rfl
    _ = _ := by ring

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs.Reveal
end

section
/- Adapted from the Path Overlap Lean formalization, TerminalNoiseMoment. See the unit credit record. -/

/-! The terminal square-root estimate, with predictable coefficient cutoffs removed. -/
open MeasureTheory Filter
open scoped BigOperators NNReal ENNReal Topology
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs.Reveal
public section
variable {Ω : Type*}

@[expose] noncomputable def clippedNoiseCoefficient (c : ℕ → Ω → ℝ)
    (ℓ i : ℕ) (z : Ω) : ℝ := if |c i z| ≤ (ℓ : ℝ) then c i z else 0

theorem clippedNoiseCoefficient_abs_le (c : ℕ → Ω → ℝ) (ℓ i : ℕ) (z : Ω) :
    |clippedNoiseCoefficient c ℓ i z| ≤ ℓ := by
  unfold clippedNoiseCoefficient
  split_ifs with h
  · exact h
  · simp only [abs_zero, Nat.cast_nonneg]

theorem finiteNoiseVariance_clipped_le (v : ℝ≥0) (c : ℕ → Ω → ℝ)
    (ℓ R : ℕ) (z : Ω) :
    finiteNoiseVariance v (clippedNoiseCoefficient c ℓ) R z ≤ finiteNoiseVariance v c R z := by
  apply Finset.sum_le_sum
  intro i _
  change (v : ℝ) * (if |c i z| ≤ (ℓ : ℝ) then c i z else 0) ^ 2 ≤ (v : ℝ) * c i z ^ 2
  split_ifs
  · exact le_rfl
  · simp only [zero_pow (by decide : 2 ≠ 0), mul_zero]
    positivity

theorem finiteNoiseSum_clipped_eventually_eq (c η : ℕ → Ω → ℝ) (R : ℕ) (z : Ω) :
    ∀ᶠ ℓ : ℕ in atTop, finiteNoiseSum (clippedNoiseCoefficient c ℓ) η R z = finiteNoiseSum c η R z := by
  obtain ⟨L, hL⟩ := exists_nat_ge (∑ i ∈ Finset.range R, |c i z|)
  refine eventually_atTop.mpr ⟨L, fun ℓ hℓ => ?_⟩
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : |c i z| ≤ ∑ j ∈ Finset.range R, |c j z| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (c j z)) hi
  have hb : |c i z| ≤ (ℓ : ℝ) := hi'.trans (hL.trans (by exact_mod_cast hℓ))
  simp only [clippedNoiseCoefficient, hb, ↓reduceIte]

variable [mΩ : MeasurableSpace Ω]

theorem stronglyMeasurable_clippedNoiseCoefficient (ℱ : Filtration ℕ mΩ)
    (c : ℕ → Ω → ℝ) (ℓ i : ℕ) (hc : StronglyMeasurable[ℱ i] (c i)) :
    StronglyMeasurable[ℱ i] (clippedNoiseCoefficient c ℓ i) := by
  let : MeasurableSpace Ω := ℱ i
  exact StronglyMeasurable.ite
    (measurableSet_le (continuous_abs.measurable.comp hc.measurable) measurable_const)
    hc stronglyMeasurable_const

theorem lintegral_sqrt_finiteNoiseSum_le_of_bounded (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (c η : ℕ → Ω → ℝ) (R : ℕ) (C H v : ℝ≥0)
    (hc : ∀ i < R, StronglyMeasurable[ℱ i] (c i))
    (hη : ∀ i < R, StronglyMeasurable[ℱ (i + 1)] (η i))
    (hcb : ∀ i < R, ∀ z, |c i z| ≤ C) (hηb : ∀ i < R, ∀ z, |η i z| ≤ H)
    (hcenter : ∀ i < R, P[η i | ℱ i] =ᵐ[P] 0)
    (hvar : ∀ i < R, P[(fun z => η i z ^ 2) | ℱ i] =ᵐ[P] fun _ => (v : ℝ)) :
    (∫⁻ z, ENNReal.ofReal (Real.sqrt |finiteNoiseSum c η R z|) ∂P) ≤
      3 * (∫⁻ z, ENNReal.ofReal (Real.sqrt (Real.sqrt (finiteNoiseVariance v c R z))) ∂P) := by
  have hS := ((stronglyMeasurable_finiteNoiseSum ℱ c η R hc hη).mono (ℱ.le R)).measurable
  have hB := (stronglyMeasurable_finiteNoiseVariance mΩ v c R
    (fun i hi => (hc i hi).mono (ℱ.le i))).measurable
  exact terminal_sqrt_moment_of_tail_bound P (fun z => |finiteNoiseSum c η R z|)
    (finiteNoiseVariance v c R) (continuous_abs.measurable.comp hS) hB
    (finiteNoiseVariance_nonneg v c R)
    (finiteNoiseSum_tail_bound P ℱ c η R C H v hc hη hcb hηb hcenter hvar)

theorem lintegral_sqrt_finiteNoiseSum_le (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (c η : ℕ → Ω → ℝ) (R : ℕ) (H v : ℝ≥0)
    (hc : ∀ i < R, StronglyMeasurable[ℱ i] (c i))
    (hη : ∀ i < R, StronglyMeasurable[ℱ (i + 1)] (η i))
    (hηb : ∀ i < R, ∀ z, |η i z| ≤ H)
    (hcenter : ∀ i < R, P[η i | ℱ i] =ᵐ[P] 0)
    (hvar : ∀ i < R, P[(fun z => η i z ^ 2) | ℱ i] =ᵐ[P] fun _ => (v : ℝ)) :
    (∫⁻ z, ENNReal.ofReal (Real.sqrt |finiteNoiseSum c η R z|) ∂P) ≤
      3 * (∫⁻ z, ENNReal.ofReal (Real.sqrt (Real.sqrt (finiteNoiseVariance v c R z))) ∂P) := by
  let f := fun (ℓ : ℕ) (z : Ω) =>
    ENNReal.ofReal (Real.sqrt |finiteNoiseSum (clippedNoiseCoefficient c ℓ) η R z|)
  have hcm (ℓ i : ℕ) (hi : i < R) : StronglyMeasurable[ℱ i] (clippedNoiseCoefficient c ℓ i) :=
    stronglyMeasurable_clippedNoiseCoefficient ℱ c ℓ i (hc i hi)
  have hfm (ℓ : ℕ) : Measurable (f ℓ) := by
    have hm := ((stronglyMeasurable_finiteNoiseSum ℱ (clippedNoiseCoefficient c ℓ) η R
      (hcm ℓ) hη).mono (ℱ.le R)).measurable
    exact (continuous_abs.measurable.comp hm).sqrt.ennreal_ofReal
  have hbound (ℓ : ℕ) : (∫⁻ z, f ℓ z ∂P) ≤
      3 * (∫⁻ z, ENNReal.ofReal (Real.sqrt (Real.sqrt (finiteNoiseVariance v c R z))) ∂P) := by
    have h := lintegral_sqrt_finiteNoiseSum_le_of_bounded P ℱ (clippedNoiseCoefficient c ℓ) η R
      (ℓ : ℝ≥0) H v (hcm ℓ) hη (fun i _ z => clippedNoiseCoefficient_abs_le c ℓ i z)
      hηb hcenter hvar
    refine h.trans ?_
    gcongr with z
    exact finiteNoiseVariance_clipped_le v c ℓ R z
  have hlim (z : Ω) : liminf (fun ℓ => f ℓ z) atTop =
      ENNReal.ofReal (Real.sqrt |finiteNoiseSum c η R z|) := by
    have he : (fun ℓ => f ℓ z) =ᶠ[atTop] fun _ => ENNReal.ofReal (Real.sqrt |finiteNoiseSum c η R z|) := by
      filter_upwards [finiteNoiseSum_clipped_eventually_eq c η R z] with ℓ hℓ
      simp only [f, hℓ]
    exact (tendsto_const_nhds.congr' he.symm).liminf_eq
  calc
    _ = ∫⁻ z, liminf (fun ℓ => f ℓ z) atTop ∂P := lintegral_congr (fun z => (hlim z).symm)
    _ ≤ liminf (fun ℓ => ∫⁻ z, f ℓ z ∂P) atTop := lintegral_liminf_le hfm
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hbound)

theorem integral_sqrt_finiteNoiseSum_le (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (c η : ℕ → Ω → ℝ) (R : ℕ) (H v : ℝ≥0)
    (hc : ∀ i < R, StronglyMeasurable[ℱ i] (c i))
    (hη : ∀ i < R, StronglyMeasurable[ℱ (i + 1)] (η i))
    (hηb : ∀ i < R, ∀ z, |η i z| ≤ H)
    (hcenter : ∀ i < R, P[η i | ℱ i] =ᵐ[P] 0)
    (hvar : ∀ i < R, P[(fun z => η i z ^ 2) | ℱ i] =ᵐ[P] fun _ => (v : ℝ))
    (hroot : Integrable (fun z => Real.sqrt (Real.sqrt (finiteNoiseVariance v c R z))) P) :
    Integrable (fun z => Real.sqrt |finiteNoiseSum c η R z|) P ∧
      (∫ z, Real.sqrt |finiteNoiseSum c η R z| ∂P) ≤
        3 * (∫ z, Real.sqrt (Real.sqrt (finiteNoiseVariance v c R z)) ∂P) := by
  have h := lintegral_sqrt_finiteNoiseSum_le P ℱ c η R H v hc hη hηb hcenter hvar
  have hS := ((stronglyMeasurable_finiteNoiseSum ℱ c η R hc hη).mono (ℱ.le R)).measurable
  have hm := (continuous_abs.measurable.comp hS).sqrt.stronglyMeasurable.aestronglyMeasurable (μ := P)
  have hfini : HasFiniteIntegral (fun z => Real.sqrt |finiteNoiseSum c η R z|) P := by
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun z => Real.sqrt_nonneg _))]
    exact lt_of_le_of_lt h (ENNReal.mul_lt_top (by norm_num) hroot.lintegral_lt_top)
  have hi : Integrable (fun z => Real.sqrt |finiteNoiseSum c η R z|) P := ⟨hm, hfini⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun z => Real.sqrt_nonneg _)),
    ← ofReal_integral_eq_lintegral_ofReal hroot (Filter.Eventually.of_forall (fun z => Real.sqrt_nonneg _))] at h
  have h' : ENNReal.ofReal (∫ z, Real.sqrt |finiteNoiseSum c η R z| ∂P) ≤
      ENNReal.ofReal (3 * (∫ z, Real.sqrt (Real.sqrt (finiteNoiseVariance v c R z)) ∂P)) := by
    simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat] using h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h'

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs.Reveal
end
