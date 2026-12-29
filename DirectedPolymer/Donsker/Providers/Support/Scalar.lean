module
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
ATLAS-LICENSE file in docs/verification/donsker-v1.

Adapted on 22 December 2026 from MathlibExt/Probability/Donsker.lean
at ATLAS 035e1808ca0c8983682b74153a02628d616d77ce.
Retained polygonal paths, block helpers and tightness. Changed namespace,
imports and visibility of selected internal lemmas for vector use.
-/

import Mathlib.Tactic.FunProp
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal ProbabilityTheory Real

namespace DirectedPolymer.Internal.Donsker.Scalar
noncomputable section

/-- Clamps a real to `[0,1]`. -/
noncomputable def donskerClamp (x : ℝ) : ℝ :=
  min (max x 0) 1

/-- Weight `t ↦ clamp(n·t - i)` for the polygonal interpolation. -/
noncomputable def donskerWeight (n i : ℕ) (t : Set.Icc (0 : ℝ) 1) : ℝ :=
  donskerClamp ((n : ℝ) * t.val - (i : ℝ))

/-- Bundled continuous version of `donskerWeight` in `C([0,1],ℝ)`. -/
noncomputable def donskerWeightCM (n i : ℕ) : C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun := donskerWeight n i
  continuous_toFun := by
    unfold donskerWeight donskerClamp
    have h_val : Continuous (fun t : Set.Icc (0 : ℝ) 1 => (t.val : ℝ)) :=
      continuous_subtype_val
    have h_lin : Continuous (fun t : Set.Icc (0 : ℝ) 1 => (n : ℝ) * t.val - (i : ℝ)) := by
      fun_prop
    have h_clamp : Continuous (fun x : ℝ => min (max x 0) 1) := by
      fun_prop
    exact h_clamp.comp h_lin

private lemma donskerWeight_eq_one_of_lt_floor (n i : ℕ) (t : Set.Icc (0 : ℝ) 1)
    (hi : i < Nat.floor ((n : ℝ) * t.1)) : donskerWeight n i t = 1 := by
  have ha0 : 0 ≤ (n : ℝ) * t.1 := mul_nonneg (Nat.cast_nonneg n) t.2.1
  have hi' : (i : ℝ) + 1 ≤ (n : ℝ) * t.1 := by
    calc
      (i : ℝ) + 1 = ((i + 1 : ℕ) : ℝ) := by norm_num
      _ ≤ (Nat.floor ((n : ℝ) * t.1) : ℝ) := by exact_mod_cast hi
      _ ≤ (n : ℝ) * t.1 := Nat.floor_le ha0
  have hweight : 1 ≤ (n : ℝ) * t.1 - (i : ℝ) := by linarith
  simp [donskerWeight, donskerClamp, max_eq_left (le_trans zero_le_one hweight),
    min_eq_right hweight]

private lemma donskerWeight_floor (n : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    donskerWeight n (Nat.floor ((n : ℝ) * t.1)) t =
      (n : ℝ) * t.1 - Nat.floor ((n : ℝ) * t.1) := by
  have ha0 : 0 ≤ (n : ℝ) * t.1 := mul_nonneg (Nat.cast_nonneg n) t.2.1
  have hfrac0 := Nat.zero_le_self_sub_floor ha0
  have hfrac1 := (Nat.self_sub_floor_lt_one ((n : ℝ) * t.1)).le
  simp [donskerWeight, donskerClamp, max_eq_left hfrac0, min_eq_left hfrac1]

private lemma donskerWeight_eq_zero_of_floor_lt (n i : ℕ) (t : Set.Icc (0 : ℝ) 1)
    (hi : Nat.floor ((n : ℝ) * t.1) < i) : donskerWeight n i t = 0 := by
  have ha0 : 0 ≤ (n : ℝ) * t.1 := mul_nonneg (Nat.cast_nonneg n) t.2.1
  have hi' : (n : ℝ) * t.1 < (i : ℝ) := (Nat.floor_lt ha0).mp hi
  have hweight : (n : ℝ) * t.1 - (i : ℝ) ≤ 0 := by linarith
  simp [donskerWeight, donskerClamp, max_eq_right hweight]

private lemma donsker_weighted_sum_eq {Ω : Type*} (n : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω)
    (t : Set.Icc (0 : ℝ) 1) :
    (∑ i ∈ Finset.range n, X i ω * donskerWeight n i t) =
      (∑ i ∈ Finset.range (Nat.floor ((n : ℝ) * t.1)), X i ω) +
        if Nat.floor ((n : ℝ) * t.1) < n then
          X (Nat.floor ((n : ℝ) * t.1)) ω *
            ((n : ℝ) * t.1 - Nat.floor ((n : ℝ) * t.1))
        else 0 := by
  let m := Nat.floor ((n : ℝ) * t.1)
  have ha_le : (n : ℝ) * t.1 ≤ (n : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg n)
  have hm_le : m ≤ n := Nat.floor_le_of_le ha_le
  have hprefix : (∑ i ∈ Finset.range m, X i ω * donskerWeight n i t) =
      ∑ i ∈ Finset.range m, X i ω := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [donskerWeight_eq_one_of_lt_floor n i t (Finset.mem_range.mp hi)]
    simp
  by_cases hm_lt : m < n
  · have htail : (∑ i ∈ Finset.Ico (m + 1) n, X i ω * donskerWeight n i t) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [donskerWeight_eq_zero_of_floor_lt n i t]
      · simp
      · exact (Nat.succ_le_iff.mp (Finset.mem_Ico.mp hi).1)
    rw [← Finset.sum_range_add_sum_Ico (fun i => X i ω * donskerWeight n i t) hm_le,
      Finset.sum_eq_sum_Ico_succ_bot hm_lt, hprefix, donskerWeight_floor, htail]
    simp [m, hm_lt]
  · have hm_eq : m = n := le_antisymm hm_le (not_lt.mp hm_lt)
    change (∑ i ∈ Finset.range n, X i ω * donskerWeight n i t) =
      (∑ i ∈ Finset.range m, X i ω) +
        if m < n then X m ω * ((n : ℝ) * t.1 - m) else 0
    simp only [hm_lt, ↓reduceIte, add_zero]
    simpa [hm_eq] using hprefix

/-- Polygonal normalized partial-sum process as a `C([0,1],ℝ)`-valued variable. -/
noncomputable def donskerProcess {Ω : Type*} (n : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    C(Set.Icc (0 : ℝ) 1, ℝ) :=
  if n = 0 then 0
  else
    let sqrtInv : ℝ := (Real.sqrt (n : ℝ))⁻¹
    sqrtInv • (Finset.sum (Finset.range n) fun i => (X i ω) • donskerWeightCM n i)

/-- Explicit partial-sum interpolation formula for `donskerProcess`. -/
public theorem donskerProcess_apply_eq {Ω : Type*} (n : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω)
    (t : Set.Icc (0 : ℝ) 1) (hn : n ≠ 0) :
    donskerProcess n X ω t =
      ((∑ i ∈ Finset.range (Nat.floor ((n : ℝ) * t.1)), X i ω) +
        if Nat.floor ((n : ℝ) * t.1) < n then
          X (Nat.floor ((n : ℝ) * t.1)) ω *
            ((n : ℝ) * t.1 - Nat.floor ((n : ℝ) * t.1))
        else 0) / Real.sqrt (n : ℝ) := by
  simp only [donskerProcess, hn, ↓reduceIte]
  simp only [ContinuousMap.smul_apply, ContinuousMap.sum_apply]
  change (Real.sqrt (n : ℝ))⁻¹ *
      (∑ i ∈ Finset.range n, X i ω * donskerWeight n i t) = _
  rw [donsker_weighted_sum_eq]
  ring

public lemma donskerProcess_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hMeas : ∀ n, Measurable (X n)) (n : ℕ) :
    Measurable (fun ω => donskerProcess n X ω) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  by_cases hn : n = 0
  · simp [donskerProcess, hn]
  · simp only [donskerProcess, hn, ↓reduceIte, ContinuousMap.smul_apply,
      ContinuousMap.sum_apply]
    fun_prop

private lemma second_moment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : Ω → ℝ) (hX : AEMeasurable X P) (hmean : P[X] = 0) (hvar : Var[X; P] = 1) :
    P[X ^ 2] = 1 := by
  rw [← hvar, variance_eq_integral hX]
  simp [hmean]

public def bsize (a b : ℝ) (n : ℕ) : ℕ :=
  Nat.floor ((n : ℝ) * b) - Nat.floor ((n : ℝ) * a)

public def bsum {Ω : Type*} (a b : ℝ) (n : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ *
    ∑ i ∈ Finset.range (bsize a b n), X (Nat.floor ((n : ℝ) * a) + i) ω

public lemma bsum_eq_sub {Ω : Type*} (a b : ℝ) (hab : a ≤ b)
    (n : ℕ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    bsum a b n X ω = (Real.sqrt (n : ℝ))⁻¹ *
      ((∑ i ∈ Finset.range (Nat.floor ((n : ℝ) * b)), X i ω) -
        ∑ i ∈ Finset.range (Nat.floor ((n : ℝ) * a)), X i ω) := by
  have hfloor : Nat.floor ((n : ℝ) * a) ≤ Nat.floor ((n : ℝ) * b) :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg n))
  have hshift :
      (∑ i ∈ Finset.range
          (Nat.floor ((n : ℝ) * b) - Nat.floor ((n : ℝ) * a)),
          X (Nat.floor ((n : ℝ) * a) + i) ω) =
        ∑ i ∈ Finset.Ico (Nat.floor ((n : ℝ) * a)) (Nat.floor ((n : ℝ) * b)), X i ω :=
    (Finset.sum_Ico_eq_sum_range (fun i => X i ω)
      (Nat.floor ((n : ℝ) * a)) (Nat.floor ((n : ℝ) * b))).symm
  rw [bsum, bsize, hshift, Finset.sum_Ico_eq_sub (fun i => X i ω) hfloor]

private lemma floor_mul_div_tendsto (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (Nat.floor ((n : ℝ) * t) : ℝ) / (n : ℝ)) atTop (𝓝 t) := by
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun n : ℕ => t - ((n : ℝ))⁻¹) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hlt : (n : ℝ) * t < (Nat.floor ((n : ℝ) * t) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [inv_eq_one_div]
    apply (sub_le_iff_le_add).2
    rw [← add_div, le_div_iff₀ hnR]
    nlinarith
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hfl : (Nat.floor ((n : ℝ) * t) : ℝ) ≤ (n : ℝ) * t :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) ht)
    rw [div_le_iff₀ hnR]
    nlinarith

public lemma bsize_ratio_tendsto (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    Tendsto (fun n : ℕ => (bsize a b n : ℝ) / (n : ℝ)) atTop (𝓝 (b - a)) := by
  have hfloor (n : ℕ) : Nat.floor ((n : ℝ) * a) ≤ Nat.floor ((n : ℝ) * b) :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg n))
  have heq (n : ℕ) : (bsize a b n : ℝ) / (n : ℝ) =
      (Nat.floor ((n : ℝ) * b) : ℝ) / (n : ℝ) -
        (Nat.floor ((n : ℝ) * a) : ℝ) / (n : ℝ) := by
    rw [bsize, Nat.cast_sub (hfloor n)]
    ring
  simp_rw [heq]
  exact (floor_mul_div_tendsto b (ha.trans hab)).sub (floor_mul_div_tendsto a ha)

public lemma bsize_tendsto_atTop (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    Tendsto (bsize a b) atTop atTop := by
  have hratio := bsize_ratio_tendsto a b ha hab.le
  rw [tendsto_atTop]
  intro K
  have hd : 0 < b - a := sub_pos.mpr hab
  have hevent_ratio : ∀ᶠ n : ℕ in atTop,
      (b - a) / 2 < (bsize a b n : ℝ) / (n : ℝ) :=
    hratio.eventually (Ioi_mem_nhds (half_lt_self hd))
  have hevent_n : ∀ᶠ n : ℕ in atTop, (2 * K : ℝ) / (b - a) < n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [hevent_ratio, hevent_n, eventually_gt_atTop (0 : ℕ)] with n hr hn hn0
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hK : (K : ℝ) < (bsize a b n : ℕ) := by
    have hmul : (K : ℝ) < ((b - a) / 2) * n := by
      rw [div_lt_iff₀ hd] at hn
      nlinarith
    have hprod := mul_lt_mul_of_pos_right hr hnR
    rw [div_mul_cancel₀ _ hnR.ne'] at hprod
    exact hmul.trans hprod
  exact_mod_cast hK.le

public lemma tid_reindex
    {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {W : ℕ → Ω → E} {Y : Ω' → E}
    (h : TendstoInDistribution W atTop Y (fun _ => P) P')
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    TendstoInDistribution (fun n => W (m n)) atTop Y (fun _ => P) P' where
  forall_aemeasurable n := h.forall_aemeasurable (m n)
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := h.tendsto.comp hm

public lemma tid_of_identDistrib
    {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {W V : ℕ → Ω → E} {Y : Ω' → E}
    (h : TendstoInDistribution W atTop Y (fun _ => P) P')
    (hWV : ∀ n, IdentDistrib (W n) (V n) P P) :
    TendstoInDistribution V atTop Y (fun _ => P) P' where
  forall_aemeasurable n := (hWV n).aemeasurable_snd
  aemeasurable_limit := h.aemeasurable_limit
  tendsto := by
    refine h.tendsto.congr' (.of_forall fun n => ?_)
    apply Subtype.ext
    exact (hWV n).map_eq

public lemma shifted_ident
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hIndep : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (start m : ℕ) :
    IdentDistrib
      (fun ω => ∑ i ∈ Finset.range m, X (start + i) ω)
      (fun ω => ∑ i ∈ Finset.range m, X i ω) P P := by
  let A : Fin m → Ω → ℝ := fun i => X (start + i)
  let C : Fin m → Ω → ℝ := fun i => X i
  have hcomp : ∀ i : Fin m, IdentDistrib (A i) (C i) P P := by
    intro i
    exact (hIdent (start + i)).trans (hIdent i).symm
  have hA : iIndepFun A P := by
    exact hIndep.precomp (fun _ _ h => Fin.ext (Nat.add_left_cancel h))
  have hC : iIndepFun C P := by
    exact hIndep.precomp Fin.val_injective
  have hpi := IdentDistrib.pi hcomp hA hC
  have hsum := hpi.comp (u := fun z : Fin m → ℝ => ∑ i, z i) (by fun_prop)
  convert hsum using 1 <;> ext ω
  · exact (Fin.sum_univ_eq_sum_range (fun i => X (start + i) ω) m).symm
  · exact (Fin.sum_univ_eq_sum_range (fun i => X i ω) m).symm

private def psum {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range k, X i ω

private def level {Ω : Type*} (X : ℕ → Ω → ℝ) (a : ℝ) (k : ℕ) : Set Ω :=
  {ω | a ≤ |psum X k ω|}

private lemma measurable_psum {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (k : ℕ) :
    Measurable (psum X k) := by
  unfold psum
  fun_prop

private lemma measurableSet_level {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (a : ℝ) (k : ℕ) :
    MeasurableSet (level X a k) := by
  exact measurableSet_le measurable_const (measurable_psum X hX k).norm

private def firstHit {Ω : Type*} (X : ℕ → Ω → ℝ) (a : ℝ) (k : ℕ) : Set Ω :=
  disjointed (level X a) k

private lemma measurableSet_firstHit {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (a : ℝ) (k : ℕ) :
    MeasurableSet (firstHit X a k) := by
  exact MeasurableSet.disjointed (measurableSet_level X hX a) k

private def prefixTuple {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) :
    Ω → (Finset.range k → ℝ) :=
  fun ω i => X i ω

private def tailTuple {Ω : Type*} (X : ℕ → Ω → ℝ) (k n : ℕ) :
    Ω → (Finset.Ico k n → ℝ) :=
  fun ω i => X i ω

private def tuplePsum (k : ℕ) (z : Finset.range k → ℝ) (j : Fin (k + 1)) : ℝ :=
  ∑ i : Fin j, z ⟨i, Finset.mem_range.mpr
    (lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ j.isLt))⟩

private def tupleFirstHit (k : ℕ) (a : ℝ) : Set (Finset.range k → ℝ) :=
  {z | a ≤ |tuplePsum k z (Fin.last k)| ∧
    ∀ j : Fin k, |tuplePsum k z j.castSucc| < a}

private def tupleTailLarge (k n : ℕ) (a : ℝ) : Set (Finset.Ico k n → ℝ) :=
  {z | a < |∑ i, z i|}

private lemma tuplePsum_prefixTuple
    {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) (j : Fin (k + 1)) :
    tuplePsum k (prefixTuple X k ω) j = psum X j ω := by
  rw [tuplePsum, psum]
  simpa [prefixTuple] using
    (Fin.sum_univ_eq_sum_range (fun i => X i ω) j)

private lemma measurableSet_tupleFirstHit (k : ℕ) (a : ℝ) :
    MeasurableSet (tupleFirstHit k a) := by
  have hsum (j : Fin (k + 1)) :
      Measurable (fun z : Finset.range k → ℝ => tuplePsum k z j) := by
    unfold tuplePsum
    fun_prop
  rw [show tupleFirstHit k a =
      {z | a ≤ |tuplePsum k z (Fin.last k)|} ∩
        ⋂ j : Fin k, {z | |tuplePsum k z j.castSucc| < a} by
    ext z
    simp [tupleFirstHit]]
  exact (measurableSet_le measurable_const (hsum (Fin.last k)).norm).inter
    (MeasurableSet.iInter fun j => measurableSet_lt (hsum j.castSucc).norm measurable_const)

private lemma measurableSet_tupleTailLarge (k n : ℕ) (a : ℝ) :
    MeasurableSet (tupleTailLarge k n a) := by
  exact measurableSet_lt measurable_const (by fun_prop)

private lemma firstHit_eq_preimage_prefixTuple
    {Ω : Type*} (X : ℕ → Ω → ℝ) (a : ℝ) (k : ℕ) :
    firstHit X a k = prefixTuple X k ⁻¹' tupleFirstHit k a := by
  ext ω
  simp only [firstHit, disjointed_eq_inter_compl, Set.mem_inter_iff, Set.mem_iInter,
    Set.mem_compl_iff, Set.mem_preimage, level, Set.mem_ofPred_eq, tupleFirstHit]
  constructor
  · rintro ⟨hk, hprev⟩
    refine ⟨?_, fun j => ?_⟩
    · rw [tuplePsum_prefixTuple]
      simpa using hk
    · have := hprev j j.isLt
      simp only [not_le] at this
      rw [tuplePsum_prefixTuple]
      simpa using this
  · rintro ⟨hk, hprev⟩
    refine ⟨?_, fun j hj => ?_⟩
    · rw [tuplePsum_prefixTuple] at hk
      simpa using hk
    · simp only [not_le]
      have hp := hprev ⟨j, hj⟩
      rw [tuplePsum_prefixTuple] at hp
      simpa using hp

private lemma tailLarge_eq_preimage_tailTuple
    {Ω : Type*} (X : ℕ → Ω → ℝ) (a : ℝ) (k n : ℕ) (hkn : k ≤ n) :
    {ω | a < |psum X n ω - psum X k ω|} =
      tailTuple X k n ⁻¹' tupleTailLarge k n a := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, tupleTailLarge, tailTuple]
  rw [psum, psum, ← Finset.sum_Ico_eq_sub (fun i => X i ω) hkn]
  rw [Finset.sum_subtype]
  simp

private lemma firstHit_inter_tailLarge_measure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hIndep : iIndepFun X P) (a b : ℝ) (k n : ℕ) (hkn : k ≤ n) :
    P (firstHit X a k ∩ {ω | b < |psum X n ω - psum X k ω|}) =
      P (firstHit X a k) * P {ω | b < |psum X n ω - psum X k ω|} := by
  have hdisj : Disjoint (Finset.range k) (Finset.Ico k n) := by
    rw [Finset.disjoint_left]
    intro i hi h'i
    exact (not_lt_of_ge (Finset.mem_Ico.mp h'i).1) (Finset.mem_range.mp hi)
  have hraw : IndepFun (prefixTuple X k) (tailTuple X k n) P := by
    exact hIndep.indepFun_finset (Finset.range k) (Finset.Ico k n) hdisj hX
  have hmeasure := hraw.measure_inter_preimage_eq_mul
    (tupleFirstHit k a) (tupleTailLarge k n b)
    (measurableSet_tupleFirstHit k a) (measurableSet_tupleTailLarge k n b)
  rw [← firstHit_eq_preimage_prefixTuple X a k,
    ← tailLarge_eq_preimage_tailTuple X b k n hkn] at hmeasure
  exact hmeasure

private lemma tailLarge_subset_level_union
    {Ω : Type*} (X : ℕ → Ω → ℝ) (a : ℝ) (k n : ℕ) :
    {ω | 2 * a < |psum X n ω - psum X k ω|} ⊆
      level X a n ∪ level X a k := by
  intro ω hω
  by_contra hmem
  simp only [Set.mem_union, level, Set.mem_ofPred_eq, not_or, not_le] at hmem
  change 2 * a < |psum X n ω - psum X k ω| at hω
  have htri := abs_sub (psum X n ω) (psum X k ω)
  linarith

private lemma firstHit_subset_level_union_inter_tail
    {Ω : Type*} (X : ℕ → Ω → ℝ) (a : ℝ) (k n : ℕ) :
    firstHit X (3 * a) k ⊆
      level X a n ∪
        (firstHit X (3 * a) k ∩ {ω | 2 * a < |psum X n ω - psum X k ω|}) := by
  intro ω hω
  by_cases htail : 2 * a < |psum X n ω - psum X k ω|
  · exact Or.inr ⟨hω, htail⟩
  · left
    have hk : 3 * a ≤ |psum X k ω| :=
      (disjointed_subset (level X (3 * a)) k hω)
    have htri : |psum X k ω| ≤
        |psum X n ω| + |psum X n ω - psum X k ω| := by
      calc
        |psum X k ω| = |psum X n ω - (psum X n ω - psum X k ω)| := by ring_nf
        _ ≤ |psum X n ω| + |psum X n ω - psum X k ω| := abs_sub _ _
    change a ≤ |psum X n ω|
    linarith

private lemma biUnion_firstHit_eq_biUnion_level
    {Ω : Type*} (X : ℕ → Ω → ℝ) (a : ℝ) (n : ℕ) :
    ⋃ k ∈ Finset.range (n + 1), firstHit X a k =
      ⋃ k ∈ Finset.range (n + 1), level X a k := by
  rw [show (⋃ k ∈ Finset.range (n + 1), firstHit X a k) =
      partialSups (level X a) n by
    exact biUnion_range_succ_disjointed (level X a) n]
  rw [partialSups_apply, Finset.sup'_eq_sup, Finset.sup_set_eq_biUnion]
  ext ω
  simp

/-- Etemadi's maximal inequality for partial sums of independent real random variables. -/
public theorem etemadi_maximal_inequality
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hIndep : iIndepFun X P) (n : ℕ) (a : ℝ) :
    P {ω | ∃ k ∈ Finset.range (n + 1),
        3 * a ≤ |∑ i ∈ Finset.range k, X i ω|} ≤
      3 * (⨆ k ∈ Finset.range (n + 1),
        P {ω | a ≤ |∑ i ∈ Finset.range k, X i ω|}) := by
  rw [show {ω | ∃ k ∈ Finset.range (n + 1),
      3 * a ≤ |∑ i ∈ Finset.range k, X i ω|} =
      ⋃ k ∈ Finset.range (n + 1), level X (3 * a) k by
    ext ω
    simp [level, psum]]
  change P (⋃ k ∈ Finset.range (n + 1), level X (3 * a) k) ≤
    3 * (⨆ k ∈ Finset.range (n + 1), P (level X a k))
  let M : ℝ≥0∞ := ⨆ k ∈ Finset.range (n + 1), P (level X a k)
  have hM (k : ℕ) (hk : k ∈ Finset.range (n + 1)) : P (level X a k) ≤ M := by
    exact le_iSup_of_le k (le_iSup_of_le hk le_rfl)
  have htail (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      P {ω | 2 * a < |psum X n ω - psum X k ω|} ≤ 2 * M := by
    have hkn : k ≤ n := by
      have hlt := Finset.mem_range.mp hk
      omega
    calc
      P {ω | 2 * a < |psum X n ω - psum X k ω|}
          ≤ P (level X a n ∪ level X a k) :=
        measure_mono (tailLarge_subset_level_union X a k n)
      _ ≤ P (level X a n) + P (level X a k) := measure_union_le _ _
      _ ≤ M + M := add_le_add (hM n (by simp)) (hM k hk)
      _ = 2 * M := by ring
  have hinter (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      P (firstHit X (3 * a) k ∩
          {ω | 2 * a < |psum X n ω - psum X k ω|}) ≤
        P (firstHit X (3 * a) k) * (2 * M) := by
    have hkn : k ≤ n := by
      have hlt := Finset.mem_range.mp hk
      omega
    rw [firstHit_inter_tailLarge_measure X hX hIndep (3 * a) (2 * a) k n hkn]
    exact mul_le_mul_right (htail k hk) _
  have hsumHit :
      (∑ k ∈ Finset.range (n + 1), P (firstHit X (3 * a) k)) ≤ 1 := by
    change (∑ k ∈ Finset.range (n + 1),
      P (disjointed (level X (3 * a)) k)) ≤ 1
    rw [← measure_biUnion_finset
      ((disjoint_disjointed (level X (3 * a))).set_pairwise _)
      (fun k _ => measurableSet_firstHit X hX (3 * a) k)]
    exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hsubset :
      (⋃ k ∈ Finset.range (n + 1), firstHit X (3 * a) k) ⊆
        level X a n ∪
          ⋃ k ∈ Finset.range (n + 1),
            (firstHit X (3 * a) k ∩
              {ω | 2 * a < |psum X n ω - psum X k ω|}) := by
    intro ω hω
    simp only [Set.mem_iUnion, Set.mem_union] at hω ⊢
    obtain ⟨k, hk, hωk⟩ := hω
    rcases firstHit_subset_level_union_inter_tail X a k n hωk with hn | ht
    · exact Or.inl hn
    · exact Or.inr ⟨k, hk, ht⟩
  change P (⋃ k ∈ Finset.range (n + 1), level X (3 * a) k) ≤ 3 * M
  rw [← biUnion_firstHit_eq_biUnion_level X (3 * a) n]
  calc
    P (⋃ k ∈ Finset.range (n + 1), firstHit X (3 * a) k)
        ≤ P (level X a n ∪
          ⋃ k ∈ Finset.range (n + 1),
            (firstHit X (3 * a) k ∩
              {ω | 2 * a < |psum X n ω - psum X k ω|})) := measure_mono hsubset
    _ ≤ P (level X a n) +
          P (⋃ k ∈ Finset.range (n + 1),
            (firstHit X (3 * a) k ∩
              {ω | 2 * a < |psum X n ω - psum X k ω|})) := measure_union_le _ _
    _ ≤ M + ∑ k ∈ Finset.range (n + 1),
          P (firstHit X (3 * a) k ∩
            {ω | 2 * a < |psum X n ω - psum X k ω|}) := by
      gcongr
      · exact hM n (by simp)
      · exact measure_biUnion_finset_le _ _
    _ ≤ M + ∑ k ∈ Finset.range (n + 1),
          P (firstHit X (3 * a) k) * (2 * M) := by
      gcongr with k hk
      exact hinter k hk
    _ = M + (∑ k ∈ Finset.range (n + 1), P (firstHit X (3 * a) k)) *
          (2 * M) := by rw [Finset.sum_mul]
    _ ≤ M + 1 * (2 * M) := by gcongr
    _ = 3 * M := by ring

private lemma donsker_memLp_ident
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → Ω → ℝ) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hMemLp : MemLp (X 0) 2 P) (i : ℕ) :
    MemLp (X i) 2 P :=
  (hIdent i).memLp_iff.mpr hMemLp

private lemma donsker_psum_memLp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → Ω → ℝ) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hMemLp : MemLp (X 0) 2 P) (k : ℕ) :
    MemLp (psum X k) 2 P := by
  change MemLp (fun a => ∑ i ∈ Finset.range k, X i a) 2 P
  exact memLp_finsetSum (Finset.range k)
    (fun i _ => donsker_memLp_ident X hIdent hMemLp i)

private lemma donsker_psum_mean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hMemLp : MemLp (X 0) 2 P) (hMean : P[X 0] = 0) (k : ℕ) :
    P[psum X k] = 0 := by
  change ∫ ω, ∑ i ∈ Finset.range k, X i ω ∂P = 0
  rw [integral_finsetSum]
  · simp only [(hIdent _).integral_eq, hMean, Finset.sum_const_zero]
  · exact fun i _ => (donsker_memLp_ident X hIdent hMemLp i).integrable (by norm_num)

private lemma donsker_psum_variance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → Ω → ℝ) (hIndep : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hMemLp : MemLp (X 0) 2 P) (hVar : Var[X 0; P] = 1) (k : ℕ) :
    Var[psum X k; P] = k := by
  change Var[fun ω => ∑ i ∈ Finset.range k, X i ω; P] = k
  rw [show (fun ω => ∑ i ∈ Finset.range k, X i ω) =
      ∑ i ∈ Finset.range k, X i by
    funext ω
    simp only [Finset.sum_apply]]
  rw [IndepFun.variance_sum]
  · simp only [(hIdent _).variance_eq, hVar, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
  · exact fun i _ => donsker_memLp_ident X hIdent hMemLp i
  · intro i hi j hj hij
    exact hIndep.indepFun hij

private lemma donsker_psum_tail_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hIndep : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hMemLp : MemLp (X 0) 2 P) (hMean : P[X 0] = 0)
    (hVar : Var[X 0; P] = 1) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    P {ω | a ≤ |psum X k ω|} ≤ ENNReal.ofReal ((k : ℝ) / a ^ 2) := by
  have h := meas_ge_le_variance_div_sq
    (donsker_psum_memLp X hIdent hMemLp k) ha
  rw [donsker_psum_mean X hIdent hMemLp hMean k,
    donsker_psum_variance X hIndep hIdent hMemLp hVar k] at h
  simpa using h

private lemma donsker_psum_tail_real_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hIndep : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hMemLp : MemLp (X 0) 2 P) (hMean : P[X 0] = 0)
    (hVar : Var[X 0; P] = 1) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    P.real {ω | a ≤ |psum X k ω|} ≤ (k : ℝ) / a ^ 2 := by
  have h := donsker_psum_tail_le X hIndep hIdent hMemLp hMean hVar k ha
  have ht := (ENNReal.toReal_le_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).2 h
  simpa only [measureReal_def, ENNReal.toReal_ofReal
    (div_nonneg (Nat.cast_nonneg k) (sq_nonneg a))] using ht

private lemma donsker_normalized_psum_tendstoInDistribution
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hIndep : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hMean : P[X 0] = 0) (hVar : Var[X 0; P] = 1) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, X i ω)
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  exact tendstoInDistribution_inv_sqrt_mul_sum HasLaw.id hMean
    (second_moment (X 0) (hIdent 0).aemeasurable_fst hMean hVar) hIndep hIdent

private noncomputable def donskerGaussianFourthBound : ℝ :=
  (eLpNorm id 4 (gaussianReal 0 1)).toReal ^ 4

private lemma donsker_gaussian_tail_fourth {a : ℝ} (ha : 0 < a) :
    a ^ 4 * (gaussianReal 0 1).real {x | a ≤ |x|} ≤ donskerGaussianFourthBound := by
  have h := mul_meas_ge_le_pow_eLpNorm' (gaussianReal 0 1)
    (p := (4 : ℝ≥0∞)) (f := (id : ℝ → ℝ))
    (by norm_num) (by norm_num) (ENNReal.ofReal a)
  have hset : {x : ℝ | ENNReal.ofReal a ≤ ‖id x‖ₑ} = {x | a ≤ |x|} := by
    ext x
    simp only [id_eq, Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal_iff (abs_nonneg x)
  rw [hset] at h
  have hleft : (ENNReal.ofReal a ^ (4 : ℝ≥0∞).toReal *
      gaussianReal 0 1 {x | a ≤ |x|}) ≠ ∞ := by
    finiteness
  have hright : (eLpNorm id (4 : ℝ≥0∞) (gaussianReal 0 1) ^
      (4 : ℝ≥0∞).toReal) ≠ ∞ := by
    apply ENNReal.rpow_ne_top_of_nonneg
    · norm_num
    · exact (memLp_id_gaussianReal (4 : ℝ≥0)).eLpNorm_lt_top.ne
  have ht := (ENNReal.toReal_le_toReal hleft hright).2 h
  simpa [donskerGaussianFourthBound, measureReal_def, ENNReal.toReal_mul,
    ENNReal.toReal_rpow, ENNReal.toReal_ofReal ha.le] using ht

private lemma donsker_gaussian_tail_frontier_null {a : ℝ} (ha : 0 ≤ a) :
    gaussianReal 0 1 (frontier {x : ℝ | a ≤ |x|}) = 0 := by
  let _ := nullSingletonClass_gaussianReal (μ := 0) (v := 1) (by norm_num)
  have hset : {x : ℝ | a ≤ |x|} = (Metric.ball 0 a)ᶜ := by
    ext x
    simp [Metric.mem_ball]
  rw [hset, frontier_compl]
  refine measure_mono_null Metric.frontier_ball_subset_sphere ?_
  rw [Real.sphere_eq_pair 0 ha]
  simpa only [zero_sub, zero_add] using
    ((Set.countable_singleton a).insert (-a)).measure_zero (gaussianReal 0 1)

private lemma donsker_normalized_psum_tail_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hIndep : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hMean : P[X 0] = 0) (hVar : Var[X 0; P] = 1)
    {a : ℝ} (ha : 0 ≤ a) :
    Tendsto
      (fun (k : ℕ) => P.real {ω | a ≤
        |(Real.sqrt (k : ℝ))⁻¹ * ∑ i ∈ Finset.range k, X i ω|})
      atTop (𝓝 ((gaussianReal 0 1).real {x | a ≤ |x|})) := by
  let W : ℕ → Ω → ℝ := fun k ω =>
    (Real.sqrt (k : ℝ))⁻¹ * ∑ i ∈ Finset.range k, X i ω
  let F : Set ℝ := {x | a ≤ |x|}
  have hF : IsClosed F := by
    exact isClosed_le (by fun_prop) (by fun_prop)
  have htid : TendstoInDistribution W atTop id (fun _ => P) (gaussianReal 0 1) := by
    exact donsker_normalized_psum_tendstoInDistribution X hIndep hIdent hMean hVar
  have hmeasure := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    htid.tendsto (E := F) (by
      simpa [F] using donsker_gaussian_tail_frontier_null ha)
  have hsource (k : ℕ) : P.map (W k) F = P {ω | a ≤ |W k ω|} := by
    rw [Measure.map_apply_of_aemeasurable (htid.forall_aemeasurable k) hF.measurableSet]
    rfl
  have htarget : (gaussianReal 0 1).map id F = gaussianReal 0 1 F := by
    rw [Measure.map_id]
  have hfinite :
      (↑(⟨(gaussianReal 0 1).map id, inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) F ≠
        ∞ := by
    simp only [htarget]
    exact measure_ne_top _ _
  have hreal := (ENNReal.continuousAt_toReal hfinite).tendsto.comp hmeasure
  simpa only [ProbabilityMeasure.coe_mk, hsource, htarget, measureReal_def, W, F,
    Function.comp_def] using hreal

private lemma donsker_normalized_psum_tail_eventually
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hIndep : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hMean : P[X 0] = 0) (hVar : Var[X 0; P] = 1)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop,
      P.real {ω | a ≤
          |(Real.sqrt (k : ℝ))⁻¹ * ∑ i ∈ Finset.range k, X i ω|} ≤
        (gaussianReal 0 1).real {x | a ≤ |x|} + δ := by
  have ht := donsker_normalized_psum_tail_tendsto X hIndep hIdent hMean hVar ha.le
  have hev := ht.eventually
    (Iio_mem_nhds (lt_add_of_pos_right ((gaussianReal 0 1).real {x | a ≤ |x|}) hδ))
  filter_upwards [hev] with k hk
  exact hk.le

private lemma donsker_normalized_psum_tail_scaled_eventually
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hIndep : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hMean : P[X 0] = 0) (hVar : Var[X 0; P] = 1)
    {a η : ℝ} (ha : 0 < a) (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop,
      a ^ 2 * P.real {ω | a ≤
          |(Real.sqrt (k : ℝ))⁻¹ * ∑ i ∈ Finset.range k, X i ω|} ≤
        donskerGaussianFourthBound / a ^ 2 + η := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hev := donsker_normalized_psum_tail_eventually X hIndep hIdent hMean hVar
    ha (div_pos hη ha2)
  have hg := donsker_gaussian_tail_fourth ha
  have hg' : a ^ 2 * (gaussianReal 0 1).real {x | a ≤ |x|} ≤
      donskerGaussianFourthBound / a ^ 2 := by
    rw [le_div_iff₀ ha2]
    nlinarith [hg]
  filter_upwards [hev] with k hk
  calc
    a ^ 2 * P.real {ω | a ≤
        |(Real.sqrt (k : ℝ))⁻¹ * ∑ i ∈ Finset.range k, X i ω|}
        ≤ a ^ 2 * ((gaussianReal 0 1).real {x | a ≤ |x|} + η / a ^ 2) :=
      mul_le_mul_of_nonneg_left hk ha2.le
    _ = a ^ 2 * (gaussianReal 0 1).real {x | a ≤ |x|} + η := by
      field_simp
    _ ≤ donskerGaussianFourthBound / a ^ 2 + η := by
      simpa only [add_comm] using add_le_add_right hg' η

private lemma donsker_psum_tail_subset_normalized
    {Ω : Type*} (X : ℕ → Ω → ℝ) {c : ℝ} (hc : 0 ≤ c)
    {k m : ℕ} (hk0 : 0 < k) (hkm : k ≤ m) :
    {ω | c * Real.sqrt (m : ℝ) ≤ |psum X k ω|} ⊆
      {ω | c ≤ |(Real.sqrt (k : ℝ))⁻¹ * psum X k ω|} := by
  intro ω hω
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk0
  have hsqrtk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 hkR
  have hsqrt_le : Real.sqrt (k : ℝ) ≤ Real.sqrt (m : ℝ) := by
    exact Real.sqrt_le_sqrt (by exact_mod_cast hkm)
  change c * Real.sqrt (m : ℝ) ≤ |psum X k ω| at hω
  change c ≤ |(Real.sqrt (k : ℝ))⁻¹ * psum X k ω|
  rw [abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), inv_mul_eq_div,
    le_div_iff₀ hsqrtk]
  exact (mul_le_mul_of_nonneg_left hsqrt_le hc).trans hω

private lemma donsker_psum_tail_small_index
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hIndep : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hMemLp : MemLp (X 0) 2 P) (hMean : P[X 0] = 0)
    (hVar : Var[X 0; P] = 1) {c ρ : ℝ} (hc : 0 < c)
    {k m : ℕ} (hm0 : 0 < m) (hkρ : (k : ℝ) ≤ ρ * m) :
    c ^ 2 * P.real {ω | c * Real.sqrt (m : ℝ) ≤ |psum X k ω|} ≤ ρ := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm0
  have hsqrtm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hmR
  have htail := donsker_psum_tail_real_le X hIndep hIdent hMemLp hMean hVar k
    (mul_pos hc hsqrtm)
  calc
    c ^ 2 * P.real {ω | c * Real.sqrt (m : ℝ) ≤ |psum X k ω|}
        ≤ c ^ 2 * ((k : ℝ) / (c * Real.sqrt (m : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left htail (sq_nonneg c)
    _ = (k : ℝ) / m := by
      rw [mul_pow, Real.sq_sqrt hmR.le]
      field_simp
    _ ≤ ρ := by
      rw [div_le_iff₀ hmR]
      simpa only [Nat.cast_ofNat, mul_comm] using hkρ

private lemma donsker_psum_tail_large_index_eventually
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hIndep : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hMean : P[X 0] = 0) (hVar : Var[X 0; P] = 1)
    {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ m, k ≤ m →
      c ^ 2 * P.real {ω | c * Real.sqrt (m : ℝ) ≤ |psum X k ω|} ≤
        donskerGaussianFourthBound / c ^ 2 + η := by
  have hev := donsker_normalized_psum_tail_scaled_eventually X hIndep hIdent hMean hVar hc hη
  filter_upwards [hev, eventually_gt_atTop (0 : ℕ)] with k hk hk0
  intro m hkm
  have hmono :
      P.real {ω | c * Real.sqrt (m : ℝ) ≤ |psum X k ω|} ≤
        P.real {ω | c ≤ |(Real.sqrt (k : ℝ))⁻¹ * psum X k ω|} :=
    measureReal_mono (donsker_psum_tail_subset_normalized X hc.le hk0 hkm)
  exact (mul_le_mul_of_nonneg_left hmono (sq_nonneg c)).trans hk

private lemma donsker_fourth_bound_div_eventually {ε : ℝ} (hε : 0 < ε) :
    ∃ L > 0, ∀ c, L ≤ c → donskerGaussianFourthBound / c ^ 2 ≤ ε := by
  have hC : 0 ≤ donskerGaussianFourthBound := by
    unfold donskerGaussianFourthBound
    positivity
  let L := 1 + donskerGaussianFourthBound / ε
  have hL : 0 < L := by
    dsimp [L]
    positivity
  refine ⟨L, hL, fun c hLc => ?_⟩
  have hc : 0 < c := hL.trans_le hLc
  have hc1 : 1 ≤ c := by
    calc
      1 ≤ L := by
        dsimp [L]
        exact le_add_of_nonneg_right (div_nonneg hC hε.le)
      _ ≤ c := hLc
  have hCε : donskerGaussianFourthBound ≤ ε * c := by
    have hdiv : donskerGaussianFourthBound / ε ≤ c := by
      dsimp [L] at hLc
      linarith
    simpa only [mul_comm] using (div_le_iff₀ hε).mp hdiv
  apply (div_le_iff₀ (sq_pos_of_pos hc)).2
  nlinarith

private lemma donsker_partial_sum_tail_uniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hIndep : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hMemLp : MemLp (X 0) 2 P) (hMean : P[X 0] = 0)
    (hVar : Var[X 0; P] = 1) {η : ℝ} (hη : 0 < η) :
    ∃ L > 0, ∀ c, L ≤ c → ∀ᶠ m : ℕ in atTop, ∀ k ≤ m,
      c ^ 2 * P.real {ω | c * Real.sqrt (m : ℝ) ≤ |psum X k ω|} ≤ η := by
  obtain ⟨L, hL, hfourth⟩ := donsker_fourth_bound_div_eventually (half_pos hη)
  refine ⟨L, hL, fun c hLc => ?_⟩
  have hc : 0 < c := hL.trans_le hLc
  have hlarge := donsker_psum_tail_large_index_eventually X hIndep hIdent hMean hVar
    hc (half_pos hη)
  obtain ⟨K, hK⟩ := eventually_atTop.1 hlarge
  have hmdiv : ∀ᶠ m : ℕ in atTop, (K : ℝ) / η ≤ (m : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((K : ℝ) / η))
  filter_upwards [hmdiv, eventually_gt_atTop (0 : ℕ)] with m hmdiv hm0
  have hmK : (K : ℝ) ≤ η * m := by
    rw [div_le_iff₀ hη] at hmdiv
    simpa only [Nat.cast_ofNat, mul_comm] using hmdiv
  intro k hkm
  by_cases hsmall : (k : ℝ) ≤ η * m
  · exact donsker_psum_tail_small_index X hIndep hIdent hMemLp hMean hVar hc hm0 hsmall
  · have hkgt : η * (m : ℝ) < k := lt_of_not_ge hsmall
    have hKk : K ≤ k := by
      exact_mod_cast (hmK.trans_lt hkgt).le
    exact (hK k hKk m hkm).trans (by linarith [hfourth c hLc])

private lemma donsker_etemadi_scaled_of_tail_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (hMeas : ∀ i, Measurable (Y i)) (hIndep : iIndepFun Y P)
    {c η : ℝ} (hc : 0 < c) (hη : 0 < η) {m : ℕ}
    (htail : ∀ k ≤ m,
      c ^ 2 * P.real {ω | c * Real.sqrt (m : ℝ) ≤ |psum Y k ω|} ≤ η / 3) :
    c ^ 2 * P.real {ω | ∃ k ∈ Finset.range (m + 1),
      3 * (c * Real.sqrt (m : ℝ)) ≤ |psum Y k ω|} ≤ η := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  let M : ℝ≥0∞ := ⨆ k ∈ Finset.range (m + 1),
    P {ω | c * Real.sqrt (m : ℝ) ≤ |psum Y k ω|}
  have hq : 0 ≤ (η / 3) / c ^ 2 := div_nonneg (div_nonneg hη.le (by norm_num)) hc2.le
  have hpoint (k : ℕ) (hk : k ∈ Finset.range (m + 1)) :
      P {ω | c * Real.sqrt (m : ℝ) ≤ |psum Y k ω|} ≤
        ENNReal.ofReal ((η / 3) / c ^ 2) := by
    have hkm : k ≤ m := by
      have := Finset.mem_range.mp hk
      omega
    have hreal : P.real {ω | c * Real.sqrt (m : ℝ) ≤ |psum Y k ω|} ≤
        (η / 3) / c ^ 2 := by
      rw [le_div_iff₀ hc2]
      simpa only [mul_comm] using htail k hkm
    apply (ENNReal.toReal_le_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).1
    simpa only [measureReal_def, ENNReal.toReal_ofReal hq] using hreal
  have hMbound : M ≤ ENNReal.ofReal ((η / 3) / c ^ 2) := by
    dsimp only [M]
    exact iSup_le fun k => iSup_le fun hk => hpoint k hk
  have hMtop : M ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hMbound
  have hMreal : M.toReal ≤ (η / 3) / c ^ 2 := by
    have := (ENNReal.toReal_le_toReal hMtop ENNReal.ofReal_ne_top).2 hMbound
    simpa only [ENNReal.toReal_ofReal hq] using this
  have het := etemadi_maximal_inequality Y hMeas hIndep m
    (c * Real.sqrt (m : ℝ))
  change P {ω | ∃ k ∈ Finset.range (m + 1),
      3 * (c * Real.sqrt (m : ℝ)) ≤ |psum Y k ω|} ≤ 3 * M at het
  have hthreeMtop : (3 * M : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hMtop
  have hetReal := (ENNReal.toReal_le_toReal (measure_ne_top P _) hthreeMtop).2 het
  have hmax : P.real {ω | ∃ k ∈ Finset.range (m + 1),
      3 * (c * Real.sqrt (m : ℝ)) ≤ |psum Y k ω|} ≤ 3 * M.toReal := by
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofNat] using hetReal
  calc
    c ^ 2 * P.real {ω | ∃ k ∈ Finset.range (m + 1),
        3 * (c * Real.sqrt (m : ℝ)) ≤ |psum Y k ω|}
        ≤ c ^ 2 * (3 * M.toReal) := mul_le_mul_of_nonneg_left hmax hc2.le
    _ ≤ c ^ 2 * (3 * ((η / 3) / c ^ 2)) := by gcongr
    _ = η := by field_simp

private lemma donsker_maximal_partial_sum_tail_uniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hMeas : ∀ i, Measurable (X i)) (hIndep : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hMemLp : MemLp (X 0) 2 P) (hMean : P[X 0] = 0)
    (hVar : Var[X 0; P] = 1) {η : ℝ} (hη : 0 < η) :
    ∃ L > 0, ∀ c, L ≤ c → ∀ᶠ m : ℕ in atTop,
      c ^ 2 * P.real {ω | ∃ k ∈ Finset.range (m + 1),
        3 * (c * Real.sqrt (m : ℝ)) ≤ |psum X k ω|} ≤ η := by
  obtain ⟨L, hL, htail⟩ :=
    donsker_partial_sum_tail_uniform X hIndep hIdent hMemLp hMean hVar
      (div_pos hη (by norm_num : (0 : ℝ) < 3))
  refine ⟨L, hL, fun c hLc => ?_⟩
  have hc : 0 < c := hL.trans_le hLc
  filter_upwards [htail c hLc] with m hm
  exact donsker_etemadi_scaled_of_tail_bound X hMeas hIndep hc hη hm

private lemma donsker_shifted_psum_tail_real_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hIndep : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P) (start k : ℕ) (a : ℝ) :
    P.real {ω | a ≤ |psum (fun i => X (start + i)) k ω|} =
      P.real {ω | a ≤ |psum X k ω|} := by
  have hset : MeasurableSet {x : ℝ | a ≤ |x|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  have h := (shifted_ident X hIndep hIdent start k).measure_preimage_eq hset
  change P {ω | a ≤ |∑ i ∈ Finset.range k, X (start + i) ω|} =
    P {ω | a ≤ |∑ i ∈ Finset.range k, X i ω|} at h
  have h' := congrArg ENNReal.toReal h
  simpa only [measureReal_def, psum] using h'

private lemma donsker_block_maximal_partial_sum_tail_uniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hMeas : ∀ i, Measurable (X i)) (hIndep : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hMemLp : MemLp (X 0) 2 P) (hMean : P[X 0] = 0)
    (hVar : Var[X 0; P] = 1) {η : ℝ} (hη : 0 < η) :
    ∃ L > 0, ∀ c, L ≤ c → ∀ᶠ m : ℕ in atTop, ∀ start,
      c ^ 2 * P.real {ω | ∃ k ∈ Finset.range (m + 1),
        3 * (c * Real.sqrt (m : ℝ)) ≤
          |psum (fun i => X (start + i)) k ω|} ≤ η := by
  obtain ⟨L, hL, htail⟩ :=
    donsker_partial_sum_tail_uniform X hIndep hIdent hMemLp hMean hVar
      (div_pos hη (by norm_num : (0 : ℝ) < 3))
  refine ⟨L, hL, fun c hLc => ?_⟩
  have hc : 0 < c := hL.trans_le hLc
  filter_upwards [htail c hLc] with m hm
  intro start
  apply donsker_etemadi_scaled_of_tail_bound (fun i => X (start + i))
    (fun i => hMeas (start + i))
    (hIndep.precomp (fun _ _ h => Nat.add_left_cancel h)) hc hη
  intro k hkm
  rw [donsker_shifted_psum_tail_real_eq X hIndep hIdent start k]
  exact hm k hkm

private lemma donsker_psum_add {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω)
    (start k : ℕ) :
    psum X (start + k) ω =
      psum X start ω + psum (fun i => X (start + i)) k ω := by
  simp only [psum, Finset.sum_range_add]

private lemma donskerProcess_apply_eq_convex {Ω : Type*} (n : ℕ)
    (X : ℕ → Ω → ℝ) (ω : Ω) (t : Set.Icc (0 : ℝ) 1) (hn : n ≠ 0) :
    let j := Nat.floor ((n : ℝ) * t.1)
    let r := (n : ℝ) * t.1 - j
    donskerProcess n X ω t =
      if j < n then
        ((1 - r) * psum X j ω + r * psum X (j + 1) ω) / Real.sqrt (n : ℝ)
      else psum X j ω / Real.sqrt (n : ℝ) := by
  rw [donskerProcess_apply_eq n X ω t hn]
  dsimp only
  split_ifs with hj
  · rw [show psum X (Nat.floor ((n : ℝ) * t.1) + 1) ω =
        psum X (Nat.floor ((n : ℝ) * t.1)) ω +
          X (Nat.floor ((n : ℝ) * t.1)) ω by
      simp only [psum, Finset.sum_range_succ]]
    simp only [psum]
    ring
  · simp only [psum, add_zero]

private lemma donsker_abs_convex_le {a b r A : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ha : |a| ≤ A) (hb : |b| ≤ A) :
    |(1 - r) * a + r * b| ≤ A := by
  calc
    |(1 - r) * a + r * b| ≤ |(1 - r) * a| + |r * b| := abs_add_le _ _
    _ = (1 - r) * |a| + r * |b| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hr1), abs_of_nonneg hr0]
    _ ≤ (1 - r) * A + r * A := by gcongr
    _ = A := by ring

private lemma donskerProcess_sub_psum_le {Ω : Type*} (n : ℕ)
    (X : ℕ → Ω → ℝ) (ω : Ω) (t : Set.Icc (0 : ℝ) 1) (hn : n ≠ 0)
    (start M : ℕ) (A : ℝ)
    (hstart : start ≤ Nat.floor ((n : ℝ) * t.1))
    (hjM : Nat.floor ((n : ℝ) * t.1) ≤ start + M)
    (hsucc : Nat.floor ((n : ℝ) * t.1) < n →
      Nat.floor ((n : ℝ) * t.1) + 1 ≤ start + M)
    (hblock : ∀ k ≤ M, |psum (fun i => X (start + i)) k ω| ≤ A) :
    |donskerProcess n X ω t - psum X start ω / Real.sqrt (n : ℝ)| ≤
      A / Real.sqrt (n : ℝ) := by
  let j := Nat.floor ((n : ℝ) * t.1)
  let r := (n : ℝ) * t.1 - j
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
  have hr0 : 0 ≤ r := Nat.zero_le_self_sub_floor
    (mul_nonneg (Nat.cast_nonneg n) t.2.1)
  have hr1 : r ≤ 1 := (Nat.self_sub_floor_lt_one ((n : ℝ) * t.1)).le
  have hdiff (k : ℕ) (hk : start ≤ k) (hkM : k ≤ start + M) :
      |psum X k ω - psum X start ω| ≤ A := by
    have hsub : k - start ≤ M := by omega
    have hadd := donsker_psum_add X ω start (k - start)
    rw [Nat.add_sub_of_le hk] at hadd
    rw [hadd, add_sub_cancel_left]
    exact hblock (k - start) hsub
  rw [donskerProcess_apply_eq_convex n X ω t hn]
  split_ifs with hjn
  · have hconv :
        |(1 - r) * (psum X j ω - psum X start ω) +
            r * (psum X (j + 1) ω - psum X start ω)| ≤ A :=
      donsker_abs_convex_le hr0 hr1
        (hdiff j hstart hjM) (hdiff (j + 1) (by omega) (hsucc hjn))
    have heq :
        (1 - r) * psum X j ω + r * psum X (j + 1) ω - psum X start ω =
          (1 - r) * (psum X j ω - psum X start ω) +
            r * (psum X (j + 1) ω - psum X start ω) := by
      ring
    rw [← sub_div, abs_div, abs_of_pos hsqrt]
    apply div_le_div_of_nonneg_right _ hsqrt.le
    rw [heq]
    exact hconv
  · rw [← sub_div, abs_div, abs_of_pos hsqrt]
    exact div_le_div_of_nonneg_right (hdiff j hstart hjM) hsqrt.le

private lemma donsker_bad_oscillation_subset_block_max
    {Ω : Type*} (X : ℕ → Ω → ℝ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {ε : ℝ} (hε : 0 < ε) :
    {ω | ∃ s t : Set.Icc (0 : ℝ) 1,
        dist s t ≤ (m : ℝ) / n ∧
          ε ≤ dist (donskerProcess n X ω s) (donskerProcess n X ω t)} ⊆
      {ω | ∃ q ∈ Finset.range (n / m + 1),
        ∃ k ∈ Finset.range ((2 * m + 1) + 1),
          ε * Real.sqrt (n : ℝ) / 3 ≤
            |psum (fun i => X (q * m + i)) k ω|} := by
  intro ω hω
  obtain ⟨s, t, hdist, hbad⟩ := hω
  have hord (s t : Set.Icc (0 : ℝ) 1) (hst : (s : ℝ) ≤ t)
      (hdist : dist s t ≤ (m : ℝ) / n)
      (hbad : ε ≤ dist (donskerProcess n X ω s) (donskerProcess n X ω t)) :
      ∃ q ∈ Finset.range (n / m + 1),
        ∃ k ∈ Finset.range ((2 * m + 1) + 1),
          ε * Real.sqrt (n : ℝ) / 3 ≤
            |psum (fun i => X (q * m + i)) k ω| := by
    let js := Nat.floor ((n : ℝ) * s.1)
    let jt := Nat.floor ((n : ℝ) * t.1)
    let q := js / m
    let start := q * m
    let M := 2 * m + 1
    let A := ε * Real.sqrt (n : ℝ) / 3
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
    have hjsn : js ≤ n := by
      exact Nat.floor_le_of_le (by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left s.2.2 (Nat.cast_nonneg n))
    have hqmem : q ∈ Finset.range (n / m + 1) := by
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hjsn)
    refine ⟨q, hqmem, ?_⟩
    have hstartjs : start ≤ js := by
      dsimp only [start, q]
      simpa only [mul_comm] using Nat.div_mul_le_self js m
    have hjslt : js < start + m := by
      have hmod := Nat.mod_lt js hm
      have hdecomp := Nat.mod_add_div js m
      dsimp only [start, q]
      simp only [mul_comm] at hdecomp ⊢
      omega
    have hjsjt : js ≤ jt := by
      exact Nat.floor_mono (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n))
    have hts : (t : ℝ) - s ≤ (m : ℝ) / n := by
      change |(s : ℝ) - t| ≤ (m : ℝ) / n at hdist
      rw [abs_of_nonpos (sub_nonpos.mpr hst)] at hdist
      simpa only [neg_sub] using hdist
    have hscaled : (n : ℝ) * ((t : ℝ) - s) ≤ m := by
      have := (le_div_iff₀ hnR).mp hts
      nlinarith
    have hnslt : (n : ℝ) * s < (js : ℝ) + 1 := by
      exact Nat.lt_floor_add_one _
    have hntlt : (n : ℝ) * t < (js + m + 1 : ℕ) := by
      norm_num only [Nat.cast_add, Nat.cast_one]
      nlinarith
    have hjtle : jt ≤ js + m := by
      have hjtcast : (jt : ℝ) ≤ (n : ℝ) * t :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) t.2.1)
      have : jt < js + m + 1 := by exact_mod_cast hjtcast.trans_lt hntlt
      omega
    have hstartjt : start ≤ jt := hstartjs.trans hjsjt
    have hjsM : js ≤ start + M := by dsimp only [M]; omega
    have hjsSucc : js < n → js + 1 ≤ start + M := by
      intro
      dsimp only [M]
      omega
    have hjtM : jt ≤ start + M := by dsimp only [M]; omega
    have hjtSucc : jt < n → jt + 1 ≤ start + M := by
      intro
      dsimp only [M]
      omega
    by_contra hlarge
    have hblock (k : ℕ) (hk : k ≤ M) :
        |psum (fun i => X (start + i)) k ω| ≤ A := by
      have hkmem : k ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
      have hnot : ¬A ≤ |psum (fun i => X (start + i)) k ω| := by
        intro hkA
        apply hlarge
        simpa only [M, A, start, q] using ⟨k, hkmem, hkA⟩
      exact (lt_of_not_ge hnot).le
    have hsbound := donskerProcess_sub_psum_le n X ω s hn.ne'
      start M A hstartjs hjsM hjsSucc hblock
    have htbound := donskerProcess_sub_psum_le n X ω t hn.ne'
      start M A hstartjt hjtM hjtSucc hblock
    have hAdiv : A / Real.sqrt (n : ℝ) = ε / 3 := by
      dsimp only [A]
      field_simp
    rw [hAdiv] at hsbound htbound
    have hclose : dist (donskerProcess n X ω s) (donskerProcess n X ω t) < ε := by
      calc
        dist (donskerProcess n X ω s) (donskerProcess n X ω t)
            ≤ dist (donskerProcess n X ω s)
                (psum X start ω / Real.sqrt (n : ℝ)) +
              dist (psum X start ω / Real.sqrt (n : ℝ))
                (donskerProcess n X ω t) := dist_triangle _ _ _
        _ ≤ ε / 3 + ε / 3 := by
          rw [Real.dist_eq, Real.dist_eq, abs_sub_comm
            (psum X start ω / Real.sqrt (n : ℝ))]
          exact add_le_add hsbound htbound
        _ < ε := by linarith
    exact (not_lt_of_ge hbad) hclose
  rcases le_total (s : ℝ) t with hst | hts
  · exact hord s t hst hdist hbad
  · exact hord t s hts (by simpa only [dist_comm] using hdist)
      (by simpa only [dist_comm] using hbad)

private lemma donsker_oscillation_eventually
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hMeas : ∀ i, Measurable (X i)) (hIndep : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hMemLp : MemLp (X 0) 2 P) (hMean : P[X 0] = 0)
    (hVar : Var[X 0; P] = 1) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop,
      P.real {ω | ∃ s t : Set.Icc (0 : ℝ) 1,
        dist s t ≤ δ ∧
          ε ≤ dist (donskerProcess n X ω s) (donskerProcess n X ω t)} ≤ η := by
  let θ := η * ε ^ 2 / 3600
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  obtain ⟨L, hL, hmax⟩ :=
    donsker_block_maximal_partial_sum_tail_uniform
      X hMeas hIndep hIdent hMemLp hMean hVar hθ
  let R := 30 * L / ε
  let q := Nat.ceil (R ^ 2) + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  have hq : 0 < q := by dsimp only [q]; omega
  let c := ε * Real.sqrt (q : ℝ) / 30
  have hc : 0 < c := by dsimp only [c]; positivity
  have hR2q : R ^ 2 ≤ (q : ℝ) := by
    have hceil := Nat.le_ceil (R ^ 2)
    dsimp only [q]
    norm_num only [Nat.cast_add, Nat.cast_one]
    linarith
  have hRsqrt : R ≤ Real.sqrt (q : ℝ) :=
    (Real.le_sqrt hR.le (Nat.cast_nonneg q)).2 hR2q
  have hLc : L ≤ c := by
    dsimp only [R] at hRsqrt
    dsimp only [c]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 30)]
    have hs := (div_le_iff₀ hε).mp hRsqrt
    simpa only [mul_comm] using hs
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hmax c hLc)
  refine ⟨1 / (q : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max (3 * q) (q * K))] with n hn
  have hn3q : 3 * q ≤ n := (le_max_left _ _).trans hn
  have hnqK : q * K ≤ n := (le_max_right _ _).trans hn
  have hn : 0 < n := lt_of_lt_of_le (by positivity : 0 < 3 * q) hn3q
  let m := Nat.ceil ((n : ℝ) / q)
  let M := 2 * m + 1
  let A := ε * Real.sqrt (n : ℝ) / 3
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm : 0 < m := by
    rw [Nat.ceil_pos]
    exact div_pos hnR hqR
  have hmLower : (n : ℝ) / q ≤ m := Nat.le_ceil _
  have hmUpper : (m : ℝ) < (n : ℝ) / q + 1 := by
    exact Nat.ceil_lt_add_one (div_nonneg hnR.le hqR.le)
  have hnqm : n ≤ q * m := by
    have : n ≤ m * q := by exact_mod_cast ((div_le_iff₀ hqR).mp hmLower)
    simpa only [mul_comm] using this
  have hblocks : n / m + 1 ≤ q + 1 := by
    exact Nat.add_le_add_right (Nat.div_le_of_le_mul (by simpa [mul_comm] using hnqm)) 1
  have hKM : K ≤ M := by
    have hKm : K ≤ m := by
      have hcast : (K : ℝ) ≤ (n : ℝ) / q := by
        rw [le_div_iff₀ hqR]
        exact_mod_cast (by simpa only [mul_comm] using hnqK)
      exact_mod_cast hcast.trans hmLower
    dsimp only [M]
    omega
  have hMbound : (q : ℝ) * M ≤ 3 * n := by
    have hratio : (3 : ℝ) ≤ (n : ℝ) / q := by
      rw [le_div_iff₀ hqR]
      exact_mod_cast hn3q
    dsimp only [M]
    norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have : (2 : ℝ) * m + 1 ≤ 3 * ((n : ℝ) / q) := by linarith
    calc
      (q : ℝ) * ((2 : ℝ) * m + 1)
          ≤ q * (3 * ((n : ℝ) / q)) := mul_le_mul_of_nonneg_left this hqR.le
      _ = 3 * n := by field_simp
  have hsqrtProd : Real.sqrt (q : ℝ) * Real.sqrt (M : ℝ) ≤
      2 * Real.sqrt (n : ℝ) := by
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).1
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q), Real.sq_sqrt (Nat.cast_nonneg M),
      mul_pow, Real.sq_sqrt hnR.le]
    nlinarith
  have hthreshold : 3 * (c * Real.sqrt (M : ℝ)) ≤ A := by
    calc
      3 * (c * Real.sqrt (M : ℝ)) =
          ε / 10 * (Real.sqrt (q : ℝ) * Real.sqrt (M : ℝ)) := by
        dsimp only [c]
        ring
      _ ≤ ε / 10 * (2 * Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrtProd (by positivity)
      _ ≤ A := by
        dsimp only [A]
        nlinarith [mul_nonneg hε.le (Real.sqrt_nonneg (n : ℝ))]
  have hδm : 1 / (q : ℝ) ≤ (m : ℝ) / n := by
    rw [div_le_div_iff₀ hqR hnR]
    have hcast : (n : ℝ) ≤ (q : ℝ) * m := by exact_mod_cast hnqm
    calc
      (1 : ℝ) * n = n := one_mul _
      _ ≤ (q : ℝ) * m := hcast
      _ = (m : ℝ) * q := mul_comm _ _
  let block : ℕ → Set Ω := fun start =>
    {ω | ∃ k ∈ Finset.range (M + 1),
      A ≤ |psum (fun i => X (start + i)) k ω|}
  have hblockProb (start : ℕ) : P.real (block start) ≤ θ / c ^ 2 := by
    have hsubset : block start ⊆
        {ω | ∃ k ∈ Finset.range (M + 1),
          3 * (c * Real.sqrt (M : ℝ)) ≤
            |psum (fun i => X (start + i)) k ω|} := by
      rintro ω ⟨k, hk, hkA⟩
      exact ⟨k, hk, hthreshold.trans hkA⟩
    have hmono := measureReal_mono (μ := P) hsubset (measure_ne_top P _)
    have htail := hK M hKM start
    rw [le_div_iff₀ (sq_pos_of_pos hc)]
    calc
      P.real (block start) * c ^ 2 = c ^ 2 * P.real (block start) := mul_comm _ _
      _ ≤ θ := (mul_le_mul_of_nonneg_left hmono (sq_nonneg c)).trans htail
  have hcover :
      {ω | ∃ s t : Set.Icc (0 : ℝ) 1,
        dist s t ≤ 1 / (q : ℝ) ∧
          ε ≤ dist (donskerProcess n X ω s) (donskerProcess n X ω t)} ⊆
        ⋃ start ∈ Finset.range (n / m + 1), block (start * m) := by
    intro ω hω
    have hdet := donsker_bad_oscillation_subset_block_max X hn hm hε
    obtain ⟨s, t, hst, hbad⟩ := hω
    have hdet' := hdet ⟨s, t, hst.trans hδm, hbad⟩
    obtain ⟨start, hstart, k, hk, hklarge⟩ := hdet'
    refine Set.mem_iUnion.2 ⟨start, Set.mem_iUnion.2 ⟨hstart, ?_⟩⟩
    exact ⟨k, by simpa only [M] using hk, by simpa only [block, M, A] using hklarge⟩
  have hunion := measureReal_biUnion_finset_le
    (μ := P) (Finset.range (n / m + 1)) (fun start => block (start * m))
  calc
    P.real {ω | ∃ s t : Set.Icc (0 : ℝ) 1,
        dist s t ≤ 1 / (q : ℝ) ∧
          ε ≤ dist (donskerProcess n X ω s) (donskerProcess n X ω t)}
        ≤ P.real (⋃ start ∈ Finset.range (n / m + 1), block (start * m)) :=
      measureReal_mono (μ := P) hcover (measure_ne_top P _)
    _ ≤ ∑ start ∈ Finset.range (n / m + 1), P.real (block (start * m)) := hunion
    _ ≤ ∑ _start ∈ Finset.range (n / m + 1), θ / c ^ 2 := by
      exact Finset.sum_le_sum fun start _ => hblockProb (start * m)
    _ = ((n / m + 1 : ℕ) : ℝ) * (θ / c ^ 2) := by simp
    _ ≤ (2 * q : ℕ) * (θ / c ^ 2) := by
      gcongr
      omega
    _ = η / 2 := by
      dsimp only [θ, c]
      norm_num only [Nat.cast_mul, Nat.cast_ofNat]
      rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
      field_simp [hε.ne', hqR.ne']
      all_goals ring
    _ ≤ η := by linarith

private lemma donsker_norm_tail_subset_max
    {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) :
    {ω | 3 * c < ‖donskerProcess n X ω‖} ⊆
      {ω | ∃ k ∈ Finset.range (n + 1),
        3 * (c * Real.sqrt (n : ℝ)) ≤ |psum X k ω|} := by
  intro ω hω
  by_contra hlarge
  have hblock (k : ℕ) (hk : k ≤ n) :
      |psum (fun i => X (0 + i)) k ω| ≤ 3 * (c * Real.sqrt (n : ℝ)) := by
    have hkmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hnot : ¬3 * (c * Real.sqrt (n : ℝ)) ≤ |psum X k ω| := by
      intro hklarge
      exact hlarge ⟨k, hkmem, hklarge⟩
    simpa only [zero_add] using (lt_of_not_ge hnot).le
  have hfloor (t : Set.Icc (0 : ℝ) 1) :
      Nat.floor ((n : ℝ) * t.1) ≤ n :=
    Nat.floor_le_of_le (by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg n))
  have hpoint (t : Set.Icc (0 : ℝ) 1) :
      |donskerProcess n X ω t| ≤ 3 * c := by
    have h := donskerProcess_sub_psum_le n X ω t hn.ne' 0 n
      (3 * (c * Real.sqrt (n : ℝ))) (Nat.zero_le _)
      (by simpa only [zero_add] using hfloor t) (by intro; omega) hblock
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnR
    simpa only [psum, Finset.sum_range_zero, zero_div, sub_zero, mul_div_assoc,
      div_self hsqrt.ne', mul_one] using h
  have hnorm : ‖donskerProcess n X ω‖ ≤ 3 * c := by
    apply (ContinuousMap.norm_le (donskerProcess n X ω)
      (mul_nonneg (by norm_num) hc.le)).2
    intro t
    simpa only [Real.norm_eq_abs] using hpoint t
  exact (not_lt_of_ge hnorm) hω

private lemma donsker_norm_tail_eventually
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hMeas : ∀ i, Measurable (X i)) (hIndep : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hMemLp : MemLp (X 0) 2 P) (hMean : P[X 0] = 0)
    (hVar : Var[X 0; P] = 1) {η : ℝ} (hη : 0 < η) :
    ∃ R > 0, ∀ᶠ n : ℕ in atTop,
      P.real {ω | R < ‖donskerProcess n X ω‖} ≤ η := by
  obtain ⟨L, hL, hmax⟩ :=
    donsker_maximal_partial_sum_tail_uniform
      X hMeas hIndep hIdent hMemLp hMean hVar hη
  let c := max L 1
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hLc : L ≤ c := le_max_left _ _
  refine ⟨3 * c, mul_pos (by norm_num) hc, ?_⟩
  filter_upwards [hmax c hLc, eventually_gt_atTop (0 : ℕ)] with n hnmax hn
  have hmono := measureReal_mono (μ := P)
    (donsker_norm_tail_subset_max X hn hc) (measure_ne_top P _)
  have hc1 : 1 ≤ c ^ 2 := by nlinarith [le_max_right L 1]
  calc
    P.real {ω | 3 * c < ‖donskerProcess n X ω‖}
        ≤ P.real {ω | ∃ k ∈ Finset.range (n + 1),
          3 * (c * Real.sqrt (n : ℝ)) ≤ |psum X k ω|} := hmono
    _ ≤ c ^ 2 * P.real {ω | ∃ k ∈ Finset.range (n + 1),
          3 * (c * Real.sqrt (n : ℝ)) ≤ |psum X k ω|} := by
      exact le_mul_of_one_le_left measureReal_nonneg hc1
    _ ≤ η := hnmax

private lemma donsker_isCompact_equicontinuous
    {C : Set C(Set.Icc (0 : ℝ) 1, ℝ)} (hC : IsCompact C) :
    Equicontinuous ((↑) : C → Set.Icc (0 : ℝ) 1 → ℝ) := by
  have hcompact : IsCompact (C ×ˢ (Set.univ : Set (Set.Icc (0 : ℝ) 1))) :=
    hC.prod isCompact_univ
  have heval : Continuous (fun p : C(Set.Icc (0 : ℝ) 1, ℝ) × Set.Icc (0 : ℝ) 1 =>
      p.1 p.2) := continuous_eval
  have huc := hcompact.uniformContinuousOn_of_continuous heval.continuousOn
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hcontrol⟩ := (Metric.uniformContinuousOn_iff.mp huc) ε hε
  refine ⟨δ, hδ, fun y hy f => ?_⟩
  have hp : ((f.1, x) : C(Set.Icc (0 : ℝ) 1, ℝ) × Set.Icc (0 : ℝ) 1) ∈
      C ×ˢ (Set.univ : Set (Set.Icc (0 : ℝ) 1)) := ⟨f.2, Set.mem_univ _⟩
  have hq : ((f.1, y) : C(Set.Icc (0 : ℝ) 1, ℝ) × Set.Icc (0 : ℝ) 1) ∈
      C ×ˢ (Set.univ : Set (Set.Icc (0 : ℝ) 1)) := ⟨f.2, Set.mem_univ _⟩
  apply hcontrol (f.1, x) hp (f.1, y) hq
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  simpa only [dist_comm] using hy

private lemma donsker_isCompact_closure_of_bounded_equicontinuous
    {A : Set C(Set.Icc (0 : ℝ) 1, ℝ)} {R : ℝ}
    (hbound : ∀ f ∈ A, ‖f‖ ≤ R)
    (hequi : Equicontinuous ((↑) : A → Set.Icc (0 : ℝ) 1 → ℝ)) :
    IsCompact (closure A) := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc (0 : ℝ) 1) ℝ
  let D : Set (BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ) := e '' A
  have hin (g : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ)
      (x : Set.Icc (0 : ℝ) 1) (hg : g ∈ D) : g x ∈ Metric.closedBall 0 R := by
    obtain ⟨f, hf, rfl⟩ := hg
    have hfx := (ContinuousMap.norm_coe_le_norm f x).trans (hbound f hf)
    change f x ∈ Metric.closedBall 0 R
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, Real.norm_eq_abs] using hfx
  let u : D → A := fun g => ⟨e.symm g.1, by
    obtain ⟨f, hf, hfg⟩ := g.2
    have : e.symm g.1 = f := by
      calc
        e.symm g.1 = e.symm (e f) := congrArg e.symm hfg.symm
        _ = f := e.symm_apply_apply f
    rwa [this]⟩
  have hequiD : Equicontinuous ((↑) : D → Set.Icc (0 : ℝ) 1 → ℝ) := by
    have h := hequi.comp u
    have hfun :
        (fun g : D => fun x => (u g).1 x) = (fun g : D => fun x => g.1 x) := by
      funext g x
      rfl
    rw [← hfun]
    exact h
  have hD : IsCompact (closure D) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℝ) R)
      (isCompact_closedBall (0 : ℝ) R) D hin hequiD
  have himage : e '' closure A = closure D := by
    have h := e.toHomeomorph.image_closure A
    change e '' closure A = closure (e '' A) at h
    simpa only [D] using h
  have heq : e.symm '' closure D = closure A := by
    rw [← himage]
    apply Set.Subset.antisymm
    · rintro f ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      simpa only [e.symm_apply_apply] using hg
    · intro f hf
      exact ⟨e f, ⟨f, hf, rfl⟩, e.symm_apply_apply f⟩
  rw [← heq]
  exact hD.image e.symm.continuous

private lemma donsker_compact_capture
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → C(Set.Icc (0 : ℝ) 1, ℝ)} (hW : Measurable W)
    {b : ℝ} (hb : 0 < b) :
    ∃ C : Set C(Set.Icc (0 : ℝ) 1, ℝ), IsCompact C ∧
      P.real {ω | W ω ∉ C} ≤ b := by
  let _ : IsFiniteMeasure (P.map W) := P.isFiniteMeasure_map W
  have htight : IsTightMeasureSet {P.map W} := isTightMeasureSet_singleton
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
  obtain ⟨C, hC, hbound⟩ := htight (ENNReal.ofReal b) (ENNReal.ofReal_pos.2 hb)
  refine ⟨C, hC, ?_⟩
  have hmap := hbound (P.map W) (Set.mem_singleton _)
  rw [Measure.map_apply_of_aemeasurable hW.aemeasurable hC.isClosed.measurableSet.compl] at hmap
  have hreal := (ENNReal.toReal_le_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).2 hmap
  change (P (W ⁻¹' Cᶜ)).toReal ≤ b
  simpa only [ENNReal.toReal_ofReal hb.le] using hreal

private lemma donsker_oscillation_schedule
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hMeas : ∀ i, Measurable (X i)) (hIndep : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hMemLp : MemLp (X 0) 2 P) (hMean : P[X 0] = 0)
    (hVar : Var[X 0; P] = 1) {b : ℝ} (hb : 0 < b) :
    ∃ δ : ℕ → ℝ, ∃ N : ℕ → ℕ,
      (∀ j, 0 < δ j) ∧ (∀ j, j ≤ N j) ∧
        ∀ j n, N j ≤ n →
          P.real {ω | ∃ s t : Set.Icc (0 : ℝ) 1,
            dist s t ≤ δ j ∧
              1 / ((j : ℝ) + 1) ≤
                dist (donskerProcess n X ω s) (donskerProcess n X ω t)} ≤
            b / 8 * (1 / 2 : ℝ) ^ j := by
  have hdata (j : ℕ) :
      ∃ δ > 0, ∃ N : ℕ, j ≤ N ∧ ∀ n, N ≤ n →
        P.real {ω | ∃ s t : Set.Icc (0 : ℝ) 1,
          dist s t ≤ δ ∧
            1 / ((j : ℝ) + 1) ≤
              dist (donskerProcess n X ω s) (donskerProcess n X ω t)} ≤
          b / 8 * (1 / 2 : ℝ) ^ j := by
    have hjε : 0 < 1 / ((j : ℝ) + 1) := by positivity
    have hjb : 0 < b / 8 * (1 / 2 : ℝ) ^ j := by positivity
    obtain ⟨δ, hδ, hev⟩ := donsker_oscillation_eventually
      X hMeas hIndep hIdent hMemLp hMean hVar hjε hjb
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨δ, hδ, max N j, le_max_right _ _, fun n hn => ?_⟩
    exact hN n ((le_max_left _ _).trans hn)
  choose δ hδ N hjN hprob using hdata
  exact ⟨δ, N, hδ, hjN, hprob⟩

private def donskerGoodFamily
    (C : ℕ → Set C(Set.Icc (0 : ℝ) 1, ℝ)) (R : ℝ) (NR : ℕ)
    (δ : ℕ → ℝ) (N : ℕ → ℕ) : Set C(Set.Icc (0 : ℝ) 1, ℝ) :=
  {f | ∃ n, f ∈ C n ∧ (NR ≤ n → ‖f‖ ≤ R) ∧
    ∀ j, N j ≤ n → ∀ s t : Set.Icc (0 : ℝ) 1, dist s t ≤ δ j →
      dist (f s) (f t) < 1 / ((j : ℝ) + 1)}

private lemma donsker_good_family_compact
    (C : ℕ → Set C(Set.Icc (0 : ℝ) 1, ℝ)) (hC : ∀ n, IsCompact (C n))
    (R : ℝ) (NR : ℕ) (δ : ℕ → ℝ) (N : ℕ → ℕ)
    (hδ : ∀ j, 0 < δ j) :
    IsCompact (closure (donskerGoodFamily C R NR δ N)) := by
  let CEarly : Set C(Set.Icc (0 : ℝ) 1, ℝ) := ⋃ n ∈ Finset.range NR, C n
  have hCEarly : IsCompact CEarly := by
    exact (Finset.range NR).isCompact_biUnion fun n _ => hC n
  obtain ⟨S, hS⟩ :=
    (Metric.isBounded_iff_subset_closedBall
      (0 : C(Set.Icc (0 : ℝ) 1, ℝ))).mp hCEarly.isBounded
  have hbound (f : C(Set.Icc (0 : ℝ) 1, ℝ))
      (hf : f ∈ donskerGoodFamily C R NR δ N) : ‖f‖ ≤ max R S := by
    obtain ⟨n, hfn, hnorm, _⟩ := hf
    by_cases hn : NR ≤ n
    · exact (hnorm hn).trans (le_max_left _ _)
    · have hnlt : n < NR := lt_of_not_ge hn
      have hfearly : f ∈ CEarly := by
        refine Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨Finset.mem_range.2 hnlt, hfn⟩⟩
      have hfball := hS hfearly
      rw [Metric.mem_closedBall, dist_zero_right] at hfball
      exact hfball.trans (le_max_right _ _)
  have hequi : Equicontinuous
      ((↑) : donskerGoodFamily C R NR δ N → Set.Icc (0 : ℝ) 1 → ℝ) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    let CSmall : Set C(Set.Icc (0 : ℝ) 1, ℝ) := ⋃ n ∈ Finset.range (N j), C n
    have hCSmall : IsCompact CSmall := by
      exact (Finset.range (N j)).isCompact_biUnion fun n _ => hC n
    have hearly := donsker_isCompact_equicontinuous hCSmall
    have hearlyAt := hearly x
    rw [Metric.equicontinuousAt_iff] at hearlyAt
    obtain ⟨d, hd, hcontrol⟩ := hearlyAt ε hε
    refine ⟨min d (δ j), lt_min hd (hδ j), fun y hy f => ?_⟩
    obtain ⟨n, hfn, _, hosc⟩ := f.2
    by_cases hjn : N j ≤ n
    · have hxy : dist x y ≤ δ j := by
        rw [dist_comm]
        exact (hy.trans_le (min_le_right _ _)).le
      exact (hosc j hjn x y hxy).trans hj
    · have hnlt : n < N j := lt_of_not_ge hjn
      have hfsmall : f.1 ∈ CSmall := by
        refine Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨Finset.mem_range.2 hnlt, hfn⟩⟩
      exact hcontrol y (hy.trans_le (min_le_left _ _)) ⟨f.1, hfsmall⟩
  exact donsker_isCompact_closure_of_bounded_equicontinuous hbound hequi

public lemma donsker_laws_isTightMeasureSet
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hMeas : ∀ i, Measurable (X i)) (hIndep : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hMemLp : MemLp (X 0) 2 P) (hMean : P[X 0] = 0)
    (hVar : Var[X 0; P] = 1) :
    IsTightMeasureSet (Set.range fun n =>
      P.map (fun ω => donskerProcess n X ω)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ζ hζ
  by_cases hζtop : ζ = ∞
  · exact ⟨∅, isCompact_empty, by simp only [hζtop, le_top, implies_true]⟩
  let b := ζ.toReal
  have hb : 0 < b := ENNReal.toReal_pos hζ.ne' hζtop
  have hcapture (n : ℕ) :
      ∃ C : Set C(Set.Icc (0 : ℝ) 1, ℝ), IsCompact C ∧
        P.real {ω | donskerProcess n X ω ∉ C} ≤ b / 4 :=
    donsker_compact_capture (donskerProcess_measurable X hMeas n) (div_pos hb (by norm_num))
  choose C hC hCprob using hcapture
  obtain ⟨R, hR, hnormEv⟩ := donsker_norm_tail_eventually
    X hMeas hIndep hIdent hMemLp hMean hVar (div_pos hb (by norm_num : (0 : ℝ) < 4))
  obtain ⟨NR, hnorm⟩ := eventually_atTop.1 hnormEv
  obtain ⟨δ, N, hδ, hjN, hosc⟩ := donsker_oscillation_schedule
    X hMeas hIndep hIdent hMemLp hMean hVar hb
  let A := donskerGoodFamily C R NR δ N
  let K := closure A
  have hK : IsCompact K := by
    exact donsker_good_family_compact C hC R NR δ N hδ
  refine ⟨K, hK, ?_⟩
  rintro μ ⟨n, rfl⟩
  let W : Ω → C(Set.Icc (0 : ℝ) 1, ℝ) := fun ω => donskerProcess n X ω
  let baseFail : Set Ω := {ω | W ω ∉ C n}
  let normFail : Set Ω := {ω | R < ‖W ω‖}
  let oscFail : ℕ → Set Ω := fun j =>
    {ω | ∃ s t : Set.Icc (0 : ℝ) 1,
      dist s t ≤ δ j ∧ 1 / ((j : ℝ) + 1) ≤ dist (W ω s) (W ω t)}
  let J := (Finset.range (n + 1)).filter fun j => N j ≤ n
  let allFail := baseFail ∪ (if NR ≤ n then normFail else ∅) ∪ ⋃ j ∈ J, oscFail j
  have hpre : W ⁻¹' Kᶜ ⊆ allFail := by
    intro ω hω
    by_cases hCω : W ω ∈ C n
    · by_cases hnR : NR ≤ n
      · by_cases hnormω : R < ‖W ω‖
        · exact Or.inl (Or.inr (by simp only [hnR, ite_true, normFail]; exact hnormω))
        · by_cases hoscω : ∀ j, N j ≤ n → ∀ s t : Set.Icc (0 : ℝ) 1,
              dist s t ≤ δ j → dist (W ω s) (W ω t) < 1 / ((j : ℝ) + 1)
          · exfalso
            apply hω
            apply subset_closure
            exact ⟨n, hCω, fun _ => le_of_not_gt hnormω, hoscω⟩
          · push Not at hoscω
            obtain ⟨j, hjn, s, t, hst, hbad⟩ := hoscω
            have hjJ : j ∈ J := by
              rw [Finset.mem_filter, Finset.mem_range]
              exact ⟨Nat.lt_succ_of_le ((hjN j).trans hjn), hjn⟩
            refine Or.inr (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hjJ, ?_⟩⟩)
            exact ⟨s, t, hst, hbad⟩
      · by_cases hoscω : ∀ j, N j ≤ n → ∀ s t : Set.Icc (0 : ℝ) 1,
            dist s t ≤ δ j → dist (W ω s) (W ω t) < 1 / ((j : ℝ) + 1)
        · exfalso
          apply hω
          apply subset_closure
          exact ⟨n, hCω, fun h => False.elim (hnR h), hoscω⟩
        · push Not at hoscω
          obtain ⟨j, hjn, s, t, hst, hbad⟩ := hoscω
          have hjJ : j ∈ J := by
            rw [Finset.mem_filter, Finset.mem_range]
            exact ⟨Nat.lt_succ_of_le ((hjN j).trans hjn), hjn⟩
          refine Or.inr (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hjJ, ?_⟩⟩)
          exact ⟨s, t, hst, hbad⟩
    · exact Or.inl (Or.inl hCω)
  have hnormFail : P.real (if NR ≤ n then normFail else ∅) ≤ b / 4 := by
    by_cases hnR : NR ≤ n
    · simp only [hnR, ite_true, normFail, W]
      exact hnorm n hnR
    · simp only [hnR, ite_false, measureReal_empty]
      exact div_nonneg hb.le (by norm_num)
  have hoscUnion : P.real (⋃ j ∈ J, oscFail j) ≤ b / 4 := by
    calc
      P.real (⋃ j ∈ J, oscFail j)
          ≤ ∑ j ∈ J, P.real (oscFail j) :=
        measureReal_biUnion_finset_le J oscFail
      _ ≤ ∑ j ∈ J, b / 8 * (1 / 2 : ℝ) ^ j := by
        apply Finset.sum_le_sum
        intro j hj
        have hjn := (Finset.mem_filter.mp hj).2
        simpa only [oscFail, W] using hosc j n hjn
      _ ≤ ∑ j ∈ Finset.range (n + 1), b / 8 * (1 / 2 : ℝ) ^ j := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro j _ _
        positivity
      _ = b / 8 * ∑ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum]
      _ ≤ b / 8 * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
      _ = b / 4 := by ring
  have hallFail : P.real allFail ≤ b := by
    calc
      P.real allFail
          ≤ P.real baseFail + P.real (if NR ≤ n then normFail else ∅) +
              P.real (⋃ j ∈ J, oscFail j) := by
        dsimp only [allFail]
        calc
          P.real ((baseFail ∪ if NR ≤ n then normFail else ∅) ∪
              ⋃ j ∈ J, oscFail j)
              ≤ P.real (baseFail ∪ if NR ≤ n then normFail else ∅) +
                P.real (⋃ j ∈ J, oscFail j) := measureReal_union_le _ _
          _ ≤ (P.real baseFail + P.real (if NR ≤ n then normFail else ∅)) +
                P.real (⋃ j ∈ J, oscFail j) := by
            gcongr
            exact measureReal_union_le _ _
      _ ≤ b / 4 + b / 4 + b / 4 :=
        add_le_add (add_le_add (hCprob n) hnormFail) hoscUnion
      _ ≤ b := by linarith
  have hreal : P.real (W ⁻¹' Kᶜ) ≤ b :=
    (measureReal_mono (μ := P) hpre (measure_ne_top P _)).trans hallFail
  rw [Measure.map_apply_of_aemeasurable
    (donskerProcess_measurable X hMeas n).aemeasurable hK.isClosed.measurableSet.compl]
  apply (ENNReal.toReal_le_toReal (measure_ne_top P _) hζtop).1
  simpa only [measureReal_def, b, W] using hreal


end
end DirectedPolymer.Internal.Donsker.Scalar
