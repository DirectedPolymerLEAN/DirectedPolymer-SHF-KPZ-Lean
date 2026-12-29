module
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
ATLAS-LICENSE file in docs/verification/donsker-v1.

Adapted on 22 December 2026 from MathlibExt/Probability/Donsker.lean
at ATLAS 035e1808ca0c8983682b74153a02628d616d77ce.
Adapted the private Blocks, Directions and TwoTimes feasibility module for the library definitions
and locally attributed scalar estimates.
-/

public import DirectedPolymer.Donsker.Providers.Support.Common
public import DirectedPolymer.InvariancePrinciple
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology DirectedPolymer
open DirectedPolymer.Internal.Donsker.Scalar
open scoped ENNReal NNReal ProbabilityTheory Real BigOperators
noncomputable section
namespace DirectedPolymer.Internal.Donsker.WalkLimits
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {d : ℕ+}

/- Based on the block decomposition in ATLAS, Donsker.lean (Meta).
   Use Mathlib's arbitrary-variance CLT and an explicit Gaussian law. -/
def normal (v : ℝ) := gaussianReal 0 v.toNNReal
instance (v : ℝ) : IsProbabilityMeasure (normal v) := by unfold normal; infer_instance

lemma block_limit (X : ℕ → Ω → ℝ) (hi : iIndepFun X P)
    (he : ∀ k, IdentDistrib (X k) (X 0) P P) (h2 : MemLp (X 0) 2 P)
    (h0 : P[X 0] = 0) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    TendstoInDistribution (fun n => bsum a b n X) atTop id
      (fun _ => P) (normal ((b - a) * Var[X 0; P])) := by
  let v := Var[X 0; P]
  let G := normal v
  have law : HasLaw id (gaussianReal 0 v.toNNReal) G := HasLaw.id
  let W := fun (m : ℕ) ω => (Real.sqrt m)⁻¹ * ∑ k ∈ Finset.range m, X k ω
  have hW : TendstoInDistribution W atTop id (fun _ => P) G := by
    simpa only [h0,mul_zero,sub_zero] using
      (tendstoInDistribution_inv_sqrt_mul_sum_sub law h2 hi he)
  let m := bsize a b
  have ht := tid_reindex hW m (bsize_tendsto_atTop a b ha hab)
  let r := fun n : ℕ => √(m n) / √n
  have hr : Tendsto r atTop (𝓝 (√(b-a))) := by
    have hh := (bsize_ratio_tendsto a b ha hab.le).sqrt
    simpa only [Real.sqrt_div (Nat.cast_nonneg _)] using hh
  have hmeas : TendstoInMeasure P (fun n _ => r n) atTop (fun _ => √(b-a)) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => measurable_const.aestronglyMeasurable)
      (.of_forall fun _ => hr)
  have hprod : TendstoInDistribution (fun n ω => r n * W (m n) ω) atTop
      (fun z : ℝ => √(b-a) * z) (fun _ => P) G :=
    ht.continuous_comp_prodMk_of_tendstoInMeasure_const (g := fun q : ℝ × ℝ => q.2 * q.1)
      (by fun_prop) hmeas (fun _ => measurable_const.aemeasurable)
  have hp : TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ *
      ∑ k ∈ Finset.range (m n), X k ω) atTop (fun z : ℝ => √(b-a) * z) (fun _ => P) G := by
    refine hprod.congr (fun n => .of_forall fun ω => ?_) (.of_forall fun _ => rfl)
    dsimp [W,r]
    by_cases hn : n = 0
    · simp [hn]
    by_cases hm : m n = 0
    · simp [hm]
    have hmn : √(m n : ℝ) ≠ 0 := by positivity
    have hnn : √(n : ℝ) ≠ 0 := by positivity
    field_simp
  have hlaw : HasLaw (fun z : ℝ => √(b-a) * z) (normal ((b-a)*v)) G := by
    have hh := gaussianReal_const_mul law (√(b-a))
    have hv : (NNReal.mk ((√(b-a)) ^ 2) (sq_nonneg _)) * v.toNNReal = ((b-a)*v).toNNReal := by
      ext
      simp [Real.sq_sqrt (sub_nonneg.mpr hab.le),
        show 0 ≤ v from variance_nonneg _ _, mul_nonneg (sub_nonneg.mpr hab.le) (show 0 ≤ v from variance_nonneg _ _)]
    simpa only [normal,mul_zero,hv,id_eq] using hh
  have hp' : TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ *
      ∑ k ∈ Finset.range (m n), X k ω) atTop id (fun _ => P) (normal ((b-a)*v)) := by
    refine ⟨hp.forall_aemeasurable, measurable_id.aemeasurable, ?_⟩
    have h := hp.tendsto
    rw! [hlaw.map_eq] at h
    rw! [Measure.map_id]
    exact h
  apply tid_of_identDistrib hp'
  intro n
  exact (shifted_ident X hi he ⌊(n : ℝ) * a⌋₊ (m n)).symm.comp
    (u := fun z : ℝ => (√(n : ℝ))⁻¹ * z) (by fun_prop)

abbrev Direction (d : ℕ+) := Coord d → ℝ

def proj (u y : Direction d) := ∑ i, u i * y i

def projectStep (p : PMF (LatticeSite d)) (u : Direction d) (z : LatticeSite d) :=
  proj u fun i => (z i : ℝ) - mean p i

def X (p : PMF (LatticeSite d)) (u : Direction d) (k : ℕ) (b : Path d) :=
  projectStep p u (b k)

def projectedVariance (p : PMF (LatticeSite d)) (u : Direction d) :=
  Var[projectStep p u; p.toMeasure]

lemma projMeas (p : PMF (LatticeSite d)) (u : Direction d) (k : ℕ) :
    Measurable (X p u k) :=
  (measurable_of_countable (projectStep p u)).comp (measurable_pi_apply k)

lemma projLaw (p : PMF (LatticeSite d)) (u : Direction d) (k : ℕ) :
    IdentDistrib (X p u k) (projectStep p u) (Walk p) p.toMeasure :=
  (eval_law p k).comp (u := projectStep p u) (measurable_of_countable _)

lemma projIdent (p : PMF (LatticeSite d)) (u : Direction d) (k : ℕ) :
    IdentDistrib (X p u k) (X p u 0) (Walk p) (Walk p) :=
  (projLaw p u k).trans (projLaw p u 0).symm

lemma projMom (p : PMF (LatticeSite d))
    (h : ∀ i : Coord d, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure)
    (u : Direction d) :
    MemLp (X p u 0) 2 (Walk p) ∧ (∫ b, X p u 0 b ∂Walk p) = 0 := by
  have hh (i : Coord d) := step_moments p i (h i)
  have h' (i : Coord d) := (hh i).1.const_mul (u i)
  change MemLp (fun b => ∑ i, u i * step p i 0 b) 2 (Walk p) ∧
    (∫ b, ∑ i, u i * step p i 0 b ∂Walk p) = 0
  refine ⟨memLp_finsetSum _ (fun i _ => h' i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (h' i).integrable (by norm_num))]
  exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, (hh i).2, mul_zero]

lemma projected_path (p : PMF (LatticeSite d)) (u : Direction d) (n : ℕ) (b : Path d) (s : Time) :
    proj u (path p n b s) = donskerProcess n (X p u) b s := by
  unfold proj
  simp_rw [coord_path]
  by_cases hn : n = 0
  · simp [hn, donskerProcess]
  simp only [donskerProcess,hn, ↓reduceIte,ContinuousMap.smul_apply,ContinuousMap.sum_apply,
    smul_eq_mul, X, projectStep, step, proj]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  ring

end DirectedPolymer.Internal.Donsker.WalkLimits
end
end
