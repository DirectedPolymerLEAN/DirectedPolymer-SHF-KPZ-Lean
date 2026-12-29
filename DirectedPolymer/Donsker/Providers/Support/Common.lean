module
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
ATLAS-LICENSE file in docs/verification/donsker-v1.

Adapted on 22 December 2026 from MathlibExt/Probability/Donsker.lean
at ATLAS 035e1808ca0c8983682b74153a02628d616d77ce.
Adapted the private Common feasibility module for the library definitions
and locally attributed scalar estimates.
-/

public import DirectedPolymer.Donsker.Providers.Support.Scalar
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

abbrev Time := Set.Icc (0 : ℝ) 1
abbrev Path (d : ℕ+) := ℕ → LatticeSite d
abbrev Coord (d : ℕ+) := Fin (d : ℕ)
-- The product measure is definitionally equal to referenceWalkIncrementLaw p.
abbrev Walk (p : PMF (LatticeSite d)) :=
  Measure.infinitePi (fun _ : ℕ => p.toMeasure)

def mean (p : PMF (LatticeSite d)) (i : Coord d) :=
  ∫ z : LatticeSite d, (z i : ℝ) ∂p.toMeasure

def step (p : PMF (LatticeSite d)) (i : Coord d) (k : ℕ) (b : Path d) :=
  (b k i : ℝ) - mean p i

def path (p : PMF (LatticeSite d)) :=
  rescaledWalkPath (mean p) (fun n => Real.sqrt n)

lemma eval_law (p : PMF (LatticeSite d)) (k : ℕ) :
    IdentDistrib (fun b : Path d => b k) id (Walk p) p.toMeasure :=
  ⟨(measurable_pi_apply _).aemeasurable, measurable_id.aemeasurable, by
    rw [Measure.map_id]; exact Measure.infinitePi_map_eval (fun _ => p.toMeasure) k⟩

lemma increments (p : PMF (LatticeSite d)) :
    iIndepFun (fun k (b : Path d) => b k) (Walk p) :=
  iIndepFun_infinitePi (P := fun _ : ℕ => p.toMeasure) (X := fun _ => id) (fun _ => measurable_id)

lemma step_meas (p : PMF (LatticeSite d)) (i : Coord d) (k : ℕ) : Measurable (step p i k) :=
  (measurable_of_countable (fun z : LatticeSite d => (z i : ℝ) - mean p i)).comp (measurable_pi_apply k)

lemma step_law (p : PMF (LatticeSite d)) (i : Coord d) (k : ℕ) :
    IdentDistrib (step p i k) (step p i 0) (Walk p) (Walk p) :=
  ((eval_law p k).trans (eval_law p 0).symm).comp
    (u := fun z : LatticeSite d => (z i : ℝ) - mean p i) (measurable_of_countable _)

lemma step_moments (p : PMF (LatticeSite d)) (i : Coord d)
    (h : MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure) :
    MemLp (step p i 0) 2 (Walk p) ∧ (∫ b, step p i 0 b ∂Walk p) = 0 := by
  have e : IdentDistrib (fun b : Path d => (b 0 i : ℝ)) (fun z => (z i : ℝ))
      (Walk p) p.toMeasure :=
    (eval_law p 0).comp (u := fun z : LatticeSite d => (z i : ℝ)) (measurable_of_countable _)
  have h0 := e.memLp_iff.mpr h
  refine ⟨h0.sub (memLp_const (mean p i)), ?_⟩
  unfold step
  rw [integral_sub (h0.integrable (by norm_num)) (integrable_const _), e.integral_eq]
  simp [mean]

lemma coord_path (p : PMF (LatticeSite d)) (n : ℕ) (b : Path d) (t : Time) (i : Coord d) :
    path p n b t i = donskerProcess n (step p i) b t := by
  by_cases hn : n = 0
  · subst n; simp [path, rescaledWalkPath, donskerProcess]
  simp only [path, rescaledWalkPath, ContinuousMap.coe_mk, donskerProcess,
    hn, ↓reduceIte, ContinuousMap.smul_apply, ContinuousMap.sum_apply,
    smul_eq_mul, div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  change _ = step p i k b * donskerWeight n k t
  simp only [step, donskerWeight, donskerClamp, mul_comm t.val, min_comm (1:ℝ), max_comm (0:ℝ)]
  exact mul_comm _ _

end DirectedPolymer.Internal.Donsker.WalkLimits
end
end
