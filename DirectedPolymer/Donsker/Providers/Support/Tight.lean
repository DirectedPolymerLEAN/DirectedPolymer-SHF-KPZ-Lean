module
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
ATLAS-LICENSE file in docs/verification/donsker-v1.

Adapted on 22 December 2026 from MathlibExt/Probability/Donsker.lean
at ATLAS 035e1808ca0c8983682b74153a02628d616d77ce.
Adapted the private Tight feasibility module for the library definitions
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

lemma scalar_tight (X : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X P)
    (he : ∀ k, IdentDistrib (X k) (X 0) P P) (h2 : MemLp (X 0) 2 P)
    (h0 : P[X 0] = 0) :
    IsTightMeasureSet (Set.range fun n => P.map (fun b => donskerProcess n X b)) := by
  by_cases hv : Var[X 0; P] = 0
  · have h : ∀ᵐ b ∂P, ∀ k, X k b = 0 := by
      apply ae_all_iff.mpr
      intro k
      have e := ae_eq_integral_of_variance_eq_zero ((he k).memLp_iff.mpr h2)
        ((he k).variance_eq.trans hv)
      rwa [(he k).integral_eq, h0] at e
    apply (isTightMeasureSet_singleton (μ := P.map (fun _ => (0 : C(Time, ℝ))))).subset
    rintro _ ⟨n, rfl⟩
    apply Set.mem_singleton_iff.mpr
    apply Measure.map_congr
    filter_upwards [h] with b hb
    simp [donskerProcess,hb]
  let σ := √Var[X 0; P]
  have hσ : σ ≠ 0 := Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm hv))
  let Y := fun k b => σ⁻¹ * X k b
  have hm' : ∀ k, Measurable (Y k) := fun k => measurable_const.mul (hm k)
  have hi' : iIndepFun Y P := hi.comp (fun _ z => σ⁻¹ * z) (by fun_prop)
  have he' : ∀ k, IdentDistrib (Y k) (Y 0) P P := fun k =>
    (he k).comp (u := fun z : ℝ => σ⁻¹ * z) (by fun_prop)
  have hv' : Var[Y 0; P] = 1 := by
    dsimp [Y,σ]
    rw [variance_const_mul,inv_pow,Real.sq_sqrt (variance_nonneg _ _),inv_mul_cancel₀ hv]
  have h0' : P[Y 0] = 0 := by simp [Y,integral_const_mul,h0]
  have hs := donsker_laws_isTightMeasureSet Y hm' hi' he' (h2.const_mul _) h0' hv'
  let f : C(Time, ℝ) → C(Time, ℝ) := fun g => σ • g
  have hc : Continuous f := by unfold f; fun_prop
  apply (hs.map hc).subset
  rintro _ ⟨n, rfl⟩
  refine ⟨_, ⟨n, rfl⟩, ?_⟩
  rw [Measure.map_map hc.measurable (donskerProcess_measurable Y hm' n)]
  apply congrArg (fun g => P.map g)
  funext b
  change σ • donskerProcess n Y b = _
  by_cases hn : n = 0
  · simp [hn, donskerProcess]
  simp only [donskerProcess, hn, ↓reduceIte]
  rw [smul_comm σ, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_smul, show σ * Y k b = X k b from mul_inv_cancel_left₀ hσ _]

theorem tight (p : PMF (LatticeSite d))
    (h : ∀ i : Coord d, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure) :
    IsTightMeasureSet (Set.range fun n => (referenceWalkIncrementLaw p).map
      (rescaledWalkPath (mean p) (fun n => Real.sqrt n) n)) := by
  let m := (d : ℕ)
  let Y := fun (i : Coord d) (n : ℕ) (b : Path d) => donskerProcess n (step p i) b
  have ht (i : Coord d) :
      IsTightMeasureSet (Set.range fun n => (Walk p).map (Y i n)) := by
    obtain ⟨h2,h0⟩ := step_moments p i (h i)
    exact scalar_tight _ (step_meas p i)
      ((increments p).comp (fun _ (z : LatticeSite d) => (z i : ℝ) - mean p i)
        (fun _ => measurable_of_countable _)) (step_law p i) h2 h0
  have hm (i : Coord d) (n : ℕ) : Measurable (Y i n) :=
    donskerProcess_measurable _ (step_meas p i) n
  let F : (Coord d → C(Time, ℝ)) → C(Time, Coord d → ℝ) := fun f => ContinuousMap.pi f
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply continuous_pi
    intro i
    change Continuous (fun a : (Coord d → C(Time, ℝ)) × Time => a.1 i a.2)
    fun_prop
  have he (n : ℕ) (b : Path d) : path p n b = F (fun i => Y i n b) := by
    ext t i
    exact coord_path p n b t i
  have hm' (n : ℕ) : Measurable (path p n) := by
    rw [show path p n = F ∘ (fun b i => Y i n b) from funext (he n)]
    exact hF.measurable.comp (Measurable.of_eval fun i => hm i n)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have hd : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt d.2)
  have hε' : 0 < ε / m := ENNReal.div_pos hε.ne' (ENNReal.natCast_ne_top _)
  choose K hK hc using fun i => (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (ht i)) _ hε'
  have hk := (isCompact_univ_pi hK).image hF
  refine ⟨_, hk, ?_⟩
  rintro _ ⟨n, rfl⟩
  change (Walk p).map (path p n) _ ≤ _
  rw [Measure.map_apply (hm' n) hk.measurableSet.compl]
  have hu : path p n ⁻¹' (F '' (Set.univ.pi K))ᶜ ⊆
      ⋃ i, Y i n ⁻¹' (K i)ᶜ := by
    intro b hb
    by_contra hx
    apply hb
    refine ⟨(fun i => Y i n b), ?_, (he n b).symm⟩
    intro i _
    by_contra hbad
    exact hx (Set.mem_iUnion.mpr ⟨i,hbad⟩)
  refine (measure_mono hu).trans ((measure_iUnion_fintype_le (Walk p) _).trans ?_)
  calc
    _ ≤ ∑ _i : Coord d, ε / m := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Measure.map_apply (hm i n) (hK i).measurableSet.compl]
      exact hc i _ ⟨n,rfl⟩
    _ = ε := by
      rw [Finset.sum_const,Finset.card_univ, nsmul_eq_mul]
      simp only [Coord,Fintype.card_fin]
      exact ENNReal.mul_div_cancel hd (ENNReal.natCast_ne_top _)

end DirectedPolymer.Internal.Donsker.WalkLimits
end
end
