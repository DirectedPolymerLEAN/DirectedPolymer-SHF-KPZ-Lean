module

public import DirectedPolymer.Donsker
public import DirectedPolymer.InvariancePrinciple
public import DirectedPolymer.InfiniteVolume
public import DirectedPolymer.MeanSquareConvergenceRate
public import DirectedPolymer.Frozen.RecurrentCollisions.C1
public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Measure.Portmanteau

import Mathlib.Tactic
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import DirectedPolymer.AlmostSureInvariance.Providers.Support.MeshDistance
public import DirectedPolymer.AlmostSureInvariance.Providers.Support.MeshSeries

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer.Internal.AlmostSureInvariance.Proofs
@[expose] public section

variable {d : ℕ+}

lemma meshReplacement (p : PMF (LatticeSite d))
    (h₂ : ∀ i : Fin d.val, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure)
    (c : Fin d.val → ℝ) (k : ℕ)
    (F : C(Set.Icc (0 : ℝ) 1, Fin d.val → ℝ) → ℝ) {L : ℝ≥0}
    (hL : LipschitzWith L F) :
    let R := referenceWalkIncrementLaw p
    let X := fun n : ℕ => rescaledWalkPath c (fun j => Real.sqrt j) ((n + 1)^(2*k+4))
    (∑' n : ℕ, ∫⁻ z, ENNReal.ofReal
      |F (X n z.1) - F (X n (fun i => if i < (n + 1)^k then z.2 i else z.1 i))| ∂(R.prod R)) < ∞ := by
  intro R X
  have : IsProbabilityMeasure R := by unfold R referenceWalkIncrementLaw; infer_instance
  have hnorm : Integrable meshNorm p.toMeasure := by
    have hv : Integrable (fun z : LatticeSite d => fun i => (z i : ℝ)) p.toMeasure :=
      integrable_pi_iff.mpr (fun i => (h₂ i).integrable (by norm_num))
    exact hv.norm
  let M := ∫ z, meshNorm z ∂p.toMeasure
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have he (g : (ℕ → LatticeSite d) × (ℕ → LatticeSite d) → LatticeSite d)
      (hg : MeasurePreserving g (R.prod R) p.toMeasure) :
      Integrable (fun z => meshNorm (g z)) (R.prod R) ∧
      (∫ z, meshNorm (g z) ∂(R.prod R)) = M := by
    refine ⟨hg.integrable_comp_of_integrable hnorm,?_⟩
    rw [← integral_map hg.measurable.aemeasurable (f := meshNorm)
      (by rw [hg.map_eq]; exact hnorm.aestronglyMeasurable),hg.map_eq]
  have hev (i : ℕ) : MeasurePreserving (fun b : ℕ → LatticeSite d => b i) R p.toMeasure :=
    ⟨measurable_pi_apply i,Measure.infinitePi_map_eval (fun _ : ℕ => p.toMeasure) i⟩
  have hf (i : ℕ) := he _ ((hev i).comp measurePreserving_fst)
  have hs (i : ℕ) := he _ ((hev i).comp measurePreserving_snd)
  let Y := fun i (z : (ℕ → LatticeSite d) × (ℕ → LatticeSite d)) =>
    meshNorm (z.1 i) + meshNorm (z.2 i)
  have hY (i) : Integrable (Y i) (R.prod R) := (hf i).1.add (hs i).1
  have heY (i) : (∫ z, Y i z ∂(R.prod R)) = M + M :=
    (integral_add (hf i).1 (hs i).1).trans (congrArg₂ (· + ·) (hf i).2 (hs i).2)
  apply meshSeriesTwo (C := (L : ℝ) * (M + M)) (by positivity) k
  intro n
  let m := (n+1)^k
  let l := (n+1)^(2*k+4)
  let B := fun z => (L : ℝ) * ((∑ i ∈ Finset.range m, Y i z) / Real.sqrt l)
  have hi : Integrable B (R.prod R) :=
    ((integrable_finsetSum _ (fun i _ => hY i)).div_const _).const_mul _
  have hn : ∀ z, 0 ≤ B z := by
    intro z
    unfold B Y meshNorm
    positivity
  apply le_trans (b := ∫⁻ z, ENNReal.ofReal (B z) ∂(R.prod R))
  · refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
    rw [← Real.dist_eq]
    apply (hL.dist_le_mul _ _).trans
    exact mul_le_mul_of_nonneg_left
      (meshDistance c m l (Nat.pow_le_pow_right (by omega) (by omega))
        (by unfold l; positivity) z.1 z.2) (by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
  unfold B
  rw [integral_const_mul, integral_div, integral_finsetSum _ (fun i _ => hY i)]
  simp only [heY, Finset.sum_const, Finset.card_range, nsmul_eq_mul, m, l]
  apply le_of_eq
  congr 1
  ring

end
end DirectedPolymer.Internal.AlmostSureInvariance.Proofs
