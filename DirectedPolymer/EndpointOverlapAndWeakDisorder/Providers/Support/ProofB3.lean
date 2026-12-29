module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.SingleTime
public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.ProofB2
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section


theorem tendsto_expected_sup_single_time_overlap_zero_of_weakDisorder : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν),
  let Y : ℝ → ℝ := fun r => (normalizedDisorderWeight ν β hExp r).val
  (¬ (∀ᵐ r ∂ν, Y r = 1)) →
  ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  WeakDisorder p ν β hExp P ω x →
  let M : ℕ+ → Ω → ℝ := fun k η =>
    let w := gibbsFactor β (fun j => ω j η)
    ⨆ N : {N : ℕ // (k : ℕ) ≤ N},
      if h : pointToPlanePartitionFunction p w 0 N.val (Nat.zero_le _) x ≠ ∞ then
        expectedIntervalOverlap p w 0 N.val (Nat.zero_le _) x h
          k k (Nat.zero_le _) le_rfl N.property
      else 0
  (∀ᵐ η ∂P, ∀ N : ℕ+,
    pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η))
      0 N (Nat.zero_le _) x ≠ ∞) ∧
  (∀ k : ℕ+, Integrable (M k) P) ∧
  Tendsto (fun k : ℕ+ => ∫ η, M k η ∂P) atTop (𝓝 0)
) := by
  intro ν _ β hExp Y hne d Ω _ p P _ ω hIndep hLaw x hwk M
  obtain ⟨hf, hi, ht⟩ :=
    tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder
      ν β hExp hne p P ω hIndep hLaw x hwk
  let w := fun η => gibbsFactor β (fun j => ω j η)
  have hw (j) : AEMeasurable (fun η => (w η j).val) P :=
    ((hLaw j).aemeasurable_fst.const_mul β).exp
  have step := single_time_sup_bounds p P w hw x
  refine ⟨hf, fun k => (step k).1, ?_⟩
  refine squeeze_zero (fun k => integral_nonneg fun η => ((step k).2 η).1) (fun k => ?_) ht
  exact integral_mono (step k).1 (hi k) fun η => ((step k).2 η).2

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
