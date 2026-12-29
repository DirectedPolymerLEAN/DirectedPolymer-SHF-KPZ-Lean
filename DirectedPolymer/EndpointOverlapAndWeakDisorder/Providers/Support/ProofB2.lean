module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.ProofB1
public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.VisitLimit
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section



open FreeEnergy PredictiveOverlapAndSecondMoments

set_option maxHeartbeats 560000 in
theorem tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder : (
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
        ⨆ y : LatticeSite d, polymerVisitProbability p w 0 N.val (Nat.zero_le _) x h
          ⟨(k : ℕ), Nat.zero_le _, N.property⟩ y
      else 0
  (∀ᵐ η ∂P, ∀ N : ℕ+,
    pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η))
      0 N (Nat.zero_le _) x ≠ ∞) ∧
  (∀ k : ℕ+, Integrable (M k) P) ∧
  Tendsto (fun k : ℕ+ => ∫ η, M k η ∂P) atTop (𝓝 0)
) := by
  intro ν _ β hExp Y hY d Ω _ p P _ ω hi hl x hw M
  obtain ⟨v,hv,hvi,hvl,hvω⟩ := exists_measurable_iid_version P ν ω hl hi
  let V := fun η j => v j η
  let F := fun η j => ω j η
  let Z := fun f n => normalizedPointToPlanePartitionFunction p ν β hExp f 0 n (Nat.zero_le _) x
  let M' := fun (k : ℕ+) f => ⨆ N : {N : ℕ // (k:ℕ) ≤ N}, visitSup p β x k N.val N.property f
  have he : F =ᵐ[P] V := hvω.mono (fun _ h => funext h)
  have hw' : WeakDisorder p ν β hExp P v x := by
    filter_upwards [hw,he] with η hη h
    change ∃ L : ℝ, 0 < L ∧ Tendsto (Z (V η)) atTop (𝓝 (ENNReal.ofReal L))
    rw [← h]
    exact hη
  have hf : ∀ᵐ η ∂P, ∀ N : ℕ+, Z (V η) N ≠ ∞ := ae_all_iff.mpr fun N =>
    (pointToPlane_first_moment p ν β hExp P v hv hvi hvl 0 N (Nat.zero_le _) x).2.2
  have heM (k) : M k =ᵐ[P] fun η => M' k (V η) := he.fun_comp (M' k)
  obtain ⟨hint,hlim⟩ := visit_limit_measurable p ν β hExp P v hv hvi hvl x hY hw'
  refine ⟨?_,fun k => (hint k).congr (heM k).symm,
    hlim.congr' (Eventually.of_forall fun k => integral_congr_ae (heM k).symm)⟩
  filter_upwards [he,hf] with η h hη
  intro N
  refine (WposFinite p ν β hExp (F η) 0 N (Nat.zero_le _) x).2.mp ?_
  rw [h]
  exact hη N

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
