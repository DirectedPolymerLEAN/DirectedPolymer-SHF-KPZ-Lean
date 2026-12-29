module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.MartSetup
public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.ProofA1
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section


open PredictiveOverlapAndSecondMoments

theorem overlap_transfer {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r}) (x : LatticeSite d)
    (hf : ∀ n, pointToPlanePartitionFunction p w 0 n (Nat.zero_le n) x ≠ ∞) :
    let I (n : ℕ) := if h : pointToPlanePartitionFunction p w 0 n (Nat.zero_le n) x ≠ ∞ then
        predictiveEndpointOverlap p w 0 (n + 1) (Nat.zero_lt_succ n) x h else 0
    let R (n : ℕ) := if h : pointToPlanePartitionFunction p w 0 (n+1) (Nat.zero_le _) x ≠ ∞ then
        expectedIntervalOverlap p w 0 (n + 1) (Nat.zero_le _) x h
          (n + 1) (n + 1) (Nat.zero_le _) le_rfl le_rfl else 0
    Summable I ↔ Summable R := by
  intro I R
  let q := ∑' z : LatticeSite d, (p z).toReal ^ 2
  have H (n) : 0 < q ∧ q * R n ≤ I (n+1) ∧ I (n+1) ≤ R n := by
    dsimp only [I,R]
    rw [dite_eq_left (hf _),dite_eq_left (hf _)]
    exact predictiveEndpointOverlap_comparison_with_endpointOverlap p w 0 _ (Nat.zero_le _) x (hf _)
  have hn (n) : 0 ≤ I (n+1) := by
    dsimp only [I]
    rw [dite_eq_left (hf _)]
    exact (predictiveEndpointProbability_normalization_and_overlap_bounds
      p w 0 _ (Nat.succ_pos _) x (hf _)).2.2.2.1.le
  rw [← summable_nat_add_iff 1]
  constructor
  · intro h
    refine Summable.of_nonneg_of_le (fun n => (hn n).trans (H n).2.2) ?_ (h.mul_left q⁻¹)
    exact fun n => (le_inv_mul_iff₀ (H n).1).mpr (H n).2.1
  · exact fun h => Summable.of_nonneg_of_le hn (fun n => (H n).2.2) h

theorem overlap_paths {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hm : ∀ j, Measurable (ω j)) (hi : iIndepFun ω P)
    (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (x : LatticeSite d) :
    let W := fun (n : ℕ) η => (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le _) x).toReal
    let L := fun η => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x
    ∀ᵐ η ∂P, (∀ n, pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η))
      0 n (Nat.zero_le n) x ≠ ∞) ∧ L η ≠ ∞ ∧ Tendsto (fun n => W n η) atTop (𝓝 (L η).toReal) := by
  intro W L
  have hf n := (normalizedPointToPlanePartitionFunction_first_moment p ν β hExp P ω hm hi hl
    0 n (Nat.zero_le _) x).2.2
  have h := (normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit
    p ν β hExp P ω hm hi hl x).2.2.2
  filter_upwards [h,ae_all_iff.mpr hf] with η hη hfin
  exact ⟨fun n => (WposFinite p ν β hExp _ 0 n (Nat.zero_le _) x).2.mp (hfin n),
    hη.1, (ENNReal.tendsto_toReal hη.1).comp hη.2⟩

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
