module
public import DirectedPolymer.FreeEnergy.Proofs.LogIntegrability
import Mathlib.Tactic
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.Frozen.StoppedMoments.B1
public import DirectedPolymer.Frozen.StoppedMoments.B2
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.NegativeMoments.Proofs
public section

lemma path_facts :
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  let Wlim := fun ζ => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
    (fun j => ω j ζ) x
  (∀ n, AEMeasurable (W n) P) ∧ AEMeasurable Wlim P ∧
  (∀ᵐ z ∂P, Wlim z ≠ ∞ ∧ Tendsto (fun n => W n z) atTop (𝓝 (Wlim z))) := by
  intro d p ν hν β e Ω m P hP ω hi hl x W L
  obtain ⟨f, hm, hf, hνf, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  let V := fun n : ℕ => fun z => normalizedPointToPlanePartitionFunction p ν β e
    (fun i => f i z) 0 n (Nat.zero_le _) x
  let U := fun z => normalizedPointToPlanePartitionFunctionLowerLimit p ν β e (fun i => f i z) x
  have ht (n) := pointToPlane_first_moment p ν β e P f hm hf hνf 0 n (Nat.zero_le _) x
  have hlim := normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit p ν β e P f hm hf hνf x
  refine ⟨fun n => (ht n).1.aemeasurable.congr ?_, hlim.1.aemeasurable.congr ?_, ?_⟩
  · filter_upwards [he] with z hz
    simp only [W, hz]
  · filter_upwards [he] with z hz
    simp only [L, hz]
  · filter_upwards [he, hlim.2.2.2] with z hz h
    simp only [W, L, hz]
    exact h

end
end DirectedPolymer.Internal.NegativeMoments.Proofs
