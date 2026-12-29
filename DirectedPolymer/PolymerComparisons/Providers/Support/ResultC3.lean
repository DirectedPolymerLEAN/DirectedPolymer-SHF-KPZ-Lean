module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.PolymerComparisons.Providers.Support.ResultC2
public import DirectedPolymer.PolymerComparisons.Providers.Support.MaxIntegral
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

theorem C3 : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  let c := ∫⁻ ζ, min (normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
    (fun j => ω j ζ) x) 1 ∂P
  0 < c ∧ c ≤ 1 ∧ (∫⁻ ζ, ⨆ n : ℕ, W n ζ ∂P) ≤ 4 / c ^ 2
) := by
  intro d p ν hν β e Ω m P hP ω hi hl x hw W c
  obtain ⟨hc,hc',_⟩ := C2 p ν β e P ω hi hl x hw 0 1 zero_lt_one ENNReal.one_lt_top
  obtain ⟨hlQ,hiQ⟩ := FreeEnergyAndL2.canonicalEnergyLaw d ν
  have h (n : ℕ) : AEMeasurable (W n) P ∧ (∫⁻ ζ, W n ζ ∂P) = 1 := by
    have hd := StrongDisorderGap.Proofs.restart_plane_time_law p ν β e P ω hi hl 0 n x
    simp only [Nat.zero_add] at hd
    have h1 := (normalizedPointToPlanePartitionFunction_first_moment p ν β e (Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν))
      (fun j η => η j) (fun i => measurable_pi_apply i) hiQ hlQ 0 n (Nat.zero_le _) 0).2.1
    exact ⟨hd.aemeasurable_fst, hd.lintegral_eq.trans h1⟩
  exact ⟨hc,hc',integrate_crossing P W (fun n => (h n).1) (fun n => (h n).2)
    c hc hc' (fun n a ha ha' => (C2 p ν β e P ω hi hl x hw n a ha ha').2.2)⟩

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
