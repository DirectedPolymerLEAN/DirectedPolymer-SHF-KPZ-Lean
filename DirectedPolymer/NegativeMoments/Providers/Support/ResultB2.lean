module
public import DirectedPolymer.NegativeMoments.Providers.Support.FirstHitBound
public import DirectedPolymer.FreeEnergy.Proofs.LogIntegrability
import Mathlib.Tactic
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FreeEnergyAndL2
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.NegativeMoments.Proofs
public section

theorem B2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
  (r : ℝ) (hr : 0 < r) (u : ℝ) (hu : 0 < u),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  let Wlim := fun ζ => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
    (fun j => ω j ζ) x
  P {ζ | (⨅ n : ℕ, W n ζ) ≤ ENNReal.ofReal u} ≤
    (ENNReal.ofReal u) ^ r * (∫⁻ ζ, (Wlim ζ) ^ (-r) ∂P)
) := by
  intro d p ν hν β e Ω m P hP ω hi hl x r hr u hu W L
  obtain ⟨f, hm, hf, hνf, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  let V := fun n : ℕ => fun z => normalizedPointToPlanePartitionFunction p ν β e
    (fun i => f i z) 0 n (Nat.zero_le _) x
  let U := fun z => normalizedPointToPlanePartitionFunctionLowerLimit p ν β e (fun i => f i z) x
  have heq : {z | (⨅ n, W n z) ≤ ENNReal.ofReal u} =ᵐ[P]
      {z | (⨅ n, V n z) ≤ ENNReal.ofReal u} := by
    filter_upwards [he] with z hz
    simp only [W, V, hz]
  have heqL : (∫⁻ z, L z ^ (-r) ∂P) = ∫⁻ z, U z ^ (-r) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [he] with z hz
    simp only [L, U, hz]
  rw [measure_congr heq, heqL]
  have ht (n) := pointToPlane_first_moment p ν β e P f hm hf hνf 0 n (Nat.zero_le _) x
  have hmart := MartingaleLimits.canonical_real_martingale p ν β e P f hm hf hνf x
  have hlim := normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit p ν β e P f hm hf hνf x
  have hc : ∀ᵐ z ∂P, Tendsto (fun n => V n z) atTop (𝓝 (U z)) :=
    hlim.2.2.2.mono fun _ hz => hz.2
  have had := (normalizedPointToPlanePartitionFunction_martingale_property p ν β e P f hm hf hνf x).1
  exact down_bound (W := V) had hmart (fun n => (ht n).1) (fun n => (ht n).2.2) hc hr hu

end
end DirectedPolymer.Internal.NegativeMoments.Proofs
