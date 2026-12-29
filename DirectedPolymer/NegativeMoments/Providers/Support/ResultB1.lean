module
public import DirectedPolymer.NegativeMoments.Providers.Support.LimitBound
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

theorem B1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
  (r : ℝ) (hr : 0 < r),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  let Wlim := fun ζ => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
    (fun j => ω j ζ) x
  Monotone (fun n => ∫⁻ ζ, (W n ζ) ^ (-r) ∂P) ∧
  (⨆ n : ℕ, ∫⁻ ζ, (W n ζ) ^ (-r) ∂P) = (∫⁻ ζ, (Wlim ζ) ^ (-r) ∂P) ∧
  Tendsto (fun n => ∫⁻ ζ, (W n ζ) ^ (-r) ∂P) atTop
    (𝓝 (∫⁻ ζ, (Wlim ζ) ^ (-r) ∂P))
) := by
  intro d p ν hν β e Ω m P hP ω hi hl x r hr W L
  obtain ⟨f, hm, hf, hνf, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  let V := fun n : ℕ => fun z => normalizedPointToPlanePartitionFunction p ν β e
    (fun i => f i z) 0 n (Nat.zero_le _) x
  let U := fun z => normalizedPointToPlanePartitionFunctionLowerLimit p ν β e (fun i => f i z) x
  have heq : (fun n => ∫⁻ z, W n z ^ (-r) ∂P) = fun n => ∫⁻ z, V n z ^ (-r) ∂P := by
    funext n
    apply lintegral_congr_ae
    filter_upwards [he] with z hz
    simp only [V, W, hz]
  have heqL : (∫⁻ z, L z ^ (-r) ∂P) = ∫⁻ z, U z ^ (-r) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [he] with z hz
    simp only [L, U, hz]
  change Monotone (fun n => ∫⁻ z, W n z ^ (-r) ∂P) ∧
    iSup (fun n => ∫⁻ z, W n z ^ (-r) ∂P) = (∫⁻ z, L z ^ (-r) ∂P) ∧
    Tendsto (fun n => ∫⁻ z, W n z ^ (-r) ∂P) atTop (𝓝 (∫⁻ z, L z ^ (-r) ∂P))
  rw [heq, heqL]
  have ht (n) := pointToPlane_first_moment p ν β e P f hm hf hνf 0 n (Nat.zero_le _) x
  have hmart := MartingaleLimits.canonical_real_martingale p ν β e P f hm hf hνf x
  have hlim := normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit p ν β e P f hm hf hνf x
  have hc : ∀ᵐ z ∂P, Tendsto (fun n => V n z) atTop (𝓝 (U z)) :=
    hlim.2.2.2.mono fun _ hz => hz.2
  have hb (k : ℕ) := inverse_event_bounds (W := V) hmart (fun i => (ht i).1)
    (fun i => (ht i).2.2) hc hr (k := k) MeasurableSet.univ
  simp only [Measure.restrict_univ] at hb
  have hmon : Monotone (fun n => ∫⁻ z, V n z ^ (-r) ∂P) :=
    fun k n hn => (hb k).1 n hn
  have hid : (⨆ n, ∫⁻ z, V n z ^ (-r) ∂P) = ∫⁻ z, U z ^ (-r) ∂P := by
    refine le_antisymm (iSup_le fun k => (hb k).2) ?_
    simpa only [Measure.restrict_univ] using
      inverse_integral_fatou (X := V) r (fun i => (ht i).1) Set.univ hc
        (B := ⨆ n, ∫⁻ z, V n z ^ (-r) ∂P)
        (fun n => by rw [Measure.restrict_univ]; exact le_iSup (fun i => ∫⁻ z, V i z ^ (-r) ∂P) n)
  exact ⟨hmon, hid, hid ▸ tendsto_atTop_iSup hmon⟩

end
end DirectedPolymer.Internal.NegativeMoments.Proofs
