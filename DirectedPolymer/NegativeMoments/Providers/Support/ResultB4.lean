module
public import DirectedPolymer.NegativeMoments.Providers.Support.LogConvergence
public import DirectedPolymer.NegativeMoments.Providers.Support.ResultB3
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

theorem B4 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
  (r : ℝ) (hr : 0 < r) (q : ℝ) (hq : 0 < q),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  let Wlim := fun ζ => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
    (fun j => ω j ζ) x
  let logW := fun n ζ => Real.log (W n ζ).toReal
  let logWlim := fun ζ => Real.log (Wlim ζ).toReal
  (∫⁻ ζ, (Wlim ζ) ^ (-r) ∂P) < ∞ →
    (∀ n, MemLp (logW n) (ENNReal.ofReal q) P) ∧
    MemLp logWlim (ENNReal.ofReal q) P ∧
    (∀ᵐ ζ ∂P, Tendsto (fun n => logW n ζ) atTop (𝓝 (logWlim ζ))) ∧
    Tendsto (fun n => eLpNorm (logW n - logWlim) (ENNReal.ofReal q) P) atTop (𝓝 0)
) := by
  intro d p ν hν β e Ω m P hP ω hi hl x r hr q hq W L g l hI
  obtain ⟨hm, hL, hc⟩ := path_facts p ν β e P ω hi hl x
  have hpos : ∀ᵐ z ∂P, L z ≠ 0 := by
    filter_upwards [ae_lt_top' (hL.pow_const (-r)) hI.ne] with z hz
    change L z ^ (-r) < ∞ at hz
    intro hz'
    rw [hz', ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hr)] at hz
    exact lt_irrefl _ hz
  have hconv : ∀ᵐ z ∂P, Tendsto (fun n => g n z) atTop (𝓝 (l z)) := by
    filter_upwards [hpos, hc] with z hz h
    have hn : (L z).toReal ≠ 0 := (ENNReal.toReal_pos hz h.1).ne'
    exact (Real.continuousAt_log hn).tendsto.comp ((ENNReal.tendsto_toReal h.1).comp h.2)
  have ht := B3 p ν β e P ω hi hl x r hr q hq hI
  obtain ⟨h₁, h₂, h₃⟩ := log_envelope (P := P) (g := g) (l := l) hq
    (fun n => (hm n).ennreal_toReal.log) hL.ennreal_toReal.log hconv ht
  exact ⟨h₁, h₂, hconv, h₃⟩

end
end DirectedPolymer.Internal.NegativeMoments.Proofs
