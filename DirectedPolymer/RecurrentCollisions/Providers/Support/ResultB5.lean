module
public import DirectedPolymer.RecurrentCollisions.ReferenceWalkCollisionLocalTimeLaplaceTransform
public import DirectedPolymer.RecurrentCollisions.Providers.Support.ResultB1
public import DirectedPolymer.RecurrentCollisions.Providers.Support.ResultB4
public import DirectedPolymer.RecurrentCollisions.Providers.Support.Rate
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.RecurrentCollisions.Proofs
public section

theorem B5 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (_hν : ¬ ∃ c : ℝ, ∀ᵐ r ∂ν, r = c) (_hβ : β ≠ 0)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
  (θ : ℝ) (_hθ : 0 < θ) (_hθ1 : θ < 1),
  let W := fun η => (normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) m N hmN x).toReal
  let G := (truncatedCollisionGreenFunction p (N - m) 0 0).toReal
  let Δ := disorderTiltTotalVariationDistance ν β hExp
  Integrable (fun η => Real.rpow (W η) θ) P ∧
  (∫ η, Real.rpow (W η) θ ∂P) ≤
    Real.exp (θ / (8 * (1 - θ))) * Real.rpow (2 / Δ) θ *
      Real.rpow (1 + G) (-θ / 2)
) := by
  intro d Ω _ p ν _ β e P _ ω hi hl hn hb m N h x θ ht ht1 W G Δ
  obtain ⟨_,_,h0,h1,_,_,_,_,hz⟩ := B1 ν β e
  have hd : 0 < Δ := lt_of_le_of_ne h0 (Ne.symm fun he => hn ((hz.mp he).resolve_left hb))
  have hg : 0 ≤ G := ENNReal.toReal_nonneg
  obtain ⟨hint,hf,hk⟩ := B4 p ν β e P ω hi hl m N h x θ ht ht1
    (Real.sqrt (1 + G))⁻¹ (by positivity)
  exact ⟨hint, hf.trans (hk.trans (optimize G Δ θ hg hd h1 ht ht1))⟩

end
end DirectedPolymer.Internal.RecurrentCollisions.Proofs
