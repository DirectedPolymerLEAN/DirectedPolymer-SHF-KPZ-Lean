module

public import DirectedPolymer.EntropyCriteria.Providers.Support.ResultA3

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.EntropyCriteria.Providers
@[expose] public section

theorem A3 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  let W := fun (N : ℕ) (η : Ω) => normalizedPointToPlanePartitionFunction
    p ν β hExp (fun j => ω j η) 0 N (Nat.zero_le N) x
  let Ptilde := fun N : ℕ => sizeBiasedDisorderMeasure
    p ν β hExp P ω 0 N (Nat.zero_le N) x
  StrongDisorder p ν β hExp P ω x ↔
  (∀ L : ℝ, 0 < L →
    Tendsto (fun N => Ptilde N {η | ENNReal.ofReal L < W N η}) atTop (𝓝 1))
) := @DirectedPolymer.Internal.EntropyCriteria.Proofs.A3

end
end DirectedPolymer.Internal.EntropyCriteria.Providers
