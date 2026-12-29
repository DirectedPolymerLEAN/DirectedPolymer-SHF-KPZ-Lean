module

public import DirectedPolymer.PolymerChaos.Providers.Support.ResultPC6_3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u uι
namespace DirectedPolymer.Internal.PolymerChaos.Providers
public section

theorem PC6_3 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hσ : normalizedDisorderWeightVariance ν β hExp < ⊤)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ i, IdentDistrib (ω i) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d),
  let ξ := fun i η => (normalizedDisorderWeight ν β hExp (ω i η)).val - 1
  let σSq := (normalizedDisorderWeightVariance ν β hExp).toReal
  let Z := fun x η => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun i => ω i η) m n hmn x
  let u := fun r => (referenceWalkCollisionProbability p r).toReal
  let b := fun (k t : ℕ) => ∑ r ∈ Finset.range (t + 1),
    renewalKernelConvolution (fun _ j => u (j : ℕ)) k 0 r (Nat.zero_le r)
  let ψ := referenceWalkVisitWeight p m n hmn x (fun _ => 1)
  let ψk := fun (k : ℕ) (A : Finset (ℕ+ × LatticeSite d)) =>
    if A.card = k then ψ A else 0
  ∃ Y : ℕ → Ω → ℝ,
    (∀ k, HasPolynomialChaos P ξ (ψk k) (Y k)) ∧
    ((fun η => (Z x η).toReal) =ᵐ[P] fun η => ∑ k ∈ Finset.range (n - m + 1), Y k η) ∧
    (∀ k, HasSum (fun A => (ψk k A) ^ 2) (b k (n - m)) ∧
      (∫ η, Y k η ^ 2 ∂P) = σSq ^ k * b k (n - m)) ∧
    ∀ K : ℕ, (∫ η, ((Z x η).toReal - ∑ k ∈ Finset.range (K + 1), Y k η) ^ 2 ∂P) =
      ∑ k ∈ Finset.Ioc K (n - m), σSq ^ k * b k (n - m)
) := @DirectedPolymer.Internal.PolymerChaos.Proofs.PC6_3

end
end DirectedPolymer.Internal.PolymerChaos.Providers
