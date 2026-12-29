module
public import DirectedPolymer.FullPathOverlapSecondMomentRegime.Proofs.C1

public import DirectedPolymer.CollisionSecondMoments
public import DirectedPolymer.FiniteVolume.Overlaps



set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.FullPathOverlapSecondMomentRegime.Providers
public section

theorem neg_expected_log_normalizedPointToPlane_le_of_variance_mul_green_lt_one : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun z : ℝ => Real.exp (β * z)) ν)
  (hLog : Integrable (fun z => max 0 (-Real.log (normalizedDisorderWeight ν β hExp z).val)) ν),
  let χ := normalizedDisorderWeightVariance ν β hExp
  let G := referenceWalkCollisionGreenFunction p
  let H := ∫ z, max 0 (-Real.log (normalizedDisorderWeight ν β hExp z).val) ∂ν
  let B := ((1 - χ * G)⁻¹).toReal
  let C₀ := (1 + 16 * H) * (1 + χ.toReal)
  G < ⊤ → χ * G < 1 →
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d),
    let W := fun η => normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m n hmn x
    (∀ᵐ η ∂P, 0 < W η ∧ W η < ⊤) ∧
    Integrable (fun η => Real.log (W η).toReal) P ∧
    0 ≤ -(∫ η, Real.log (W η).toReal ∂P) ∧
    -(∫ η, Real.log (W η).toReal ∂P) ≤ 16 * C₀ * G.toReal * B ^ 2
) :=
  @DirectedPolymer.Internal.FullPathOverlapSecondMomentRegime.Proofs.neg_expected_log_normalizedPointToPlane_le_of_variance_mul_green_lt_one

end
end DirectedPolymer.Internal.FullPathOverlapSecondMomentRegime.Providers
