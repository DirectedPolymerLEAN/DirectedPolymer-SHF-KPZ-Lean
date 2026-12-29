module

public import DirectedPolymer.RandomEnvironment.SizeBiasedDisorderMeasure
public import DirectedPolymer.RandomEnvironment.NormalizedGibbsFactor
public import DirectedPolymer.Foundations.UnnormalizedPolymerWeight
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer
@[expose] public section

/-- The joint measure of a finite reference path and disorder, weighted by its
normalized environmental path weight. -/
noncomputable def sizeBiasedPathDisorderMeasure {d : ℕ+} {Ω : Type u}
    [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d) :
    Measure (PathIncrements d (N - m) × Ω) :=
  Measure.sum fun a : PathIncrements d (N - m) =>
    Measure.map (fun η : Ω => (a, η))
      (P.withDensity (fun η => unnormalizedPolymerWeight p
        (normalizedGibbsFactor ν β hExp (fun j => ω j η)) m N hmN x a))

end
end DirectedPolymer
