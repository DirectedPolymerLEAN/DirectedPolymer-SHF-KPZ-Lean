module

public import DirectedPolymer.RandomEnvironment.NormalizedGibbsFactor
public import DirectedPolymer.Foundations.PathWeight
public import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer
@[expose] public section

noncomputable def pathTiltedDisorderMeasure {d : ℕ+} {Ω : Type u}
    [MeasurableSpace Ω] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (a : PathIncrements d (N - m)) : Measure Ω :=
  P.withDensity fun η => ENNReal.ofReal
    (pathWeight (normalizedGibbsFactor ν β hExp (fun j => ω j η)) m N hmN x a).val

end
end DirectedPolymer
