module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic

public import DirectedPolymer.Renewal.RenewalCount

set_option autoImplicit false

open scoped BigOperators Classical ENNReal Topology
open Filter
namespace DirectedPolymer
public section

@[expose] noncomputable def renewalCountLaplaceTransform
    (K : PMF ℕ+) (a : ℝ) (n : ℕ) : ℝ :=
  letI : MeasurableSpace ℕ+ := ⊤
  ∫ r : ↥(Finset.Icc (1 : ℕ) n) → ℕ+,
    Real.exp (-a * (renewalCount n r : ℝ))
    ∂MeasureTheory.Measure.pi (fun _ : ↥(Finset.Icc (1 : ℕ) n) => K.toMeasure)

end
end DirectedPolymer
