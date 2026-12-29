module

public import DirectedPolymer.HigherMoments.Proofs.WeakDisorderCriterion
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! Two generic proof ingredients: converting a finite real moment into an
extended moment, and disjointness of positive and zero martingale limits. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical
public section

theorem lintegral_rpow_le_of_real_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ≥0∞) (q C : ℝ) (hq : 0 ≤ q)
    (hX : ∀ z, X z ≠ ∞)
    (hint : Integrable (fun z => Real.rpow (X z).toReal q) P)
    (hbound : (∫ z, Real.rpow (X z).toReal q ∂P) ≤ C) :
    (∫⁻ z, (X z) ^ q ∂P) ≤ ENNReal.ofReal C := by
  have hp (z : Ω) : ENNReal.ofReal (Real.rpow (X z).toReal q) = (X z) ^ q := by
    simpa only [Real.rpow_eq_pow, ENNReal.ofReal_toReal (hX z)] using
      (ENNReal.ofReal_rpow_of_nonneg (x := (X z).toReal)
        ENNReal.toReal_nonneg hq).symm
  calc
    _ = ∫⁻ z, ENNReal.ofReal (Real.rpow (X z).toReal q) ∂P :=
      lintegral_congr_ae (.of_forall fun z => (hp z).symm)
    _ = ENNReal.ofReal (∫ z, Real.rpow (X z).toReal q ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg _)).symm
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hbound

theorem weak_strong_disorder_false {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (x : LatticeSite d)
    (hWeak : WeakDisorder p ν β hExp P ω x)
    (hStrong : StrongDisorder p ν β hExp P ω x) : False := by
  obtain ⟨z, hz0, L, hL, hzL⟩ := (hStrong.and hWeak).exists
  have hzero : (0 : ℝ≥0∞) = ENNReal.ofReal L := tendsto_nhds_unique hz0 hzL
  exact (ENNReal.ofReal_pos.mpr hL).ne' hzero.symm

end
end DirectedPolymer.Internal.HigherMoments.Critical
