module

public import DirectedPolymer.Donsker
public import DirectedPolymer.InvariancePrinciple
public import DirectedPolymer.InfiniteVolume
public import DirectedPolymer.MeanSquareConvergenceRate
public import DirectedPolymer.Frozen.RecurrentCollisions.C1
public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Measure.Portmanteau

import Mathlib.Tactic
public import DirectedPolymer.InvariancePrinciple.Providers.Support.Interpolation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer.Internal.AlmostSureInvariance.Proofs
@[expose] public section

open DirectedPolymer.Internal.InvariancePrinciple.Proofs

variable {d : ℕ+}

lemma meshLaw (p : PMF (LatticeSite d)) (x : LatticeSite d)
    (w : ℕ+ × LatticeSite d → ℝ) (hw : ∀ j, 0 ≤ w j) (N : ℕ)
    (h : 0 < weightedPathExpectation p w x N (fun _ => 1)) :
    ∃ Q : ProbabilityMeasure (ℕ → LatticeSite d),
      ∀ F : (ℕ → LatticeSite d) → ℝ,
      (∫ b, F b ∂(Q : Measure _)) = polymerExpectation p w x N F := by
  let R := referenceWalkIncrementLaw p
  let L := fun b : ℕ → LatticeSite d =>
    ∏ j : Fin N, w (⟨j.val + 1, Nat.succ_pos _⟩, x + ∑ i ∈ Finset.range (j.val + 1), b i)
  have hL : Measurable L := by
    unfold L
    apply Finset.measurable_prod
    intro j _
    have ho : Measurable (fun b : ℕ → LatticeSite d => x + ∑ i ∈ Finset.range (j.val + 1), b i) := by fun_prop
    exact (measurable_of_countable (fun z : LatticeSite d => w (⟨j.val + 1,Nat.succ_pos _⟩,z))).comp ho
  have hnn : ∀ b, 0 ≤ L b := fun b => Finset.prod_nonneg fun _ _ => hw _
  let Z := ∫ b, L b ∂R
  have hz : 0 < Z := by simpa only [weightedPathExpectation,one_mul] using! h
  have hi : Integrable L R := by
    by_contra hf
    exact hz.ne' (integral_undef hf)
  let D := fun b => ENNReal.ofReal (L b / Z)
  have hm : Measurable D := (hL.div_const Z).ennreal_ofReal
  have htotal : IsProbabilityMeasure (R.withDensity D) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    unfold D
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
          (ae_of_all _ fun b => div_nonneg (hnn b) hz.le), integral_div]
    change ENNReal.ofReal (Z / Z) = 1
    rw [div_self hz.ne', ENNReal.ofReal_one]
  refine ⟨⟨R.withDensity D,htotal⟩, fun F => ?_⟩
  change (∫ b, F b ∂(R.withDensity D)) = (∫ b, F b * L b ∂R) / (∫ b, 1 * L b ∂R)
  rw [integral_withDensity_eq_integral_toReal_smul hm
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) F]
  simp only [one_mul, D, ENNReal.toReal_ofReal (div_nonneg (hnn _) hz.le), smul_eq_mul]
  rw [← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ fun b => by dsimp [Z]; ring

end
end DirectedPolymer.Internal.AlmostSureInvariance.Proofs
