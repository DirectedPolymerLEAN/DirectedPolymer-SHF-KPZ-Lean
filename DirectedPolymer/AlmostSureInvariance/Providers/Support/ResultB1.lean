module

public import DirectedPolymer.Donsker
public import DirectedPolymer.InvariancePrinciple
public import DirectedPolymer.InfiniteVolume
public import DirectedPolymer.MeanSquareConvergenceRate
public import DirectedPolymer.Frozen.RecurrentCollisions.C1
public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Measure.Portmanteau

public import Mathlib.Tactic
public import DirectedPolymer.AlmostSureInvariance.Providers.Support.UnitTests
public import DirectedPolymer.AlmostSureInvariance.Providers.Support.BoundedTests

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer.Internal.AlmostSureInvariance.Proofs
@[expose] public section

open DirectedPolymer.Internal.InvariancePrinciple.Proofs
open DirectedPolymer.Internal.InfiniteVolume.Proofs
noncomputable section
theorem B1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  let w := fun η j => (normalizedGibbsFactor ν β hExp (fun l => ω l η) j).val
  let R := referenceWalkIncrementLaw p
  let W := fun (n : ℕ) η =>
    (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal
  let Wlim := fun η =>
    (normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x).toReal
  ∀ (F : ℕ → (ℕ → LatticeSite d) → ℝ) (hF : ∀ n, Measurable (F n))
    (hBound : ∃ C : ℝ, ∀ n b, |F n b| ≤ C) (m : ℕ → ℕ)
    (hW : (∑' n, ∫⁻ η, ENNReal.ofReal |W (m n) η - Wlim η| ∂P) < ∞)
    (hReplace : (∑' n, ∫⁻ z, ENNReal.ofReal
      |F n z.1 - F n (fun i => if i < m n then z.2 i else z.1 i)| ∂(R.prod R)) < ∞),
    ∀ᵐ η ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ N : ℕ,
      |polymerExpectation p (w η) x N (F n) - (∫ b, F n b ∂R)| < ε
) := by

  intro d p ν _ β e Ω _ P _ ω hi hl x w R W Wlim F hf hb m hW hr
  obtain ⟨D,G,hd,hg,hg',he,ht⟩ := boundedTests p ν β e P ω hi hl x F hf hb
  have hgr : (∑' n, ∫⁻ z, ENNReal.ofReal
      |G n z.1 - G n (fun i => if i < m n then z.2 i else z.1 i)| ∂(R.prod R)) < ∞ := by
    simp_rw [he,div_eq_inv_mul,ENNReal.ofReal_mul (inv_pos.mpr hd).le,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hr
  have hall := ae_all_iff.mpr fun n => ae_all_iff.mpr fun N => (ht n N).2
  filter_upwards [summableUnitTests p ν β e P ω hi hl x G hg hg' m hW hgr,hall] with η hη h
  intro ε hε
  filter_upwards [hη (ε/D) (div_pos hε hd)] with n hn
  intro N
  rw [(h n N).1]
  exact (lt_div_iff₀' hd).mp (hn N)

end
end
end DirectedPolymer.Internal.AlmostSureInvariance.Proofs
