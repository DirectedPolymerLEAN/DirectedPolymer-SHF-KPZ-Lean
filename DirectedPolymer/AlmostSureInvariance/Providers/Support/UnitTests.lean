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
public import DirectedPolymer.AlmostSureInvariance.Providers.Support.LowerBound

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
lemma summableUnitTests : (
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
    (hBound : ∀ n b, F n b ∈ Set.Icc (0 : ℝ) 1) (m : ℕ → ℕ)
    (hW : (∑' n, ∫⁻ η, ENNReal.ofReal |W (m n) η - Wlim η| ∂P) < ∞)
    (hReplace : (∑' n, ∫⁻ z, ENNReal.ofReal
      |F n z.1 - F n (fun i => if i < m n then z.2 i else z.1 i)| ∂(R.prod R)) < ∞),
    ∀ᵐ η ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ N : ℕ,
      |polymerExpectation p (w η) x N (F n) - (∫ b, F n b ∂R)| < ε
) := by

  intro d p ν _ β e Ω _ P _ ω hi hl x w R W Wlim G hg hb m hW hr
  obtain ⟨k,hk⟩ := ((ENNReal.tendsto_atTop_zero_of_tsum_ne_top hW.ne).eventually
    (gt_mem_nhds zero_lt_one)).exists
  have hw := weakOfOneError p ν β e P ω hi hl x (m k) hk
  let Y := fun η N => weightedPathExpectation p (w η) x N (fun _ => 1)
  let X := fun n η N => weightedPathExpectation p (w η) x N (G n) - (∫ b, G n b ∂R) * Y η N
  have hh := summableCrossings P X _ _ hW hr
    (fun u hu n => allTimes p ν β e P ω hi hl x hw (G n) (hg n) (hb n) (m n) u hu)
  filter_upwards [hh,lowerBound p ν β e P ω hi hl x hw] with η hη hc
  obtain ⟨c,hc,hN⟩ := hc
  intro ε hε
  filter_upwards [hη (ε*c) (mul_pos hε hc)] with n hn
  intro N
  have hp : 0 < Y η N := hc.trans_le (hN N)
  unfold polymerExpectation
  rw [div_sub' hp.ne',mul_comm (Y η N),abs_div,abs_of_pos hp]
  exact (div_lt_iff₀ hp).mpr ((hn N).trans_le (mul_le_mul_of_nonneg_left (hN N) hε.le))

end
end
end DirectedPolymer.Internal.AlmostSureInvariance.Proofs
