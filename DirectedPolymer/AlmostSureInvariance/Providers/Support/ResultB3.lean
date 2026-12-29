module

public import DirectedPolymer.Donsker
public import DirectedPolymer.InvariancePrinciple
public import DirectedPolymer.InfiniteVolume
public import DirectedPolymer.MeanSquareConvergenceRate
public import DirectedPolymer.Frozen.RecurrentCollisions.C1
public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Measure.Portmanteau

public import DirectedPolymer.InvariancePrinciple.Providers.Support.PrefixLimit
public import DirectedPolymer.InvariancePrinciple.Providers.Support.Interpolation
public import DirectedPolymer.AlmostSureInvariance.Providers.Support.ResultB2
public import DirectedPolymer.AlmostSureInvariance.Providers.Support.WeakFromLimit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer.Internal.AlmostSureInvariance.Proofs
@[expose] public section

open DirectedPolymer.Internal.InvariancePrinciple.Proofs
  (site_weights test_integrable along transfer_prefix cyl path_measurable determined)

theorem B3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (h₂ : ∀ i : Fin d.val, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure)
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  let W := fun (n : ℕ) η =>
    (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal
  let Wlim := fun η =>
    (normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x).toReal
  (∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ m : ℕ+,
      (∫⁻ η, ENNReal.ofReal |W (m : ℕ) η - Wlim η| ∂P) ≤
        ENNReal.ofReal (C * Real.rpow (m : ℝ) (-a))) →
  let c := fun i : Fin d.val => ∫ z : LatticeSite d, (z i : ℝ) ∂p.toMeasure
  ∀ (μ : ProbabilityMeasure C(Set.Icc (0 : ℝ) 1, Fin d.val → ℝ))
    (hμ : IsBrownianMotionLaw (referenceWalkCovariance p h₂) μ)
    (κ : Kernel Ω (ℕ → LatticeSite d)) [IsMarkovKernel κ]
    (hκ : ∀ᵐ η ∂P, ∀ (n : ℕ) (a : PathIncrements d (n - 0)),
      κ η {b | ∀ i : Fin (n - 0), b i.val = a i} =
        infiniteVolumePolymerPrefixProbability p ν β hExp (fun j => ω j η)
          0 n (Nat.zero_le _) x a),
    ∀ᵐ η ∂P, ∀ f : (C(Set.Icc (0 : ℝ) 1, Fin (d : ℕ) → ℝ)) →ᵇ ℝ,
      Tendsto (fun n => ∫ b, f (rescaledWalkPath c (fun j => Real.sqrt j) n b) ∂κ η)
        atTop (𝓝 (∫ y, f y ∂(μ : Measure _)))
) := by
  intro d p h₂ ν _ β hExp Ω _ P _ ω hi hl x W Wlim hRate c μ hμ κ _ hκ
  let w := fun η j => (normalizedGibbsFactor ν β hExp (fun i => ω i η) j).val
  have hw := weakOfRate p ν β hExp P ω hi hl x hRate
  have : IsProbabilityMeasure (referenceWalkIncrementLaw p) := by
    unfold referenceWalkIncrementLaw
    infer_instance
  obtain ⟨ha, hi', hp, hm⟩ := site_weights ν β hExp P ω hi hl
  have H := DirectedPolymer.Internal.InvariancePrinciple.Proofs.A2 p P _ ha hi' hp hm x
  have hu := ae_all_iff.mpr fun N => (H N (fun _ => 1) (integrable_const _) measurable_const).1
  -- Fix the environment before choosing a test function.
  filter_upwards [DirectedPolymer.Internal.InvariancePrinciple.Proofs.A4 p ν β hExp P ω hi hl x,
    hκ, hu, ae_tendsto_polymerPrefixProbability_totalVariation p ν β hExp P ω hi hl x hw,
    B2 p h₂ ν β hExp P ω hi hl x hRate μ hμ] with η h hK h1 ht hB
  intro f
  let F := fun n b => f (rescaledWalkPath c (fun j => Real.sqrt j) n b)
  have hb (n b) : |F n b| ≤ ‖f‖ := by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hB f (ε/2) (half_pos he)] with n hn
  have hx := path_measurable c (fun j => Real.sqrt j) n
  have hiF : ∀ N, Integrable (fun b => F n b * along x N (w η) b) (referenceWalkIncrementLaw p) := by
    intro N
    have hi1 : Integrable (along x N (w η)) (referenceWalkIncrementLaw p) := by
      have h1N : Integrable (fun b => 1 * along x N (w η) b) (referenceWalkIncrementLaw p) := h1 N
      simpa only [one_mul] using h1N
    exact hi1.bdd_mul (f.continuous.measurable.comp hx).aestronglyMeasurable
      (ae_of_all _ fun b => f.norm_coe_le_norm _)
  -- First hold the observed prefix fixed and send the terminal time to infinity.
  have hT : Tendsto (fun k => polymerExpectation p (w η) x (n+k) (F n))
      atTop (𝓝 (∫ b, F n b ∂κ η)) := by
    refine (transfer_prefix p x n (w η) (fun _ =>
      (normalizedGibbsFactor ν β hExp (fun i => ω i η) _).property.le) (fun N => (h N).1)
      (F n) hiF h1 (fun b b' hbb => congrArg f (determined c (fun j => Real.sqrt j) n b b' hbb))
      (κ η) (test_integrable f hx) ‖f‖ (hb n) ?_).2
    refine (ht n).congr' (Eventually.of_forall fun k => ?_)
    have ha := (h (n+k)).2.2 n (Nat.le_add_right n k)
    let a₀ : PathIncrements d (n - 0) := fun _ => 0
    have hf := (ha a₀).choose
    dsimp only
    rw [dite_eq_left hf]
    apply tsum_congr
    intro a
    unfold cyl w
    rw [hK n a, (ha a).choose_spec]
  rw [Real.dist_eq]
  exact (le_of_tendsto (hT.sub_const (∫ y, f y ∂(μ : Measure _))).abs
    (Eventually.of_forall fun k => (hn (n+k) (Nat.le_add_right n k)).le)).trans_lt (half_lt_self he)

end
end DirectedPolymer.Internal.AlmostSureInvariance.Proofs
