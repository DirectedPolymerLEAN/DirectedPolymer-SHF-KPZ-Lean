module

public import DirectedPolymer.MixedSecondMomentsAndOverlap.D1
public import DirectedPolymer.ReferenceWalk.CollisionProbability
public import DirectedPolymer.RandomEnvironment.NormalizedPointToPlanePartitionFunction
public import DirectedPolymer.RandomEnvironment.NormalizedDisorderWeightVariance
public import Mathlib.Probability.Moments.Variance
public import DirectedPolymer.TransitionAveragedMoments.Providers.Support.Transition
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.TransitionAveragedMoments
public section

open Internal.SpatialLogVariance Internal.MixedSecondMomentsAndOverlap.Proofs
open Internal.ReferenceWalkEstimates
variable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)

include hIndep hLaw in
/-- Each transition average is measurable up to null sets and has unit mass. -/
theorem prefix_mean (s n : ℕ) (hs : s ≤ n) (x : LatticeSite d) :
  let Z := fun (k : ℕ) (hk : k ≤ n) (z : LatticeSite d) (η : Ω) =>
    ∑' v : LatticeSite d, referenceWalkTransitionProbability p 0 k (Nat.zero_le k) z v *
      normalizedPointToPlanePartitionFunction p ν β hExp (fun i => ω i η) k n hk v
  AEMeasurable (Z s hs x) P ∧ (∫⁻ η, Z s hs x η ∂P) = 1 := by
  intro Z
  let q := referenceWalkTransitionProbability p 0 s (Nat.zero_le _) x
  let U := fun v η =>
    normalizedPointToPlanePartitionFunction p ν β hExp (fun i => ω i η) s n hs v
  have h (v) : AEMeasurable (U v) P ∧ (∫⁻ η, U v η ∂P) = 1 :=
    ⟨(weightFacts p ν β hExp P ω hIndep hLaw s n hs v).1, (weightFacts p ν β hExp P ω hIndep hLaw s n hs v).2.1⟩
  have hm (v) : AEMeasurable (fun η => q v * U v η) P :=
    aemeasurable_const.mul (h v).1
  refine ⟨AEMeasurable.tsum hm, (lintegral_tsum hm).trans ?_⟩
  refine (tsum_congr fun v => ?_).trans (transition_mass p x s).tsum_eq
  rw [lintegral_const_mul'' _ (h v).1, (h v).2, mul_one]

include hIndep hLaw in
theorem origin_moment_finite (hσ : normalizedDisorderWeightVariance ν β hExp < ⊤) (j : ℕ) :
    (∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun i => ω i η) 0 j (Nat.zero_le j) 0) ^ 2 ∂P) ≠ ∞ := by
  simpa only [Nat.zero_add] using diagFinite p ν β hExp P ω hIndep hLaw 0 hσ j

include hIndep hLaw in
theorem collision_sum_finite (I : Finset ℕ) (n : ℕ) (x y : LatticeSite d) :
  let σSq := normalizedDisorderWeightVariance ν β hExp
  let b : ℕ → ℝ≥0∞ := fun j =>
    ∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun i => ω i η) 0 j (Nat.zero_le j) 0) ^ 2 ∂P
  (σSq < ⊤ ∨ ∀ r ∈ I, referenceWalkCollisionProbabilityFromSites p x y r = 0) →
    σSq * ∑ r ∈ I, referenceWalkCollisionProbabilityFromSites p x y r * b (n-r) < ⊤ := by
  intro σSq b h
  rcases h with hσ | hzero
  · exact ENNReal.mul_lt_top hσ (lt_top_iff_ne_top.mpr (ENNReal.sum_ne_top.mpr
      fun r _ => ENNReal.mul_ne_top (qFinite p x y r)
        (origin_moment_finite p ν β hExp P ω hIndep hLaw hσ (n-r))))
  · rw [Finset.sum_eq_zero (fun r hr => by rw [hzero r hr, zero_mul]), mul_zero]
    exact ENNReal.zero_lt_top

/-- Direct integration also covers disjoint paths when neither marginal is in L². -/
theorem covariance_of_unit_means {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ≥0∞} {C : ℝ≥0∞}
    (hx : AEMeasurable X P ∧ (∫⁻ η, X η ∂P) = 1)
    (hy : AEMeasurable Y P ∧ (∫⁻ η, Y η ∂P) = 1)
    (hxy : (∫⁻ η, X η * Y η ∂P) = 1 + C) (hc : C < ⊤) :
    Integrable (fun η => (X η).toReal * (Y η).toReal) P ∧
    cov[fun η => (X η).toReal, fun η => (Y η).toReal; P] = C.toReal := by
  have hxf := hx.2.trans_ne ENNReal.one_ne_top
  have hyf := hy.2.trans_ne ENNReal.one_ne_top
  have hxt := ae_lt_top' hx.1 hxf
  have hyt := ae_lt_top' hy.1 hyf
  have ix := integrable_toReal_of_lintegral_ne_top hx.1 hxf
  have iy := integrable_toReal_of_lintegral_ne_top hy.1 hyf
  have ip : Integrable (fun η => (X η).toReal * (Y η).toReal) P := by
    simp_rw [← ENNReal.toReal_mul]
    exact integrable_toReal_of_lintegral_ne_top (hx.1.mul hy.1)
      (hxy.trans_ne (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hc.ne⟩))
  have ex : (∫ η, (X η).toReal ∂P) = 1 := by
    rw [integral_toReal hx.1 hxt, hx.2, ENNReal.toReal_one]
  have ey : (∫ η, (Y η).toReal ∂P) = 1 := by
    rw [integral_toReal hy.1 hyt, hy.2, ENNReal.toReal_one]
  have ep : (∫ η, (X η).toReal * (Y η).toReal ∂P) = 1 + C.toReal := by
    simp_rw [← ENNReal.toReal_mul]
    rw [integral_toReal (show AEMeasurable (fun η => X η * Y η) P from hx.1.mul hy.1) (by
      filter_upwards [hxt,hyt] with η h k using ENNReal.mul_lt_top h k), hxy, ENNReal.toReal_add ENNReal.one_ne_top hc.ne,
      ENNReal.toReal_one]
  refine ⟨ip, ?_⟩
  rw [covariance, ex, ey]
  simp_rw [show ∀ a b : ℝ, (a-1)*(b-1) = a*b-a-b+1 from fun a b => by ring]
  rw [integral_add ((ip.sub' ix).sub' iy) (integrable_const _),
    integral_sub (ip.sub' ix) iy, integral_sub ip ix, ex, ey, ep, integral_const,
    probReal_univ, one_smul]
  ring

end
end DirectedPolymer.Internal.TransitionAveragedMoments
