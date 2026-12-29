module
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.B2
public import DirectedPolymer.FractionalMoments
public import DirectedPolymer.FiniteVolume.OverlapProofs.PmfSums
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic

public import DirectedPolymer.ReferenceWalk.DifferenceStepDistribution
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Finset.Range

public import DirectedPolymer.MixedSecondMomentsAndOverlap.D1
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D2
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D3
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D4

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
@[expose] public section

open GibbsOverlap

theorem boundedPairIntegral {α : Type*} [MeasurableSpace (α × α)]
    [MeasurableSingletonClass (α × α)] (q : PMF α) (Q : PMF (α × α))
    (hQ : ∀ i, Q i = q i.1 * q i.2) (f : α × α → ℝ)
    (hf : Integrable f Q.toMeasure) (h0 : ∀ i, 0 ≤ f i) (K : ℝ) (hk : ∀ i, f i ≤ K) :
    (∫ i, f i ∂Q.toMeasure) =
      ∑' s, ∑' t, (q s).toReal * (q t).toReal * f (s,t) := by
  have hs : Summable fun i => (Q i).toReal * f i := by
    apply ((pmf_real_summable Q).mul_right K).of_norm_bounded
    intro i
    rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (h0 i))]
    exact mul_le_mul_of_nonneg_left (hk i) ENNReal.toReal_nonneg
  rw [Q.integral_eq_tsum f hf]
  simp only [smul_eq_mul]
  rw [hs.tsum_prod]
  simp only [hQ, ENNReal.toReal_mul]

theorem pairJensen {α : Type*} [Countable α] (q : PMF α) (f : α × α → ℝ)
    (N : ℝ) (hN : 0 < N) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ N) (a : ℝ) (ha : 0 ≤ a) :
    let U := fun u : ℝ => (∑' s, ∑' t, q s * q t *
      ENNReal.ofReal (Real.exp (u * f (s,t)))).toReal
    let R := ∑' s, ∑' t, (q s).toReal * (q t).toReal * (f (s,t) / N)
    Real.exp (a * N * R) ≤ U a ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ 1 → U (θ * a) ≤ (U a) ^ θ := by
  intro U R
  let : MeasurableSpace (α × α) := ⊤
  let : DiscreteMeasurableSpace (α × α) := ⟨fun _ => trivial⟩
  have hq : ∑' i : α × α, q i.1 * q i.2 = 1 := by
    rw [ENNReal.tsum_prod']
    simp only [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  let Q : PMF (α × α) := ⟨_, ENNReal.summable.hasSum_iff.mpr hq⟩
  let μ := Q.toMeasure
  have hQ (i) : Q i = q i.1 * q i.2 := rfl
  have hfi : Integrable f μ := Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable N
    (Eventually.of_forall fun i => (Real.norm_of_nonneg (hf i).1).trans_le (hf i).2)
  let X (u : ℝ) (i : α × α) := Real.exp (u * f i)
  have hx (u : ℝ) (hu : 0 ≤ u) (i) : X u i ≤ Real.exp (u * N) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hf i).2 hu)
  have hi (u : ℝ) (hu : 0 ≤ u) : Integrable (X u) μ :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (Real.exp (u*N))
      (Eventually.of_forall fun i => (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le (hx u hu i))
  have hu (u : ℝ) (hu : 0 ≤ u) : U u = ∫ i, X u i ∂μ := by
    have hle (s : α) : (∑' t, q s * q t * ENNReal.ofReal (X u (s,t))) ≠ ∞ := by
      apply ne_of_lt
      refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun t => mul_le_mul_right
        (ENNReal.ofReal_le_ofReal (hx u hu (s,t))) (q s * q t))) ?_
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
      exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (q.apply_ne_top s) ENNReal.ofReal_ne_top)
    rw [boundedPairIntegral q Q hQ _ (hi u hu) (fun _ => (Real.exp_pos _).le) _ (hx u hu)]
    unfold U
    rw [ENNReal.tsum_toReal_eq hle]
    apply tsum_congr
    intro s
    rw [ENNReal.tsum_toReal_eq (fun t => ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (q.apply_ne_top s) (q.apply_ne_top t)) ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, X]
  have hR : R = (∫ i, f i ∂μ) / N := by
    rw [← integral_div]
    exact (boundedPairIntegral q Q hQ _ (hfi.div_const N) (fun i => div_nonneg (hf i).1 hN.le)
      1 (fun i => (div_le_one hN).mpr (hf i).2)).symm
  constructor
  · rw [hR, hu a ha, show a * N * ((∫ i, f i ∂μ) / N) = a * (∫ i, f i ∂μ) by field_simp,
      ← integral_const_mul]
    exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Eventually.of_forall fun _ => Set.mem_univ _) (hfi.const_mul a) (hi a ha)
  · intro θ hθ hθ1
    rw [hu _ (mul_nonneg hθ.le ha), hu a ha]
    have h := (integrable_rpow_and_integral_rpow_le μ (X a) θ hθ hθ1
      (Eventually.of_forall fun _ => (Real.exp_pos _).le) (hi a ha)).2
    have eq : X (θ*a) = fun i => (X a i) ^ θ := by
      funext i
      unfold X
      rw [← Real.exp_mul, mul_assoc, mul_comm θ]
    rw [eq]
    exact h

end
end DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
