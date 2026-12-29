module
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import DirectedPolymer.LocalRenewal.Providers.Support.PolyRenewal
public import DirectedPolymer.CollisionSecondMoments.Environment
public import DirectedPolymer.Frozen.NormalizationAndMartingale.NormalizedPointToPointFirstMoment
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction
universe uι u uα uγ
namespace DirectedPolymer.Internal.LocalRenewal.Proofs
public section


namespace Poly
open DirectedPolymer.Internal DirectedPolymer.Internal.CollisionSecondMoments

/- The path-pair integral follows CollisionSecondMoments.Environment.
The common endpoint is kept using WalkIdentity.common_image_probability. -/
variable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hm : ∀ i, Measurable (ω i)) (hi : iIndepFun ω P) (hl : ∀ i, IdentDistrib (ω i) id P ν)
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)

omit [MeasurableSpace Ω] in
lemma point_square (η : Ω) :
    let W := fun a => unnormalizedPolymerWeight p
      (normalizedGibbsFactor ν β hExp (fun j => ω j η)) m n hmn x a
    (∑' y, (normalizedPointToPointPartitionFunction p ν β hExp
      (fun i => ω i η) m n hmn x y)^2) =
      ∑' a, ∑' b, W a * W b * meet a b := by
  intro W
  simp_rw [normalized_pointToPoint_eq,pointToPointPartitionFunction]
  have h := common_image_probability W
    (fun a => pathPosition m n x a ⟨n,hmn,le_rfl⟩)
  refine h.symm.trans (tsum_congr fun a => tsum_congr fun b => ?_)
  simp only [meet,pathPosition_eq_incrementPrefixSum,add_right_inj]

include hm hi hl in
lemma total_pair :
    (∑' y, ∫⁻ η, (normalizedPointToPointPartitionFunction p ν β hExp
        (fun i => ω i η) m n hmn x y)^2 ∂P) =
      pair p (normalizedDisorderWeightVariance ν β hExp) (n-m) := by
  let U := fun (a : PathIncrements d (n-m)) (η : Ω) =>
    unnormalizedPolymerWeight p (normalizedGibbsFactor ν β hExp (fun i => ω i η)) m n hmn x a
  have hU (a) : Measurable (U a) :=
    measurable_const.mul (normalized_pathWeight_measurable ν β hExp ω m n hmn
      (fun i _ _ => hm i) x a)
  have hX (y : LatticeSite d) := (normalizedPointToPointPartitionFunction_first_moment
    p ν β hExp P ω hm hi hl m n hmn x y).1
  rw [← lintegral_tsum (fun y => ((hX y).pow_const 2).aemeasurable)]
  simp_rw [point_square]
  have hm' (a b) := ((hU a).mul (hU b)).mul (measurable_const (a := meet a b))
  rw [lintegral_tsum (f := fun a η => ∑' b, U a η * U b η * meet a b)
    (fun a => (Measurable.tsum (hm' a)).aemeasurable)]
  refine tsum_congr fun a => ?_
  rw [lintegral_tsum (f := fun b η => U a η * U b η * meet a b)
    (fun b => (hm' a b).aemeasurable)]
  refine tsum_congr fun b => ?_
  rw [lintegral_mul_const (f := fun η => U a η * U b η) (meet a b) ((hU a).mul (hU b))]
  change (∫⁻ η, (referencePathProbability p a * ENNReal.ofReal
      (pathWeight (normalizedGibbsFactor ν β hExp (fun i => ω i η)) m n hmn x a).val) *
      (referencePathProbability p b * ENNReal.ofReal
      (pathWeight (normalizedGibbsFactor ν β hExp (fun i => ω i η)) m n hmn x b).val) ∂P) *
    meet a b = _
  simp_rw [mul_mul_mul_comm]
  rw [lintegral_const_mul (f := fun η =>
      ENNReal.ofReal (pathWeight (normalizedGibbsFactor ν β hExp (fun i => ω i η))
        m n hmn x a).val *
      ENNReal.ofReal (pathWeight (normalizedGibbsFactor ν β hExp (fun i => ω i η))
        m n hmn x b).val) _ ((normalized_pathWeight_measurable ν β hExp ω m n hmn
      (fun i _ _ => hm i) x a).mul (normalized_pathWeight_measurable ν β hExp ω m n hmn
      (fun i _ _ => hm i) x b)), path_pair_lintegral ν β hExp P ω hm hi hl,
      collisionProduct_eq_power, mul_right_comm]

end Poly

end
end DirectedPolymer.Internal.LocalRenewal.Proofs
