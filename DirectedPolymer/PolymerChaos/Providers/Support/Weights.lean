module
public import DirectedPolymer.RandomEnvironment.Proofs.PartitionFunctionFirstMoments
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.SpatialMoments.Providers.Support.Kernel
public import DirectedPolymer.PolynomialChaos.Providers.Support.Closure
import Mathlib.Tactic
public import DirectedPolymer.PolymerChaos.ReferenceWalkVisitWeight
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology RealInnerProductSpace
universe uι u uα uγ
namespace DirectedPolymer.Internal.PolymerChaos.Proofs
public section

open DirectedPolymer.Internal.SpatialMoments
variable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {p : PMF (LatticeSite d)} {m n : ℕ} {hmn : m ≤ n} {x y : LatticeSite d}
  {g : LatticeSite d → ℝ} {A : Finset (ℕ+ × LatticeSite d)}

open DirectedPolymer.Internal.ReferenceWalkEstimates

theorem trans_time (p : PMF (LatticeSite d)) (m n : ℕ) (h : m ≤ n) (x y : LatticeSite d) :
    (referenceWalkTransitionProbability p m n h x y).toReal = q p (n-m) x y := by
  simp only [q, transition_eq_endpointProbability, Nat.sub_zero]

theorem group_real {α β : Type*} [DecidableEq β] {f : α → ℝ} (hf : Summable f) (e : α → β) :
    HasSum (fun b => ∑' a, if e a = b then f a else 0) (∑' a, f a) := by
  refine (hf.hasSum.tsum_fiberwise e).congr_fun fun b => ?_
  rw [tsum_subtype]
  simp [Set.indicator]

theorem selected {α : Type*} {f : α → ℝ} (hf : Summable f) (E : α → Prop)
    [DecidablePred E] : Summable (fun a => if E a then f a else 0) := by
  exact hf.norm.of_norm_bounded fun a => by split <;> simp

theorem push_real {α β : Type*} [DecidableEq β] (w : α → ℝ≥0∞) (e : α → β) (g : β → ℝ)
    (hw : ∀ a, w a ≠ ⊤) (h : Summable fun a => (w a).toReal * g (e a)) :
    HasSum (fun y => (∑' a, if e a = y then w a else 0).toReal * g y)
      (∑' a, (w a).toReal * g (e a)) := by
  refine (group_real h e).congr_fun fun y => ?_
  rw [ENNReal.tsum_toReal_eq (fun a => by split <;> simp [hw]), ← tsum_mul_right]
  exact tsum_congr fun a => by by_cases h : e a = y <;> simp [h]

theorem pay (hg : Summable (fun y => (referenceWalkTransitionProbability p m n hmn x y).toReal * |g y|)) :
    HasSum (fun a : PathIncrements d (n-m) => (referencePathProbability p a).toReal *
      |g (pathPosition m n x a ⟨n,hmn,le_rfl⟩)|)
      (∑' y, (referenceWalkTransitionProbability p m n hmn x y).toReal * |g y|) := by
  let e := fun a : PathIncrements d (n-m) => pathPosition m n x a ⟨n,hmn,le_rfl⟩
  have h : (∑' a, referencePathProbability p a * ENNReal.ofReal |g (e a)|) =
      ENNReal.ofReal (∑' y, (referenceWalkTransitionProbability p m n hmn x y).toReal * |g y|) := by
    rw [tsum_group_endpoint _ e (fun y => ENNReal.ofReal |g y|),
      ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)) hg]
    refine tsum_congr fun y => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
      (ne_of_lt ((referenceWalkTransitionProbability_le_one p m n hmn x y).trans_lt ENNReal.one_lt_top))]
    rfl
  have hh := real_sum (h.trans_ne ENNReal.ofReal_ne_top)
  rw [h,ENNReal.toReal_ofReal (tsum_nonneg (fun _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)))] at hh
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] using hh

theorem ref_ne (p : PMF (LatticeSite d)) {l : ℕ} (a : PathIncrements d l) :
    referencePathProbability p a ≠ ⊤ :=
  ENNReal.ne_top_of_tsum_ne_top (show (∑' a : PathIncrements d l, referencePathProbability p a) ≠ ⊤
    by rw [referencePathProbability_total]; exact ENNReal.one_ne_top) a

end
end DirectedPolymer.Internal.PolymerChaos.Proofs
