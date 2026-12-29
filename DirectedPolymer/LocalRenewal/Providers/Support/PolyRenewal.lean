module
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import DirectedPolymer.LocalRenewal.Providers.Support.PolyWalk
public import DirectedPolymer.LocalRenewal.Providers.Support.LastGapMass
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
open Finset DirectedPolymer.Internal.RenewalMoments
open DirectedPolymer.Internal.ReferenceWalkEstimates

variable {d : ℕ+} (p : PMF (LatticeSite d)) {χ : ℝ≥0∞}

lemma u_finite (n : ℕ) : referenceWalkCollisionProbability p n ≠ ⊤ :=
  ((collisionProbability_le_one p n).trans_lt ENNReal.one_lt_top).ne

lemma pair_finite (hχ : χ < ⊤) (n : ℕ) : pair p χ n ≠ ⊤ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [first_selected]
    apply ENNReal.add_ne_top.mpr
    refine ⟨u_finite p n, ENNReal.sum_ne_top.mpr (fun j hj => ?_)⟩
    have := mem_range.mp hj
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hχ.ne (u_finite p _)) (ih _ (by omega))

lemma real_pair (hχ : χ < ⊤) (n : ℕ) :
    (pair p χ n).toReal = (referenceWalkCollisionProbability p n).toReal +
      ∑ j ∈ range n, χ.toReal * (referenceWalkCollisionProbability p (n-j)).toReal *
        (pair p χ j).toReal := by
  rw [first_selected, ENNReal.toReal_add (u_finite p _)
    (ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hχ.ne (u_finite p _)) (pair_finite p hχ _))),
    ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hχ.ne (u_finite p _)) (pair_finite p hχ _))]
  simp only [ENNReal.toReal_mul]
  rw [← sum_range_reflect (fun i => χ.toReal * (referenceWalkCollisionProbability p (i+1)).toReal *
    (pair p χ (n-(i+1))).toReal) n]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [show n-1-i+1 = n-i by omega,show n-(n-i) = i by omega]

lemma solve (u M : ℕ → ℝ) (v : ℝ) (hz : M 0 = 1)
    (he : ∀ n, M n = u n + ∑ j ∈ range n, v * u (n-j) * M j)
    (n : ℕ) (hn : 1 ≤ n) :
    M n = (1 + v) * ∑ j ∈ range n, mass u v j * u (n-j) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h0 : (∑ j ∈ range n, if j = 0 then u n else 0) = u n := by
      rw [sum_ite_eq', ite_eq_left (mem_range.mpr hn)]
    rw [he n, ← h0, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    by_cases h : i = 0
    · simp only [h,Nat.sub_zero,hz,mass_zero,ite_true]
      ring
    have hi' : 1 ≤ i := Nat.pos_of_ne_zero h
    rw [ite_eq_right h,zero_add,ih i (mem_range.mp hi) hi',← last_gap_mass u v i hi']
    ring

lemma pair_value (hχ : χ < ⊤) (n : ℕ) (hn : 1 ≤ n) :
    let u := fun r => (referenceWalkCollisionProbability p r).toReal
    (pair p χ n).toReal = (1 + χ.toReal) * ∑ j ∈ range n, mass u χ.toReal j * u (n-j) :=
  solve _ (fun j => (pair p χ j).toReal) χ.toReal (by rw [pair_zero, ENNReal.toReal_one])
    (real_pair p hχ) n hn

end Poly

end
end DirectedPolymer.Internal.LocalRenewal.Proofs
