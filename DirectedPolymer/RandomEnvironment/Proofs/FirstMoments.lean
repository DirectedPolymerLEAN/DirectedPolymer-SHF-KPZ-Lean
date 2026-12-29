module

public import DirectedPolymer.RandomEnvironment.Proofs.ScalarNormalization
public import DirectedPolymer.RandomEnvironment.Proofs.PathNormalization
public import DirectedPolymer.ReferenceWalk.TransitionProbability
public import DirectedPolymer.Foundations.PointToPlanePartitionFunctionSum
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal

namespace DirectedPolymer.Internal
@[expose] public section

/-- The arrival coordinate used by one increment of a fixed reference path. -/
def pathArrival {d : ℕ+} (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
    (a : PathIncrements d (n - m)) (j : Fin (n - m)) : ℕ+ × LatticeSite d :=
  (⟨m + j.val + 1, Nat.succ_pos _⟩,
    pathPosition m n x a ⟨m + j.val + 1, by omega, by omega⟩)

theorem pathArrival_injective {d : ℕ+} (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
    (a : PathIncrements d (n - m)) : Function.Injective (pathArrival m n hmn x a) := by
  intro i j hij
  apply Fin.ext
  have ht := congrArg (fun q : ℕ+ × LatticeSite d => q.1.val) hij
  change m + i.val + 1 = m + j.val + 1 at ht
  omega

theorem normalized_pathWeight_eq_prod {d : ℕ+}
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (m n : ℕ) (hmn : m ≤ n)
    (x : LatticeSite d) (a : PathIncrements d (n - m)) :
    ENNReal.ofReal (pathWeight (normalizedGibbsFactor ν β hExp ω) m n hmn x a).val =
      ∏ j : Fin (n - m), ENNReal.ofReal
        (normalizedDisorderWeight ν β hExp (ω (pathArrival m n hmn x a j))).val := by
  unfold pathWeight normalizedGibbsFactor pathArrival
  dsimp only
  exact ENNReal.ofReal_prod_of_nonneg (fun j _ => (normalizedDisorderWeight ν β hExp _).property.le)

theorem normalized_weight_measurable (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν) :
    Measurable (fun r : ℝ => ENNReal.ofReal (normalizedDisorderWeight ν β hExp r).val) := by
  unfold normalizedDisorderWeight
  fun_prop

theorem normalized_weight_lintegral (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν) :
    (∫⁻ r, ENNReal.ofReal (normalizedDisorderWeight ν β hExp r).val ∂ν) = 1 := by
  have h := scalar_normalization ν β hExp
  rw [← ofReal_integral_eq_lintegral_ofReal h.2.1
    (Filter.Eventually.of_forall fun r => (normalizedDisorderWeight ν β hExp r).property.le),
    h.2.2, ENNReal.ofReal_one]

theorem normalized_pathWeight_measurable {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (m n : ℕ) (hmn : m ≤ n)
    (hMeas : ∀ q, m < q.1.val → q.1.val ≤ n → Measurable (ω q))
    (x : LatticeSite d) (a : PathIncrements d (n - m)) :
    Measurable (fun η => ENNReal.ofReal
      (pathWeight (normalizedGibbsFactor ν β hExp (fun q => ω q η)) m n hmn x a).val) := by
  simp_rw [normalized_pathWeight_eq_prod]
  apply Finset.measurable_prod
  intro j _
  apply (normalized_weight_measurable ν β hExp).comp
  apply hMeas
  · change m < m + j.val + 1
    omega
  · change m + j.val + 1 ≤ n
    omega

theorem normalized_partitionFunctions_measurable {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (m n : ℕ) (hmn : m ≤ n)
    (hMeas : ∀ q, m < q.1.val → q.1.val ≤ n → Measurable (ω q))
    (x : LatticeSite d) :
    (∀ y, Measurable (fun η => normalizedPointToPointPartitionFunction p ν β hExp
      (fun q => ω q η) m n hmn x y)) ∧
    Measurable (fun η => normalizedPointToPlanePartitionFunction p ν β hExp
      (fun q => ω q η) m n hmn x) := by
  classical
  have hpath (a : PathIncrements d (n - m)) : Measurable (fun η =>
      unnormalizedPolymerWeight p (normalizedGibbsFactor ν β hExp (fun q => ω q η)) m n hmn x a) :=
    measurable_const.mul (normalized_pathWeight_measurable ν β hExp ω m n hmn hMeas x a)
  have hpoint (y : LatticeSite d) : Measurable (fun η =>
      normalizedPointToPointPartitionFunction p ν β hExp (fun q => ω q η) m n hmn x y) := by
    simp_rw [normalized_pointToPoint_eq, pointToPointPartitionFunction]
    apply Measurable.tsum
    intro a
    by_cases h : pathPosition m n x a ⟨n, hmn, le_rfl⟩ = y
    · simp only [ite_eq_left h]
      exact hpath a
    · simp only [ite_eq_right h]
      exact measurable_const
  exact ⟨hpoint, by
    unfold normalizedPointToPlanePartitionFunction
    exact Measurable.tsum hpoint⟩

theorem normalized_pathWeight_lintegral {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hMeas : ∀ q, Measurable (ω q)) (hIndep : iIndepFun ω P)
    (hLaw : ∀ q, IdentDistrib (ω q) id P ν)
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
    (a : PathIncrements d (n - m)) :
    (∫⁻ η, ENNReal.ofReal
      (pathWeight (normalizedGibbsFactor ν β hExp (fun q => ω q η)) m n hmn x a).val ∂P) = 1 := by
  simp_rw [normalized_pathWeight_eq_prod]
  let Y (j : Fin (n - m)) (η : Ω) : ℝ≥0∞ :=
    ENNReal.ofReal (normalizedDisorderWeight ν β hExp (ω (pathArrival m n hmn x a j) η)).val
  have hscalar := normalized_weight_measurable ν β hExp
  have hY : ∀ j, Measurable (Y j) := fun j => hscalar.comp (hMeas _)
  have hI : iIndepFun Y P :=
    (hIndep.precomp (pathArrival_injective m n hmn x a)).comp (fun _ r =>
      ENNReal.ofReal (normalizedDisorderWeight ν β hExp r).val) (fun _ => hscalar)
  change (∫⁻ η, ∏ j : Fin (n - m), Y j η ∂P) = 1
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ Y hI hY]
  have hmean (j : Fin (n - m)) : (∫⁻ η, Y j η ∂P) = 1 := by
    exact ((hLaw (pathArrival m n hmn x a j)).comp hscalar).lintegral_eq.trans
      (normalized_weight_lintegral ν β hExp)
  simp only [hmean, Finset.prod_const_one]

theorem referencePathProbability_total {d : ℕ+} (p : PMF (LatticeSite d)) (L : ℕ) :
    (∑' a : PathIncrements d L, referencePathProbability p a) = 1 := by
  change (∑' a : Fin L → LatticeSite d, ∏ j : Fin L, p (a j)) = 1
  induction L with
  | zero => simp
  | succ L ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (L + 1) => LatticeSite d)).tsum_eq]
    rw [ENNReal.tsum_prod']
    change (∑' z : LatticeSite d, ∑' a : Fin L → LatticeSite d,
      ∏ j : Fin (L + 1), p (Fin.cons (α := fun _ : Fin (L + 1) => LatticeSite d) z a j)) = 1
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left]
    rw [ih]
    simpa only [mul_one] using p.tsum_coe

end
end DirectedPolymer.Internal
