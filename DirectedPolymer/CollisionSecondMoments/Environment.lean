module

public import DirectedPolymer.CollisionSecondMoments.EnvironmentPairs

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.CollisionSecondMoments
public section

/-- The environment average for a fixed pair of paths, without a finite second-moment assumption. -/
theorem path_pair_lintegral {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hMeas : ∀ q, Measurable (ω q)) (hIndep : iIndepFun ω P)
    (hLaw : ∀ q, IdentDistrib (ω q) id P ν)
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
    (a b : PathIncrements d (n - m)) :
    (∫⁻ η, ENNReal.ofReal
      (pathWeight (normalizedGibbsFactor ν β hExp (fun q => ω q η)) m n hmn x a).val *
      ENNReal.ofReal
      (pathWeight (normalizedGibbsFactor ν β hExp (fun q => ω q η)) m n hmn x b).val ∂P) =
      (1 + normalizedDisorderWeightVariance ν β hExp) ^ pathCollisionLocalTime (n - m) a b := by
  classical
  let Y (q : ℕ+ × LatticeSite d) (η : Ω) : ℝ≥0∞ :=
    ENNReal.ofReal (normalizedDisorderWeight ν β hExp (ω q η)).val
  have hscalar := normalized_weight_measurable ν β hExp
  have hY : ∀ q, Measurable (Y q) := fun q => hscalar.comp (hMeas q)
  have hI : iIndepFun Y P := hIndep.comp
    (fun _ r => ENNReal.ofReal (normalizedDisorderWeight ν β hExp r).val) (fun _ => hscalar)
  have hmean (q : ℕ+ × LatticeSite d) : (∫⁻ η, Y q η ∂P) = 1 :=
    ((hLaw q).comp hscalar).lintegral_eq.trans (normalized_weight_lintegral ν β hExp)
  have htwo (q : ℕ+ × LatticeSite d) :
      (∫⁻ η, (Y q η) ^ 2 ∂P) = 1 + normalizedDisorderWeightVariance ν β hExp :=
    ((hLaw q).comp (hscalar.pow_const 2)).lintegral_eq.trans
      (weight_second_moment_eq_one_add_variance ν β hExp)
  have hpair (j : Fin (n - m)) :
      (∫⁻ η, Y (pathArrival m n hmn x a j) η * Y (pathArrival m n hmn x b j) η ∂P) =
        if pathArrival m n hmn x a j = pathArrival m n hmn x b j
        then 1 + normalizedDisorderWeightVariance ν β hExp else 1 := by
    by_cases h : pathArrival m n hmn x a j = pathArrival m n hmn x b j
    · simp only [h, ite_true, ← pow_two]
      exact htwo _
    · rw [ite_eq_right h]
      calc
        _ = (∫⁻ η, Y (pathArrival m n hmn x a j) η ∂P) *
            (∫⁻ η, Y (pathArrival m n hmn x b j) η ∂P) :=
          lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hY _) (hY _) (hI.indepFun h)
        _ = 1 := by rw [hmean, hmean, mul_one]
  simp_rw [normalized_pathWeight_eq_prod, ← Finset.prod_mul_distrib]
  change (∫⁻ η, ∏ j : Fin (n - m),
    (Y (pathArrival m n hmn x a j) η * Y (pathArrival m n hmn x b j) η) ∂P) = _
  rw [lintegral_prod_pairs P Y hY hI _ _ (pathArrival_pair_separated m n hmn x a b)]
  simp_rw [hpair, pathArrival_eq_iff_collision]
  unfold pathCollisionLocalTime
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro j _
  split_ifs <;> simp only [pow_one, pow_zero]

/-- Tonelli's theorem turns the squared path sum into a countable sum over two paths. -/
theorem partition_second_moment_eq_collision_moment : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j))
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d),
  (∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m n hmn x) ^ 2 ∂P) =
    ∑' a : PathIncrements d (n - m), ∑' b : PathIncrements d (n - m),
      referencePathProbability p a * referencePathProbability p b *
        (1 + normalizedDisorderWeightVariance ν β hExp) ^
          pathCollisionLocalTime (n - m) a b
) := by
  intro d Ω _ p ν _ β hExp P _ ω hMeas hIndep hLaw m n hmn x
  let U (a : PathIncrements d (n - m)) (η : Ω) : ℝ≥0∞ :=
    unnormalizedPolymerWeight p (normalizedGibbsFactor ν β hExp
      (fun q => ω q η)) m n hmn x a
  have hU (a : PathIncrements d (n - m)) : Measurable (U a) :=
    measurable_const.mul (normalized_pathWeight_measurable ν β hExp ω m n hmn
      (fun q _ _ => hMeas q) x a)
  simp_rw [normalized_pointToPlane_eq, pointToPlanePartitionFunction_eq_tsum, pow_two]
  simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  change (∫⁻ η, ∑' a : PathIncrements d (n - m), ∑' b : PathIncrements d (n - m),
    U a η * U b η ∂P) = _
  rw [lintegral_tsum (f := fun a η => ∑' b : PathIncrements d (n - m), U a η * U b η)
    (fun a => (Measurable.tsum (fun b => (hU a).mul (hU b))).aemeasurable)]
  apply tsum_congr
  intro a
  rw [lintegral_tsum (f := fun b η => U a η * U b η)
    (fun b => ((hU a).mul (hU b)).aemeasurable)]
  apply tsum_congr
  intro b
  change (∫⁻ η, (referencePathProbability p a * ENNReal.ofReal
      (pathWeight (normalizedGibbsFactor ν β hExp (fun q => ω q η)) m n hmn x a).val) *
      (referencePathProbability p b * ENNReal.ofReal
      (pathWeight (normalizedGibbsFactor ν β hExp (fun q => ω q η)) m n hmn x b).val) ∂P) = _
  simp_rw [mul_mul_mul_comm]
  rw [lintegral_const_mul (f := fun η =>
      ENNReal.ofReal (pathWeight (normalizedGibbsFactor ν β hExp (fun q => ω q η))
        m n hmn x a).val *
      ENNReal.ofReal (pathWeight (normalizedGibbsFactor ν β hExp (fun q => ω q η))
        m n hmn x b).val) _ ((normalized_pathWeight_measurable ν β hExp ω m n hmn
      (fun q _ _ => hMeas q) x a).mul (normalized_pathWeight_measurable ν β hExp ω m n hmn
      (fun q _ _ => hMeas q) x b)), path_pair_lintegral ν β hExp P ω hMeas hIndep hLaw]

end
end DirectedPolymer.Internal.CollisionSecondMoments
