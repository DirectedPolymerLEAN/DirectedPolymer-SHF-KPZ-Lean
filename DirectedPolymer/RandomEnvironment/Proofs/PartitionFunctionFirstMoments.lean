module

public import DirectedPolymer.RandomEnvironment.Proofs.FirstMoments

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal
public section

theorem normalized_polymerWeight_lintegral {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hMeas : ∀ q, Measurable (ω q)) (hIndep : iIndepFun ω P)
    (hLaw : ∀ q, IdentDistrib (ω q) id P ν)
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
    (a : PathIncrements d (n - m)) :
    (∫⁻ η, unnormalizedPolymerWeight p (normalizedGibbsFactor ν β hExp
      (fun q => ω q η)) m n hmn x a ∂P) = referencePathProbability p a := by
  unfold unnormalizedPolymerWeight
  rw [lintegral_const_mul _ (normalized_pathWeight_measurable ν β hExp ω m n hmn
    (fun q _ _ => hMeas q) x a),
    normalized_pathWeight_lintegral ν β hExp P ω hMeas hIndep hLaw, mul_one]

theorem pointToPlane_first_moment {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hMeas : ∀ q, Measurable (ω q)) (hIndep : iIndepFun ω P)
    (hLaw : ∀ q, IdentDistrib (ω q) id P ν)
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d) :
    Measurable (fun η => normalizedPointToPlanePartitionFunction p ν β hExp
      (fun q => ω q η) m n hmn x) ∧
    (∫⁻ η, normalizedPointToPlanePartitionFunction p ν β hExp
      (fun q => ω q η) m n hmn x ∂P) = 1 ∧
    ∀ᵐ η ∂P, normalizedPointToPlanePartitionFunction p ν β hExp
      (fun q => ω q η) m n hmn x ≠ ∞ := by
  have hM := (normalized_partitionFunctions_measurable p ν β hExp ω m n hmn
    (fun q _ _ => hMeas q) x).2
  have hmean : (∫⁻ η, normalizedPointToPlanePartitionFunction p ν β hExp
      (fun q => ω q η) m n hmn x ∂P) = 1 := by
    simp_rw [normalized_pointToPlane_eq, pointToPlanePartitionFunction_eq_tsum]
    have hU (a : PathIncrements d (n - m)) : AEMeasurable (fun η =>
        unnormalizedPolymerWeight p (normalizedGibbsFactor ν β hExp
          (fun q => ω q η)) m n hmn x a) P := by
      exact (measurable_const.mul (normalized_pathWeight_measurable ν β hExp ω m n hmn
        (fun q _ _ => hMeas q) x a)).aemeasurable
    rw [lintegral_tsum hU]
    simp_rw [normalized_polymerWeight_lintegral p ν β hExp P ω hMeas hIndep hLaw]
    exact referencePathProbability_total p (n - m)
  refine ⟨hM, hmean, ?_⟩
  have hfinite : (∫⁻ η, normalizedPointToPlanePartitionFunction p ν β hExp
      (fun q => ω q η) m n hmn x ∂P) ≠ ∞ := by rw [hmean]; exact ENNReal.one_ne_top
  exact (ae_lt_top hM hfinite).mono (fun _ h => h.ne)

theorem referenceWalkTransitionProbability_le_one {d : ℕ+} (p : PMF (LatticeSite d))
    (m n : ℕ) (hmn : m ≤ n) (x y : LatticeSite d) :
    referenceWalkTransitionProbability p m n hmn x y ≤ 1 := by
  classical
  calc
    referenceWalkTransitionProbability p m n hmn x y ≤
        ∑' a : PathIncrements d (n - m), referencePathProbability p a := by
      apply ENNReal.tsum_le_tsum
      intro a
      split_ifs
      · exact le_rfl
      · exact bot_le
    _ = 1 := referencePathProbability_total p (n - m)

theorem pointToPoint_first_moment {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hMeas : ∀ q, Measurable (ω q)) (hIndep : iIndepFun ω P)
    (hLaw : ∀ q, IdentDistrib (ω q) id P ν)
    (m n : ℕ) (hmn : m ≤ n) (x y : LatticeSite d) :
    Measurable (fun η => normalizedPointToPointPartitionFunction p ν β hExp
      (fun q => ω q η) m n hmn x y) ∧
    (∫⁻ η, normalizedPointToPointPartitionFunction p ν β hExp
      (fun q => ω q η) m n hmn x y ∂P) = referenceWalkTransitionProbability p m n hmn x y ∧
    ∀ᵐ η ∂P, normalizedPointToPointPartitionFunction p ν β hExp
      (fun q => ω q η) m n hmn x y ≠ ∞ := by
  classical
  have hM := (normalized_partitionFunctions_measurable p ν β hExp ω m n hmn
    (fun q _ _ => hMeas q) x).1 y
  have hmean : (∫⁻ η, normalizedPointToPointPartitionFunction p ν β hExp
      (fun q => ω q η) m n hmn x y ∂P) = referenceWalkTransitionProbability p m n hmn x y := by
    simp_rw [normalized_pointToPoint_eq, pointToPointPartitionFunction]
    rw [lintegral_tsum]
    · apply tsum_congr
      intro a
      by_cases h : pathPosition m n x a ⟨n, hmn, le_rfl⟩ = y
      · simp only [ite_eq_left h]
        exact normalized_polymerWeight_lintegral p ν β hExp P ω hMeas hIndep hLaw m n hmn x a
      · simp only [ite_eq_right h, lintegral_zero]
    · intro a
      by_cases h : pathPosition m n x a ⟨n, hmn, le_rfl⟩ = y
      · simp only [ite_eq_left h]
        exact (measurable_const.mul (normalized_pathWeight_measurable ν β hExp ω m n hmn
          (fun q _ _ => hMeas q) x a)).aemeasurable
      · simp only [ite_eq_right h]
        exact aemeasurable_const
  refine ⟨hM, hmean, ?_⟩
  have hfinite : (∫⁻ η, normalizedPointToPointPartitionFunction p ν β hExp
      (fun q => ω q η) m n hmn x y ∂P) ≠ ∞ := by
    rw [hmean]
    exact ne_of_lt (lt_of_le_of_lt (referenceWalkTransitionProbability_le_one p m n hmn x y)
      ENNReal.one_lt_top)
  exact (ae_lt_top hM hfinite).mono (fun _ h => h.ne)

end
end DirectedPolymer.Internal
