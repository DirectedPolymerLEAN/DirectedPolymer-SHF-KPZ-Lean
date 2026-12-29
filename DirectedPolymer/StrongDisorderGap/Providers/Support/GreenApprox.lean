module
public import DirectedPolymer.StrongDisorderGap.Providers.Support.GreenCollision
public import DirectedPolymer.StrongDisorderGap.Providers.Support.GreenMaxima
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

theorem comparison_of_finite (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (n₀ : ℕ+) (g : ℝ≥0)
  (hMargin : 1 < normalizedDisorderWeightVariance ν β hExp * (g : ℝ≥0∞))
  (hfin : ∀ (g : ℝ≥0)
      (_hMargin : 1 < normalizedDisorderWeightVariance ν β hExp * (g : ℝ≥0∞)),
      ∃ C : ℝ, 0 < C ∧
        ∀ (d : ℕ+) (p : PMF (LatticeSite d))
          (_hfin : p.support.Finite)
          (_hGreen : (g : ℝ≥0∞) ≤ truncatedCollisionGreenFunction p n₀.val 0 0)
          (Ω : Type u) [MeasurableSpace Ω]
          (P : Measure Ω) [IsProbabilityMeasure P]
          (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
          (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
          (m L : ℕ) (x : LatticeSite d),
          (∫⁻ η, normalizedPointToPlanePartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x ∂P) ≤
            ENNReal.ofReal C * (∫⁻ η, normalizedPointToPointPartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x ∂P)) :
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ+) (p : PMF (LatticeSite d))
      (_hGreen : (g : ℝ≥0∞) ≤ truncatedCollisionGreenFunction p n₀.val 0 0)
      (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
      (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
      (m L : ℕ) (x : LatticeSite d),
      (∫⁻ η, normalizedPointToPlanePartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x ∂P) ≤
        ENNReal.ofReal C * (∫⁻ η, normalizedPointToPointPartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x ∂P) := by
  -- The finite-support constant is fixed at the smaller level before
  -- choosing the dimension, increment law, horizon, or realization.
  obtain ⟨g', hg', hprod⟩ := green_slack hMargin
  obtain ⟨C, hC, hbound⟩ := hfin g' hprod
  refine ⟨C, hC, ?_⟩
  intro d p hGreen Ω mΩ P hP ω hind hlaw m L x
  obtain ⟨a, q, hqfin, ha, hq⟩ := green_restrict p
  obtain ⟨i₀, hi₀⟩ := green_above ha hq n₀.val (hg'.trans_le hGreen)
  let M (r : PMF (LatticeSite d)) (η : Ω) :=
    normalizedPointToPlanePartitionFunctionSupremum r ν β hExp (fun j => ω j η) m L x
  let Mpt (r : PMF (LatticeSite d)) (η : Ω) :=
    normalizedPointToPointPartitionFunctionSupremum r ν β hExp (fun j => ω j η) m L x
  let H (i : Finset (LatticeSite d)) (η : Ω) := a i ^ L * M (q i) η
  have hm (η : Ω) := green_maxima ha hq ν β hExp (fun j => ω j η) m L x
  have hmono : Monotone H := fun _ _ hij η => (hm η).1.1 hij
  have hlim (η : Ω) : (⨆ i, H i η) = M p η := (hm η).1.2
  have hmeas (r : PMF (LatticeSite d)) : AEMeasurable (M r) P := by
    have hfield : AEMeasurable (fun η j => ω j η) P :=
      aemeasurable_pi_iff.mpr fun j => (hlaw j).aemeasurable_fst
    have h : Measurable (fun e => normalizedPointToPlanePartitionFunctionSupremum
        r ν β hExp e m L x) := by
      unfold normalizedPointToPlanePartitionFunctionSupremum
      refine Measurable.iSup fun j => ?_
      exact (Internal.normalized_partitionFunctions_measurable
        r ν β hExp (fun k (e : ℕ+ × LatticeSite d → ℝ) => e k) m (m+j.val)
        (Nat.le_add_right _ _) (fun k _ _ => measurable_pi_apply k) x).2
    exact h.comp_aemeasurable hfield
  have hmeasH (i) : AEMeasurable (H i) P := aemeasurable_const.mul (hmeas _)
  change (∫⁻ η, M p η ∂P) ≤ ENNReal.ofReal C * (∫⁻ η, Mpt p η ∂P)
  simp_rw [← hlim]
  rw [lintegral_iSup_directed hmeasH hmono.directed_le]
  refine iSup_le fun i => ?_
  -- Enlarge any restriction to one with sufficient Green mass.
  let k := i ⊔ i₀
  have hk := hbound d (q k) (hqfin k) (hi₀ k le_sup_right) Ω P ω hind hlaw m L x
  calc
    _ ≤ ∫⁻ η, H k η ∂P := lintegral_mono (hmono le_sup_left)
    _ = a k ^ L * (∫⁻ η, M (q k) η ∂P) :=
      lintegral_const_mul'' _ (hmeas (q k))
    _ ≤ a k ^ L * (ENNReal.ofReal C * ∫⁻ η, Mpt (q k) η ∂P) :=
      mul_le_mul' le_rfl hk
    _ = ENNReal.ofReal C * (a k ^ L * ∫⁻ η, Mpt (q k) η ∂P) := mul_left_comm _ _ _
    _ ≤ ENNReal.ofReal C * (∫⁻ η, Mpt p η ∂P) := by
      refine mul_le_mul' le_rfl ((lintegral_const_mul_le _ _).trans ?_)
      apply lintegral_mono
      intro η
      exact (le_iSup (fun j => a j ^ L * Mpt (q j) η) k).trans_eq (hm η).2.2

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
