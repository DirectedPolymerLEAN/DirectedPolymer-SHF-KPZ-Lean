module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.VisitPartition
public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.VisitWeights
import Mathlib.Tactic
public import DirectedPolymer.Frozen.OverlapAndLayerRemoval.B1

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section



open PredictiveOverlapAndSecondMoments OverlapAndLayerRemoval.Proofs FreeEnergy

variable {d : ℕ+} (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)

set_option maxHeartbeats 610000 in
/-- The ratio and the restored supremum use the same site probabilities
after deletion. The omitted weight is the normalized weight. -/
theorem visit_restored_sup (x : LatticeSite d) (k : ℕ+) (N : ℕ)
    (h : (k : ℕ) ≤ N) (g f : ℕ+ × LatticeSite d → ℝ)
    (hfg : ∀ j : ℕ+ × LatticeSite d, j.1 ≠ k → f j = g j)
    (hu : pointToPlanePartitionFunction p
      (weightWithoutTimeLayer (normalizedGibbsFactor ν β hExp g) k) 0 N (Nat.zero_le _) x ≠ ∞)
    (hf : normalizedPointToPlanePartitionFunction p ν β hExp f 0 N (Nat.zero_le _) x ≠ ∞) :
    let w := weightWithoutTimeLayer (normalizedGibbsFactor ν β hExp g) k
    let U := (pointToPlanePartitionFunction p w 0 N (Nat.zero_le _) x).toReal
    let W := (normalizedPointToPlanePartitionFunction p ν β hExp f 0 N (Nat.zero_le _) x).toReal
    let π := polymerVisitProbability p w 0 N (Nat.zero_le _) x hu ⟨k,Nat.zero_le _,h⟩
    let a := fun y => π y * (normalizedDisorderWeight ν β hExp (f (k,y))).val
    W = U * (∑' y, a y) ∧ W * visitSup p β x k N h f = ⨆ y, U * a y := by
  intro w U W π a
  have hw : w = weightWithoutTimeLayer (normalizedGibbsFactor ν β hExp f) k := by
    funext j
    by_cases hh : j.1 = k
    · simp [w,weightWithoutTimeLayer,hh]
    simp [w,weightWithoutTimeLayer,hh,normalizedGibbsFactor,hfg j hh]
  have hraw := (WposFinite p ν β hExp f 0 N (Nat.zero_le _) x).2.mp hf
  have hn := hf
  rw [normalized_pointToPlane_eq] at hn
  have hu' : pointToPlanePartitionFunction p w 0 N (Nat.zero_le _) x ≠ ∞ := hu
  have hu'' := hu'
  rw [hw] at hu''
  have h1 := DirectedPolymer.partitionFunction_ratio_and_polymerVisitProbability_restore_time_layer
    p (normalizedGibbsFactor ν β hExp f) 0 N x k k.property h hu'' hn
  have hπ (i) : π i = polymerVisitProbability p
      (weightWithoutTimeLayer (normalizedGibbsFactor ν β hExp f) k) 0 N (Nat.zero_le _) x hu''
      ⟨k,Nat.zero_le _,h⟩ i := by
    change polymerVisitProbability p w 0 N (Nat.zero_le _) x hu' _ i = _
    generalize_proofs
    congr 1
  have hZ : (∑' y, a y) = W / U := by
    unfold a W U
    simp_rw [hπ,hw,normalized_pointToPlane_eq]
    exact h1.1.tsum_eq
  have hU : 0 < U := ENNReal.toReal_pos (pointToPlanePartitionFunction_pos p w _ _ _ _).ne' hu'
  have hW : 0 < W := ENNReal.toReal_pos (WposFinite p ν β hExp f 0 N (Nat.zero_le _) x).1.ne' hf
  have hZp : 0 < ∑' y, a y := hZ.symm ▸ div_pos hW hU
  have he : W = U * ∑' y, a y := by rw [hZ, mul_div_cancel₀ _ hU.ne']
  refine ⟨he,?_⟩
  unfold visitSup
  dsimp only
  rw [dite_eq_left hraw,Real.mul_iSup_of_nonneg hW.le]
  apply iSup_congr
  intro i
  have hh : polymerVisitProbability p (gibbsFactor β f) 0 N (Nat.zero_le _) x hraw
      ⟨k,Nat.zero_le _,h⟩ i = a i / ∑' y, a y := by
    rw [visit_normalization p ν β hExp f 0 N (Nat.zero_le _) x hraw hn]
    unfold a
    simp_rw [hπ]
    exact h1.2.2 i
  rw [hh,he,mul_assoc,mul_div_cancel₀ _ hZp.ne']

/-- The real partition function is integrable and the supremum is bounded by one. -/
theorem visit_integrable {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hm : ∀ j, Measurable (ω j)) (hi : iIndepFun ω P)
    (hl : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d) (k : ℕ+) (N : ℕ)
    (h : (k : ℕ) ≤ N) :
    let F := fun η j => ω j η
    let W := fun n η => (normalizedPointToPlanePartitionFunction p ν β hExp (F η)
      0 n (Nat.zero_le _) x).toReal
    (∀ n, Integrable (W n) P) ∧ Integrable (fun η => W N η * visitSup p β x k N h (F η)) P := by
  intro F W
  have hw (n) : Integrable (W n) P := by
    have hh := pointToPlane_first_moment p ν β hExp P ω hm hi hl 0 n (Nat.zero_le _) x
    exact integrable_toReal_of_lintegral_ne_top hh.1.aemeasurable (by rw [hh.2.1]; exact ENNReal.one_ne_top)
  refine ⟨hw,?_⟩
  have hv := (visitSup_measurable p β x k N h).comp (show Measurable F from Measurable.of_eval hm)
  refine (hw N).mono' ((hw N).aestronglyMeasurable.mul hv.aestronglyMeasurable) ?_
  filter_upwards with η
  have hb := visitSup_bounds p β x k N h (F η)
  change ‖W N η * visitSup p β x k N h (F η)‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg hb.1)]
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg hb.2

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
