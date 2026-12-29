module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.ProofB1
public import DirectedPolymer.RandomEnvironment.MartingaleLimitProofs.RealAnalysis
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section



/-- The one-site tail in B1 can be made small with a fixed truncation. -/
theorem visit_weight_tail {ν : Measure ℝ} {Y : ℝ → ℝ}
    (hm : Measurable Y) (hY : Integrable Y ν) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, 0 < L ∧ (∫ r in {r | L < Y r}, Y r ∂ν) ≤ δ := by
  let A := fun n : ℕ => {r | (n:ℝ) < Y r}
  have ha : Antitone A := fun i j h x h' =>
    (show (i:ℝ) ≤ (j:ℝ) from Nat.cast_le.mpr h).trans_lt (show (j:ℝ) < Y x from h')
  have he : (⋂ n, A n) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro r hr
    obtain ⟨n,hn⟩ := exists_nat_gt (Y r)
    exact hn.asymm (Set.mem_iInter.mp hr n)
  have ht := tendsto_setIntegral_of_antitone (fun n => measurableSet_lt measurable_const hm)
    ha ⟨0,hY.integrableOn⟩
  rw [he,setIntegral_empty] at ht
  obtain ⟨n,h,h'⟩ := ((ht.eventually (gt_mem_nhds hδ)).and (eventually_gt_atTop 0)).exists
  exact ⟨n,by positivity,h.le⟩

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- L¹ convergence implies a uniform estimate for any two late horizons. -/
theorem visit_late_difference {W : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hw : ∀ n, Integrable (W n) P) (hz : Integrable Z P)
    (ht : Tendsto (fun n => eLpNorm (fun η => W n η - Z η) 1 P) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ i ≥ m, (∫ η, |W n η - W i η| ∂P) ≤ δ := by
  let V := fun n η => |W n η - Z η|
  have hv (n) : Integrable (V n) P := ((hw n).sub hz).abs
  have hh : Tendsto (fun n => ∫ η, V n η ∂P) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    rw [ENNReal.toReal_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change (eLpNorm (W n - Z) 1 P).toReal = _
    rw [MartingaleLimits.norm_one_eq_integral_abs ((hw n).sub hz), ENNReal.toReal_ofReal
      (integral_nonneg fun _ => abs_nonneg _)]
    rfl
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hh.eventually (gt_mem_nhds (half_pos hδ)))
  refine ⟨m,fun n hn i hi => ?_⟩
  have h : (∫ η, |W n η - W i η| ∂P) ≤ ∫ η, V n η + V i η ∂P := by
    refine integral_mono ((hw n).sub (hw i)).abs ((hv n).add (hv i)) ?_
    intro η
    change |W n η - W i η| ≤ |W n η - Z η| + |W i η - Z η|
    rw [abs_sub_comm (W i η)]
    exact abs_sub_le _ _ _
  rw [integral_add (hv n) (hv i)] at h
  exact h.trans ((add_le_add (hm n hn).le (hm i hi).le).trans_eq (add_halves δ))

set_option maxHeartbeats 790000 in
/-- First fix the truncation in B1. Then L¹ convergence makes its other
term small simultaneously over all terminal times after k. -/
theorem visit_mean_small {d : ℕ+} (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hm : ∀ j, Measurable (ω j))
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
    (hY : ¬ (∀ᵐ r ∂ν, (normalizedDisorderWeight ν β hExp r).val = 1))
    (hw : WeakDisorder p ν β hExp P ω x) {δ : ℝ} (hδ : 0 < δ) :
    let W := fun n η => (normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η)
      0 n (Nat.zero_le _) x).toReal
    ∀ᶠ k : ℕ+ in atTop, ∀ n : ℕ, (∫ η, W (k.val+n) η *
      visitSup p β x k (k.val+n) (Nat.le_add_right _ _) (fun j => ω j η) ∂P) ≤ δ := by
  intro W
  let Y := fun r => (normalizedDisorderWeight ν β hExp r).val
  let a := ∫ r, max 0 (Y r - 1) ∂ν
  let Z := fun η => (normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
    (fun j => ω j η) x).toReal
  have hz : Integrable Z P := (normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit
    p ν β hExp P ω hm hi hl x).2.1
  have hW : ∀ n, Integrable (W n) P :=
    (visit_integrable p ν β hExp P ω hm hi hl x 1 1 le_rfl).1
  have hui := (disorderPhases_iff_uniformIntegrable p ν β hExp P ω hm hi hl x).1.mp hw
  have ht := (normalizedPointToPlanePartitionFunction_uniformIntegrable_iff
    p ν β hExp P ω hm hi hl x).1.mp hui
  have hym : Measurable Y := by unfold Y normalizedDisorderWeight; fun_prop
  obtain ⟨L,hL,hT⟩ := visit_weight_tail hym (normalizedDisorderWeight_mean_one ν β hExp).2.1
    (half_pos hδ)
  obtain ⟨ha,hB⟩ := integral_normalizedPointToPlane_mul_sup_polymerVisitProbability_le ν β hExp hY
  have hc : 0 < L / a := div_pos hL ha
  obtain ⟨m,h⟩ := visit_late_difference hW hz ht (div_pos (half_pos hδ) hc)
  filter_upwards [tendsto_PNat_val_atTop_atTop.eventually (eventually_ge_atTop (m+1))] with k hk
  intro n
  have hk' : m+1 ≤ k.val := hk
  have hh := h (k.val+n) (by omega) (k.val-1) (by omega)
  refine (hB p P ω hi hl x k (k.val+n) (Nat.le_add_right _ _) L hL).2.trans ?_
  exact (add_le_add ((le_div_iff₀' hc).mp hh) hT).trans_eq (add_halves δ)

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
