module

public import DirectedPolymer.OverlapAndDowncrossing
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.MeasureTheory.Measure.Prod

public import DirectedPolymer.InfiniteVolume.NormalizedPointToPlanePartitionFunctionLowerLimitFrom
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerTransitionProbability
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerPrefixProbability
public import DirectedPolymer.InfiniteVolume.PolymerPrefixProbability
public import DirectedPolymer.InfiniteVolume.Providers.Support.Limits
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.PairWeight
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

open MixedSecondMomentsAndOverlap.Proofs

lemma weak_of_small {d : ℕ+} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (e : Integrable (fun y => Real.exp (β*y)) ν)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : ℕ+ × LatticeSite d → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (h : normalizedDisorderWeightVariance ν β e * referenceWalkCollisionGreenFunction p < 1)
    (x : LatticeSite d) : WeakDisorder p ν β e P ω x := by
  obtain ⟨f, hm, hfi, hfl, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  have hw := (normalizedPointToPlane_second_moment_bound_and_weakDisorder
    p ν β e P f hm hfi hfl h x).2.2
  filter_upwards [he, hw] with η hη hv
  have eq : (fun j => ω j η) = fun j => f j η := funext hη
  rw [eq]
  exact hv

lemma inf_positive (w : ℕ → ℝ≥0∞) (hp : ∀ n, 0 < w n)
    {L : ℝ≥0∞} (hl : 0 < L) (h : Tendsto w atTop (𝓝 L)) :
    0 < ⨅ N : ℕ+, w N.val := by
  obtain ⟨a, ha, hal⟩ := exists_between hl
  obtain ⟨n,hn⟩ := eventually_atTop.1 (h.eventually (lt_mem_nhds hal))
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image (Finset.range (n+1)) w
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  refine lt_of_lt_of_le (lt_min ha (hp i)) (le_iInf fun k => ?_)
  rcases le_total n k.val with hk|hk
  · exact (min_le_left _ _).trans (hn k.val hk).le
  · exact (min_le_right _ _).trans (hmin k.val (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

lemma small_weight {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (w : Ω → ℝ≥0∞) (hm : AEMeasurable w P) (hp : ∀ᵐ η ∂P, 0 < w η) :
    Tendsto (fun n : ℕ => P {η | w η ≤ ENNReal.ofReal ((n+1 : ℝ)⁻¹)}) atTop (𝓝 0) := by
  let s (n : ℕ) := {η | w η ≤ ENNReal.ofReal ((n+1 : ℝ)⁻¹)}
  have hs (n : ℕ) : NullMeasurableSet (s n) P := nullMeasurableSet_le hm aemeasurable_const
  have hd : Antitone s := by
    intro i j h η he
    change w η ≤ ENNReal.ofReal ((i+1 : ℝ)⁻¹)
    apply le_trans he
    apply ENNReal.ofReal_le_ofReal
    gcongr
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal ((n+1 : ℝ)⁻¹)) atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using (ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp hh))
  have hn : P (⋂ n, s n) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hp] with η hη
    simp only [Set.mem_iInter, not_forall]
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hη)).exists
    exact ⟨n, hn.not_ge⟩
  rw [← hn]
  exact tendsto_measure_iInter_atTop hs hd ⟨0,measure_ne_top _ _⟩

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
