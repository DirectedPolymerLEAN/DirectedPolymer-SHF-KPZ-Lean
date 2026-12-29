module
public import DirectedPolymer.FirstCrossings.Providers.Support.ResultA1
import Mathlib.Tactic
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.Frozen.StoppedMoments.B1
public import DirectedPolymer.Frozen.StoppedMoments.B2
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.FirstCrossings.Proofs
public section

lemma never_meas {Ω : Type u} [MeasurableSpace Ω] {τ : Ω → WithTop ℕ}
    (ht : ∀ n : ℕ, MeasurableSet {ζ | (n : WithTop ℕ) < τ ζ}) :
    MeasurableSet {ζ | τ ζ = ⊤} := by
  have hs : {ζ | τ ζ = ⊤} = ⋂ n : ℕ, {ζ | (n : WithTop ℕ) < τ ζ} := by
    ext ζ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h n; simp [h]
    · intro h
      by_contra hn
      obtain ⟨j,hj⟩ := WithTop.ne_top_iff_exists.mp hn
      exact (h j).ne hj
  rw [hs]
  exact MeasurableSet.iInter ht

lemma passage_limit {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℕ → Ω → ℝ≥0∞) (a : ℝ≥0∞) (ha : a ≠ ∞)
    (L : Ω → ℝ≥0∞) (hw : ∀ n, Measurable (W n)) (hw0 : ∀ ζ, W 0 ζ ≤ a)
    (hc : ∀ᵐ ζ ∂P, Tendsto (fun n => W n ζ) atTop (𝓝 (L ζ)))
    (ht : ∀ n : ℕ, MeasurableSet {ζ | (n : WithTop ℕ) < firstCrossingTime W a ζ})
    (hid : ∀ n : ℕ, (∫⁻ ζ in {η | firstCrossingTime W a η ≤ (n : WithTop ℕ)},
        valueAtFirstCrossing W a ζ ∂P) +
      (∫⁻ ζ in {η | (n : WithTop ℕ) < firstCrossingTime W a η}, W n ζ ∂P) = 1) :
    (∫⁻ ζ, valueAtFirstCrossing W a ζ ∂P) +
      (∫⁻ ζ in {η | firstCrossingTime W a η = ⊤}, L ζ ∂P) = 1 := by
  let τ := firstCrossingTime W a
  let H := valueAtFirstCrossing W a
  let X := fun n : ℕ => {ζ | τ ζ ≤ (n : WithTop ℕ)}.indicator H
  let Y := fun n : ℕ => {ζ | (n : WithTop ℕ) < τ ζ}.indicator (W n)
  have hs (n : ℕ) : MeasurableSet {ζ | τ ζ ≤ (n : WithTop ℕ)} := by
    simpa only [Set.compl_ofPred, not_lt] using (ht n).compl
  have hm : AEMeasurable H P :=
    StoppedMoments.Proofs.crossing_aemeasurable P W (fun n => (hw n).aemeasurable) a
  have hx : Tendsto (fun n => ∫⁻ ζ, X n ζ ∂P) atTop (𝓝 (∫⁻ ζ, H ζ ∂P)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n => hm.indicator (hs n)) (ae_of_all P ?_) (ae_of_all P ?_)
    · intro ζ i j hij
      by_cases hz : τ ζ ≤ (i : WithTop ℕ)
      · have hz' : τ ζ ≤ (j : WithTop ℕ) := hz.trans (WithTop.coe_le_coe.mpr hij)
        dsimp only [X,Set.indicator,Set.mem_ofPred_eq]
        rw [ite_eq_left hz,ite_eq_left hz']
      · simp [X,hz]
    · intro ζ
      apply tendsto_const_nhds.congr'
      by_cases hz : τ ζ = ⊤
      · have h : H ζ = 0 := (firstCrossingTime_and_valueAtFirstCrossing W a ζ).2.2.1 hz
        exact Eventually.of_forall fun n => by simp [X,Set.indicator,h]
      · obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp hz
        filter_upwards [eventually_ge_atTop k] with n hn
        simp [X,← hk,hn]
  have hy : Tendsto (fun n => ∫⁻ ζ, Y n ζ ∂P) atTop
      (𝓝 (∫⁻ ζ, {η | τ η = ⊤}.indicator L ζ ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => a)
      (fun n => (hw n).indicator (ht n)) ?_ (by simpa using ha) ?_
    · intro n
      refine ae_of_all P fun ζ => ?_
      change Y n ζ ≤ a
      by_cases hz : (n : WithTop ℕ) < τ ζ
      · rw [show Y n ζ = W n ζ from Set.indicator_of_mem (show ζ ∈ {z | (n : WithTop ℕ) < τ z} from hz) _]
        cases n with
        | zero => exact hw0 ζ
        | succ n => exact (lt_of_not_ge (notMem_of_lt_hittingAfter hz (Nat.succ_pos n))).le
      · simp [Y,hz]
    · filter_upwards [hc] with ζ hζ
      by_cases h : τ ζ = ⊤
      · simpa [Y,h] using hζ
      · obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp h
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop k] with n hn
        simp [Y,← hk, hn.not_gt]
  rw [lintegral_indicator (never_meas ht)] at hy
  refine tendsto_nhds_unique (hx.add hy) (tendsto_const_nhds.congr' (Eventually.of_forall ?_))
  intro n
  dsimp only [X,Y]
  rw [lintegral_indicator (hs n), lintegral_indicator (show MeasurableSet {ζ | (n : WithTop ℕ) < τ ζ} from ht n)]
  exact (hid n).symm

end
end DirectedPolymer.Internal.FirstCrossings.Proofs
