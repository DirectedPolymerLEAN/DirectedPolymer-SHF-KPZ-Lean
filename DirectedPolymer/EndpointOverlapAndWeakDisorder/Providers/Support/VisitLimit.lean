module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.VisitSubmartingale
public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.VisitMean
public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.VisitLower
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section



variable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hm : ∀ j, Measurable (ω j)) (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d)

include hm hi hl in
set_option maxHeartbeats 1100000 in
/-- On the event of an eventual lower bound b on the partition function,
an exceedance at a normalized threshold t forces an exceedance at b t for
the unnormalized maximum. Doob's bound then applies simultaneously in N. -/
theorem visit_limit_measurable (hY : ¬ (∀ᵐ r ∂ν, (normalizedDisorderWeight ν β hExp r).val = 1))
    (hw : WeakDisorder p ν β hExp P ω x) :
    let M := fun (k : ℕ+) η => ⨆ N : {N : ℕ // (k:ℕ) ≤ N},
      visitSup p β x k N.val N.property (fun j => ω j η)
    (∀ k, Integrable (M k) P) ∧
      Tendsto (fun k : ℕ+ => ∫ η, M k η ∂P) atTop (𝓝 0) := by
  intro M
  let W := fun n η => (normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η)
      0 n (Nat.zero_le _) x).toReal
  let J := fun (k : ℕ+) (n : ℕ) η => W (k.val+n) η *
    visitSup p β x k (k.val+n) (Nat.le_add_right _ _) (fun j => ω j η)
  have hmW (n) : Measurable (W n) :=
    (pointToPlane_first_moment p ν β hExp P ω hm hi hl 0 n (Nat.zero_le _) x).1.ennreal_toReal
  have hlim : ∀ᵐ η ∂P, ∃ L : ℝ, 0 < L ∧ Tendsto (fun n => W n η) atTop (𝓝 L) := by
    filter_upwards [hw] with η hη
    obtain ⟨L,hL,h⟩ := hη
    exact ⟨L,hL,(ENNReal.toReal_ofReal hL.le) ▸
      (show Tendsto (fun n => W n η) atTop (𝓝 (ENNReal.ofReal L).toReal) from
        (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h)⟩
  have hmM (k) : Measurable (M k) :=
    Measurable.iSup fun N => (visitSup_measurable p β x k N.val N.property).comp
      (Measurable.of_eval hm)
  have hM (k : ℕ+) (η) : M k η ∈ Set.Icc (0:ℝ) 1 := by
    let I := {N : ℕ // (k:ℕ) ≤ N}
    let i₀ : I := ⟨k.val,le_rfl⟩
    let : Nonempty I := ⟨i₀⟩
    let f := fun N : I => visitSup p β x k N.val N.property (fun j => ω j η)
    have hf (N : I) : f N ∈ Set.Icc (0:ℝ) 1 := visitSup_bounds p β x k _ _ _
    exact ⟨(hf i₀).1.trans (le_ciSup (f := f) ⟨1,Set.forall_mem_range.mpr
      (fun N => (hf N).2)⟩ i₀),ciSup_le (f := f) (fun N => (hf N).2)⟩
  refine ⟨fun k => (visit_bounded_integral (P := P) (hmM k) (hM k) zero_lt_one).1,?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let t := ε / 4
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨m,b,hb,hbad⟩ := visit_eventual_lower hmW hlim ht
  let A := {η | ∃ n ≥ m, W n η < b}
  have hsmall : ∀ᶠ k : ℕ+ in atTop, ∀ n : ℕ, (∫ η, J k n η ∂P) ≤ b * t * t :=
    visit_mean_small p ν β hExp ω hm hi hl x hY hw (mul_pos (mul_pos hb ht) ht)
  filter_upwards [hsmall,tendsto_PNat_val_atTop_atTop.eventually (eventually_ge_atTop m)]
    with k hk hkm
  let B := ⋃ n : ℕ, {η | b * t ≤ J k n η}
  obtain ⟨ℱ,hs,hpos⟩ := visit_submartingale p ν β hExp P ω hm hi hl x k
  have hB : P.real B ≤ t := visit_maximal hs hpos (mul_pos hb ht) ht hk
  have hsub : {η | t < M k η} ⊆ A ∪ B := by
    intro η hη
    by_contra hn
    have ha : η ∉ A := fun h => hn (Or.inl h)
    have hb' : η ∉ B := fun h => hn (Or.inr h)
    apply (not_le_of_gt (show t < M k η from hη))
    let : Nonempty {N : ℕ // (k:ℕ) ≤ N} := ⟨⟨k.val,le_rfl⟩⟩
    apply ciSup_le
    rintro ⟨N,hN⟩
    dsimp only
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hN
    have hlow : b ≤ W (k.val+n) η := le_of_not_gt fun h =>
      ha ⟨_,(show m ≤ k.val from hkm).trans (Nat.le_add_right _ _),h⟩
    apply le_of_not_gt
    intro ht'
    exact hb' (Set.mem_iUnion.mpr ⟨n,mul_le_mul hlow ht'.le ht.le (hb.le.trans hlow)⟩)
  have hh : P.real {η | t < M k η} ≤ t + t :=
    (measureReal_mono hsub).trans ((measureReal_union_le A B).trans (add_le_add hbad hB))
  have hI := (visit_bounded_integral (P := P) (hmM k) (hM k) ht).2
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun η => (hM k η).1))]
  refine hI.trans_lt ((add_le_add le_rfl hh).trans_lt ?_)
  unfold t
  linarith only [hε]

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
