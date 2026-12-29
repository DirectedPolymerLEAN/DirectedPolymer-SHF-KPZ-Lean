module

public import DirectedPolymer.CoarseGraining.Proofs.Truncation
public import DirectedPolymer.Frozen.NormalizationAndMartingale.NormalizedPointToPointFirstMoment
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.CoarseGraining.Proofs
public section

variable {d : ℕ+} (p : PMF (LatticeSite d))

/-- The point-to-point transition probabilities summed over a set give the
probability of the corresponding endpoint event for the independent increments. -/
theorem endpoint_event (n : ℕ) (x : LatticeSite d) (B : Set (LatticeSite d)) :
    (∑' y : ↥B, referenceWalkTransitionProbability p 0 n (Nat.zero_le _) x y.val) =
      (Measure.pi (fun _ : Fin (n-0) => p.toMeasure))
        {a | pathPosition 0 n x a ⟨n, Nat.zero_le _, le_rfl⟩ ∈ B} := by
  let Y := fun a => pathPosition 0 n x a ⟨n, Nat.zero_le _, le_rfl⟩
  let A := {a | Y a ∈ B}
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  unfold referenceWalkTransitionProbability
  rw [ENNReal.tsum_comm, ← lintegral_indicator_one hA, lintegral_countable']
  apply tsum_congr
  intro a
  by_cases h : Y a ∈ B
  · rw [tsum_eq_single (⟨Y a,h⟩ : ↥B)]
    · rw [ite_eq_left (by rfl), Set.indicator_of_mem (show a ∈ A from h)]
      simp only [Pi.one_apply, one_mul, Measure.pi_singleton, referencePathProbability,
        PMF.toMeasure_apply_singleton, measurableSet_singleton]
    · intro y hy
      exact ite_eq_right (fun he => hy (Subtype.ext he.symm))
  · rw [Set.indicator_of_notMem (show a ∉ A from h), zero_mul]
    refine Eq.trans (tsum_congr (g := fun _ : ↥B => (0 : ℝ≥0∞)) ?_) tsum_zero
    intro y
    apply ite_eq_right
    intro he
    apply h
    change Y a = y.val at he
    rw [he]
    exact y.property

variable (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)

/-- Each weighted cell expectation is bounded by both the choice of tilt
and the reference walk. The cap is applied only in the proof. -/
theorem two_cell_bounds (l n : ℕ+) (i j x : LatticeSite d) (hx : x ∈ coarseLatticeCell l i)
    (g : ((ℕ+ × LatticeSite d) → ℝ) → ℝ) (δ : ℝ) :
    let P := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
    let μ := Measure.pi (fun _ : Fin (n.val - 0) => p.toMeasure)
    (∫⁻ η, ENNReal.ofReal (g η) *
      normalizedPointToPlanePartitionFunction p ν β hExp η 0 n.val (Nat.zero_le _) x ∂P) ≤
        ENNReal.ofReal δ →
    (∫⁻ η, ENNReal.ofReal (min (g η) 1) *
      (∑' y : {y : LatticeSite d // (fun b => y b / (l.val : ℤ)) = j},
        normalizedPointToPointPartitionFunction p ν β hExp η
          0 n.val (Nat.zero_le _) x y.val) ∂P) ≤
      min (ENNReal.ofReal δ) (⨆ z : ↥(coarseLatticeCell l i),
        μ {a | pathPosition 0 n.val z.val a ⟨n.val, Nat.zero_le _, le_rfl⟩ ∈
          coarseLatticeCell l j}) := by
  intro P μ hs
  let B := coarseLatticeCell l j
  let W (y : LatticeSite d) (η : (ℕ+ × LatticeSite d) → ℝ) :=
    normalizedPointToPointPartitionFunction p ν β hExp η 0 n.val (Nat.zero_le _) x y
  have he : (fun y : LatticeSite d => (fun b => y b / (l.val : ℤ)) = j) =
      (fun y => y ∈ B) := funext fun y => propext (cell_coordinates l y j)
  change (∫⁻ η, ENNReal.ofReal (min (g η) 1) *
    (∑' y : Subtype (fun y : LatticeSite d => (fun b => y b / (l.val : ℤ)) = j),
      W y.val η) ∂P) ≤ _
  rw [he]
  apply le_min
  · refine le_trans (lintegral_mono fun η => ?_) hs
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (min_le_left _ _))
      (ENNReal.tsum_comp_le_tsum_of_injective
        (Subtype.val_injective (p := fun y => y ∈ B)) (fun y => W y η))
  have hi := iIndepFun_infinitePi (P := fun _ : ℕ+ × LatticeSite d => ν)
    (X := fun _ (r : ℝ) => r) (fun _ => measurable_id)
  have hm (y : LatticeSite d) := normalizedPointToPointPartitionFunction_first_moment
    p ν β hExp P (fun k η => η k) (fun k => measurable_pi_apply k) hi
    (fun k => ⟨(measurable_pi_apply k).aemeasurable, measurable_id.aemeasurable,
      (Measure.infinitePi_map_eval (fun _ : ℕ+ × LatticeSite d => ν) k).trans
        Measure.map_id.symm⟩) 0 n.val (Nat.zero_le _) x y
  calc
    _ ≤ ∫⁻ η, ∑' y : ↥B, W y.val η ∂P := by
      refine lintegral_mono fun η => ?_
      exact mul_le_of_le_one_left' ((ENNReal.ofReal_le_ofReal (min_le_right (g η) 1)).trans_eq
        ENNReal.ofReal_one)
    _ = ∑' y : ↥B, ∫⁻ η, W y.val η ∂P :=
      lintegral_tsum fun y => (hm y.val).1.aemeasurable
    _ = ∑' y : ↥B, referenceWalkTransitionProbability p 0 n.val (Nat.zero_le _) x y.val :=
      tsum_congr fun y => (hm y.val).2.1
    _ = μ {a | pathPosition 0 n.val x a ⟨n.val, Nat.zero_le _, le_rfl⟩ ∈ B} :=
      endpoint_event p n.val x B
    _ ≤ _ := le_iSup (fun z : ↥(coarseLatticeCell l i) =>
      μ {a | pathPosition 0 n.val z.val a ⟨n.val, Nat.zero_le _, le_rfl⟩ ∈ B}) ⟨x,hx⟩

end
end DirectedPolymer.Internal.CoarseGraining.Proofs
