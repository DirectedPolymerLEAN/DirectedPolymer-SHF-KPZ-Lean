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
public import DirectedPolymer.InfiniteVolume.Providers.Support.ResultC4
public import DirectedPolymer.InfiniteVolume.Providers.Support.ResultA9
public import DirectedPolymer.InfiniteVolume.Providers.Support.OverlapSum
import Mathlib.Tactic
public import DirectedPolymer.Frozen.OverlapAndDowncrossing.A1
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

open GibbsOverlap
theorem B1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  (hGreen : referenceWalkCollisionGreenFunction p < ∞)
  (hSmall : normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p < 1)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d),
  let ξ := fun η j => ω j η
  let vLimit := fun (k : ℕ+) (η : Ω) (y : LatticeSite d) =>
    (infiniteVolumePolymerTransitionProbability p ν β hExp (ξ η) 0 k (Nat.zero_le _) x y).toReal
  let limitCount := fun (η : Ω) =>
    ∑' k : ℕ+, ∑' y, ENNReal.ofReal ((vLimit k η y)^2)
  let R := fun (N : ℕ+) η =>
    if hf : pointToPlanePartitionFunction p (gibbsFactor β (ξ η)) 0 N (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p (gibbsFactor β (ξ η)) 0 N (Nat.zero_le _) x hf 1 N
        (Nat.zero_le _) N.property le_rfl
    else 0
  ∀ᵐ η ∂P, limitCount η < ∞ ∧
    Tendsto (fun N : ℕ+ => (N : ℝ) * R N η) atTop (𝓝 (limitCount η).toReal)
) := by
  intro d p ν hν β e hG hs Ω mΩ P hP ω hi hl x ξ vLimit limitCount R
  let v := fun (N k : ℕ+) (η : Ω) (y : LatticeSite d) =>
    if hk : k.val ≤ N.val then
      if hf : pointToPlanePartitionFunction p (gibbsFactor β (ξ η)) 0 N (Nat.zero_le _) x ≠ ∞ then
        polymerVisitProbability p (gibbsFactor β (ξ η)) 0 N (Nat.zero_le _) x hf
          ⟨k.val, Nat.zero_le _, hk⟩ y
      else 0
    else 0
  have hw := weak_of_small p ν β e P ω hi hl hs x
  filter_upwards [A2 p ν β e P ω hi hl x hw, A9 p ν β e P ω hi hl x hw,
    C4 p ν β e hG hs P ω hi hl x, shifted_limits p ν β e P ω hi hl,
    (ae_tendsto_expected_collision_count_of_variance_mul_green_lt_one
      p ν β e hG hs P ω hi hl x).2] with η ha hv ht hf hc
  let V (N : ℕ+) (k : ℕ) := v N ⟨k+1,Nat.succ_pos _⟩ η
  let U (k : ℕ) := vLimit ⟨k+1,Nat.succ_pos _⟩ η
  have hp (N : ℕ+) (k : ℕ) (z : LatticeSite d) : 0 ≤ V N k z ∧ V N k z ≤ 1 := by
    unfold V v
    split
    · split
      · exact pmf_real_bounds _ _
      · simp
    · simp
  have hq (k : ℕ) (z : LatticeSite d) : 0 ≤ U k z ∧ U k z ≤ 1 := by
    let μ : PMF (LatticeSite d) :=
      ⟨infiniteVolumePolymerTransitionProbability p ν β e (ξ η) 0 (k+1) (Nat.zero_le _) x,
        (ha 0 x).2.2.1 (k+1) (Nat.zero_le _) ▸ ENNReal.summable.hasSum⟩
    exact pmf_real_bounds μ z
  let L := liminf (fun N : ℕ+ => (N : ℝ) * R N η) atTop
  have hL : 0 ≤ L := hc.1
  have hc' : Tendsto (fun N : ℕ+ => (N : ℝ) * R N η) atTop (𝓝 L) := hc.2
  have htotal : Tendsto (fun N : ℕ+ => ∑ k ∈ Finset.range N.val,
      ∑' z, ENNReal.ofReal (V N k z ^ 2)) atTop (𝓝 (ENNReal.ofReal L)) := by
    refine (ENNReal.tendsto_ofReal hc').congr' (Eventually.of_forall fun N => ?_)
    have hN : pointToPlanePartitionFunction p (gibbsFactor β (ξ η)) 0 N (Nat.zero_le _) x ≠ ∞ := by
      simpa only [Nat.zero_add] using (hf 0 x).1 N.val
    simp only [R, dite_eq_left hN]
    refine overlap_sum p _ x N hN (V N) ?_
    intro k hk z
    unfold V v
    split
    · rfl
    · rename_i hn
      exact (hn hk).elim
  have he : limitCount η = ENNReal.ofReal L := by
    refine (Equiv.pnatEquivNat.symm.tsum_eq (fun k => ∑' z,
      ENNReal.ofReal ((vLimit k η z)^2))).symm.trans ?_
    exact identify_total V U hp hq (fun k => hv ⟨k+1,Nat.succ_pos _⟩) ht htotal
  rw [he, ENNReal.toReal_ofReal hL]
  exact ⟨ENNReal.ofReal_lt_top, hc'⟩

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
