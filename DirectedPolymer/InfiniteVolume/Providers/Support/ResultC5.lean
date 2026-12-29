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
public import DirectedPolymer.InfiniteVolume.Providers.Support.FiniteVisitSums
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

open GibbsOverlap
theorem C5 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  (hGreen : referenceWalkCollisionGreenFunction p < ∞)
  (hSmall : normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p < 1)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d),
  let ξ := fun η j => ω j η
  let v := fun (N k : ℕ+) (η : Ω) (y : LatticeSite d) =>
    if hk : k.val ≤ N.val then
      if hf : pointToPlanePartitionFunction p (gibbsFactor β (ξ η)) 0 N (Nat.zero_le _) x ≠ ∞ then
        polymerVisitProbability p (gibbsFactor β (ξ η)) 0 N (Nat.zero_le _) x hf
          ⟨k.val, Nat.zero_le _, hk⟩ y
      else 0
    else 0
  let vLimit := fun (k : ℕ+) (η : Ω) (y : LatticeSite d) =>
    (infiniteVolumePolymerTransitionProbability p ν β hExp (ξ η) 0 k (Nat.zero_le _) x y).toReal
  ∀ᵐ η ∂P, Tendsto (fun N : ℕ+ =>
    ∑' k : ℕ+, ∑' y, ENNReal.ofReal ((v N k η y - vLimit k η y)^2)) atTop (𝓝 0)
) := by
  intro d p ν hν β e hG hs Ω mΩ P hP ω hi hl x ξ v vLimit
  have hw := weak_of_small p ν β e P ω hi hl hs x
  filter_upwards [A2 p ν β e P ω hi hl x hw, A9 p ν β e P ω hi hl x hw,
    C4 p ν β e hG hs P ω hi hl x] with η ha hv ht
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
  have hz (N : ℕ+) (k : ℕ) (hk : N.val ≤ k) (z : LatticeSite d) : V N k z = 0 := by
    have hn : ¬ k+1 ≤ N.val := by omega
    unfold V v
    split
    · rename_i h
      exact (hn h).elim
    · rfl
  refine (visit_squares_converge V U hp hq (fun k => hv ⟨k+1,Nat.succ_pos _⟩) hz ht).congr'
    (Eventually.of_forall fun N => ?_)
  exact Equiv.pnatEquivNat.symm.tsum_eq (fun k => ∑' z, ENNReal.ofReal
    ((v N k η z - vLimit k η z)^2))

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
