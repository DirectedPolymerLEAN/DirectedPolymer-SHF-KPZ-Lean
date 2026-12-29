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
public import DirectedPolymer.InfiniteVolume.Providers.Support.VisitRatio
public import DirectedPolymer.InfiniteVolume.Providers.Support.CountableVariation
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

theorem A9 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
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
  ∀ᵐ η ∂P, ∀ k, Tendsto
    (fun N => ∑' y, ENNReal.ofReal |v N k η y - vLimit k η y|) atTop (𝓝 0)
) := by
  intro d p ν hν β hExp Ω mΩ P hP ω hi hl x hw
  dsimp only
  filter_upwards [A2 p ν β hExp P ω hi hl x hw, shifted_limits p ν β hExp P ω hi hl]
    with η ht hc
  intro k
  let ξ := fun j => ω j η
  have hf (N : ℕ) : pointToPlanePartitionFunction p (gibbsFactor β ξ)
      0 N (Nat.zero_le _) x ≠ ∞ := by
    simpa only [Nat.zero_add] using (hc 0 x).1 N
  let μ (r : ℕ) : PMF (LatticeSite d) :=
    (polymerMeasure p (gibbsFactor β ξ) 0 (k.val+r) (Nat.zero_le _) x (hf _)).map
      (fun b => pathPosition 0 (k.val+r) x b ⟨k.val, Nat.zero_le _, Nat.le_add_right _ _⟩)
  let ρ : PMF (LatticeSite d) :=
    ⟨infiniteVolumePolymerTransitionProbability p ν β hExp ξ 0 k (Nat.zero_le _) x,
      (ht 0 x).2.2.1 k.val (Nat.zero_le _) ▸ ENNReal.summable.hasSum⟩
  have hd : Tendsto (fun r => normalizedPointToPlanePartitionFunction p ν β hExp ξ
      0 (k.val+r) (Nat.zero_le _) x) atTop (𝓝
        (normalizedPointToPlanePartitionFunctionLowerLimitFrom p ν β hExp ξ 0 x)) := by
    simpa only [Nat.zero_add, Function.comp_def, ξ] using
      (hc 0 x).2.comp (show Tendsto (fun r : ℕ => k.val+r) atTop atTop by
        simpa only [Nat.add_comm] using tendsto_add_atTop_nat k.val)
  have ha (z : LatticeSite d) : Tendsto (fun r => μ r z) atTop (𝓝 (ρ z)) := by
    have he (r : ℕ) := visitMass p ν β hExp ξ k.val (k.val+r) (Nat.le_add_right _ _) x
      (hf _) z
    change Tendsto (fun r => (PMF.map (fun b : PathIncrements d (k.val+r-0) =>
      pathPosition 0 (k.val+r) x b ⟨k.val,Nat.zero_le _,Nat.le_add_right _ _⟩)
      (polymerMeasure p (gibbsFactor β ξ) 0 (k.val+r) (Nat.zero_le _) x (hf _))) z)
      atTop (𝓝 (infiniteVolumePolymerTransitionProbability p ν β hExp ξ 0 k (Nat.zero_le _) x z))
    simp only [he, infiniteVolumePolymerTransitionProbability]
    exact ENNReal.Tendsto.div (ENNReal.Tendsto.const_mul (hc k.val z).2 (Or.inl (ht k.val z).1.ne'))
      (Or.inr (ht 0 x).1.ne') hd (Or.inl (ht 0 x).2.1.ne)
  apply ((variation_tendsto μ ρ ha).comp
    ((tendsto_sub_atTop_nat k.val).comp tendsto_PNat_val_atTop_atTop)).congr'
  filter_upwards [tendsto_PNat_val_atTop_atTop.eventually (eventually_ge_atTop k.val)] with N h
  dsimp only [Function.comp_def]
  apply tsum_congr
  intro z
  have hEq (l : ℕ) (hl : k.val ≤ l) :
      (μ (l-k.val) z).toReal = polymerVisitProbability p (gibbsFactor β ξ)
        0 l (Nat.zero_le _) x (hf l) ⟨k.val,Nat.zero_le _,hl⟩ z := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [Nat.add_sub_cancel_left]
    rfl
  rw [hEq N.val h]
  simp only [h, dite_true]
  split
  · rfl
  · rename_i bad
    exact (bad (hf _)).elim

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
