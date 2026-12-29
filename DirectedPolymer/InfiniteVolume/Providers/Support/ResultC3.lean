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
public import DirectedPolymer.InfiniteVolume.Providers.Support.CrossProcess
public import DirectedPolymer.InfiniteVolume.Providers.Support.CrossNormalize
public import DirectedPolymer.InfiniteVolume.Providers.Support.CrossMax
public import DirectedPolymer.InfiniteVolume.Providers.Support.Limits
public import DirectedPolymer.InfiniteVolume.Providers.Support.ResultC1
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

theorem C3 : (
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
  let late := fun (m : ℕ) (N : ℕ+) (η : Ω) =>
    ∑ k ∈ Finset.Ico m N.val, ∑' y,
      ENNReal.ofReal ((v N ⟨k+1, Nat.succ_pos k⟩ η y) ^ 2)
  let W := fun (N : ℕ+) (η : Ω) =>
    normalizedPointToPlanePartitionFunction p ν β hExp (ξ η) 0 N (Nat.zero_le _) x
  let WLimit := fun η => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (ξ η) x
  let tailMean := fun (m : ℕ) =>
    ∫⁻ η, (WLimit η)^2 * (∑' k : ℕ+, if m < k.val then
      ∑' y, ENNReal.ofReal ((vLimit k η y)^2) else 0) ∂P
  ∀ (m : ℕ) (a u : ℝ), 0 < a → 0 < u →
    P {η | ENNReal.ofReal u ≤ ⨆ N : ℕ+, late m N η} ≤
      P {η | (⨅ N : ℕ+, W N η) ≤ ENNReal.ofReal a} +
        tailMean m / ENNReal.ofReal (a^2 * u)
) := by
  intro d p ν hν β e hG hs Ω mΩ P hP ω hi hl x ξ v vLimit late W WLimit tailMean m a u ha hu
  obtain ⟨f, hm, hfi, hfl, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  let V (n : ℕ) (z : Ω) :=
    weightedLateMeetings p (normalizedGibbsFactor ν β e (fun j => f j z)) x m n
  have hK : tailMean m < ∞ := ((C1 p ν β e hG hs P ω hi hl x).1 m).2.2
  have heq : ∀ᵐ z ∂P, ∀ i : ℕ+, V i z = (W i z)^2 * late m i z := by
    filter_upwards [he, shifted_limits p ν β e P ω hi hl] with z hz ht
    intro i
    have hf : pointToPlanePartitionFunction p (gibbsFactor β (ξ z)) 0 i (Nat.zero_le _) x ≠ ∞ := by
      simpa only [Nat.zero_add] using (ht 0 x).1 i
    have hξ : ξ z = fun j => f j z := funext hz
    unfold V
    rw [← hξ]
    refine identify_weightedLateMeetings p ν β e (ξ z) x m i hf
      (fun k => v i ⟨k+1, Nat.succ_pos k⟩ z) ?_
    intro k hk y
    unfold v
    split
    · rfl
    · rename_i hnot
      exact (hnot hk).elim
  have hb (n : ℕ) : (∫⁻ z, V n z ∂P) ≤ tailMean m := by
    cases n with
    | zero =>
      simp [V, weightedLateMeetings, lateMeetings]
    | succ j =>
      let i : ℕ+ := ⟨j+1, Nat.succ_pos _⟩
      have hsup : (⨆ N : ℕ+, ∫⁻ z, (W N z)^2 * late m N z ∂P) = tailMean m :=
        ((C1 p ν β e hG hs P ω hi hl x).1 m).1
      exact (lintegral_congr_ae (heq.mono fun z hz => hz i)).trans_le
        ((le_iSup (fun N : ℕ+ => ∫⁻ z, (W N z)^2 * late m N z ∂P) i).trans_eq hsup)
  obtain ⟨hsub, hn, hmean⟩ :=
    weightedLateMeetings_submartingale p ν β e P f hm hfi hfl x m hK hb
  have hfin (n : ℕ) : ∀ᵐ z ∂P, V n z < ∞ := ae_lt_top'
    ((weightedLateMeetings_past p ν β e f hm x m n).mono
      ((disorderFiltration f hm).le n) le_rfl).aemeasurable ((hb n).trans_lt hK).ne
  refine tail_of_weighted_counts W (late m) hK hsub hn hmean ?_ ha hu
  filter_upwards [heq, ae_all_iff.mpr hfin] with z hz hf
  intro i
  change _ ≤ ENNReal.ofReal ((V i.val z).toReal)
  rw [ENNReal.ofReal_toReal (hf i.val).ne, hz i]

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
