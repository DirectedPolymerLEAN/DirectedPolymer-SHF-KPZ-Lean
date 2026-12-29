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
public import DirectedPolymer.InfiniteVolume.Providers.Support.ResultA7
public import DirectedPolymer.InfiniteVolume.Providers.Support.VariationEstimate
public import DirectedPolymer.InfiniteVolume.Providers.Support.FutureError
public import DirectedPolymer.InfiniteVolume.Providers.Support.RemoveWeight
public import DirectedPolymer.InfiniteVolume.Providers.Support.MeanLimit
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

open PredictiveOverlapAndSecondMoments
theorem A8 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  let ξ := fun η j => ω j η
  let variation := fun (n k : ℕ) (η : Ω) =>
    if hf : pointToPlanePartitionFunction p (gibbsFactor β (ξ η)) 0 (n+k)
        (Nat.zero_le _) x ≠ ∞ then
      ∑' a : PathIncrements d (n - 0),
        ENNReal.ofReal |(polymerPrefixProbability p (gibbsFactor β (ξ η)) 0 n (n+k)
          (Nat.zero_le _) (Nat.le_add_right _ _) x hf a).toReal -
          (infiniteVolumePolymerPrefixProbability p ν β hExp (ξ η) 0 n
            (Nat.zero_le _) x a).toReal|
    else 0
  let W := fun (η : Ω) => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (ξ η) x
  (∀ n k : ℕ, (∫⁻ η, W η * variation n k η ∂P) ≤ 2 *
    ∫⁻ η, ENNReal.ofReal |(normalizedPointToPlanePartitionFunction p ν β hExp
      (ξ η) 0 k (Nat.zero_le _) x).toReal - (W η).toReal| ∂P) ∧
  Tendsto (fun k => ⨆ n, ∫⁻ η, variation n k η ∂P) atTop (𝓝 0)
) := by
  intro d p ν hν β hExp Ω mΩ P hP ω hi hl x hw ξ variation W
  let g (k : ℕ) := 2 * ∫⁻ η, ENNReal.ofReal
    |(normalizedPointToPlanePartitionFunction p ν β hExp (ξ η) 0 k (Nat.zero_le _) x).toReal -
      (W η).toReal| ∂P
  have lim := shifted_limits p ν β hExp P ω hi hl
  have pos := A2 p ν β hExp P ω hi hl x hw
  have law := A4 p ν β hExp P ω hi hl x hw
  have weighted (n k : ℕ) : (∫⁻ η, W η * variation n k η ∂P) ≤ g k := by
    unfold g W
    rw [← futureError p ν β hExp P ω hi hl x n k, ← lintegral_const_mul' _ _ (by norm_num)]
    apply lintegral_mono_ae
    filter_upwards [lim, pos, law] with η hc ht hs
    have hf (t : ℕ) : pointToPlanePartitionFunction p (gibbsFactor β (ξ η))
        0 t (Nat.zero_le _) x ≠ ∞ := by
      simpa only [Nat.zero_add] using (hc 0 x).1 t
    have hb := comparePrefixes p ν β hExp (ξ η) x n k (hf (n+k))
      (hs 0 n (Nat.zero_le _) x).1 (ht 0 x).1 (ht 0 x).2.1
      ((WposFinite p ν β hExp (ξ η) 0 n (Nat.zero_le _) x).2.mpr (hf n))
    have he : normalizedPointToPlanePartitionFunctionLowerLimitFrom p ν β hExp (ξ η) 0 x =
        normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (ξ η) x := by
      rw [normalizedPointToPlanePartitionFunctionLowerLimitFrom, (environmentShift_zero_and_comp _).1]
    unfold variation
    split
    · rw [← he]
      exact hb
    · rename_i hn
      exact (hn (hf _)).elim
  refine ⟨weighted, ?_⟩
  obtain ⟨hmeas,hpos,hlim⟩ := meanLimit p ν β hExp P ω hi hl x hw
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul
      hlim (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
  refine remove_weight P W hmeas hpos variation ?_ g hg weighted
  filter_upwards [law] with η hs
  intro n k
  unfold variation
  split
  · rename_i hf
    let μ : PMF (PathIncrements d (n-0)) :=
      (polymerMeasure p (gibbsFactor β (ξ η)) 0 (n+k) (Nat.zero_le _) x hf).map
        (fun b => fun i => b (Fin.castLE (Nat.sub_le_sub_right (Nat.le_add_right n k) 0) i))
    let ρ : PMF (PathIncrements d (n-0)) :=
      ⟨infiniteVolumePolymerPrefixProbability p ν β hExp (ξ η) 0 n (Nat.zero_le _) x,
        (hs 0 n (Nat.zero_le _) x).1 ▸ ENNReal.summable.hasSum⟩
    refine (variation_identity μ ρ).le.trans ?_
    have hb : 0 ≤ ∑' i, min (μ i).toReal (ρ i).toReal :=
      tsum_nonneg fun _ => le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    exact (ENNReal.ofReal_le_ofReal (sub_le_self (2 : ℝ) (mul_nonneg (by norm_num) hb))).trans_eq
      (by norm_num)
  · exact zero_le

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
