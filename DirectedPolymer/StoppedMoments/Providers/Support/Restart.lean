module
public import DirectedPolymer.StoppedMoments.ValueAtFirstCrossing
public import DirectedPolymer.StoppedMoments.Providers.Support.PowerSet
public import DirectedPolymer.StoppedMoments.Providers.Support.ResultB3
public import DirectedPolymer.StoppedMoments.Providers.Support.ResultB2
import Mathlib.Tactic
public import DirectedPolymer.Frozen.PolymerComparisons.B1
public import DirectedPolymer.Frozen.PolymerComparisons.C1
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.StoppedMoments.Proofs
public section

lemma restart_on_hit {d : ℕ+} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (e : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
    (r : ℝ) (hr : 1 < r) (er : Integrable (fun y : ℝ => Real.exp (r * β * y)) ν)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (hm : ∀ j, Measurable (ω j)) (x : LatticeSite d)
    (A : ℝ≥0∞) (k N : ℕ) (hk : k ≤ N) :
    let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β e
      (fun j => ω j ζ) 0 n (Nat.zero_le n) x
    let E := {ζ | firstCrossingTime W A ζ = (k : WithTop ℕ)}
    (∫⁻ ζ in E, W N ζ ^ r ∂P) ≤ (∫⁻ ζ in E, W k ζ ^ r ∂P) *
      (∫⁻ ζ, W (N-k) ζ ^ r ∂P) := by
  intro W E
  have hn := zero_lt_one.trans hr
  have hw (n) := pointToPlane_first_moment p ν β e P ω hm hi hl 0 n (Nat.zero_le _) x
  have hwI (n) : (∫⁻ ζ, W n ζ ^ r ∂P) < ∞ := by
    obtain ⟨h, h'⟩ := B3 p ν β e r hr.le er P ω hi hl x n
    exact h'.trans_lt (ENNReal.pow_lt_top h)
  have hpos : ∀ᵐ ζ ∂P, 0 < W k ζ := by
    refine ae_of_all P fun ζ => ?_
    dsimp only [W]
    rw [normalized_pointToPlane_eq]
    exact pointToPlanePartitionFunction_pos _ _ _ _ _ _
  refine power_restart ((disorderFiltration ω hm).le k)
    (partitionFunctions_measurable_past p ν β e ω hm 0 k (Nat.zero_le _) x).2
    (hw N).1 (hw (N-k)).1 hpos (hw k).2.2 (hw N).2.2 (hw (N-k)).2.2 hn.le
    (hwI k) (hwI N) (hwI (N-k)) ?_ ((B2 p ν β e ω hm x A).measurableSet_eq k)
  let f := fun w : ℝ => w^r
  have hf : Measurable f := (Real.continuous_rpow_const hn.le).measurable
  have hlaw : normalizedPointToPlanePartitionFunctionLaw p ν β e (N-k) =
      P.map (fun ζ => (W (N-k) ζ).toReal) := by
    simpa only [Nat.sub_zero] using
      (normalizedPointToPlanePartitionFunctionLaw_eq_map_and_mean
        p ν β e P ω hi hl 0 (N-k) (Nat.zero_le _) x).1
  have hfI : Integrable f (normalizedPointToPlanePartitionFunctionLaw p ν β e (N-k)) := by
    rw [hlaw, integrable_map_measure hf.aestronglyMeasurable
      (hw (N-k)).1.ennreal_toReal.aemeasurable]
    exact (power_identity (hw (N-k)).1 (hw (N-k)).2.2 r hn.le (hwI _)).1
  have h := condExp_convex_ratio_le p ν β e P ω hi hl hm x k N hk f
    ((convexOn_rpow hr.le).subset Set.Ioi_subset_Ici_self (convex_Ioi _)) hfI
  dsimp only at h
  rw [hlaw, integral_map (hw (N-k)).1.ennreal_toReal.aemeasurable hf.aestronglyMeasurable] at h
  exact h

end
end DirectedPolymer.Internal.StoppedMoments.Proofs
