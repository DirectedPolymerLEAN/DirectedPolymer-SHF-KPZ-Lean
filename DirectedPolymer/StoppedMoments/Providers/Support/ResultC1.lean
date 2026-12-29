module
public import DirectedPolymer.StoppedMoments.ValueAtFirstCrossing
public import DirectedPolymer.StoppedMoments.Providers.Support.Restart
public import DirectedPolymer.StoppedMoments.Providers.Support.CrossingBound
public import DirectedPolymer.Frozen.FiniteVolumeIdentities.PointToPlanePartitionFunctionZeroDuration
public import DirectedPolymer.StoppedMoments.Providers.Support.CrossingValue
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.StoppedMoments.Proofs
public section

theorem C1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  (r : ℝ) (hr : 1 < r)
  (hExpR : Integrable (fun y : ℝ => Real.exp ((r * β) * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
  (A : ℝ) (hA : 1 < A),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  let H := valueAtFirstCrossing W (ENNReal.ofReal A)
  let θ := ∫⁻ ζ, (H ζ) ^ r ∂P
  θ < 1 → (⨆ N : ℕ, ∫⁻ ζ, (W N ζ) ^ r ∂P) ≤ (ENNReal.ofReal A) ^ r / (1 - θ)
) := by
  intro d p ν hν β e r hr er Ω m P hP ω hi hl x A hA W H θ ht
  obtain ⟨f, hm, hf, hνf, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  let V := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β e
    (fun j => f j ζ) 0 n (Nat.zero_le n) x
  let a := ENNReal.ofReal A
  have hew : ∀ᵐ ζ ∂P, ∀ n, W n ζ = V n ζ := by
    filter_upwards [he] with ζ hz
    simp only [W,V,hz,forall_const,eq_self]
  have heq : θ = (∫⁻ ζ, valueAtFirstCrossing V a ζ ^ r ∂P) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hew] with ζ hz
    have hhit : firstCrossingTime W a ζ = firstCrossingTime V a ζ := by
      simp only [firstCrossingTime, hittingAfter, hz]
    change valueAtFirstCrossing W a ζ ^ r = _
    rw [crossing_sum W a, crossing_sum V a]
    apply congrArg (fun z : ℝ≥0∞ => z ^ r)
    apply tsum_congr
    intro n
    by_cases h : firstCrossingTime V a ζ = ↑n <;> simp [Set.indicator, hhit,h,hz]
  have hv : ∀ n, Measurable (V n) := fun n =>
    (pointToPlane_first_moment p ν β e P f hm hf hνf 0 n (Nat.zero_le _) x).1
  have h₀ (ζ) : V 0 ζ ≤ a := by
    dsimp only [V]
    rw [normalized_pointToPlane_eq, pointToPlanePartitionFunction_zero_duration]
    exact (ENNReal.one_lt_ofReal.mpr hA).le
  have hs := B2 p ν β e f hm x a
  apply iSup_le
  intro N
  have hvn : (∫⁻ ζ, W N ζ ^ r ∂P) = ∫⁻ ζ, V N ζ ^ r ∂P :=
    lintegral_congr_ae (hew.mono fun ζ hz => congrArg (fun z : ℝ≥0∞ => z ^ r) (hz N))
  rw [hvn,heq]
  exact crossing_bound P V hv a h₀ r (zero_lt_one.trans hr)
    (fun k => (disorderFiltration f hm).le k _ (hs.measurableSet_eq k))
    (restart_on_hit p ν β e r hr er P f hf hνf hm x a) (heq.symm.trans_lt ht) N

end
end DirectedPolymer.Internal.StoppedMoments.Proofs
