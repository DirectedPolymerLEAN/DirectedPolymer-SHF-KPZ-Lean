module
public import DirectedPolymer.StoppedMoments.ValueAtFirstCrossing
public import DirectedPolymer.StoppedMoments.Providers.Support.FreshLayer
public import DirectedPolymer.StoppedMoments.Providers.Support.Stop
public import DirectedPolymer.StoppedMoments.Providers.Support.ResultB2
public import DirectedPolymer.StoppedMoments.Providers.Support.CrossingValue
public import DirectedPolymer.CriticalInverseTemperature.Providers.Support.Phases
public import DirectedPolymer.Frozen.FiniteVolumeIdentities.PointToPlanePartitionFunctionZeroDuration
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.StoppedMoments.Proofs
public section

open EndpointOverlapAndWeakDisorder
theorem B4 : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExpTwo : Integrable (fun y : ℝ => Real.exp ((2 * β) * y)) ν),
  let hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν :=
    (le_total 0 β).elim
      (fun h => integrable_exp_mul_of_nonneg_of_le (X := id) hExpTwo h
        ((le_add_of_nonneg_right h).trans (two_mul β).symm.le))
      (fun h => integrable_exp_mul_of_nonpos_of_ge (X := id) hExpTwo h
        ((two_mul β).le.trans (add_le_of_nonpos_right h)))
  ∃ C : ℝ, 1 ≤ C ∧ ∀ {d : ℕ+} (p : PMF (LatticeSite d))
  {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
  (A : ℝ) (hA : 1 < A),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  let τ := firstCrossingTime W (ENNReal.ofReal A)
  let H := valueAtFirstCrossing W (ENNReal.ofReal A)
  (∀ N : ℕ, (∫⁻ ζ, (stoppedProcess W τ N ζ)^2 ∂P) ≤ ENNReal.ofReal (C * A)) ∧
  (∫⁻ ζ, (H ζ)^2 ∂P) ≤ ENNReal.ofReal (C * A)
) := by
  intro ν hν β h₂ e
  obtain ⟨K,hK,hstep⟩ := choose_layer_cutoff.{u} ν β e h₂
  refine ⟨2*K,by linarith,?_⟩
  intro d p Ω m P hP ω hi hl x A hA W τ H
  obtain ⟨f, hm, hf, hνf, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  let V := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β e
    (fun i => f i ζ) 0 n (Nat.zero_le n) x
  let a := ENNReal.ofReal A
  let σ := firstCrossingTime V a
  let F := disorderFiltration f hm
  have hs : IsStoppingTime F σ := B2 p ν β e f hm x a
  have hmeas (n : ℕ) := pointToPlane_first_moment p ν β e P f hm hf hνf 0 n (Nat.zero_le _) x
  have hv₀ (ζ) : V 0 ζ = 1 := by
    dsimp only [V]
    rw [normalized_pointToPlane_eq, pointToPlanePartitionFunction_zero_duration]
  have hb := one_le_mul_of_one_le_of_one_le hK hA.le
  have heq : ∀ᵐ ζ ∂P, (∀ n, W n ζ = V n ζ) ∧ τ ζ = σ ζ := by
    filter_upwards [he] with ζ hz
    have hv (n) : W n ζ = V n ζ := by simp only [W,V,hz]
    exact ⟨hv,by simp only [τ,σ,firstCrossingTime,hittingAfter,hv,a]⟩
  have ht : (∀ n, (∫⁻ ζ, stoppedProcess V σ n ζ ^ 2 ∂P) ≤ ENNReal.ofReal (2*(K*A))) ∧
      (∫⁻ ζ, (valueAtFirstCrossing V a ζ)^2 ∂P) ≤ ENNReal.ofReal (2*(K*A)) := by
    refine stopped_test_bound P V (fun n => (hmeas n).1) (fun n => (hmeas n).2.2)
      hv₀ a (K*A) hb (fun n => F.le n _ (hs.measurableSet_gt n)) ?_
    intro n E
    obtain ⟨hw,_,hp,_,_,hdata⟩ := past_and_layer p ν β e P f hm hf hνf x
    obtain ⟨G,X,U,hG,hFG,hx,hu,hU,hD,hu0,hZ⟩ := hdata n
    let _ : MeasurableSpace Ω := m
    have hle (ζ) (hζ : ζ ∈ E) : (V n ζ).toReal ≤ A := by
      by_cases hn : n = 0
      · rw [hn,hv₀,ENNReal.toReal_one]
        exact hA.le
      have hlt : V n ζ < a := lt_of_not_ge fun h => not_le_of_gt
        (show (n : WithTop ℕ) < σ ζ from hζ) (hittingAfter_le_iff.mpr
          ⟨n, ⟨Nat.one_le_iff_ne_zero.mpr hn, le_rfl⟩, show V n ζ ∈ Set.Ici a from h⟩)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt.le).trans_eq
        (ENNReal.toReal_ofReal (by linarith))
    refine fresh_layer_test (F.le n) hG hFG hx hu (hw n)
      (hp.mono fun ζ hz => hz n) (hZ.mono fun ζ hz => ⟨hz.1,hz.2.1,hz.2.2.2⟩)
      (hs.measurableSet_gt n) (zero_le_one.trans hb) hle ?_
    intro w s hw' hwS hsA
    exact hstep P (fun i ζ => U ζ i) hU hD hu0
      (fun i => (measurable_pi_apply i).comp (hu.mono hG le_rfl)) w s A hw' hwS hsA
  rw [mul_assoc]
  constructor
  · intro n
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (ht.1 n)
    filter_upwards [heq] with ζ hz
    simp only [stoppedProcess,hz.1,hz.2]
  · refine le_trans (le_of_eq (lintegral_congr_ae ?_)) ht.2
    filter_upwards [heq] with ζ hz
    change valueAtFirstCrossing W a ζ ^ 2 = _
    rw [crossing_sum W a,crossing_sum V a]
    apply congrArg (fun z : ℝ≥0∞ => z ^ 2)
    apply tsum_congr
    intro n
    have hh : firstCrossingTime W a ζ = firstCrossingTime V a ζ := hz.2
    by_cases h : firstCrossingTime V a ζ = ↑n <;> simp [Set.indicator,hh,h,hz.1]

end
end DirectedPolymer.Internal.StoppedMoments.Proofs
