module
public import DirectedPolymer.FirstCrossings.Providers.Support.Horizon
import Mathlib.Tactic
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.Frozen.StoppedMoments.B1
public import DirectedPolymer.Frozen.StoppedMoments.B2
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.FirstCrossings.Proofs
public section

lemma hit_le_mean {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (W : ℕ → Ω → ℝ≥0∞)
    (a : ℝ≥0∞) (hm : AEMeasurable (valueAtFirstCrossing W a) P) (r : ℝ) (hr : 0 ≤ r) :
    a ^ r * P {ζ | firstCrossingTime W a ζ < ⊤} ≤
    ∫⁻ ζ, (valueAtFirstCrossing W a ζ)^r ∂P := by
  let S := {ζ | firstCrossingTime W a ζ < ⊤}
  rw [← setLIntegral_const]
  apply le_trans _ (setLIntegral_le_lintegral S _)
  apply setLIntegral_mono_ae (hm.pow_const r).restrict
  refine ae_of_all P ?_
  intro ζ h
  change firstCrossingTime W a ζ < ⊤ at h
  obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt h)
  have ht := firstCrossingTime_and_valueAtFirstCrossing W a ζ
  rw [ht.2.2.2 n hn.symm]
  exact ENNReal.rpow_le_rpow ((ht.1 n).mp hn.symm).2.1 hr

theorem A2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
  (A : ℝ) (hA : 1 < A),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  let τ := firstCrossingTime W (ENNReal.ofReal A)
  let H := valueAtFirstCrossing W (ENNReal.ofReal A)
  let Wlim := fun ζ => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
    (fun j => ω j ζ) x
  (∫⁻ ζ, H ζ ∂P) + (∫⁻ ζ in {η | τ η = ⊤}, Wlim ζ ∂P) = 1 ∧
    P {ζ | τ ζ < ⊤} ≤ 1 / ENNReal.ofReal A
) := by
  intro d p ν hν β e Ω m P hP ω hi hl x A hA W τ H L
  obtain ⟨f, hm, hf, hνf, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  let V := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β e
    (fun i => f i ζ) 0 n (Nat.zero_le n) x
  let a := ENNReal.ofReal A
  let σ := firstCrossingTime V a
  let U := fun ζ => normalizedPointToPlanePartitionFunctionLowerLimit p ν β e (fun i => f i ζ) x
  have hs := isStoppingTime_firstCrossingTime_normalizedPointToPlane p ν β e f hm x a
  have hlim := normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit p ν β e P f hm hf hνf x
  have hv : ∀ n, Measurable (V n) := fun n =>
    (pointToPlane_first_moment p ν β e P f hm hf hνf 0 n (Nat.zero_le _) x).1
  have h₀ (ζ) : V 0 ζ ≤ a := by
    dsimp only [V]
    rw [normalized_pointToPlane_eq, pointToPlanePartitionFunction_zero_duration]
    exact (ENNReal.one_lt_ofReal.mpr hA).le
  have hpass := passage_limit P V a ENNReal.ofReal_ne_top U hv h₀
    (hlim.2.2.2.mono fun _ hz => hz.2)
    (fun n => (disorderFiltration f hm).le n _ (hs.measurableSet_gt n))
    (A1 p ν β e P f hf hνf x A hA)
  have heq : ∀ᵐ ζ ∂P, τ ζ = σ ζ ∧ H ζ = valueAtFirstCrossing V a ζ ∧ L ζ = U ζ := by
    filter_upwards [he] with ζ hz
    have hw (n) : W n ζ = V n ζ := by simp only [W,V,hz]
    have ht : τ ζ = σ ζ := by simp only [τ,σ,firstCrossingTime,hittingAfter,hw,a]
    refine ⟨ht,?_,by simp only [L,U,hz]⟩
    have hh : firstCrossingTime W a ζ = firstCrossingTime V a ζ := ht
    change valueAtFirstCrossing W a ζ = _
    simp only [valueAtFirstCrossing,Set.indicator,Set.mem_ofPred_eq,stoppedValue,hh,hw]
    split_ifs <;> rfl
  have hid : (∫⁻ ζ, H ζ ∂P) + (∫⁻ ζ in {η | τ η = ⊤}, L ζ ∂P) = 1 := by
    refine Eq.trans (congrArg₂ (· + ·) (lintegral_congr_ae (heq.mono fun _ h => h.2.1)) ?_) hpass
    have hh : {η | τ η = ⊤} =ᵐ[P] {η | σ η = ⊤} := by
      filter_upwards [heq] with ζ h
      simp [h.1]
    rw [setLIntegral_congr hh]
    exact lintegral_congr_ae (ae_restrict_of_ae (heq.mono fun _ h => h.2.2))
  refine ⟨hid, ?_⟩
  have ha : 0 < a := zero_lt_one.trans (ENNReal.one_lt_ofReal.mpr hA)
  apply (ENNReal.le_div_iff_mul_le (Or.inl ha.ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm]
  have hmW (n) : AEMeasurable (W n) P := by
    apply (hv n).aemeasurable.congr
    filter_upwards [he] with ζ hζ
    simp only [W,V,hζ]
  have h := hit_le_mean P W a (StoppedMoments.Proofs.crossing_aemeasurable P W hmW a) 1 zero_le_one
  simp only [ENNReal.rpow_one] at h
  exact h.trans ((le_add_right le_rfl).trans hid.le)

end
end DirectedPolymer.Internal.FirstCrossings.Proofs
