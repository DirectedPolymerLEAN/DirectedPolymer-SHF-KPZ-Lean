module
public import DirectedPolymer.FirstCrossings.Providers.Support.ResultA2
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

theorem A3 : (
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
  let H := valueAtFirstCrossing W (ENNReal.ofReal A)
  (StrongDisorder p ν β hExp P ω x ↔ (∫⁻ ζ, H ζ ∂P) = 1) ∧
    (WeakDisorder p ν β hExp P ω x ↔ (∫⁻ ζ, H ζ ∂P) < 1)
) := by
  intro d p ν hν β e Ω m P hP ω hi hl x A hA W H
  let τ := firstCrossingTime W (ENNReal.ofReal A)
  let S := {ζ | τ ζ = ⊤}
  let L := fun ζ => normalizedPointToPlanePartitionFunctionLowerLimit p ν β e
    (fun i => ω i ζ) x
  obtain ⟨hid,hb⟩ := A2 p ν β e P ω hi hl x A hA
  change (∫⁻ ζ, H ζ ∂P) + (∫⁻ ζ in S, L ζ ∂P) = 1 at hid
  have hp : P S ≠ 0 := by
    intro hn
    have hhit : ∀ᵐ ζ ∂P, τ ζ < ⊤ := by
      rw [ae_iff]
      simpa only [not_lt,top_le_iff] using hn
    have hfull : {ζ | τ ζ < ⊤} =ᵐ[P] Set.univ := by
      filter_upwards [hhit] with ζ hz
      simp [hz]
    have ha := ENNReal.one_lt_ofReal.mpr hA
    change P {ζ | τ ζ < ⊤} ≤ 1 / ENNReal.ofReal A at hb
    rw [measure_congr hfull, measure_univ, ENNReal.le_div_iff_mul_le
      (Or.inl (zero_lt_one.trans ha).ne') (Or.inl ENNReal.ofReal_ne_top),one_mul] at hb
    exact ha.not_ge hb
  obtain ⟨f, hm, hf, hνf, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  have hlm : AEMeasurable L P := by
    apply (normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit
      p ν β e P f hm hf hνf x).1.aemeasurable.congr
    filter_upwards [he] with ζ hz
    simp only [L,hz]
  have hw : WeakDisorder p ν β e P ω x → (∫⁻ ζ, H ζ ∂P) < 1 := by
    intro h
    have heL : ∀ᵐ ζ ∂P, 0 < L ζ := by
      filter_upwards [h] with ζ hz
      obtain ⟨r,hr,ht⟩ := hz
      exact (ENNReal.ofReal_pos.mpr hr).trans_eq ht.liminf_eq.symm
    have hpos : 0 < ∫⁻ ζ in S, L ζ ∂P := by
      refine pos_of_ne_zero fun h0 => ?_
      have h0' := (lintegral_eq_zero_iff' hlm.restrict).mp h0
      have hfalse : ∀ᵐ _ ∂P.restrict S, False := by
        filter_upwards [h0',ae_restrict_of_ae heL] with ζ hz hζ
        exact hζ.ne' hz
      rw [ae_iff] at hfalse
      exact hp (by simpa using hfalse)
    exact lt_of_le_of_ne ((le_add_right le_rfl).trans hid.le) fun heq => by
      rw [heq] at hid
      exact (ENNReal.lt_add_right ENNReal.one_ne_top hpos.ne').ne hid.symm
  have hs : StrongDisorder p ν β e P ω x → (∫⁻ ζ, H ζ ∂P) = 1 := by
    intro h
    have hz : L =ᵐ[P] 0 := h.mono fun _ hζ => hζ.liminf_eq
    rwa [(lintegral_eq_zero_iff' hlm.restrict).mpr (ae_restrict_of_ae hz), add_zero] at hid
  have hd := CriticalInverseTemperature.weak_iff_not_strong p ν β e P ω hi hl x
  exact ⟨⟨hs,fun h => Classical.byContradiction fun hn => (hw (hd.mpr hn)).ne h⟩,
    hw,fun h => hd.mpr fun hz => h.ne (hs hz)⟩

end
end DirectedPolymer.Internal.FirstCrossings.Proofs
