module
public import DirectedPolymer.StrongDisorderGap.Providers.Support.ResultA4
public import DirectedPolymer.StrongDisorderGap.Providers.Support.RestartLaw
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

/- Apply the logarithmic estimate at the canonical origin, then transport
the *same* positive duration to each start and each realization. The
strong-disorder implication may be vacuous, but the duration bound is not. -/

lemma restart_tail_of_exceedance (hExc :
    ∀ {d : ℕ+}
      (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
      (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
      (_hStrict : 1 < normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p),
      ∀ ρ : ℝ, 0 < ρ → ∀ U : ℝ, ∃ u : ℝ, 1 < u ∧ U ≤ u ∧
        ∀ (Ω : Type 0) [MeasurableSpace Ω]
          (P : Measure Ω) [IsProbabilityMeasure P]
          (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
          (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
          (m : ℕ) (x : LatticeSite d) (_hStrong : StrongDisorder p ν β hExp P ω x),
          ENNReal.ofReal (Real.rpow u (-1 - ρ)) ≤
            P {η | ENNReal.ofReal u < ⨆ L : ℕ,
              normalizedPointToPointPartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x}) : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (_hStrict : 1 < normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p),
  ∀ ρ : ℝ, 0 < ρ → ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, 1 < U₀ ∧
    ∀ u : ℝ, U₀ ≤ u → ∃ s : ℕ+, (s.val : ℝ) ≤ C * Real.log u ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω]
        (P : Measure Ω) [IsProbabilityMeasure P]
        (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
        (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
        (m : ℕ) (x : LatticeSite d) (_hStrong : StrongDisorder p ν β hExp P ω x),
        ENNReal.ofReal (Real.rpow u (-1 - ρ)) ≤
          P {η | ENNReal.ofReal u < normalizedPointToPlanePartitionFunction
            p ν β hExp (fun j => ω j η) m (m + s.val) (Nat.le_add_right m s.val) x}
) := by
  intro d p ν _ β h hStrict ρ hρ
  let Q := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
  let X := fun j (η : ℕ+ × LatticeSite d → ℝ) => η j
  obtain ⟨hlQ, hiQ⟩ := FreeEnergyAndL2.canonicalEnergyLaw d ν
  by_cases hS : StrongDisorder p ν β h Q X 0
  · have hTail : HasLogarithmicShortBlockTail p ν β h Q X := by
      apply A4 p ν β h Q X hiQ hlQ 0 0
      intro r hr U
      obtain ⟨v, hv, hU, hex⟩ := hExc p ν β h hStrict r hr U
      exact ⟨v, hv, hU, hex _ Q X hiQ hlQ 0 0 hS⟩
    obtain ⟨C, hC, U₀, hU₀, htime⟩ := hTail ρ hρ
    refine ⟨C, hC, U₀, hU₀, ?_⟩
    intro u hu
    obtain ⟨s, hs, hbound⟩ := htime u hu
    refine ⟨s, hs, ?_⟩
    intro Ω _ P _ ω hi hl m x _
    exact hbound.trans_eq
      ((restart_plane_time_law p ν β h P ω hi hl m s.val x).symm.measure_mem_eq
        (s := Set.Ioi (ENNReal.ofReal u)) measurableSet_Ioi)
  · refine ⟨1, zero_lt_one, Real.exp 1, Real.one_lt_exp_iff.mpr zero_lt_one, ?_⟩
    intro u hu
    refine ⟨1, ?_, ?_⟩
    · simpa only [PNat.val_ofNat, Nat.cast_one, one_mul, Real.log_exp] using
        Real.log_le_log (Real.exp_pos 1) hu
    · intro Ω _ P _ ω hi hl m x hStrong
      exact (hS ((disorderPhases_iff_canonical p ν β h P ω hi hl x).2.mp hStrong)).elim

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
