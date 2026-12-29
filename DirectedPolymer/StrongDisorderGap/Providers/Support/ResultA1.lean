module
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

/- Li, Sun, Wei and Zhang, Appendix A. The zero-duration mass and the
first moment at each time give bounds independent of the walk support. -/
theorem A1 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m L : ℕ) (x : LatticeSite d),
  let M := fun η => normalizedPointToPlanePartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x
  let Mpt := fun η => normalizedPointToPointPartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x
  AEMeasurable M P ∧ AEMeasurable Mpt P ∧
  1 ≤ (∫⁻ η, Mpt η ∂P) ∧ (∫⁻ η, Mpt η ∂P) ≤ (∫⁻ η, M η ∂P) ∧
  (∫⁻ η, M η ∂P) ≤ (L : ℝ≥0∞) + 1
) := by
  intro d Ω _ p ν _ β h P _ ω hi hl m L x M Mpt
  have hpt := restart_endpoint_law p ν β h P ω hi hl m L x
  have hpl := restart_plane_law p ν β h P ω hi hl m L x
  refine ⟨hpl.aemeasurable_fst, hpt.aemeasurable_fst, ?_, ?_, ?_⟩
  · calc
      1 = ∫⁻ _η, (1 : ℝ≥0∞) ∂P := by simp
      _ ≤ ∫⁻ η, Mpt η ∂P := by
        apply lintegral_mono
        intro η
        refine le_iSup_of_le (0 : Fin (L+1)) (le_iSup_of_le x ?_)
        simp only [Fin.val_zero, Nat.add_zero, normalized_pointToPoint_eq,
          pointToPointPartitionFunction_zero_duration, ite_true, le_refl]
  · apply lintegral_mono
    intro η
    exact iSup_le fun j => iSup_le fun y => le_iSup_of_le j (ENNReal.le_tsum y)
  · let Q := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
    let X := fun j (η : ℕ+ × LatticeSite d → ℝ) => η j
    obtain ⟨hlQ, hiQ⟩ := FreeEnergyAndL2.canonicalEnergyLaw d ν
    let Z (j : Fin (L + 1)) (η : ℕ+ × LatticeSite d → ℝ) :=
      normalizedPointToPlanePartitionFunction p ν β h η 0 (0 + j.val) (Nat.zero_le _) 0
    have hZ (j : Fin (L + 1)) : Measurable (Z j) ∧ (∫⁻ η, Z j η ∂Q) = 1 := by
      have hj := normalizedPointToPlanePartitionFunction_first_moment p ν β h Q X
        (fun i => measurable_pi_apply i) hiQ hlQ 0 (0 + j.val) (Nat.zero_le _) 0
      exact ⟨hj.1, hj.2.1⟩
    calc
      (∫⁻ η, M η ∂P) = ∫⁻ η, ⨆ j, Z j η ∂Q := hpl.lintegral_eq
      _ ≤ ∫⁻ η, ∑ j, Z j η ∂Q := lintegral_mono fun η =>
        iSup_le fun j => Finset.single_le_sum (f := fun i => Z i η)
          (fun _ _ => bot_le) (Finset.mem_univ j)
      _ = (L : ℝ≥0∞) + 1 := by
        rw [lintegral_finsetSum Finset.univ (f := Z) (fun j _ => (hZ j).1)]
        simp only [fun j => (hZ j).2, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
