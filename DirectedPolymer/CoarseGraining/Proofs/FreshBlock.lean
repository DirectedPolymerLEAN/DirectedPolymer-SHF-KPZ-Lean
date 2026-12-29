module

public import DirectedPolymer.CoarseGraining.Proofs.Cells
public import DirectedPolymer.Frozen.FiniteVolumeIdentities.PointToPointPartitionFunctionConcatenation
public import DirectedPolymer.Frozen.DisorderPhases.NormalizedPartitionFunctionsEnvironmentShift
public import DirectedPolymer.Frozen.DisorderPhases.EnvironmentShiftPreservesIidLaw
public import Mathlib.Probability.Independence.InfinitePi

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.CoarseGraining.Proofs
public section

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- Integrate the independent future field for a fixed realization of the past. -/
theorem fresh_block (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) (T : Ω → Ω)
    (hX : Measurable X) (hT : Measurable T) (hi : IndepFun X T P) (ht : P.map T = P)
    (f : E × Ω → ℝ≥0∞) (hf : Measurable f)
    (F : E → ℝ≥0∞) (hF : Measurable F) (q : ℝ≥0∞)
    (hb : ∀ b, (∫⁻ η, f (b, η) ∂P) ≤ F b * q) :
    (∫⁻ η, f (X η, T η) ∂P) ≤ (∫⁻ η, F (X η) ∂P) * q := by
  have he := IndepFun.map_prod_eq_prod_map_map hX.aemeasurable hT.aemeasurable hi
  rw [ht] at he
  calc
    _ = ∫⁻ z, f z ∂(P.map X).prod P := by
      rw [← he]
      exact (lintegral_map hf (hX.prodMk hT)).symm
    _ = ∫⁻ b, ∫⁻ η, f (b, η) ∂P ∂P.map X := lintegral_prod f hf.aemeasurable
    _ ≤ ∫⁻ b, F b * q ∂P.map X := lintegral_mono hb
    _ = _ := by rw [lintegral_mul_const _ hF, lintegral_map hF hX]

variable {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)

/-- All endpoints at time m are determined by the past. The shifted field starts at m+1. -/
theorem past_endpoints_future_field (m : ℕ) (x : LatticeSite d) :
    let P := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
    let X := fun η y => normalizedPointToPointPartitionFunction p ν β hExp η
      0 m (Nat.zero_le _) x y
    let T := environmentShift m (0 : LatticeSite d)
    Measurable X ∧ Measurable T ∧ IndepFun X T P ∧ P.map T = P := by
  intro P X T
  let ω := fun j (η : (ℕ+ × LatticeSite d) → ℝ) => η j
  have hm : ∀ j, Measurable (ω j) := fun j => measurable_pi_apply j
  have hi : iIndepFun ω P := iIndepFun_infinitePi (P := fun _ : ℕ+ × LatticeSite d => ν)
    (X := fun _ (r : ℝ) => r) (fun _ => measurable_id)
  have hl : ∀ j, IdentDistrib (ω j) id P ν := fun j =>
    ⟨(hm j).aemeasurable, measurable_id.aemeasurable,
      (Measure.infinitePi_map_eval (fun _ : ℕ+ × LatticeSite d => ν) j).trans Measure.map_id.symm⟩
  have hs := environmentShift_preserves_iid_law ν P ω hm hi hl m 0
  have hX : Measurable[(disorderFiltration ω hm) m] X := (@measurable_pi_iff _ _ _ ((disorderFiltration ω hm) m) _ X).mpr
    (partitionFunctions_measurable_past p ν β hExp ω hm 0 m (Nat.zero_le _) x).1
  let G := ⨆ (j : ℕ+ × LatticeSite d) (_ : m < j.1.val),
      MeasurableSpace.comap (ω j) (borel ℝ)
  let : MeasurableSpace ((ℕ+ × LatticeSite d) → ℝ) := MeasurableSpace.pi
  have hT : Measurable[G] T := by
    refine (@measurable_pi_iff _ _ _ G _ T).mpr ?_
    intro j
    let a : ℕ+ × LatticeSite d :=
      (⟨m + j.1.val, lt_of_lt_of_le j.1.property (Nat.le_add_left _ _)⟩, 0 + j.2)
    have ha : m < a.1.val := Nat.lt_add_of_pos_right j.1.property
    exact Measurable.of_comap_le (le_iSup_of_le a (le_iSup_of_le ha le_rfl))
  exact ⟨hX.mono ((disorderFiltration ω hm).le m) le_rfl, measurable_pi_iff.mpr hs.1,
    indep_of_indep_of_le (DisorderPhases.past_future_independent P ω hm hi m)
      hX.comap_le hT.comap_le, hs.2.2.2.map_eq.trans Measure.map_id⟩

theorem split_at_block (m n : ℕ) (x y : LatticeSite d) (η : ℕ+ × LatticeSite d → ℝ) :
    normalizedPointToPointPartitionFunction p ν β hExp η 0 (m+n) (Nat.zero_le _) x y =
      ∑' z, normalizedPointToPointPartitionFunction p ν β hExp η 0 m (Nat.zero_le _) x z *
        normalizedPointToPointPartitionFunction p ν β hExp (environmentShift m 0 η)
          0 n (Nat.zero_le _) z y := by
  rw [normalized_pointToPoint_eq, pointToPointPartitionFunction_concatenation p _
    0 m (m+n) (Nat.zero_le _) (Nat.le_add_right _ _)]
  apply tsum_congr
  intro z
  have he := (normalizedPartitionFunctions_environmentShift p ν β hExp η m 0
    0 n (Nat.zero_le _) z y).1
  simp only [Nat.add_zero, zero_add] at he
  rw [he, normalized_pointToPoint_eq, normalized_pointToPoint_eq]

end
end DirectedPolymer.Internal.CoarseGraining.Proofs
