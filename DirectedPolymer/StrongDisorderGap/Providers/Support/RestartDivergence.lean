module
public import DirectedPolymer.StrongDisorderGap.Providers.Support.RestartLaw
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

/- Li, Sun, Wei and Zhang, Appendix A. Finite expectation of the all-time
plane supremum would make the mean-one sequence converge to zero in mean.
Only the finite-horizon comparison on the canonical space is used. -/

lemma restart_divergence_of_comparison (hCompare :
    ∀ {d : ℕ+}
      (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
      (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
      (_hStrict : 1 < normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p),
      ∃ C : ℝ, 0 < C ∧
        ∀ (Ω : Type 0) [MeasurableSpace Ω]
          (P : Measure Ω) [IsProbabilityMeasure P]
          (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
          (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
          (m L : ℕ) (x : LatticeSite d),
          (∫⁻ η, normalizedPointToPlanePartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x ∂P) ≤
            ENNReal.ofReal C * (∫⁻ η, normalizedPointToPointPartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x ∂P)) : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d) (_hStrong : StrongDisorder p ν β hExp P ω x)
  (_hStrict : 1 < normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p),
  (∫⁻ η, (⨆ L : ℕ, normalizedPointToPointPartitionFunctionSupremum p ν β hExp (fun j => ω j η) m L x) ∂P) = ∞
) := by
  intro d Ω _ p ν _ β h P _ ω hi hl m x hStrong hStrict
  let Q := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
  let X := fun j (η : ℕ+ × LatticeSite d → ℝ) => η j
  obtain ⟨hlQ, hiQ⟩ := FreeEnergyAndL2.canonicalEnergyLaw d ν
  have hSQ : StrongDisorder p ν β h Q X 0 :=
    (disorderPhases_iff_canonical p ν β h P ω hi hl x).2.mp hStrong
  let M (L : ℕ) (η : ℕ+ × LatticeSite d → ℝ) :=
    normalizedPointToPlanePartitionFunctionSupremum p ν β h η 0 L 0
  let A (η : ℕ+ × LatticeSite d → ℝ) :=
    ⨆ L : ℕ, normalizedPointToPointPartitionFunctionSupremum p ν β h η 0 L 0
  have hm (L : ℕ) : Measurable (M L) := restart_plane_measurable p ν β h 0 L 0
  have hmono : Monotone M := by
    intro L N hLN η
    exact iSup_le fun j => le_iSup_of_le
      (⟨j.val, lt_of_lt_of_le j.isLt (Nat.succ_le_succ hLN)⟩ : Fin (N+1)) le_rfl
  refine (restart_all_endpoints_law p ν β h P ω hi hl m x).lintegral_eq.trans ?_
  change (∫⁻ η, A η ∂Q) = ∞
  by_contra hA
  obtain ⟨C, _, hC⟩ := hCompare p ν β h hStrict
  have hfin : (∫⁻ η, ⨆ L : ℕ, M L η ∂Q) ≠ ∞ := by
    rw [lintegral_iSup hm hmono]
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C)) hA)
    apply iSup_le
    intro L
    exact (hC _ Q X hiQ hlQ 0 L 0).trans
      (mul_le_mul' le_rfl (lintegral_mono fun η => le_iSup
        (fun n => normalizedPointToPointPartitionFunctionSupremum p ν β h η 0 n 0) L))
  let Z (n : ℕ) (η : ℕ+ × LatticeSite d → ℝ) :=
    normalizedPointToPlanePartitionFunction p ν β h η 0 n (Nat.zero_le _) 0
  have hZ (n : ℕ) : Measurable (Z n) ∧ (∫⁻ η, Z n η ∂Q) = 1 := by
    have hn := normalizedPointToPlanePartitionFunction_first_moment p ν β h Q X
      (fun i => measurable_pi_apply i) hiQ hlQ 0 n (Nat.zero_le _) 0
    exact ⟨hn.1, hn.2.1⟩
  have hbound (n : ℕ) : Z n ≤ᵐ[Q] fun η => ⨆ L : ℕ, M L η := by
    apply Eventually.of_forall
    intro η
    apply le_iSup_of_le n
    apply le_iSup_of_le (⟨n, Nat.lt_succ_self n⟩ : Fin (n+1))
    simp only [Z, Nat.zero_add, le_refl]
  have hlim := tendsto_lintegral_of_dominated_convergence (F := Z) (f := fun _ => 0)
    (fun η => ⨆ L : ℕ, M L η) (fun n => (hZ n).1) hbound hfin hSQ
  simp only [fun n => (hZ n).2, lintegral_zero] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
