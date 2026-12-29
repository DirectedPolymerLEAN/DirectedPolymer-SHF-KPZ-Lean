module

public import DirectedPolymer.FreeEnergy.Proofs.ExpectedLogBounds
public import DirectedPolymer.FreeEnergy.Proofs.Concentration.FinitePaths
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology

namespace DirectedPolymer.Internal.FreeEnergy
@[expose] public section

/-- The standard product disorder used by the finite-path concentration theorem. -/
noncomputable abbrev concentrationEnvironmentLaw {d : ℕ+} (ν : Measure ℝ) :
    Measure (ℕ → LatticeSite d → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => Measure.infinitePi (fun _ : LatticeSite d => ν))

/-- Restrict the product environment to the positive times used by the polymer. -/
def concentrationCoordinates {d : ℕ+} (j : ℕ+ × LatticeSite d)
    (η : ℕ → LatticeSite d → ℝ) : ℝ := η j.1.val j.2

@[fun_prop] theorem concentrationCoordinates_measurable {d : ℕ+}
    (j : ℕ+ × LatticeSite d) : Measurable (concentrationCoordinates j) := by
  unfold concentrationCoordinates
  fun_prop

theorem concentrationCoordinates_law {d : ℕ+} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (j : ℕ+ × LatticeSite d) :
    IdentDistrib (concentrationCoordinates j) id (concentrationEnvironmentLaw ν) ν := by
  refine ⟨by fun_prop, measurable_id.aemeasurable, ?_⟩
  rw [Measure.map_id]
  change Measure.map ((fun f : LatticeSite d → ℝ => f j.2) ∘
    (fun f : ℕ → LatticeSite d → ℝ => f j.1.val)) (concentrationEnvironmentLaw ν) = ν
  rw [← Measure.map_map (by fun_prop) (by fun_prop), Measure.infinitePi_map_eval,
    Measure.infinitePi_map_eval]

theorem concentrationCoordinates_independent {d : ℕ+} (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    iIndepFun (concentrationCoordinates (d := d)) (concentrationEnvironmentLaw ν) := by
  have h := iIndepFun_uncurry_infinitePi' (fun (_ : ℕ) (_ : LatticeSite d) => ν)
    (X := fun (_ : ℕ) (_ : LatticeSite d) (r : ℝ) => r) (fun _ _ => measurable_id)
  have hi : Function.Injective (fun j : ℕ+ × LatticeSite d => ((j.1 : ℕ), j.2)) := by
    intro i j hij
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun z : ℕ × LatticeSite d => z.1) hij
    · exact congrArg (fun z : ℕ × LatticeSite d => z.2) hij
  change iIndepFun (fun j : ℕ+ × LatticeSite d =>
    fun η : ℕ → LatticeSite d → ℝ => η j.1.val j.2) (concentrationEnvironmentLaw ν)
  exact h.precomp hi

/-- Any IID field with the approved common law has the same positive-time joint law. -/
theorem identDistrib_concentration_field {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (hIndep : iIndepFun ω P) :
    IdentDistrib (fun η j => ω j η) (fun η j => concentrationCoordinates j η)
      P (concentrationEnvironmentLaw ν) := by
  have hM : AEMeasurable (fun η j => ω j η) P :=
    aemeasurable_pi_iff.mpr (fun j => (hLaw j).aemeasurable_fst)
  have hC : Measurable (fun η j => concentrationCoordinates (d := d) j η) := by fun_prop
  refine ⟨hM, hC.aemeasurable, ?_⟩
  have h1 := hIndep.map_fun_eq_infinitePi_map₀' (fun j => (hLaw j).aemeasurable_fst)
  have h2 := (concentrationCoordinates_independent (d := d) ν).map_fun_eq_infinitePi_map
    (fun j => by fun_prop)
  have hω (j : ℕ+ × LatticeSite d) : P.map (ω j) = ν :=
    (hLaw j).map_eq.trans (Measure.map_id)
  have hη (j : ℕ+ × LatticeSite d) : (concentrationEnvironmentLaw ν).map
      (concentrationCoordinates j) = ν :=
    (concentrationCoordinates_law ν j).map_eq.trans (Measure.map_id)
  simp_rw [hω] at h1
  simp_rw [hη] at h2
  exact h1.trans h2.symm

/-- Equal distributions transfer a centered exponential moment estimate, including integrability. -/
theorem centered_mgf_of_identDistrib {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) (Q : Measure Ξ) (F : Ω → ℝ) (G : Ξ → ℝ)
    (h : IdentDistrib F G P Q) (t M : ℝ)
    (hG : Integrable (fun η => Real.exp (t * (G η - ∫ ξ, G ξ ∂Q))) Q)
    (hbound : (∫ η, Real.exp (t * (G η - ∫ ξ, G ξ ∂Q)) ∂Q) ≤ M) :
    Integrable (fun η => Real.exp (t * (F η - ∫ ξ, F ξ ∂P))) P ∧
    (∫ η, Real.exp (t * (F η - ∫ ξ, F ξ ∂P)) ∂P) ≤ M := by
  have hd := h.comp (u := fun z : ℝ => Real.exp (t * (z - ∫ ξ, G ξ ∂Q))) (by fun_prop)
  rw [h.integral_eq]
  exact ⟨hd.integrable_iff.mpr hG, hd.integral_eq.trans_le hbound⟩

end
end DirectedPolymer.Internal.FreeEnergy
