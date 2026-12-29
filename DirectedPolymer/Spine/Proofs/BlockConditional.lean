module

public import DirectedPolymer.RandomEnvironment.SpineBlock
public import DirectedPolymer.RandomEnvironment.SpineSites
public import DirectedPolymer.SizeBiasedPathDisorder
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import DirectedPolymer.Spine.Proofs.BlockGeometry
public import DirectedPolymer.Spine.Proofs.BlockLaw
public import DirectedPolymer.Spine.Proofs.SpineBase
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u v w
namespace DirectedPolymer.Internal.Spine.Proofs
public section

variable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] {m N r s : ℕ}

theorem pathMixture (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun t : ℝ => Real.exp (β * t)) ν)
    (P : Measure Ω) (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (E : Set (PathIncrements d (N - m) × Ω)) :
    sizeBiasedPathDisorderMeasure p ν β hExp P ω m N hmN x E =
      ∫⁻ a, pathTiltedDisorderMeasure ν β hExp P ω m N hmN x a (Prod.mk a ⁻¹' E)
        ∂Measure.pi (fun _ : Fin (N-m) => p.toMeasure) := by
  rw [sizeBiasedPathDisorderMeasure_apply_sum, lintegral_countable']
  refine tsum_congr fun a => ?_
  rw [Measure.pi_singleton, mul_comm]
  simp only [referencePathProbability, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

theorem stepLaw (p : PMF (LatticeSite d)) (hmr : m ≤ r) (hrs : r+s ≤ N) :
    Measure.map (steps (d := d) hmr hrs) (Measure.pi (fun _ : Fin (N-m) => p.toMeasure)) =
      Measure.pi (fun _ : Fin s => p.toMeasure) := by
  have he : Function.Injective (stepIndex hmr hrs) := by
    intro i j h
    have eq : r-m + i.val = r-m + j.val := congrArg Fin.val h
    exact Fin.ext (Nat.add_left_cancel eq)
  rw [← Measure.infinitePi_eq_pi, ← Measure.infinitePi_eq_pi]
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Fin (N-m) => p.toMeasure) he

theorem originBlock (a : PathIncrements d s) (ω : ℕ+ × LatticeSite d → ℝ) :
    spineBlock 0 s 0 a ω 0 s (Nat.zero_le _) (by omega) =
      (a, fun j : Fin s × LatticeSite d => ω (shiftedSite 0 0 j)) := by
  have e : pathPosition 0 s 0 a ⟨0,Nat.zero_le _,Nat.zero_le _⟩ = 0 := by
    simp [pathPosition]
  apply Prod.ext
  · funext j
    exact congrArg a (Fin.ext (Nat.zero_add _))
  · funext j
    change ω (shiftedSite 0 (pathPosition 0 s 0 a ⟨0,Nat.zero_le _,Nat.zero_le _⟩) j) = _
    rw [e]

set_option maxHeartbeats 700000 in
/-- The law of the translated field for a given path is the fresh law for
the restricted increment sequence. -/
theorem blockGivenPath (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun t : ℝ => Real.exp (β * t)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (hmN : m ≤ N) (x : LatticeSite d) (a : PathIncrements d (N-m))
    (hmr : m ≤ r) (hrs : r+s ≤ N) :
    let b := steps hmr hrs a
    IdentDistrib
      (fun η => spineBlock m N x a (fun j => ω j η) r s hmr hrs)
      (fun η => spineBlock 0 s 0 b (fun j => ω j η) 0 s (Nat.zero_le _) (by omega))
      (pathTiltedDisorderMeasure ν β hExp P ω m N hmN x a)
      (pathTiltedDisorderMeasure ν β hExp P ω 0 s (Nat.zero_le _) 0 b) := by
  intro b
  let y := pathPosition m N x a ⟨r,hmr,by omega⟩
  let T := pathTiltedDisorderMeasure ν β hExp P ω m N hmN x a
  let U := pathTiltedDisorderMeasure ν β hExp P ω 0 s (Nat.zero_le _) 0 b
  obtain ⟨_, iT, lT⟩ := pathTiltedDisorderMeasure_spec ν β hExp P ω hi hl m N hmN x a
  obtain ⟨_, iU, lU⟩ := pathTiltedDisorderMeasure_spec ν β hExp P ω hi hl 0 s (Nat.zero_le _) 0 b
  let f := shiftedSite (s := s) r y
  let g := shiftedSite (s := s) 0 (0 : LatticeSite d)
  have same (j : Fin s × LatticeSite d) : IdentDistrib (ω (f j)) (ω (g j)) T U := by
    have h := lT (f j)
    have k := lU (g j)
    have e : f j ∈ spineSites m N hmN x a ↔ g j ∈ spineSites 0 s (Nat.zero_le _) 0 b :=
      site_shift_iff x a hmN hmr hrs j
    simp only [e] at h
    exact h.trans k.symm
  have mt (j) := (same j).aemeasurable_fst
  have mu (j) := (same j).aemeasurable_snd
  have field : IdentDistrib (fun η j => ω (f j) η) (fun η j => ω (g j) η) T U := by
    refine ⟨aemeasurable_pi_iff.mpr mt, aemeasurable_pi_iff.mpr mu, ?_⟩
    have it : iIndepFun (fun j => ω (f j)) T := iT.precomp (shiftedSite_injective r y)
    have iu : iIndepFun (fun j => ω (g j)) U := iU.precomp (shiftedSite_injective 0 0)
    rw [it.map_fun_eq_infinitePi_map₀' mt, iu.map_fun_eq_infinitePi_map₀' mu]
    exact congrArg Measure.infinitePi (funext fun j => (same j).map_eq)
  simp_rw [originBlock]
  exact field.comp (measurable_const (a := b) |>.prodMk measurable_id)
end
end DirectedPolymer.Internal.Spine.Proofs
