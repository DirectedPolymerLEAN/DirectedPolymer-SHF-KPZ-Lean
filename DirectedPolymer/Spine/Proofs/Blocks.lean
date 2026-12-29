module

public import DirectedPolymer.RandomEnvironment.SpineBlock
public import DirectedPolymer.RandomEnvironment.SpineSites
public import DirectedPolymer.SizeBiasedPathDisorder
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import DirectedPolymer.Spine.Proofs.BlockFresh
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u v w
namespace DirectedPolymer.Internal.Spine.Proofs
public section

set_option maxHeartbeats 900000 in
theorem iIndepFun_and_identDistrib_spineBlock : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
  {ι : Type v} (r s : ι → ℕ)
  (hmr : ∀ i, m ≤ r i) (hrs : ∀ i, r i + s i ≤ N)
  (hdisj : Pairwise fun i j =>
    Disjoint (Set.Ioc (r i) (r i + s i)) (Set.Ioc (r j) (r j + s j))),
  let J := sizeBiasedPathDisorderMeasure p ν β hExp P ω m N hmN x
  let Z := fun (i : ι) (z : PathIncrements d (N - m) × Ω) =>
    spineBlock m N x z.1 (fun j => ω j z.2) (r i) (s i) (hmr i) (hrs i)
  iIndepFun Z J ∧ ∀ i,
    IdentDistrib (Z i)
      (fun z : PathIncrements d (s i) × Ω =>
        spineBlock 0 (s i) 0 z.1 (fun j => ω j z.2) 0 (s i)
          (Nat.zero_le _) (by omega))
      J (sizeBiasedPathDisorderMeasure p ν β hExp P ω 0 (s i) (Nat.zero_le _) 0)
) := by
  intro d Ω _ p ν _ β hExp P _ ω hIndep hLaw m N hmN x ι r s hmr hrs hdisj joint Z
  refine ⟨?_,fun i => freshBlock p ν β hExp P ω hIndep hLaw m N hmN x
    (r i) (s i) (hmr i) (hrs i)⟩
  let μ := Measure.pi (fun _ : Fin (N-m) => p.toMeasure)
  let T := pathTiltedDisorderMeasure ν β hExp P ω m N hmN x
  let b (i : ι) := steps (d := d) (hmr i) (hrs i)
  have ia : iIndepFun (fun (i : Fin (N-m)) (a : PathIncrements d (N-m)) => a i) μ :=
    iIndepFun_pi (μ := fun _ : Fin (N-m) => p.toMeasure)
      (X := fun _ => id) (fun _ => aemeasurable_id)
  have ib : iIndepFun b μ :=
    independentRows (fun i => (measurable_pi_apply i).aemeasurable) ia
      (fun i => stepIndex (hmr i) (hrs i)) (stepIndex_injective r s hmr hrs hdisj)
  have cond (a : PathIncrements d (N-m)) :
      iIndepFun (fun i η => Z i (a,η)) (T a) := by
    obtain ⟨_, it, lt⟩ := pathTiltedDisorderMeasure_spec ν β hExp P ω hIndep hLaw m N hmN x a
    let y (i : ι) := pathPosition m N x a ⟨r i, hmr i, by have := hrs i; omega⟩
    have layers := independentRows (fun j => (lt j).aemeasurable_fst) it
      (fun i => shiftedSite (s := s i) (r i) (y i)) (disjointSite_injective r s y hdisj)
    exact layers.comp (fun i => Prod.mk (b i a)) (fun _ => measurable_prodMk_left)
  let law (i : ι) (c : PathIncrements d (s i)) :=
    Measure.map (fun η => spineBlock 0 (s i) 0 c (fun j => ω j η)
      0 (s i) (Nat.zero_le _) (by omega))
      (pathTiltedDisorderMeasure ν β hExp P ω 0 (s i) (Nat.zero_le _) 0 c)
  refine independentMixture μ T joint (pathMixture p ν β hExp P ω m N hmN x)
    b ib Z cond law ?_
  intro i a A hA
  have eq := blockGivenPath ν β hExp P ω hIndep hLaw hmN x a (hmr i) (hrs i)
  exact (eq.measure_mem_eq hA).trans
    (Measure.map_apply_of_aemeasurable eq.aemeasurable_snd hA).symm
end
end DirectedPolymer.Internal.Spine.Proofs
