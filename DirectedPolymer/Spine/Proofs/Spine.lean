module

public import DirectedPolymer.Spine.Proofs.SpineBase
public import DirectedPolymer.RandomEnvironment.SpineEnvironment
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Process.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer.Internal.Spine.Proofs
public section

/-- A countable selection of independent real coordinates has the specified
product law. The coordinates need only be measurable up to null sets. -/
private theorem map_subfield {Ω : Type u} [MeasurableSpace Ω] {ι κ : Type}
    [Countable κ] {P : Measure Ω} {ω : ι → Ω → ℝ}
    (hind : iIndepFun ω P) {f : κ → ι} (hf : Function.Injective f)
    (ν : Measure ℝ) (hlaw : ∀ i, IdentDistrib (ω (f i)) id P ν) :
    P.map (fun η i => ω (f i) η) = Measure.infinitePi (fun _ : κ => ν) := by
  rw [(hind.precomp hf).map_fun_eq_infinitePi_map₀' (fun i => (hlaw i).aemeasurable_fst)]
  apply congrArg Measure.infinitePi
  funext i
  exact (hlaw i).map_eq.trans Measure.map_id

/-- Off the selected sites use the first sample. On the selected sites use the
second sample, at distinct time indices. Compare the resulting coordinate
fields by joining their two independent restrictions. -/
private theorem replace_field {Ω : Type u} [MeasurableSpace Ω] {ι : Type} [Countable ι]
    (P T : Measure Ω) [IsProbabilityMeasure T] (ω : ι → Ω → ℝ)
    (ν ν' : Measure ℝ) [IsProbabilityMeasure ν']
    (A : Set ι) (time : ι → ℕ+) (hinj : Set.InjOn time A)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (hi' : iIndepFun ω T)
    (hl' : ∀ j, IdentDistrib (ω j) id T (if j ∈ A then ν' else ν)) :
    IdentDistrib (fun z : Ω × (ℕ+ → ℝ) => fun j => if j ∈ A then z.2 (time j) else ω j z.1)
      (fun η j => ω j η) (P.prod (Measure.infinitePi (fun _ : ℕ+ => ν'))) T := by
  let F (η : Ω) (j : (Aᶜ : Set ι)) := ω j.val η
  let G (η : Ω) (j : A) := ω j.val η
  let H (ξ : ℕ+ → ℝ) (j : A) := ξ (time j.val)
  let K := Measure.infinitePi (fun _ : ℕ+ => ν')
  have hF : AEMeasurable F P := aemeasurable_pi_iff.mpr fun j => (hl j).aemeasurable_fst
  have hFT : AEMeasurable F T := aemeasurable_pi_iff.mpr fun j => (hl' j).aemeasurable_fst
  have hGT : AEMeasurable G T := aemeasurable_pi_iff.mpr fun j => (hl' j).aemeasurable_fst
  have hH : AEMeasurable H K :=
    (Measurable.of_eval fun j => measurable_pi_apply (time j.val)).aemeasurable
  have hsub : T.map F = P.map F := by
    have hFT' (j : (Aᶜ : Set ι)) : IdentDistrib (ω j.val) id T ν := by
      have hj : j.val ∉ A := j.property
      simpa [hj] using hl' j
    exact (map_subfield hi' (f := (Subtype.val : (Aᶜ : Set ι) → ι))
      Subtype.val_injective ν hFT').trans
        (map_subfield hi (f := (Subtype.val : (Aᶜ : Set ι) → ι))
          Subtype.val_injective ν (fun j => hl j)).symm
  have htime : T.map G = K.map H := by
    have hGT' (j : A) : IdentDistrib (ω j.val) id T ν' := by
      simpa [j.property] using hl' j
    have hj : Function.Injective (fun j : A => time j.val) :=
      fun j k h => Subtype.ext (hinj j.property k.property h)
    exact (map_subfield hi' (f := (Subtype.val : A → ι)) Subtype.val_injective ν' hGT').trans
      (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ+ => ν') hj).symm
  have hiFG : IndepFun F G T :=
    hi'.indepFun_set₀ disjoint_compl_left (fun j => (hl' j).aemeasurable_fst)
  have hpair : IdentDistrib (Prod.map F H) (fun η => (F η, G η)) (P.prod K) T := by
    refine ⟨hF.prodMap hH, hFT.prodMk hGT, ?_⟩
    rw [hiFG.map_prod_eq_prod_map_map hFT hGT, hsub, htime,
      Measure.map_prod_map_of_aemeasurable P K hF hH]
  let join (w : ((Aᶜ : Set ι) → ℝ) × (A → ℝ)) (j : ι) :=
    if hj : j ∈ A then w.2 ⟨j,hj⟩ else w.1 ⟨j,hj⟩
  have hjoin : Measurable join := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j ∈ A
    · simp only [join, dite_eq_left hj]
      exact (measurable_pi_apply (⟨j,hj⟩ : A)).comp measurable_snd
    · simp only [join, dite_eq_right hj]
      exact (measurable_pi_apply (⟨j,hj⟩ : (Aᶜ : Set ι))).comp measurable_fst
  have heq := hpair.comp hjoin
  have h1 : join ∘ Prod.map F H =
      fun z : Ω × (ℕ+ → ℝ) => fun j => if j ∈ A then z.2 (time j) else ω j z.1 := by
    funext z j
    by_cases hj : j ∈ A <;> simp [join, F, H, hj]
  have h2 : join ∘ (fun η => (F η, G η)) = fun η j => ω j η := by
    funext η j
    by_cases hj : j ∈ A <;> simp [join, F, G, hj]
  rw [h1,h2] at heq
  exact heq

/-- The time index is injective on the graph of any finite path. -/
private theorem spine_time_injective {d : ℕ+}
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d) (a : PathIncrements d (N - m)) :
    Set.InjOn Prod.fst (spineSites m N hmN x a : Set (ℕ+ × LatticeSite d)) := by
  intro j hj k hk h
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hk
  have ht : m + i.val + 1 = m + l.val + 1 := congrArg (fun n : ℕ+ => n.val) h
  have hil : i = l := Fin.ext (by omega)
  subst l
  rfl

private theorem spine_given_path {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d) (a : PathIncrements d (N - m)) :
    IdentDistrib (fun z : Ω × (ℕ+ → ℝ) =>
        spineEnvironment m N hmN x a (fun j => ω j z.1) z.2)
      (fun η j => ω j η) (P.prod (Measure.infinitePi (fun _ : ℕ+ => ν.tilted (fun r => β * r))))
      (pathTiltedDisorderMeasure ν β hExp P ω m N hmN x a) := by
  let ν' := ν.tilted (fun r => β * r)
  have hν' : IsProbabilityMeasure ν' := isProbabilityMeasure_tilted hExp
  let T := pathTiltedDisorderMeasure ν β hExp P ω m N hmN x a
  let A := (spineSites m N hmN x a : Set (ℕ+ × LatticeSite d))
  obtain ⟨hprob, hi, hl⟩ := pathTiltedDisorderMeasure_spec ν β hExp P ω hIndep hLaw m N hmN x a
  have hprobT : IsProbabilityMeasure T := hprob
  have hl' (j) : IdentDistrib (ω j) id T (@ite _ (j ∈ A) (Classical.propDecidable _) ν' ν) := by
    by_cases hj : j ∈ spineSites m N hmN x a <;> simpa [A, hj] using hl j
  have hreplace := replace_field P T ω ν ν' A Prod.fst
    (spine_time_injective m N hmN x a) hIndep hLaw hi hl'
  have heq : (fun z : Ω × (ℕ+ → ℝ) => fun j => @ite ℝ (j ∈ A) (Classical.propDecidable _) (z.2 j.1) (ω j z.1)) =
      fun z => spineEnvironment m N hmN x a (fun j => ω j z.1) z.2 := by
    funext z j
    by_cases hj : j ∈ spineSites m N hmN x a <;> simp [A, spineEnvironment, hj]
  rw [heq] at hreplace
  exact hreplace

/-- Measurability of the replacement map with its random input path. -/
private theorem spine_draw_aemeasurable {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hm : ∀ j, AEMeasurable (ω j) P)
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (μ : Measure (PathIncrements d (N - m))) (K : Measure (ℕ+ → ℝ)) :
    AEMeasurable (fun z : PathIncrements d (N - m) × Ω × (ℕ+ → ℝ) =>
        spineEnvironment m N hmN x z.1 (fun j => ω j z.2.1) z.2.2)
      (μ.prod (P.prod K)) := by
  apply aemeasurable_pi_iff.mpr
  intro j
  have hsel : MeasurableSet {a : PathIncrements d (N - m) | j ∈ spineSites m N hmN x a} :=
    (Set.to_countable _).measurableSet
  have horig : AEMeasurable
      (fun z : PathIncrements d (N - m) × Ω × (ℕ+ → ℝ) => ω j z.2.1) (μ.prod (P.prod K)) :=
    ((hm j).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  let g := fun z : PathIncrements d (N - m) × Ω × (ℕ+ → ℝ) => ω j z.2.1
  let F := fun z : PathIncrements d (N - m) × Ω × (ℕ+ → ℝ) =>
    if j ∈ spineSites m N hmN x z.1 then z.2.2 j.1 else horig.mk g z
  have hF : Measurable F := by
    unfold F
    apply Measurable.ite
    · exact measurable_fst hsel
    · exact (measurable_pi_apply j.1).comp (measurable_snd.comp measurable_snd)
    · exact horig.measurable_mk
  refine ⟨F, hF, ?_⟩
  filter_upwards [horig.ae_eq_mk] with z hz
  unfold spineEnvironment F
  exact congrArg (fun r => if j ∈ spineSites m N hmN x z.1 then z.2.2 j.1 else r) hz

/-- Mix the fixed-path identities over the countable reference walk law.
This gives the joint form of the finite-horizon construction of Junk and
Lacoin, arXiv:2502.04113v2, §3.3, with an arbitrary initial site and time. -/
private theorem spine_joint_identDistrib {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d) :
    let Q := (Measure.pi (fun _ : Fin (N - m) => p.toMeasure)).prod
      (P.prod (Measure.infinitePi (fun _ : ℕ+ => ν.tilted (fun r => β * r))))
    let Y := fun z : PathIncrements d (N - m) × Ω × (ℕ+ → ℝ) =>
      spineEnvironment m N hmN x z.1 (fun j => ω j z.2.1) z.2.2
    IdentDistrib (fun z => (z.1, Y z)) (fun z => (z.1, fun j => ω j z.2)) Q
      (sizeBiasedPathDisorderMeasure p ν β hExp P ω m N hmN x) := by
  intro Q Y
  have hν : IsProbabilityMeasure (ν.tilted (fun r => β * r)) := isProbabilityMeasure_tilted hExp
  have hm (j) := (hLaw j).aemeasurable_fst
  have hY : AEMeasurable Y Q := spine_draw_aemeasurable P ω hm m N hmN x _ _
  have hleft := (measurable_fst.aemeasurable.prodMk hY)
  let joint := sizeBiasedPathDisorderMeasure p ν β hExp P ω m N hmN x
  have hproj : Measure.map Prod.snd joint ≪ P := by
    rw [show Measure.map Prod.snd joint = _ from
      sizeBiasedPathDisorderMeasure_map_snd p ν β hExp P ω m N hmN x (fun j _ _ => hm j)]
    exact withDensity_absolutelyContinuous _ _
  have hfield : AEMeasurable (fun η j => ω j η) P := aemeasurable_pi_iff.mpr hm
  have hright : AEMeasurable (fun z => (z.1, fun j => ω j z.2)) joint :=
    measurable_fst.aemeasurable.prodMk ((hfield.mono_ac hproj).comp_measurable measurable_snd)
  refine ⟨hleft, hright, ?_⟩
  apply Measure.ext
  intro E hE
  rw [Measure.map_apply_of_aemeasurable hleft hE,
    Measure.map_apply_of_aemeasurable hright hE,
    sizeBiasedPathDisorderMeasure_apply_sum,
    Measure.prod_apply₀ (hleft.nullMeasurable hE), lintegral_countable']
  apply tsum_congr
  intro a
  rw [mul_comm, Measure.pi_singleton]
  simp only [referencePathProbability, PMF.toMeasure_apply_singleton, measurableSet_singleton]
  exact congrArg (fun r => referencePathProbability p a * r)
    ((spine_given_path ν β hExp P ω hIndep hLaw m N hmN x a).measure_mem_eq
      (measurable_prodMk_left (x := a) hE))

theorem sizeBiasedPathDisorderMeasure_spine_representation : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d),
  let Q := (Measure.pi (fun _ : Fin (N - m) => p.toMeasure)).prod
    (P.prod (Measure.infinitePi (fun _ : ℕ+ => ν.tilted (fun r => β * r))))
  let Y := fun z : PathIncrements d (N - m) × Ω × (ℕ+ → ℝ) =>
    spineEnvironment m N hmN x z.1 (fun j => ω j z.2.1) z.2.2
  Measure.map (fun z => (z.1, Y z)) Q =
    Measure.map (fun z => (z.1, fun j => ω j z.2))
      (sizeBiasedPathDisorderMeasure p ν β hExp P ω m N hmN x)
) := by
  intro d Ω _ p ν _ β hExp P _ ω hIndep hLaw m N hmN x
  exact (spine_joint_identDistrib p ν β hExp P ω hIndep hLaw m N hmN x).map_eq

/-- Integrating out the random walk gives the size-biased disorder field. -/
theorem sizeBiasedDisorderMeasure_spine_representation : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d),
  let Q := (Measure.pi (fun _ : Fin (N - m) => p.toMeasure)).prod
    (P.prod (Measure.infinitePi (fun _ : ℕ+ => ν.tilted (fun r => β * r))))
  let Y := fun z : PathIncrements d (N - m) × Ω × (ℕ+ → ℝ) =>
    spineEnvironment m N hmN x z.1 (fun j => ω j z.2.1) z.2.2
  Measure.map Y Q =
    Measure.map (fun η => fun j => ω j η)
      (sizeBiasedDisorderMeasure p ν β hExp P ω m N hmN x)
) := by
  intro d Ω _ p ν _ β hExp P _ ω hIndep hLaw m N hmN x Q Y
  have hpair := spine_joint_identDistrib p ν β hExp P ω hIndep hLaw m N hmN x
  have hproj := sizeBiasedPathDisorderMeasure_map_snd p ν β hExp P ω m N hmN x
    (fun j _ _ => (hLaw j).aemeasurable_fst)
  have hfield : AEMeasurable (fun η j => ω j η) P :=
    aemeasurable_pi_iff.mpr fun j => (hLaw j).aemeasurable_fst
  have hsecond : AEMeasurable (fun η j => ω j η) (Measure.map Prod.snd
      (sizeBiasedPathDisorderMeasure p ν β hExp P ω m N hmN x)) := by
    rw [hproj]
    exact hfield.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [← hproj, hsecond.map_map_of_aemeasurable measurable_snd.aemeasurable]
  exact (hpair.comp measurable_snd).map_eq

end
end DirectedPolymer.Internal.Spine.Proofs
