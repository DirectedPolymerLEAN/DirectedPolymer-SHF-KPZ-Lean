module

public import DirectedPolymer.RandomEnvironment.SpineBlock
public import DirectedPolymer.RandomEnvironment.SpineSites
public import DirectedPolymer.SizeBiasedPathDisorder
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import DirectedPolymer.Spine.Proofs.BlockConditional
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u v w
namespace DirectedPolymer.Internal.Spine.Proofs
public section

variable {Ω : Type u} [MeasurableSpace Ω]
    {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    {δ : Type*} [MeasurableSpace δ] [Countable δ] [MeasurableSingletonClass δ]
    {γ : Type*} [MeasurableSpace γ]

theorem aeMixture {μ : Measure α} {T : α → Measure Ω} {joint : Measure (α × Ω)}
    (mix : ∀ E : Set (α × Ω), joint E = ∫⁻ a, T a (Prod.mk a ⁻¹' E) ∂μ)
    {f : α × Ω → γ} (hf : ∀ a, AEMeasurable (fun η => f (a,η)) (T a)) :
    AEMeasurable f joint := by
  let g (z : α × Ω) := (hf z.1).mk (fun η => f (z.1,η)) z.2
  refine ⟨g, measurable_from_prod_countable_right (fun a => (hf a).measurable_mk), ?_⟩
  apply ae_iff.mpr
  rw [mix]
  have h (a : α) : T a (Prod.mk a ⁻¹' {z | ¬ f z = g z}) = 0 :=
    ae_iff.mp (hf a).ae_eq_mk
  simp only [h, lintegral_zero]

theorem identDistribMixture {μ : Measure α} {T : α → Measure Ω} {joint : Measure (α × Ω)}
    (mix : ∀ E : Set (α × Ω), joint E = ∫⁻ a, T a (Prod.mk a ⁻¹' E) ∂μ)
    {ν : Measure δ} {U : δ → Measure Ω} {fresh : Measure (δ × Ω)}
    (mix' : ∀ E : Set (δ × Ω), fresh E = ∫⁻ b, U b (Prod.mk b ⁻¹' E) ∂ν)
    {b : α → δ} (hb : μ.map b = ν)
    {f : α × Ω → γ} {g : δ × Ω → γ}
    (cond : ∀ a, IdentDistrib (fun η => f (a,η)) (fun η => g (b a,η)) (T a) (U (b a)))
    (hg : ∀ c, AEMeasurable (fun η => g (c,η)) (U c)) :
    IdentDistrib f g joint fresh := by
  have mf : AEMeasurable f joint := aeMixture mix fun a => (cond a).aemeasurable_fst
  have mg : AEMeasurable g fresh := aeMixture mix' hg
  refine ⟨mf,mg,Measure.ext fun E hE => ?_⟩
  rw [Measure.map_apply_of_aemeasurable mf hE, Measure.map_apply_of_aemeasurable mg hE,
    mix, mix', ← hb, lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  exact lintegral_congr fun a => (cond a).measure_mem_eq hE

set_option maxHeartbeats 600000 in
theorem freshBlock {d : ℕ+} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun t : ℝ => Real.exp (β * t)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P] (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (r s : ℕ) (hmr : m ≤ r) (hrs : r+s ≤ N) :
    IdentDistrib
      (fun z : PathIncrements d (N-m) × Ω =>
        spineBlock m N x z.1 (fun j => ω j z.2) r s hmr hrs)
      (fun z : PathIncrements d s × Ω =>
        spineBlock 0 s 0 z.1 (fun j => ω j z.2) 0 s (Nat.zero_le _) (by omega))
      (sizeBiasedPathDisorderMeasure p ν β hExp P ω m N hmN x)
      (sizeBiasedPathDisorderMeasure p ν β hExp P ω 0 s (Nat.zero_le _) 0) := by
  apply identDistribMixture (pathMixture p ν β hExp P ω m N hmN x)
    (pathMixture p ν β hExp P ω 0 s (Nat.zero_le _) 0) (stepLaw p hmr hrs)
  · exact fun a => blockGivenPath ν β hExp P ω hi hl hmN x a hmr hrs
  · intro a
    exact (blockGivenPath ν β hExp P ω hi hl (Nat.zero_le s) 0 a (Nat.zero_le 0)
      (show 0+s ≤ s by omega)).aemeasurable_fst
end
end DirectedPolymer.Internal.Spine.Proofs
