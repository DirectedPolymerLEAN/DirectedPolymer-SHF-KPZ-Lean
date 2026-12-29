module

public import DirectedPolymer.RandomEnvironment.SpineBlock
public import DirectedPolymer.RandomEnvironment.SpineSites
public import DirectedPolymer.SizeBiasedPathDisorder
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u v w
namespace DirectedPolymer.Internal.Spine.Proofs
public section

set_option maxHeartbeats 800000 in
/-- Regroup independent coordinates into disjoint, possibly unequal rows.
The index of a row may determine its type. -/
theorem independentRows {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [MeasurableSpace E] {α : Type*} [Countable α]
    {f : α → Ω → E} (hm : ∀ j, AEMeasurable (f j) P) (hi : iIndepFun f P)
    {ι : Type v} {κ : ι → Type w} (e : ∀ i, κ i → α)
    (he : Function.Injective (fun z : Sigma κ => e z.1 z.2)) :
    iIndepFun (fun i η j => f (e i j) η) P := by
  have := hi.isProbabilityMeasure
  let g (j : α) := (hm j).mk (f j)
  have mg (j : α) : Measurable (g j) := (hm j).measurable_mk
  have eg (j : α) : f j =ᵐ[P] g j := (hm j).ae_eq_mk
  have ig := (iIndepFun_congr eg).mp hi
  have same (i : ι) : (fun η j => f (e i j) η) =ᵐ[P] (fun η j => g (e i j) η) := by
    filter_upwards [ae_all_iff.mpr eg] with η hη
    exact funext fun j => hη (e i j)
  rw [iIndepFun_congr same]
  let X (i : ι) (j : κ i) := g (e i j)
  have mX (i : ι) (j : κ i) : Measurable (X i j) := mg _
  have hi' : iIndepFun (fun z : Sigma κ => X z.1 z.2) P := ig.precomp he
  have ir (i : ι) : iIndepFun (X i) P :=
    hi'.precomp (g := Sigma.mk i) (by intro x y h; cases h; rfl)
  have row (i : ι) : Measurable (fun η j => X i j η) := Measurable.of_eval (mX i)
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map row).2 ?_
  let c := MeasurableEquiv.piCurry (fun i (_ : κ i) => E)
  have heq : (fun η i j => X i j η) =
      c ∘ (fun η (z : Sigma κ) => X z.1 z.2 η) := rfl
  have mf : Measurable (fun η (z : Sigma κ) => X z.1 z.2 η) :=
    Measurable.of_eval fun z => mX z.1 z.2
  have hh := iIndepFun.map_fun_eq_infinitePi_map
    (X := fun z : Sigma κ => X z.1 z.2) (fun z => mX z.1 z.2) hi'
  rw [heq, ← Measure.map_map c.measurable mf, hh]
  refine (Measure.infinitePi_map_piCurry (fun i j => P.map (X i j))).trans ?_
  congr 1
  exact funext fun i => ((ir i).map_fun_eq_infinitePi_map (mX i)).symm

/-- After fixing a full path, disjoint samples are independent. If each
conditional distribution depends only on its own independent increment
vector, averaging over paths preserves their independence. -/
theorem independentMixture {Ω : Type u} [MeasurableSpace Ω]
    {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (μ : Measure α) (T : α → Measure Ω) (joint : Measure (α × Ω))
    (mix : ∀ E : Set (α × Ω), joint E = ∫⁻ a, T a (Prod.mk a ⁻¹' E) ∂μ)
    {ι : Type v} {β : ι → Type*} [∀ i, MeasurableSpace (β i)] [∀ i, Countable (β i)]
    [∀ i, MeasurableSingletonClass (β i)] (b : ∀ i, α → β i) (ib : iIndepFun b μ)
    {γ : ι → Type w} [∀ i, MeasurableSpace (γ i)] (Z : ∀ i, α × Ω → γ i)
    (ind : ∀ a, iIndepFun (fun i η => Z i (a, η)) (T a))
    (law : ∀ i, β i → Measure (γ i))
    (cond : ∀ i a (A : Set (γ i)), MeasurableSet A →
      T a ((fun η => Z i (a, η)) ⁻¹' A) = law i (b i a) A) :
    iIndepFun Z joint := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s E hE
  let f (i : ι) (z : β i) := law i z (E i)
  have mf (i : ι) : Measurable (f i) := measurable_of_countable _
  have point (i : ι) (hi : i ∈ s) :
      joint (Z i ⁻¹' E i) = ∫⁻ a, f i (b i a) ∂μ := by
    rw [mix]
    exact lintegral_congr fun a => cond i a _ (hE i hi)
  rw [mix, Finset.prod_congr rfl point]
  refine Eq.trans ?_ (lintegral_prod_eq_prod_lintegral_of_indepFun s
    (fun i a => f i (b i a)) (ib.comp f mf) (fun i => measurable_of_countable _))
  refine lintegral_congr fun a => ?_
  simp only [Set.preimage_iInter, ← Set.preimage_comp]
  refine (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (ind a) s hE).trans ?_
  exact Finset.prod_congr rfl fun i hi => cond i a _ (hE i hi)
end
end DirectedPolymer.Internal.Spine.Proofs
