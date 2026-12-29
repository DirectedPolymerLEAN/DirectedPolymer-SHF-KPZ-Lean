module
public import DirectedPolymer.PolynomialChaos.HasPolynomialChaos
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Integrable
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DirectedPolymer.PolynomialChaos.Providers.Support.Fubini
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology RealInnerProductSpace
universe uι uΩ uα uγ
namespace DirectedPolymer.Internal.PolynomialChaos.Proofs
public section

variable {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ξ ξ' : ι → Ω → ℝ}
  {ψ φ : Finset ι → ℝ} {X Y : Ω → ℝ}

theorem PC3_2 : (
∀ {ι : Type uι} [DecidableEq ι] {α : Type uα} {γ : Type uγ}
  (c : α → ℝ) (S : α → Finset ι) (b : γ → ℝ) (T : γ → Finset ι) (r : ι → ℝ)
  (hc : Summable (fun a => |c a| * ∏ i ∈ S a, Real.sqrt (1 + |r i|)))
  (hb : Summable (fun y => |b y| * ∏ i ∈ T y, Real.sqrt (1 + |r i|))),
  let ψ := fun A : Finset ι => ∑' a, if A ⊆ S a then c a else 0
  let φ := fun A : Finset ι => ∑' y, if A ⊆ T y then b y else 0
  let w := fun A => ψ A * φ A * ∏ i ∈ A, r i
  let U := fun z : α × γ => S z.1 ∩ T z.2
  let F := fun z : α × γ => c z.1 * b z.2 * ∏ i ∈ U z, (1 + r i)
  let G := fun (k : ℕ) (z : α × γ) =>
    c z.1 * b z.2 * ∑ A ∈ (U z).powersetCard k, ∏ i ∈ A, r i
  Summable F ∧ HasSum w (∑' z, F z) ∧
  ∀ k : ℕ, Summable (G k) ∧
    HasSum (fun A : Finset ι => if A.card = k then w A else 0) (∑' z, G k z)
) := by
  intro ι inst α γ c S b T r hc hb ψ φ w U F G
  let D := fun q : (α × γ) × Finset ι =>
    (if q.2 ⊆ S q.1.1 then c q.1.1 else 0) *
    (if q.2 ⊆ T q.1.2 then b q.1.2 else 0) * ∏ i ∈ q.2, r i
  have hd : Summable D := weighted_pairs hc hb
  have hcol (A : Finset ι) : HasSum (fun z => D (z,A)) (w A) := by
    have h1 := incl_sum (base_sum (fun _ => abs_nonneg _) hc) S A
    have h2 := incl_sum (base_sum (fun _ => abs_nonneg _) hb) T A
    exact (h1.hasSum.mul h2.hasSum (h1.norm.mul_norm h2.norm |>.of_norm)).mul_right _
  have he (z : α × γ) (A : Finset ι) :
      D (z,A) = if A ⊆ U z then c z.1 * b z.2 * ∏ i ∈ A, r i else 0 := by
    by_cases h1 : A ⊆ S z.1 <;> by_cases h2 : A ⊆ T z.2 <;>
      simp [D,U,Finset.subset_inter_iff,h1,h2]
  have ht (z) : HasSum (fun A => D (z,A)) (F z) := by
      have h : HasSum (fun A => D (z,A)) (∑ A ∈ (U z).powerset, D (z,A)) :=
        hasSum_sum_of_ne_finset_zero fun A hA => by simp [he,Finset.mem_powerset.mpr.mt hA]
      suffices F z = ∑ A ∈ (U z).powerset, D (z,A) by rw [this]; exact h
      unfold F
      rw [Finset.prod_one_add,Finset.mul_sum]
      exact Finset.sum_congr rfl fun A hA => by simp [he,Finset.mem_powerset.mp hA]
  obtain ⟨hF,hw⟩ := exchange hd ht hcol
  refine ⟨hF,hw,?_⟩
  · intro k
    let E := fun q : (α × γ) × Finset ι => if q.2.card = k then D q else 0
    have hk : Summable E := by
      refine hd.abs.of_norm_bounded fun q => ?_
      unfold E
      split <;> simp
    refine exchange hk (fun z => ?_) (fun A => ?_)
    · let s := (U z).powersetCard k
      have h : HasSum (fun A => E (z,A)) (∑ A ∈ s, E (z,A)) := by
        refine hasSum_sum_of_ne_finset_zero fun A hA => ?_
        simp only [s,Finset.mem_powersetCard] at hA
        by_cases ha : A.card = k
        · simp [E,he,ha,show ¬ A ⊆ U z from fun j => hA ⟨j,ha⟩]
        · simp [E,ha]
      suffices G k z = ∑ A ∈ s, E (z,A) by rw [this]; exact h
      unfold G
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      obtain ⟨ha,hb⟩ := Finset.mem_powersetCard.mp hA
      simp [E,he,ha,hb]
    · by_cases ha : A.card = k
      · simpa [E,ha] using hcol A
      · simp [E,ha]

end
end DirectedPolymer.Internal.PolynomialChaos.Proofs
