module
public import DirectedPolymer.PolynomialChaos.HasPolynomialChaos
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.Integrable
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DirectedPolymer.PolynomialChaos.Providers.Support.ResultPC3_1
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

variable {α γ : Type*} [DecidableEq ι]

theorem weighted_pairs {c : α → ℝ} {b : γ → ℝ} {S : α → Finset ι} {T : γ → Finset ι}
    {r : ι → ℝ}
    (hc : Summable (fun a => |c a| * ∏ i ∈ S a, Real.sqrt (1 + |r i|)))
    (hb : Summable (fun y => |b y| * ∏ i ∈ T y, Real.sqrt (1 + |r i|))) :
    Summable (fun q : (α × γ) × Finset ι =>
      (if q.2 ⊆ S q.1.1 then c q.1.1 else 0) *
      (if q.2 ⊆ T q.1.2 then b q.1.2 else 0) * ∏ i ∈ q.2, r i) := by
  let U := fun z : α × γ => S z.1 ∩ T z.2
  let H := fun q : (α × γ) × Finset ι => if q.2 ⊆ U q.1 then
    |c q.1.1| * |b q.1.2| * ∏ i ∈ q.2, |r i| else 0
  have hn : 0 ≤ H := by
    intro q
    simp only [Pi.zero_apply,H]
    split <;> positivity
  have hh : Summable H := by
    refine (summable_prod_of_nonneg hn).mpr ⟨fun z => ?_,?_⟩
    · apply summable_of_ne_finset_zero (s := (U z).powerset)
      intro A hA
      simp [H,Finset.mem_powerset.mpr.mt hA]
    · have he := hc.mul_of_nonneg hb (fun a => mul_nonneg (abs_nonneg _)
        (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _))
        (fun a => mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _))
      refine he.of_norm_bounded fun z => ?_
      rw [Real.norm_of_nonneg (tsum_nonneg (fun A => hn (z,A))),
        tsum_eq_sum (s := (U z).powerset)]
      · let w := fun i => Real.sqrt (1 + |r i|)
        have hle (V) (hs : U z ⊆ V) : ∏ i ∈ U z, w i ≤ ∏ i ∈ V, w i :=
          Finset.prod_le_prod_of_subset_of_one_le₀ hs (fun _ _ => Real.sqrt_nonneg _)
            (fun _ _ _ => Real.one_le_sqrt.mpr (le_add_of_nonneg_right (abs_nonneg _)))
        have hw : 0 ≤ ∏ i ∈ U z, w i := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
        calc
          _ = |c z.1| * |b z.2| * ∏ i ∈ U z, (1 + |r i|) := by
            rw [Finset.prod_one_add (f := fun i => |r i|),Finset.mul_sum]
            exact Finset.sum_congr rfl fun A hA => by simp [H,Finset.mem_powerset.mp hA]
          _ = |c z.1| * (∏ i ∈ U z, w i) * (|b z.2| * ∏ i ∈ U z, w i) := by
            rw [mul_mul_mul_comm, ← sq, ← Finset.prod_pow]
            simp [w, Real.sq_sqrt (add_nonneg zero_le_one (abs_nonneg (_ : ℝ)))]
          _ ≤ _ := mul_le_mul
            (mul_le_mul_of_nonneg_left (hle _ Finset.inter_subset_left) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hle _ Finset.inter_subset_right) (abs_nonneg _))
            (mul_nonneg (abs_nonneg _) hw) (mul_nonneg (abs_nonneg _)
              (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _))
      · intro A hA
        simp [H,Finset.mem_powerset.mpr.mt hA]
  refine summable_abs_iff.mp (hh.congr fun q => ?_)
  by_cases h1 : q.2 ⊆ S q.1.1 <;> by_cases h2 : q.2 ⊆ T q.1.2 <;>
    simp [H,U,Finset.subset_inter_iff,h1,h2,abs_mul,Finset.abs_prod]

theorem exchange {f : α × γ → ℝ} (hf : Summable f) {b : α → ℝ} {c : γ → ℝ}
    (hb : ∀ a, HasSum (fun y => f (a,y)) (b a))
    (hc : ∀ y, HasSum (fun a => f (a,y)) (c y)) :
    Summable b ∧ HasSum c (∑' a, b a) := by
  have h := hf.hasSum.prod_fiberwise hb
  rw [h.tsum_eq]
  exact ⟨h.summable, ((Equiv.prodComm γ α).hasSum_iff.mpr hf.hasSum).prod_fiberwise hc⟩

end
end DirectedPolymer.Internal.PolynomialChaos.Proofs
