module

public import DirectedPolymer.ReferenceWalkEstimates.Proofs.HeatKernelConvolution
public import DirectedPolymer.ReferenceWalkEstimates.Proofs.HeatKernelFiniteKernels
public import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic

/-! A nonnegative finite real kernel and its countably supported counterpart
have identical coefficients, convolution powers and total mass. The explicit
nonnegativity argument restricts this conversion to its mathematical domain. -/

open scoped BigOperators ENNReal Classical
namespace DirectedPolymer.ReferenceWalkEstimates
public section

namespace ConvolutionKernel
variable {G : Type*} [AddCommGroup G]
noncomputable section

@[expose] def ofFiniteKernel (f : FiniteKernel G) (_hf : ∀ x, 0 ≤ f.coeff x) :
    ConvolutionKernel G := ofFunction (fun x => ENNReal.ofReal (f.coeff x))

omit [AddCommGroup G] in
@[simp] theorem coeff_ofFiniteKernel (f : FiniteKernel G) (hf : ∀ x, 0 ≤ f.coeff x) (x : G) :
    (ofFiniteKernel f hf).coeff x = ENNReal.ofReal (f.coeff x) := rfl

omit [AddCommGroup G] in
@[simp] theorem ofFiniteKernel_single (a : G) (b : ℝ) (hb : 0 ≤ b) :
    ofFiniteKernel (AddMonoidAlgebra.single a b) (finiteKernel_single_nonneg a hb) =
      single a (ENNReal.ofReal b) := by
  ext z
  simp only [coeff_ofFiniteKernel, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    coeff_single]
  by_cases h : z = a
  · subst z
    simp only [ite_true]
  · simp only [h, Ne.symm h, ite_false, ENNReal.ofReal_zero]

@[simp] theorem ofFiniteKernel_one :
    ofFiniteKernel (1 : FiniteKernel G) finiteKernel_one_nonneg = 1 := by
  change ofFiniteKernel (AddMonoidAlgebra.single 0 1) _ = 1
  rw [ofFiniteKernel_single 0 1 zero_le_one, ENNReal.ofReal_one, single_zero_one]

@[simp] theorem ofFiniteKernel_add (f g : FiniteKernel G)
    (hf : ∀ x, 0 ≤ f.coeff x) (hg : ∀ x, 0 ≤ g.coeff x) :
    ofFiniteKernel (f + g) (finiteKernel_add_nonneg f g hf hg) =
      ofFiniteKernel f hf + ofFiniteKernel g hg := by
  ext z
  simp only [coeff_ofFiniteKernel, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_add, ENNReal.ofReal_add (hf z) (hg z)]

@[simp] theorem ofFiniteKernel_smul (a : ℝ) (ha : 0 ≤ a) (f : FiniteKernel G)
    (hf : ∀ x, 0 ≤ f.coeff x) :
    ofFiniteKernel (a • f) (finiteKernel_smul_nonneg a ha f hf) =
      single 0 (ENNReal.ofReal a) * ofFiniteKernel f hf := by
  ext z
  simp only [coeff_ofFiniteKernel, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    smul_eq_mul, ENNReal.ofReal_mul ha, single_mul_coeff, sub_zero]

@[simp] theorem ofFiniteKernel_mul (f g : FiniteKernel G)
    (hf : ∀ x, 0 ≤ f.coeff x) (hg : ∀ x, 0 ≤ g.coeff x) :
    ofFiniteKernel (f * g) (finiteKernel_mul_nonneg f g hf hg) =
      ofFiniteKernel f hf * ofFiniteKernel g hg := by
  ext z
  rw [mul_comm (ofFiniteKernel f hf)]
  simp only [coeff_ofFiniteKernel, coeff_mul]
  rw [AddMonoidAlgebra.coeff_mul_apply_right]
  simp only [Finsupp.sum, ← sub_eq_add_neg]
  change ENNReal.ofReal (∑ y ∈ g.coeff.support, f.coeff (z - y) * g.coeff y) = _
  rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => mul_nonneg (hf _) (hg y))]
  simp_rw [ENNReal.ofReal_mul (hf _)]
  have hs : (∑' y, ENNReal.ofReal (g.coeff y) * ENNReal.ofReal (f.coeff (z - y))) =
      ∑ y ∈ g.coeff.support, ENNReal.ofReal (g.coeff y) * ENNReal.ofReal (f.coeff (z - y)) := by
    apply tsum_eq_sum
    intro y hy
    simp only [Finsupp.notMem_support_iff.mp hy, ENNReal.ofReal_zero, zero_mul]
  rw [hs]
  exact Finset.sum_congr rfl fun y _ => mul_comm _ _

@[simp] theorem ofFiniteKernel_pow (f : FiniteKernel G)
    (hf : ∀ x, 0 ≤ f.coeff x) (n : ℕ) :
    ofFiniteKernel (f ^ n) (finiteKernel_pow_nonneg f hf n) = ofFiniteKernel f hf ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using (ofFiniteKernel_one (G := G))
  | succ n ih =>
    simpa only [pow_succ, ofFiniteKernel_mul, ih] using
      ofFiniteKernel_mul (f ^ n) f (finiteKernel_pow_nonneg f hf n) hf

@[simp] theorem mass_ofFiniteKernel (f : FiniteKernel G) (hf : ∀ x, 0 ≤ f.coeff x) :
    mass (ofFiniteKernel f hf) = ENNReal.ofReal (kernelMass f) := by
  rw [kernelMass_eq_sum]
  change (∑' x, ENNReal.ofReal (f.coeff x)) =
    ENNReal.ofReal (∑ x ∈ f.coeff.support, f.coeff x)
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => hf x)]
  apply tsum_eq_sum
  intro x hx
  simp only [Finsupp.notMem_support_iff.mp hx, ENNReal.ofReal_zero]

omit [AddCommGroup G] in
theorem ofFiniteKernel_coeff_le (f : FiniteKernel G) (hf : ∀ x, 0 ≤ f.coeff x)
    (M : ℝ) (h : ∀ x, f.coeff x ≤ M) (x : G) :
    (ofFiniteKernel f hf).coeff x ≤ ENNReal.ofReal M :=
  ENNReal.ofReal_le_ofReal (h x)

@[simp] theorem ofFiniteKernel_prod {ι : Type*} (s : Finset ι) (f : ι → FiniteKernel G)
    (hf : ∀ i x, 0 ≤ (f i).coeff x) :
    ofFiniteKernel (∏ i ∈ s, f i) (finiteKernel_prod_nonneg s f (fun i _ => hf i)) =
      ∏ i ∈ s, ofFiniteKernel (f i) (hf i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, ofFiniteKernel_one]
  | @insert i s hi ih =>
    have hp := finiteKernel_prod_nonneg s f (fun j _ => hf j)
    have hm := ofFiniteKernel_mul (f i) (∏ j ∈ s, f j) (hf i) hp
    simpa only [Finset.prod_insert hi] using
      hm.trans (congrArg (fun g => ofFiniteKernel (f i) (hf i) * g) ih)

end
end ConvolutionKernel
end
end DirectedPolymer.ReferenceWalkEstimates
