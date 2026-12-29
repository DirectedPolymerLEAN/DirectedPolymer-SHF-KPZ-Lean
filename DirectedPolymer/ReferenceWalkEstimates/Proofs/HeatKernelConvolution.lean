module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.InjSurj
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Tactic

/-! Nonnegative, possibly countably supported kernels with additive convolution.
All sums take values in the extended nonnegative reals, so rearrangements do
not need a separate summability assumption. -/

open scoped BigOperators ENNReal Classical
namespace DirectedPolymer.ReferenceWalkEstimates
public section

@[ext] structure ConvolutionKernel (G : Type*) where
  coeff : G → ℝ≥0∞

namespace ConvolutionKernel
variable {G : Type*}

@[expose] def ofFunction (f : G → ℝ≥0∞) : ConvolutionKernel G := ⟨f⟩
@[simp] theorem coeff_ofFunction (f : G → ℝ≥0∞) (z : G) :
    (ofFunction f).coeff z = f z := rfl

instance : Zero (ConvolutionKernel G) := ⟨⟨fun _ => 0⟩⟩
instance : Add (ConvolutionKernel G) := ⟨fun f g => ⟨fun z => f.coeff z + g.coeff z⟩⟩
instance : SMul ℕ (ConvolutionKernel G) := ⟨fun n f => ⟨fun z => n • f.coeff z⟩⟩
noncomputable instance : AddCommMonoid (ConvolutionKernel G) :=
  Function.Injective.addCommMonoid coeff (fun f g h => ConvolutionKernel.ext h)
    rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : PartialOrder (ConvolutionKernel G) :=
  PartialOrder.lift coeff (fun f g h => ConvolutionKernel.ext h)

@[simp] theorem coeff_zero (z : G) : (0 : ConvolutionKernel G).coeff z = 0 := rfl
@[simp] theorem coeff_add (f g : ConvolutionKernel G) (z : G) :
    (f + g).coeff z = f.coeff z + g.coeff z := rfl
@[simp] theorem coeff_nsmul (n : ℕ) (f : ConvolutionKernel G) (z : G) :
    (n • f).coeff z = n • f.coeff z := rfl

theorem le_def {f g : ConvolutionKernel G} : f ≤ g ↔ ∀ z, f.coeff z ≤ g.coeff z := Iff.rfl

variable [AddCommGroup G]
noncomputable section

instance : One (ConvolutionKernel G) := ⟨⟨fun z => if z = 0 then 1 else 0⟩⟩
instance : Mul (ConvolutionKernel G) :=
  ⟨fun f g => ⟨fun z => ∑' x, f.coeff x * g.coeff (z - x)⟩⟩

@[simp] theorem coeff_one (z : G) :
    (1 : ConvolutionKernel G).coeff z = if z = 0 then 1 else 0 := rfl
@[simp] theorem coeff_mul (f g : ConvolutionKernel G) (z : G) :
    (f * g).coeff z = ∑' x, f.coeff x * g.coeff (z - x) := rfl

theorem mul_comm_aux (f g : ConvolutionKernel G) : f * g = g * f := by
  ext z
  change (∑' x, f.coeff x * g.coeff (z - x)) =
    ∑' y, g.coeff y * f.coeff (z - y)
  rw [← (Equiv.subLeft z).tsum_eq]
  simp only [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

theorem mul_assoc_aux (f g h : ConvolutionKernel G) : (f * g) * h = f * (g * h) := by
  ext z
  simp only [coeff_mul, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro y
  simp only [mul_assoc, ENNReal.tsum_mul_left]
  congr 1
  rw [← (Equiv.addRight y).tsum_eq]
  change (∑' x, g.coeff (x + y - y) * h.coeff (z - (x + y))) =
    ∑' x, g.coeff x * h.coeff (z - y - x)
  simp only [add_sub_cancel_right]
  apply tsum_congr
  intro x
  congr 2
  abel

theorem one_mul_aux (f : ConvolutionKernel G) : 1 * f = f := by
  ext z
  simp only [coeff_mul, coeff_one, ite_mul, one_mul, zero_mul, tsum_ite_eq, sub_zero]

instance : CommMonoid (ConvolutionKernel G) where
  mul_assoc := mul_assoc_aux
  one_mul := one_mul_aux
  mul_one f := by rw [mul_comm_aux]; exact one_mul_aux f
  mul_comm := mul_comm_aux

instance : CommSemiring (ConvolutionKernel G) where
  zero_mul f := by ext z; simp only [coeff_mul, coeff_zero, zero_mul, tsum_zero]
  mul_zero f := by ext z; simp only [coeff_mul, coeff_zero, mul_zero, tsum_zero]
  left_distrib f g h := by
    ext z
    simp only [coeff_mul, coeff_add, mul_add, ENNReal.tsum_add]
  right_distrib f g h := by
    ext z
    simp only [coeff_mul, coeff_add, add_mul, ENNReal.tsum_add]
  natCast n := n • 1
  natCast_zero := zero_nsmul _
  natCast_succ n := by rw [succ_nsmul]

@[expose] def single (a : G) (b : ℝ≥0∞) : ConvolutionKernel G :=
  ⟨fun z => if z = a then b else 0⟩

omit [AddCommGroup G] in
@[simp] theorem coeff_single (a z : G) (b : ℝ≥0∞) :
    (single a b).coeff z = if z = a then b else 0 := rfl

@[simp] theorem single_mul_coeff (a : G) (b : ℝ≥0∞) (f : ConvolutionKernel G) (z : G) :
    (single a b * f).coeff z = b * f.coeff (z - a) := by
  simp only [coeff_mul, coeff_single, ite_mul, zero_mul, tsum_ite_eq]

@[simp] theorem single_mul_single (a c : G) (b e : ℝ≥0∞) :
    single a b * single c e = single (a + c) (b * e) := by
  ext z
  rw [single_mul_coeff, coeff_single, coeff_single]
  have hz : z - a = c ↔ z = a + c := by
    simpa only [add_comm] using (sub_eq_iff_eq_add : z - a = c ↔ z = c + a)
  simp only [hz, mul_ite, mul_zero]

@[simp] theorem single_zero_one : single (0 : G) 1 = 1 := rfl

@[simp] theorem single_zero_pow (a : ℝ≥0∞) (n : ℕ) :
    single (0 : G) a ^ n = single 0 (a ^ n) := by
  induction n with
  | zero => simp only [pow_zero, single_zero_one]
  | succ n ih => rw [pow_succ, ih, single_mul_single, zero_add, pow_succ]

omit [AddCommGroup G] in
@[simp] theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → ConvolutionKernel G) (z : G) :
    (∑ i ∈ s, f i).coeff z = ∑ i ∈ s, (f i).coeff z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, coeff_zero]
  | @insert i s hi ih => simp only [Finset.sum_insert hi, coeff_add, ih]

@[simp] theorem natCast_eq_single (n : ℕ) :
    (n : ConvolutionKernel G) = single 0 (n : ℝ≥0∞) := by
  ext z
  change n • (if z = 0 then (1 : ℝ≥0∞) else 0) = if z = 0 then (n : ℝ≥0∞) else 0
  split_ifs <;> simp only [nsmul_eq_mul, mul_one, mul_zero]

@[expose] def mass (f : ConvolutionKernel G) : ℝ≥0∞ := ∑' z, f.coeff z

omit [AddCommGroup G] in
@[simp] theorem mass_single (a : G) (b : ℝ≥0∞) : mass (single a b) = b := by
  simp only [mass, coeff_single, tsum_ite_eq]
@[simp] theorem mass_one : mass (1 : ConvolutionKernel G) = 1 := mass_single 0 1
omit [AddCommGroup G] in
@[simp] theorem mass_zero : mass (0 : ConvolutionKernel G) = 0 := by simp only [mass, coeff_zero, tsum_zero]
omit [AddCommGroup G] in
@[simp] theorem mass_add (f g : ConvolutionKernel G) : mass (f + g) = mass f + mass g := by
  simp only [mass, coeff_add, ENNReal.tsum_add]
@[simp] theorem mass_mul (f g : ConvolutionKernel G) : mass (f * g) = mass f * mass g := by
  simp only [mass, coeff_mul]
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_left]
  have hi (x : G) : (∑' z, g.coeff (z - x)) = ∑' z, g.coeff z :=
    (Equiv.subRight x).tsum_eq _
  simp_rw [hi]
  exact ENNReal.tsum_mul_right
@[simp] theorem mass_pow (f : ConvolutionKernel G) (n : ℕ) : mass (f ^ n) = mass f ^ n := by
  induction n with
  | zero => simp only [pow_zero, mass_one]
  | succ n ih => simp only [pow_succ, mass_mul, ih]

omit [AddCommGroup G] in
theorem coeff_le_mass (f : ConvolutionKernel G) (z : G) : f.coeff z ≤ mass f :=
  ENNReal.le_tsum z

omit [AddCommGroup G] in
theorem mass_mono {f g : ConvolutionKernel G} (h : f ≤ g) : mass f ≤ mass g :=
  ENNReal.tsum_le_tsum h

theorem mul_mono {f₁ f₂ g₁ g₂ : ConvolutionKernel G} (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) :
    f₁ * g₁ ≤ f₂ * g₂ := by
  intro z
  exact ENNReal.tsum_le_tsum fun x => mul_le_mul' (hf x) (hg (z - x))

theorem pow_mono {f g : ConvolutionKernel G} (h : f ≤ g) (n : ℕ) : f ^ n ≤ g ^ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => simpa only [pow_succ] using mul_mono ih h

theorem mul_coeff_le_mass (f g : ConvolutionKernel G) (M : ℝ≥0∞)
    (h : ∀ z, f.coeff z ≤ M) (z : G) : (f * g).coeff z ≤ M * mass g := by
  rw [coeff_mul]
  calc
    _ ≤ ∑' x, M * g.coeff (z - x) :=
      ENNReal.tsum_le_tsum fun x => mul_le_mul' (h x) le_rfl
    _ = M * ∑' x, g.coeff (z - x) := ENNReal.tsum_mul_left
    _ = M * mass g := by
      have heq : (∑' x, g.coeff (z - x)) = mass g := (Equiv.subLeft z).tsum_eq g.coeff
      rw [heq]

@[expose] def reflect (f : ConvolutionKernel G) : ConvolutionKernel G := ⟨fun z => f.coeff (-z)⟩
@[simp] theorem coeff_reflect (f : ConvolutionKernel G) (z : G) :
    (reflect f).coeff z = f.coeff (-z) := rfl
@[simp] theorem reflect_one : reflect (1 : ConvolutionKernel G) = 1 := by
  ext z
  simp only [coeff_reflect, coeff_one, neg_eq_zero]
@[simp] theorem reflect_mul (f g : ConvolutionKernel G) : reflect (f * g) = reflect f * reflect g := by
  ext z
  simp only [coeff_reflect, coeff_mul]
  rw [← (Equiv.neg G).tsum_eq]
  change (∑' x, f.coeff (-x) * g.coeff (-z - -x)) =
    ∑' x, f.coeff (-x) * g.coeff (-(z - x))
  apply tsum_congr
  intro x
  congr 2
  abel
@[simp] theorem reflect_pow (f : ConvolutionKernel G) (n : ℕ) : reflect (f ^ n) = reflect f ^ n := by
  induction n with
  | zero => simp only [pow_zero, reflect_one]
  | succ n ih => simp only [pow_succ, reflect_mul, ih]

end
end ConvolutionKernel
end
end DirectedPolymer.ReferenceWalkEstimates
