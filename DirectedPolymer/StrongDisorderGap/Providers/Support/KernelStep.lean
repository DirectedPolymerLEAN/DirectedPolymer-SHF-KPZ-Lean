module
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.FiniteKernelQuadraticForms
public import DirectedPolymer.FiniteVolume.Identities.ZeroDuration
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Proofs
public section

open DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary
namespace Reveal

abbrev FiniteWalk (d : ℕ+) := {p : PMF (LatticeSite d) // p.support.Finite}

variable {d : ℕ+} (hd : FiniteWalk d)

@[expose] noncomputable def stepKernel : FiniteKernel (LatticeSite d) :=
  AddMonoidAlgebra.ofCoeff (Finsupp.onFinset hd.property.toFinset (fun z => (hd.val z).toReal)
    (fun z h => hd.property.mem_toFinset.mpr (show hd.val z ≠ 0 from
      fun e => h (by simp only [e, ENNReal.toReal_zero]))))

theorem stepKernel_coeff (z : LatticeSite d) : (stepKernel hd).coeff z = (hd.val z).toReal := by
  simp only [stepKernel, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.onFinset_apply]

theorem stepKernel_nonneg (z : LatticeSite d) : 0 ≤ (stepKernel hd).coeff z := by
  rw [stepKernel_coeff]
  exact ENNReal.toReal_nonneg

theorem mass_ofReal {f : FiniteKernel (LatticeSite d)} (hf : ∀ z, 0 ≤ f.coeff z) :
    ENNReal.ofReal (kernelMass f) = ∑' z, ENNReal.ofReal (f.coeff z) := by
  rw [kernelMass_eq_sum, Finsupp.sum, ENNReal.ofReal_sum_of_nonneg (fun z _ => hf z)]
  exact (tsum_eq_sum (s := f.coeff.support) (fun z hz => by
    rw [Finsupp.notMem_support_iff.mp hz, ENNReal.ofReal_zero])).symm

theorem stepKernel_mass : kernelMass (stepKernel hd) = 1 := by
  have h := mass_ofReal (stepKernel_nonneg hd)
  simp_rw [stepKernel_coeff, ENNReal.ofReal_toReal (hd.val.apply_ne_top _)] at h
  rw [hd.val.tsum_coe] at h
  exact (ENNReal.ofReal_eq_one.mp h)

theorem step_ofReal (f : FiniteKernel (LatticeSite d)) (hf : ∀ x, 0 ≤ f.coeff x)
    (y : LatticeSite d) :
    ENNReal.ofReal ((stepKernel hd * f).coeff y) =
      ∑' x, ENNReal.ofReal (f.coeff x) * hd.val (y - x) := by
  rw [mul_comm, AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum,
    ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (hf x) (stepKernel_nonneg hd _))]
  rw [tsum_eq_sum (s := f.coeff.support) (fun x hx => by
    rw [Finsupp.notMem_support_iff.mp hx, ENNReal.ofReal_zero, zero_mul])]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ENNReal.ofReal_mul (hf x), stepKernel_coeff, ENNReal.ofReal_toReal (hd.val.apply_ne_top _),
    sub_eq_add_neg, add_comm y]

theorem step_point (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r}) (k : ℕ) (z y : LatticeSite d) :
    pointToPointPartitionFunction p w k (k+1) (Nat.le_succ k) z y =
      p (y-z) * ENNReal.ofReal (w (⟨k+1, Nat.succ_pos k⟩, y)).val := by
  rw [pointToPointPartitionFunction_eq_increment_sum, Nat.add_sub_cancel_left]
  let e : PathIncrements d 1 ≃ LatticeSite d := Equiv.funUnique (Fin 1) (LatticeSite d)
  have aux (a : PathIncrements d 1) : z + ∑ i : Fin 1, a i = y ↔ e a = y-z := by
    rw [eq_sub_iff_add_eq, add_comm (e a)]
    simp [e]
  simp_rw [aux]
  rw [← e.symm.tsum_eq]
  rw [tsum_eq_single (y-z) (fun b hb => ite_eq_right (by simpa using hb)), Equiv.apply_symm_apply,
    ite_eq_left rfl]
  simp [incrementPolymerWeight, referencePathProbability, incrementSiteWeight,
    incrementPrefixSum, e, add_sub_cancel]

end Reveal

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
