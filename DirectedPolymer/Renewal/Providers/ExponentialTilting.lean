module

public import DirectedPolymer.Renewal.KernelConvolution
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Lean.Elab.Tactic.Omega

/-!
Exponential reweighting of finite renewal convolutions.

The finite-induction proof pattern is adapted from the Google DeepMind
formal-papers / PaperLib project, commit
91adefe6461210c45db016e24d90cbff62062886,
PaperLib/Probability/Renewal/DiscreteTilt.lean,
PaperLib.ProbabilityTheory.discreteRenewalConv_eq_exp_mul_cramerTiltedKernel.
Changes: allow absolute-start dependence and arbitrary forward endpoints;
use an arbitrary per-gap scalar exponent in place of a logarithmic normalizer.
The original source uses Apache-2.0. For the license and a link to the
original Lean file at the cited revision, see docs/SOURCES.md.
-/

namespace DirectedPolymer.Internal.Renewal
public section

theorem renewalKernelConvolution_exp_tilt : (
∀ (K : ℕ → ℕ+ → ℝ) (b a : ℝ) (k m n : ℕ) (hmn : m ≤ n),
  renewalKernelConvolution
    (fun i r => Real.exp (b * ((r : ℕ) : ℝ) - a) * K i r) k m n hmn =
    Real.exp (b * ((n - m : ℕ) : ℝ) - (k : ℝ) * a) *
      renewalKernelConvolution K k m n hmn
) := by
  intro K b a k
  induction k with
  | zero =>
      intro m n hmn
      simp only [renewalKernelConvolution]
      by_cases h : m = n
      · subst n
        simp
      · simp [h]
  | succ k ih =>
      intro m n hmn
      simp only [renewalKernelConvolution]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [ih (m + (j.val + 1)) n (by omega)]
      simp only [PNat.mk_coe]
      have hsplit : (j.val + 1) + (n - (m + (j.val + 1))) = n - m := by omega
      have hreal := congrArg (fun q : ℕ => (q : ℝ)) hsplit
      push_cast at hreal
      have hexponent :
          (b * ((j.val + 1 : ℕ) : ℝ) - a) +
              (b * ((n - (m + (j.val + 1)) : ℕ) : ℝ) - (k : ℝ) * a) =
            b * ((n - m : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) * a := by
        push_cast
        rw [← hreal]
        ring
      calc
        _ = (Real.exp (b * ((j.val + 1 : ℕ) : ℝ) - a) *
              Real.exp (b * ((n - (m + (j.val + 1)) : ℕ) : ℝ) - (k : ℝ) * a)) *
            (K m ⟨j.val + 1, Nat.succ_pos j.val⟩ *
              renewalKernelConvolution K k (m + (j.val + 1)) n (by omega)) := by ring
        _ = _ := by rw [← Real.exp_add, hexponent]

end
end DirectedPolymer.Internal.Renewal
