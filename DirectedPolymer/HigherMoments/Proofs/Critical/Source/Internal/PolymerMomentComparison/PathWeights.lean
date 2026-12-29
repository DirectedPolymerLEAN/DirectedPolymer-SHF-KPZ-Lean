/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Internal.PolymerMomentComparison.PathWeights.
Original source fingerprint: 3e2bccb46be634bb07d4c668b9340c96c30a1cab3c934ba9c70fa097381a245c.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.FinitePartition
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.NormalizedDisorderWeight
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.NormalizedPartitionFunction
import Mathlib.Tactic.Ring

/-! The actual normalized path products and their finite average. All arrivals
use manuscript times 1,...,N. The first-moment computation reuses the certified
finite-path moment lemmas, including the empty path. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical NNReal ENNReal
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.PolymerMomentComparison
public section

theorem normalized_path_as_prod {d N : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (η : ℕ+ × LatticeSite d → ℝ) (s : WalkSteps d N) :
    Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) * polymerPathWeight hd β η s =
      ∏ k : ↥(Finset.Icc (1 : ℕ) N), normalizedDisorderWeight ν β hExp
        (η ((⟨k.val, Nat.lt_of_lt_of_le Nat.zero_lt_one
          (Finset.mem_Icc.mp k.property).1⟩ : ℕ+),
          walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2)) := by
  simp only [polymerPathWeight, normalizedDisorderWeight]
  rw [← Real.exp_add, ← Real.exp_sum]
  congr 1
  simp only [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul]
  ring

theorem normalized_partition_as_average {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (η : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    normalizedPartitionFunction hd ν β hExp η N =
      (∑ s : WalkSteps d N,
        Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) * polymerPathWeight hd β η s) /
          (2 * (d : ℝ)) ^ N := by
  unfold normalizedPartitionFunction partitionFunction
  rw [← mul_div_assoc, Finset.mul_sum]

theorem path_density_integrable {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hI : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (s : WalkSteps d N) :
    Integrable (fun z => Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) *
      polymerPathWeight hd β (fun j => ω j z) s) P :=
  (DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.integrable_polymerPathWeight
    hd ν P ω hI hLaw s β hExp).const_mul _

theorem integral_path_density {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ}
    (hd : 0 < d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hI : iIndepFun ω P)
    (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (s : WalkSteps d N) :
    (∫ z, Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) *
      polymerPathWeight hd β (fun j => ω j z) s ∂P) = 1 := by
  let b : ℝ := (β : ℝ)
  have hm : (∫ z, polymerPathWeight hd β (fun j => ω j z) s ∂P) =
      mgf id ν b ^ N :=
    DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.integral_polymerPathWeight hd ν P ω hI hLaw s β
  have he : mgf id ν b = Real.exp (cgf id ν b) :=
    (exp_cgf (X := id) (μ := ν) (t := b) hExp).symm
  change (∫ z, Real.exp (-(N : ℝ) * cgf id ν b) *
    polymerPathWeight hd β (fun j => ω j z) s ∂P) = 1
  rw [integral_const_mul]
  calc
    Real.exp (-(N : ℝ) * cgf id ν b) *
        (∫ z, polymerPathWeight hd β (fun j => ω j z) s ∂P) =
        Real.exp (-(N : ℝ) * cgf id ν b) * mgf id ν b ^ N :=
      congrArg (fun r : ℝ => Real.exp (-(N : ℝ) * cgf id ν b) * r) hm
    _ = Real.exp (-(N : ℝ) * cgf id ν b) *
        Real.exp ((N : ℝ) * cgf id ν b) := by rw [he, Real.exp_nat_mul]
    _ = Real.exp (-(N : ℝ) * cgf id ν b + (N : ℝ) * cgf id ν b) :=
      (Real.exp_add _ _).symm
    _ = 1 := by
      have hz : -(N : ℝ) * cgf id ν b + (N : ℝ) * cgf id ν b = 0 := by ring
      rw [hz, Real.exp_zero]

theorem path_density_pos {d N : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (η : ℕ+ × LatticeSite d → ℝ) (s : WalkSteps d N) :
    0 < Real.exp (-(N : ℝ) * cgf id ν (β : ℝ)) * polymerPathWeight hd β η s :=
  mul_pos (Real.exp_pos _) (DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.polymerPathWeight_pos hd β η s)

theorem normalized_partition_pos {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (η : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    0 < normalizedPartitionFunction hd ν β hExp η N :=
  mul_pos (Real.exp_pos _) (DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.partitionFunction_pos hd β η N)

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.PolymerMomentComparison
