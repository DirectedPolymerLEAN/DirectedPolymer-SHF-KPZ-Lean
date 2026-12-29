module
public import DirectedPolymer.StrongDisorderGap.Providers.Support.EndpointLink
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
theorem integrable_of_finite_maximum {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → Ω → ℝ) (g : Ω → ℝ)
    (hf : ∀ i, Integrable (f i) P) (hu : ∀ z i, f i z ≤ g z)
    (ha : ∀ z, ∃ i, f i z = g z) : Integrable g P := by
  classical
  have hs : Integrable ((Finset.univ : Finset ι).sup' Finset.univ_nonempty f) P :=
    Finset.sup'_induction Finset.univ_nonempty f (p := fun g : Ω → ℝ => Integrable g P)
      (fun _ hi _ hj => hi.sup hj)
      (fun i _ => hf i)
  have heq : (Finset.univ : Finset ι).sup' Finset.univ_nonempty f = g := by
    funext z
    rw [Finset.sup'_apply]
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun i _ => hu z i)
    · obtain ⟨i, hi⟩ := ha z
      rw [← hi]
      exact Finset.le_sup' (fun j : ι => f j z) (Finset.mem_univ i)
  exact heq ▸ hs

theorem averagedEndpointPartitionKernel_support_box {d : ℕ+} (hd : FiniteWalk d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (n N : ℕ) (hn : n + 1 ≤ N) :
    (stepKernel hd * endpointPartitionKernel hd ν β hExp ω n).coeff.support ⊆ walkBox hd N := by
  intro x hx
  have hne := Finsupp.mem_support_iff.mp hx
  have hw : (endpointPartitionKernel hd ν β hExp ω (n + 1)).coeff x ≠ 0 := by
    rw [endpointPartitionKernel_step]
    exact mul_ne_zero ((DirectedPolymer.Internal.HigherMoments.Critical.Source.normalizedDisorderWeight_spec ν β hExp).1 _).ne' hne
  exact endpointPartitionKernel_support_box hd ν β hExp ω (n + 1) N hn (Finsupp.mem_support_iff.mpr hw)

theorem averagedEndpointPartitionKernel_le_pointMax {d : ℕ+} (hd : FiniteWalk d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (n N : ℕ) (hn : n ≤ N) (x : LatticeSite d) :
    (stepKernel hd * endpointPartitionKernel hd ν β hExp ω n).coeff x ≤
      normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N := by
  rw [mul_comm]
  simpa only [stepKernel_mass, mul_one] using finiteKernel_mul_le_mass
    (endpointPartitionKernel hd ν β hExp ω n) (stepKernel hd)
    (normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N)
    (endpointPartitionKernel_le_pointMax hd ν β hExp ω n N hn) (stepKernel_nonneg hd) x

theorem kernelMass_averagedEndpointPartitionKernel {d : ℕ+} (hd : FiniteWalk d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    kernelMass (stepKernel hd * endpointPartitionKernel hd ν β hExp ω N) =
      normalizedPartitionFunction hd ν β hExp ω N := by
  rw [map_mul, stepKernel_mass, one_mul, kernelMass_endpointPartitionKernel]

theorem measurable_endpointPartitionKernel_coeff_throughTime {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ+} (hd : FiniteWalk d) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (N : ℕ)
    (hm : ∀ j, j.1.val ≤ N → Measurable (ω j)) (x : LatticeSite d) :
    Measurable (fun z => (endpointPartitionKernel hd ν β hExp (fun j => ω j z) N).coeff x) := by
  induction N generalizing x with
  | zero =>
    simp only [endpointPartitionKernel_zero]
    exact measurable_const
  | succ n ih =>
    simp only [endpointPartitionKernel_step]
    have hw : Measurable (fun z => realWeight ν β hExp (ω (⟨n+1, Nat.succ_pos n⟩, x) z)) :=
      (((hm _ le_rfl).const_mul β).sub_const (cgf id ν β)).exp
    apply hw.mul
    simp only [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    exact Finset.measurable_sum _ fun y _ =>
      (ih (fun j hj => hm j (Nat.le_succ_of_le hj)) (-y + x)).const_mul _

variable {d : ℕ+} (hd : FiniteWalk d) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)

theorem normalizedPartitionFunctionMax_nonneg (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    0 ≤ normalizedPartitionFunctionMax hd ν β hExp ω N := ENNReal.toReal_nonneg

theorem normalizedPointToPointPartitionFunctionMax_nonneg (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    0 ≤ normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N := ENNReal.toReal_nonneg

theorem one_le_normalizedPointToPointPartitionFunctionMax (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    1 ≤ normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N := by
  simpa only [endpointPartitionKernel_zero, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] using
    endpointPartitionKernel_le_pointMax hd ν β hExp ω 0 N (Nat.zero_le _) 0

variable {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ) (hi : iIndepFun ω P)
  (hl : ∀ j, IdentDistrib (ω j) id P ν)

include hi hl in
theorem integrable_normalizedPartitionFunctionMax (N : ℕ) :
    Integrable (fun z => normalizedPartitionFunctionMax hd ν β hExp (fun j => ω j z) N) P := by
  obtain ⟨h, _, _, _, hN⟩ := A1 hd.val ν β hExp P ω hi hl 0 N 0
  exact integrable_toReal_of_lintegral_ne_top h (ne_top_of_le_ne_top (by finiteness) hN)

include hi hl in
theorem integrable_normalizedPointToPointPartitionFunctionMax (N : ℕ) :
    Integrable (fun z => normalizedPointToPointPartitionFunctionMax hd ν β hExp (fun j => ω j z) N) P := by
  obtain ⟨_, h, _, hpt, hN⟩ := A1 hd.val ν β hExp P ω hi hl 0 N 0
  exact integrable_toReal_of_lintegral_ne_top h (ne_top_of_le_ne_top (by finiteness) (hpt.trans hN))

end Reveal

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
