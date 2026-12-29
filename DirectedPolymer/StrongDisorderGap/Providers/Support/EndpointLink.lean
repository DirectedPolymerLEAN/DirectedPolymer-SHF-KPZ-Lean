module
public import DirectedPolymer.StrongDisorderGap.Providers.Support.KernelProfile
public import DirectedPolymer.StrongDisorderGap.Providers.Support.FinitePhaseCutoffs
public import DirectedPolymer.StrongDisorderGap.Providers.Support.ResultA1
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
variable {d : ℕ+} (hd : FiniteWalk d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ)

@[expose] noncomputable def endpointPartitionKernel :=
  profile hd (normalizedGibbsFactor ν β hExp ω)

@[expose] noncomputable def normalizedPartitionFunction (n : ℕ) :=
  kernelMass (endpointPartitionKernel hd ν β hExp ω n)

@[expose] noncomputable def normalizedPartitionFunctionMax (N : ℕ) :=
  (normalizedPointToPlanePartitionFunctionSupremum hd.val ν β hExp ω 0 N 0).toReal

@[expose] noncomputable def normalizedPointToPointPartitionFunctionMax (N : ℕ) :=
  (normalizedPointToPointPartitionFunctionSupremum hd.val ν β hExp ω 0 N 0).toReal

theorem endpointPartitionKernel_zero :
    endpointPartitionKernel hd ν β hExp ω 0 = 1 := by
  simp only [endpointPartitionKernel, profile]

theorem endpointPartitionKernel_step (N : ℕ) (x : LatticeSite d) :
    (endpointPartitionKernel hd ν β hExp ω (N+1)).coeff x =
      realWeight ν β hExp (ω (⟨N+1,Nat.succ_pos _⟩, x)) *
      (stepKernel hd * endpointPartitionKernel hd ν β hExp ω N).coeff x :=
  profile_coeff hd (normalizedGibbsFactor ν β hExp ω) N x

theorem endpointPartitionKernel_nonneg (n : ℕ) :
    ∀ x, 0 ≤ (endpointPartitionKernel hd ν β hExp ω n).coeff x := profile_nonneg hd _ n

theorem endpointPartitionKernel_support_box (n N : ℕ) (hn : n ≤ N) :
    (endpointPartitionKernel hd ν β hExp ω n).coeff.support ⊆ walkBox hd N :=
  Finset.Subset.trans (profile_support hd _ n) (walkBox_mono hd hn)

theorem kernelMass_endpointPartitionKernel (N : ℕ) :
    kernelMass (endpointPartitionKernel hd ν β hExp ω N) =
      normalizedPartitionFunction hd ν β hExp ω N := rfl

theorem endpoint_eq (n : ℕ) (x : LatticeSite d) :
    normalizedPointToPointPartitionFunction hd.val ν β hExp ω 0 n (Nat.zero_le n) 0 x =
      ENNReal.ofReal ((endpointPartitionKernel hd ν β hExp ω n).coeff x) := by
  rw [normalized_pointToPoint_eq, point_eq_profile]
  rfl

theorem plane_eq (n : ℕ) :
    normalizedPointToPlanePartitionFunction hd.val ν β hExp ω 0 n (Nat.zero_le n) 0 =
      ENNReal.ofReal (normalizedPartitionFunction hd ν β hExp ω n) := by
  unfold normalizedPointToPlanePartitionFunction normalizedPartitionFunction
  rw [mass_ofReal (endpointPartitionKernel_nonneg hd ν β hExp ω n)]
  exact tsum_congr (endpoint_eq hd ν β hExp ω n)

theorem plane_nn (n : ℕ) : 0 ≤ normalizedPartitionFunction hd ν β hExp ω n := by
  rw [normalizedPartitionFunction, kernelMass_eq_sum]
  exact Finset.sum_nonneg fun x _ => endpointPartitionKernel_nonneg hd ν β hExp ω n x

theorem max_time (N : ℕ) :
    ∃ k : Fin (N+1), normalizedPointToPlanePartitionFunctionSupremum hd.val ν β hExp ω 0 N 0 =
      ENNReal.ofReal (normalizedPartitionFunction hd ν β hExp ω k.val) := by
  let f := fun k : Fin (N+1) => ENNReal.ofReal (normalizedPartitionFunction hd ν β hExp ω k.val)
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨k, ?_⟩
  simp only [normalizedPointToPlanePartitionFunctionSupremum, Nat.zero_add, plane_eq]
  exact le_antisymm (iSup_le fun j => hk j (Finset.mem_univ j)) (le_iSup f k)

theorem planeMax_finite (N : ℕ) :
    normalizedPointToPlanePartitionFunctionSupremum hd.val ν β hExp ω 0 N 0 ≠ ⊤ := by
  obtain ⟨_, e⟩ := max_time hd ν β hExp ω N
  exact e ▸ ENNReal.ofReal_ne_top

theorem pointMax_finite (N : ℕ) :
    normalizedPointToPointPartitionFunctionSupremum hd.val ν β hExp ω 0 N 0 ≠ ⊤ := by
  refine ne_top_of_le_ne_top (planeMax_finite hd ν β hExp ω N) ?_
  exact iSup_le fun j => iSup_le fun y => le_iSup_of_le j (ENNReal.le_tsum y)

theorem normalizedPartitionFunctionMaxima_spec (N : ℕ) :
    (∀ k, k ≤ N → normalizedPartitionFunction hd ν β hExp ω k ≤
      normalizedPartitionFunctionMax hd ν β hExp ω N) ∧
    ∃ k, k ≤ N ∧ normalizedPartitionFunction hd ν β hExp ω k =
      normalizedPartitionFunctionMax hd ν β hExp ω N := by
  constructor
  · intro k hk
    have h : ENNReal.ofReal (normalizedPartitionFunction hd ν β hExp ω k) ≤
        normalizedPointToPlanePartitionFunctionSupremum hd.val ν β hExp ω 0 N 0 := by
      refine le_iSup_of_le (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (N+1)) ?_
      simp only [Nat.zero_add, plane_eq, le_refl]
    simpa only [normalizedPartitionFunctionMax, ENNReal.toReal_ofReal (plane_nn hd ν β hExp ω k)] using
      ENNReal.toReal_mono (planeMax_finite hd ν β hExp ω N) h
  · obtain ⟨k, e⟩ := max_time hd ν β hExp ω N
    refine ⟨k.val, Nat.le_of_lt_succ k.isLt, ?_⟩
    rw [normalizedPartitionFunctionMax, e, ENNReal.toReal_ofReal (plane_nn hd ν β hExp ω _)]

theorem endpointPartitionKernel_le_pointMax (n N : ℕ) (hn : n ≤ N) (x : LatticeSite d) :
    (endpointPartitionKernel hd ν β hExp ω n).coeff x ≤
      normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N := by
  have h : ENNReal.ofReal ((endpointPartitionKernel hd ν β hExp ω n).coeff x) ≤
      normalizedPointToPointPartitionFunctionSupremum hd.val ν β hExp ω 0 N 0 := by
    refine le_iSup_of_le (⟨n,Nat.lt_succ_of_le hn⟩ : Fin (N+1)) (le_iSup_of_le x ?_)
    simp only [Nat.zero_add, endpoint_eq, le_refl]
  simpa only [normalizedPointToPointPartitionFunctionMax, ENNReal.toReal_ofReal (endpointPartitionKernel_nonneg hd ν β hExp ω n x)] using
    ENNReal.toReal_mono (pointMax_finite hd ν β hExp ω N) h
end Reveal

end
end DirectedPolymer.Internal.StrongDisorderGap.Proofs
