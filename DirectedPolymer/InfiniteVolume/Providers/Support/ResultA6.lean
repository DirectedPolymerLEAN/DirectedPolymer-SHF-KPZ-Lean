module

public import DirectedPolymer.OverlapAndDowncrossing
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.MeasureTheory.Measure.Prod

public import DirectedPolymer.InfiniteVolume.NormalizedPointToPlanePartitionFunctionLowerLimitFrom
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerTransitionProbability
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerPrefixProbability
public import DirectedPolymer.InfiniteVolume.PolymerPrefixProbability
public import DirectedPolymer.InfiniteVolume.Providers.Support.ResultA4
public import DirectedPolymer.InfiniteVolume.Providers.Support.KernelFromPrefixes
public import DirectedPolymer.InfiniteVolume.Providers.Support.InfiniteMeetings
public import DirectedPolymer.InfiniteVolume.Providers.Support.EndpointLaw
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

theorem A6 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  ∀ (m : ℕ) (y : LatticeSite d),
  ∃ κ : Kernel Ω (ℕ → LatticeSite d), IsMarkovKernel κ ∧
    ∀ᵐ η ∂P,
      let ξ := fun j => ω j η
      let μ := infiniteVolumePolymerPrefixProbability p ν β hExp ξ
      let transition := infiniteVolumePolymerTransitionProbability p ν β hExp ξ
      let S := fun (b : ℕ → LatticeSite d) (j : ℕ) => y + ∑ i ∈ Finset.range j, b i
      (∀ (n : ℕ) (hmn : m ≤ n) (a : PathIncrements d (n - m)),
        κ η {b | ∀ i : Fin (n - m), b i.val = a i} = μ m n hmn y a) ∧
      (∀ ρ : Measure (ℕ → LatticeSite d), IsProbabilityMeasure ρ →
        (∀ (n : ℕ) (hmn : m ≤ n) (a : PathIncrements d (n - m)),
          ρ {b | ∀ i : Fin (n - m), b i.val = a i} = μ m n hmn y a) → ρ = κ η) ∧
      (∀ (n : ℕ) (hmn : m ≤ n) (z : LatticeSite d),
        κ η {b | S b (n - m) = z} = transition m n hmn y z) ∧
      (∫⁻ b, ∑' j : ℕ+, (if S b.1 j.val = S b.2 j.val then (1 : ℝ≥0∞) else 0)
        ∂((κ η).prod (κ η))) =
        ∑' j : ℕ+, ∑' z, (transition m (m + j.val) (Nat.le_add_right m _) y z) ^ 2
) := by
  intro d p ν hν β hExp Ω mΩ P hP ω hi hl x hw m y
  obtain ⟨f, hm, hfi, hfl, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  let q (η : Ω) (n : ℕ) (h : m ≤ n) :=
    infiniteVolumePolymerPrefixProbability p ν β hExp (fun j => f j η) m n h y
  have hq (n : ℕ) (h : m ≤ n) (a : PathIncrements d (n-m)) :
      Measurable (fun η => q η n h a) := by
    have hg (i : ℕ) (z : LatticeSite d) :
        Measurable (fun η => normalizedPointToPlanePartitionFunctionLowerLimitFrom
          p ν β hExp (fun j => f j η) i z) :=
      (DisorderPhases.lowerLimit_measurable_field p ν β hExp z).comp
        (measurable_pi_iff.mpr (environmentShift_preserves_iid_law ν P f hm hfi hfl i 0).1)
    exact ((measurable_const.mul (normalized_pathWeight_measurable ν β hExp f m n h
      (fun j _ _ => hm j) y a)).mul (hg n _)).div (hg m y)
  have hs := A4 p ν β hExp P ω hi hl x hw
  obtain ⟨κ, hiκ, hk⟩ := path_kernel P m q hq (by
    filter_upwards [hs, he] with η h e
    have he' : (fun j => ω j η) = fun j => f j η := funext e
    rw [he'] at h
    exact fun n hn => h m n hn y)
  refine ⟨κ, hiκ, ?_⟩
  filter_upwards [he, hk] with η e h
  have he' : (fun j => ω j η) = fun j => f j η := funext e
  rw [he']
  let S (b : ℕ → LatticeSite d) (j : ℕ) := y + ∑ i ∈ Finset.range j, b i
  have hz (n : ℕ) (hn : m ≤ n) (z : LatticeSite d) :
      κ η {b | S b (n-m) = z} =
        infiniteVolumePolymerTransitionProbability p ν β hExp (fun j => f j η) m n hn y z :=
    position_law p ν β hExp _ m n hn y z (κ η) (h n hn)
  refine ⟨h, ?_, hz, ?_⟩
  · intro ρ hρ h'
    exact path_unique m ρ (κ η) (fun n hn a => (h' n hn a).trans (h n hn a).symm)
  · have hS (j : ℕ) : Measurable (fun b => S b j) := by
      unfold S
      exact measurable_const.add (Finset.measurable_fun_sum _ (fun i _ => measurable_pi_apply i))
    refine (meetings (κ η) S hS).trans (tsum_congr fun j => tsum_congr fun z => ?_)
    have hv := hz (m+j.val) (Nat.le_add_right _ _) z
    rw [show m+j.val-m = j.val by omega] at hv
    exact congrArg (fun v : ℝ≥0∞ => v^2) hv

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
