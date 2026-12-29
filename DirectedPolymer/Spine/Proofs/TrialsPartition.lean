module

public import DirectedPolymer.RandomEnvironment.SizeBiasedPathDisorderMeasure
public import DirectedPolymer.RandomEnvironment.SpineBlock
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Lean.Elab.Tactic.Omega
import DirectedPolymer.RandomEnvironment.Proofs.FirstMoments
import DirectedPolymer.FreeEnergy.Proofs.Expected.FinitePrefix
import DirectedPolymer.Frozen.DisorderPhases.NormalizedPartitionFunctionsEnvironmentShift
import DirectedPolymer.Frozen.SizeBiasedPathDisorder.DisorderMarginal
import DirectedPolymer.RandomEnvironment.SizeBiasedDisorderProofs.FirstMoment

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u v
namespace DirectedPolymer.Internal.Spine.Proofs
public section

/-- The normalized partition function is a measurable function of the translated
arrival layers. Integrating out the walk in a fresh block gives the size-biased
disorder law for that duration. -/
theorem iIndepFun_and_identDistrib_partitionFunction_along_spine_of_blocks
    (blocks : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
  {ι : Type v} (r s : ι → ℕ)
  (hmr : ∀ i, m ≤ r i) (hrs : ∀ i, r i + s i ≤ N)
  (hdisj : Pairwise fun i j =>
    Disjoint (Set.Ioc (r i) (r i + s i)) (Set.Ioc (r j) (r j + s j))),
  let J := sizeBiasedPathDisorderMeasure p ν β hExp P ω m N hmN x
  let Z := fun (i : ι) (z : PathIncrements d (N - m) × Ω) =>
    spineBlock m N x z.1 (fun j => ω j z.2) (r i) (s i) (hmr i) (hrs i)
  iIndepFun Z J ∧ ∀ i,
    IdentDistrib (Z i)
      (fun z : PathIncrements d (s i) × Ω =>
        spineBlock 0 (s i) 0 z.1 (fun j => ω j z.2) 0 (s i)
          (Nat.zero_le _) (by omega))
      J (sizeBiasedPathDisorderMeasure p ν β hExp P ω 0 (s i) (Nat.zero_le _) 0)
)) : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
  {ι : Type v} (r s : ι → ℕ)
  (hmr : ∀ i, m ≤ r i) (hrs : ∀ i, r i + s i ≤ N)
  (hdisj : Pairwise fun i j =>
    Disjoint (Set.Ioc (r i) (r i + s i)) (Set.Ioc (r j) (r j + s j))),
  let J := sizeBiasedPathDisorderMeasure p ν β hExp P ω m N hmN x
  let Z := fun (i : ι) (z : PathIncrements d (N - m) × Ω) =>
    normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j z.2)
      (r i) (r i + s i) (Nat.le_add_right _ _)
      (pathPosition m N x z.1 ⟨r i, hmr i, by have := hrs i; omega⟩)
  iIndepFun Z J ∧ ∀ i,
    IdentDistrib (Z i)
      (fun η => normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 (s i) (Nat.zero_le _) 0)
      J (sizeBiasedDisorderMeasure p ν β hExp P ω 0 (s i) (Nat.zero_le _) 0)
) := by
  intro d Ω _ p ν _ β hExp P _ ω hIndep hLaw m N hmN x ι r s hmr hrs hdisj joint Z
  let layers (n : ℕ) (j : ℕ+ × LatticeSite d)
      (w : PathIncrements d n × (Fin n × LatticeSite d → ℝ)) :=
    if h : j.1.val - 1 < n then w.2 (⟨j.1.val - 1, h⟩, j.2) else 0
  let blockW (n : ℕ) (w : PathIncrements d n × (Fin n × LatticeSite d → ℝ)) :=
    normalizedPointToPlanePartitionFunction p ν β hExp (fun j => layers n j w)
      0 n (Nat.zero_le _) 0
  have hm (n : ℕ) : Measurable (blockW n) := by
    have hl (j : ℕ+ × LatticeSite d) (_ : 0 < j.1.val) (_ : j.1.val ≤ n) :
        Measurable (layers n j) := by
      have h : j.1.val - 1 < n := by omega
      simp only [layers, dite_eq_left h]
      exact (measurable_pi_apply _).comp measurable_snd
    exact (normalized_partitionFunctions_measurable p ν β hExp (layers n)
      0 n (Nat.zero_le _) hl 0).2
  have recover (m N : ℕ) (x : LatticeSite d) (a : PathIncrements d (N - m))
      (ξ : ℕ+ × LatticeSite d → ℝ) (t n : ℕ) (ht : m ≤ t) (hn : t + n ≤ N) :
      blockW n (spineBlock m N x a ξ t n ht hn) =
        normalizedPointToPlanePartitionFunction p ν β hExp ξ t (t + n)
          (Nat.le_add_right _ _) (pathPosition m N x a ⟨t, ht, by omega⟩) := by
    let z := pathPosition m N x a ⟨t, ht, by omega⟩
    have heq (j : ℕ+ × LatticeSite d) (hj : 0 < j.1.val) (hj' : j.1.val ≤ n) :
        layers n j (spineBlock m N x a ξ t n ht hn) = environmentShift t z ξ j := by
      have h : j.1.val - 1 < n := by omega
      simp only [layers, dite_eq_left h, spineBlock, environmentShift, z]
      apply congrArg ξ
      refine Prod.ext ?_ rfl
      apply Subtype.ext
      change t + (j.1.val - 1) + 1 = t + j.1.val
      omega
    refine (FreeEnergy.normalized_partitionFunctions_congr_on p ν β hExp
      _ _ 0 n (Nat.zero_le _) heq 0).2.trans ?_
    simpa only [add_zero] using
      (normalizedPartitionFunctions_environmentShift p ν β hExp ξ t z
        0 n (Nat.zero_le _) 0 0).2
  let block (i : ι) (z : PathIncrements d (N - m) × Ω) :=
    spineBlock m N x z.1 (fun j => ω j z.2) (r i) (s i) (hmr i) (hrs i)
  obtain ⟨hi, hl⟩ := blocks p ν β hExp P ω hIndep hLaw m N hmN x r s hmr hrs hdisj
  have hfact (i : ι) : Z i = blockW (s i) ∘ block i := by
    funext z
    exact (recover m N x z.1 (fun j => ω j z.2) (r i) (s i) (hmr i) (hrs i)).symm
  constructor
  · rw [show Z = _ from funext hfact]
    exact hi.comp (fun i => blockW (s i)) (fun i => hm (s i))
  intro i
  rw [hfact]
  refine ((hl i).comp (hm (s i))).trans ?_
  let W (η : Ω) := normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) 0 (s i) (Nat.zero_le _) 0
  have hzero :
      blockW (s i) ∘ (fun z : PathIncrements d (s i) × Ω =>
        spineBlock 0 (s i) 0 z.1 (fun j => ω j z.2) 0 (s i) (Nat.zero_le _) (by omega)) =
      W ∘ Prod.snd := by
    funext z
    simp only [Function.comp_apply, recover, pathPosition, W]
    simp
  rw [hzero]
  let jointFresh := sizeBiasedPathDisorderMeasure p ν β hExp P ω 0 (s i) (Nat.zero_le _) 0
  let tilted := sizeBiasedDisorderMeasure p ν β hExp P ω 0 (s i) (Nat.zero_le _) 0
  have hsnd : Measure.map Prod.snd jointFresh = tilted :=
    sizeBiasedPathDisorderMeasure_map_snd p ν β hExp P ω 0 (s i) (Nat.zero_le _) 0
      (fun j _ _ => (hLaw j).aemeasurable_fst)
  have hw : AEMeasurable W P :=
    (SizeBiasedDisorder.Proofs.partitionFunction_properties p ν β hExp P ω
      hIndep hLaw 0 (s i) (Nat.zero_le _) 0).1
  have hw' : AEMeasurable W (Measure.map Prod.snd jointFresh) := by
    rw [hsnd]
    exact hw.mono_ac (withDensity_absolutelyContinuous P W)
  have he : IdentDistrib Prod.snd id jointFresh tilted :=
    ⟨measurable_snd.aemeasurable, aemeasurable_id, hsnd.trans Measure.map_id.symm⟩
  exact he.comp_of_aemeasurable hw'

end
end DirectedPolymer.Internal.Spine.Proofs
