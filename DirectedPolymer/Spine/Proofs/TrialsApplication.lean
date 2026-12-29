module

public import DirectedPolymer.Spine.Proofs.Trials
public import DirectedPolymer.RandomEnvironment.SizeBiasedPathDisorderMeasure
public import DirectedPolymer.RandomEnvironment.SpineBlock
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Order.Interval.Set.Disjoint
public import Lean.Elab.Tactic.Omega

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u v
namespace DirectedPolymer.Internal.Spine.Proofs
public section

/-- Specialize disjoint blocks to successive equal durations.
A success is a strict exceedance, so equality belongs to the miss event. -/
theorem probability_all_partitionFunctions_along_spine_le_of_blocks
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
    normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j z.2)
      (r i) (r i + s i) (Nat.le_add_right _ _)
      (pathPosition m N x z.1 ⟨r i, hmr i, by have := hrs i; omega⟩)
  iIndepFun Z J ∧ ∀ i,
    IdentDistrib (Z i)
      (fun η => normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 (s i) (Nat.zero_le _) 0)
      J (sizeBiasedDisorderMeasure p ν β hExp P ω 0 (s i) (Nat.zero_le _) 0)
)) : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
  (s k : ℕ) (hfit : m + k * s ≤ N) (u : ℝ≥0∞),
  let J := sizeBiasedPathDisorderMeasure p ν β hExp P ω m N hmN x
  let Z := fun (i : Fin k) (z : PathIncrements d (N - m) × Ω) =>
    normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j z.2)
      (m + i.val * s) (m + i.val * s + s) (Nat.le_add_right _ _)
      (pathPosition m N x z.1 ⟨m + i.val * s, Nat.le_add_right _ _,
        by have := Nat.mul_le_mul_right s i.isLt.le; omega⟩)
  let T := sizeBiasedDisorderMeasure p ν β hExp P ω 0 s (Nat.zero_le _) 0
  let q := T.real {η | u < normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) 0 s (Nat.zero_le _) 0}
  J.real {z | ∀ i, Z i z ≤ u} = (1 - q) ^ k ∧
    (1 - q) ^ k ≤ Real.exp (-(k : ℝ) * q)
) := by
  intro d Ω _ p ν _ β hExp P _ ω hIndep hLaw m N hmN x s k hfit u joint Z T q
  let r (i : ULift.{v} (Fin k)) := m + i.down.val * s
  have hstart (i) : m ≤ r i := Nat.le_add_right _ _
  have hfinish (i) : r i + s ≤ N := by
    have h := Nat.mul_le_mul_right s i.down.isLt
    rw [Nat.succ_mul] at h
    unfold r
    omega
  have hsep (i j) (h : i.down.val < j.down.val) : r i + s ≤ r j := by
    have hmul := Nat.mul_le_mul_right s h
    rw [Nat.succ_mul] at hmul
    unfold r
    omega
  have hd : Pairwise fun i j => Disjoint (Set.Ioc (r i) (r i + s))
      (Set.Ioc (r j) (r j + s)) := by
    intro i j hij
    have hne : i.down.val ≠ j.down.val := fun e => hij (ULift.ext (Fin.ext e))
    rcases lt_or_gt_of_ne hne with h|h
    · exact Set.Ioc_disjoint_Ioc_of_le (hsep i j h)
    · exact (Set.Ioc_disjoint_Ioc_of_le (hsep j i h)).symm
  obtain ⟨hi, hl⟩ := blocks p ν β hExp P ω hIndep hLaw m N hmN x r
    (fun _ => s) hstart hfinish hd
  have hZ : iIndepFun Z joint := hi.precomp ULift.up_injective
  let : IsProbabilityMeasure joint := hZ.isProbabilityMeasure
  let A (i : Fin k) := Z i ⁻¹' Set.Ioi u
  have hA (i) : NullMeasurableSet (A i) joint :=
    (hl (ULift.up i)).aemeasurable_fst.nullMeasurableSet_preimage measurableSet_Ioi
  have hiA : iIndepSet A joint := by
    apply iIndep_comap_mem_iff.mp
    have ht : Measurable (fun a : ℝ≥0∞ => u < a) := measurableSet_setOfPred.mp measurableSet_Ioi
    exact hZ.comp (γ := fun _ => Prop) (fun _ a => u < a) (fun _ => ht)
  have hq (i) : joint.real (A i) = q :=
    congrArg ENNReal.toReal ((hl (ULift.up i)).measure_mem_eq (s := Set.Ioi u) measurableSet_Ioi)
  have hmiss : {z | ∀ i, Z i z ≤ u} = ⋂ i, (A i)ᶜ := by
    ext z
    simp [A]
  constructor
  · rw [hmiss, probability_no_success_eq_prod joint A hA hiA]
    simp [hq]
  · simpa only [Fintype.card_fin] using
      (probability_no_success_le_pow_and_exp joint A hA hiA q (fun i => (hq i).ge)).2

end
end DirectedPolymer.Internal.Spine.Proofs
