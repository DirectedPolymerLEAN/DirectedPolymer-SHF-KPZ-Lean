module
public import DirectedPolymer.PolymerAndWalkIdentities.D1
public import DirectedPolymer.PolymerAndWalkIdentities.D2
public import DirectedPolymer.PolymerAndWalkIdentities.D3
public import DirectedPolymer.PolymerAndWalkIdentities.D4
public import DirectedPolymer.PolymerAndWalkIdentities.D5
public import DirectedPolymer.PolymerAndWalkIdentities.D6
public import DirectedPolymer.PolymerAndWalkIdentities.D7
public import DirectedPolymer.PolymerAndWalkIdentities.Proofs.Criterion
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs
@[expose] public section

variable {d : ℕ+}

noncomputable abbrev walkProductLaw (p : PMF (LatticeSite d)) :=
  Measure.infinitePi (fun _ : ℕ => p.toMeasure)

lemma prefixLaw (p : PMF (LatticeSite d)) (n : ℕ) :
    (walkProductLaw p).map (fun b (i : Fin n) => b i.val) =
      Measure.pi (fun _ : Fin n => p.toMeasure) := by
  have h : iIndepFun (fun (j : ℕ) (b : ℕ → LatticeSite d) => b j)
      (walkProductLaw p) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => p.toMeasure)
      (X := fun _ => id) (fun _ => measurable_id)
  have q := (h.precomp (Fin.val_injective (n := n))).map_fun_eq_pi_map
    (fun i => (measurable_pi_apply _).aemeasurable)
  simpa only [walkProductLaw, Measure.infinitePi_map_eval] using q

lemma prefixMass (p : PMF (LatticeSite d)) (n : ℕ) (a : PathIncrements d n) :
    walkProductLaw p {b | (fun i : Fin n => b i.val) = a} = referencePathProbability p a := by
  have hm : Measurable (fun (b : ℕ → LatticeSite d) (i : Fin n) => b i.val) :=
    Measurable.of_eval (fun _ => measurable_pi_apply _)
  rw [← show ((fun (b : ℕ → LatticeSite d) (i : Fin n) => b i.val) ⁻¹' {a}) =
    {b | (fun i : Fin n => b i.val) = a} from rfl, ← Measure.map_apply hm
    (measurableSet_singleton a), prefixLaw, Measure.pi_singleton]
  exact Finset.prod_congr rfl fun i _ => PMF.toMeasure_apply_singleton p _ (measurableSet_singleton _)

abbrev pairPrefix (n : ℕ) (z : (ℕ → LatticeSite d) × (ℕ → LatticeSite d)) :
    PathIncrements d n × PathIncrements d n := (fun i => z.1 i.val, fun i => z.2 i.val)

lemma measurablePairPrefix (n : ℕ) :
    Measurable (pairPrefix (d := d) n) :=
  (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_fst).prodMk
     (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd)

noncomputable abbrev collisionsThrough (n : ℕ)
    (z : (ℕ → LatticeSite d) × (ℕ → LatticeSite d)) :=
  pathCollisionLocalTime n (pairPrefix n z).1 (pairPrefix n z).2

lemma jointPrefixTail (p : PMF (LatticeSite d)) (n k : ℕ) :
    ((walkProductLaw p).prod (walkProductLaw p)) {z | k ≤ collisionsThrough n z} =
    ∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
      if k ≤ pathCollisionLocalTime n a b
      then referencePathProbability p a * referencePathProbability p b else 0 := by
  let E := fun ab : PathIncrements d n × PathIncrements d n =>
    if k ≤ pathCollisionLocalTime n ab.1 ab.2 then pairPrefix n ⁻¹' {ab} else ∅
  have hm : ∀ ab, MeasurableSet (E ab) := by
    intro ab
    unfold E
    split
    · exact measurablePairPrefix n (measurableSet_singleton _)
    · exact MeasurableSet.empty
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro z ha hb
    unfold E at ha hb
    split at ha <;> split at hb <;> try contradiction
    exact hab ((show pairPrefix n z = a from ha).symm.trans hb)
  have he : {z | k ≤ collisionsThrough (d := d) n z} = ⋃ ab, E ab := by
    ext z
    constructor
    · intro h
      apply Set.mem_iUnion.mpr
      refine ⟨pairPrefix n z, ?_⟩
      unfold E
      rw [ite_eq_left (show k ≤ pathCollisionLocalTime n _ _ from h)]
      rfl
    · intro h
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp h
      unfold E at ha
      split at ha
      · rename_i h
        change pairPrefix n z = a at ha
        subst a
        exact h
      · contradiction
  rw [he, measure_iUnion hd hm, ENNReal.tsum_prod']
  refine tsum_congr fun a => tsum_congr fun b => ?_
  simp only [E]
  split
  · have hp : (pairPrefix (d := d) n ⁻¹' {(a,b)}) =
        ({z | (fun i : Fin n => z i.val) = a} ×ˢ {z | (fun i : Fin n => z i.val) = b}) := by
      ext z
      exact Prod.mk.injEq _ _ _ _ |>.to_iff
    rw [hp, Measure.prod_prod, prefixMass, prefixMass]
  · exact measure_empty

lemma countAtPrefix (n : ℕ) (z : (ℕ → LatticeSite d) × (ℕ → LatticeSite d)) :
    collisionsThrough n z = ∑ j ∈ Finset.range n,
      if (∑ i ∈ Finset.range (j+1), z.1 i) = ∑ i ∈ Finset.range (j+1), z.2 i
      then 1 else 0 := by
  have hh (b : ℕ → LatticeSite d) (j : Fin n) :
      pathPosition 0 n 0 (fun i => b i.val)
        ⟨j.val + 1, Nat.zero_le _, j.isLt⟩ = ∑ i ∈ Finset.range (j.val+1), b i := by
    unfold pathPosition
    simp only [zero_add, Nat.sub_zero, Nat.add_le_add_iff_right]
    rw [Fin.sum_univ_eq_sum_range (fun k => if k ≤ j.val then b k else 0)]
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  unfold collisionsThrough pathCollisionLocalTime pairPrefix
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  erw [hh z.1 j, hh z.2 j]

theorem C6 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)),
  let P : Measure (ℕ → LatticeSite d) := Measure.infinitePi (fun _ : ℕ => p.toMeasure)
  let L := fun z : (ℕ → LatticeSite d) × (ℕ → LatticeSite d) =>
    ⨆ n : ℕ, (pathCollisionLocalTime n (fun i => z.1 i.val) (fun i => z.2 i.val) : ℝ≥0∞)
  Measurable L ∧
  (∀ k : ℕ, P.prod P {z | (k : ℝ≥0∞) ≤ L z} = referenceWalkMeetingProbability p ^ k ∧
    P.prod P {z | L z = (k : ℝ≥0∞)} =
      referenceWalkMeetingProbability p ^ k * (1 - referenceWalkMeetingProbability p)) ∧
  P.prod P {z | L z = ∞} = if referenceWalkMeetingProbability p = 1 then 1 else 0
) := by
  intro d p P L
  have hmeas (n : ℕ) : Measurable (collisionsThrough (d := d) n) :=
    (measurable_of_countable (fun ab : PathIncrements d n × PathIncrements d n =>
       pathCollisionLocalTime n ab.1 ab.2)).comp (measurablePairPrefix n)
  have ml : Measurable L :=
    .iSup fun n => (measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp (hmeas n)
  have hm (z : (ℕ → LatticeSite d) × (ℕ → LatticeSite d)) :
      Monotone (fun n => collisionsThrough n z) := by
    intro i j hij
    simp only [countAtPrefix]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hij)
  have below (k : ℕ) (z : (ℕ → LatticeSite d) × (ℕ → LatticeSite d)) :
      (k : ℝ≥0∞) ≤ L z ↔ ∃ n, k ≤ collisionsThrough n z := by
    constructor
    · intro h
      by_contra! hn
      cases k with
      | zero => exact (Nat.not_lt_zero _ (hn 0))
      | succ k =>
        have hu : L z ≤ (k : ℝ≥0∞) := iSup_le fun n =>
          Nat.cast_le.mpr (Nat.le_of_lt_succ (hn n))
        exact (Nat.not_succ_le_self k) (Nat.cast_le (α := ℝ≥0∞) |>.mp (h.trans hu))
    · rintro ⟨n, hn⟩
      exact (Nat.cast_le.mpr hn).trans
        (le_iSup (fun j => (collisionsThrough j z : ℝ≥0∞)) n)
  let A := fun k : ℕ => {z | (k : ℝ≥0∞) ≤ L z}
  have ma (k : ℕ) : MeasurableSet (A k) := measurableSet_le measurable_const ml
  have am : Antitone A := fun i j h _ hz => (Nat.cast_le (α := ℝ≥0∞) |>.mpr h).trans hz
  have ta (k : ℕ) : P.prod P (A k) = referenceWalkMeetingProbability p ^ k := by
    let E := fun n : ℕ => {z | k ≤ collisionsThrough (d := d) n z}
    have me : Monotone E := fun i j h z hz => le_trans hz (hm z h)
    have he : A k = ⋃ n, E n := by
      ext z
      rw [Set.mem_iUnion]
      exact below k z
    rw [he]
    refine tendsto_nhds_unique (tendsto_measure_iUnion_atTop me) ?_
    exact (C5 p k).1.congr' (Eventually.of_forall (fun n => (jointPrefixTail p n k).symm))
  refine ⟨ml, fun k => ⟨ta k, ?_⟩, ?_⟩
  · have he : {z | L z = (k : ℝ≥0∞)} = A k \ A (k+1) := by
      ext z
      change L z = (k : ℝ≥0∞) ↔ (k : ℝ≥0∞) ≤ L z ∧ ¬ ((k+1 : ℕ) : ℝ≥0∞) ≤ L z
      constructor
      · intro h
        rw [h]
        exact ⟨le_rfl, Nat.cast_lt.mpr (Nat.lt_succ_self k) |>.not_ge⟩
      · rintro ⟨h, hn⟩
        refine le_antisymm (iSup_le fun n => Nat.cast_le.mpr ?_) h
        exact Nat.le_of_not_lt fun ht => hn ((below (k+1) z).mpr ⟨n, ht⟩)
    have ne := measure_ne_top (P.prod P) (A k)
    rw [he, measure_sdiff (am k.le_succ) (ma _).nullMeasurableSet (measure_ne_top _ _),
        ta, ta, ENNReal.mul_sub (fun _ _ => (ta k) ▸ ne), mul_one, ← pow_succ]
  · have he : {z | L z = ∞} = ⋂ k, A k := by
      ext z
      simp only [Set.mem_iInter, A, Set.mem_ofPred_eq]
      constructor
      · intro h k
        exact h.symm ▸ le_top
      · intro h
        by_contra hf
        obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hf
        exact hn.not_ge (h n)
    rw [he]
    refine tendsto_nhds_unique (tendsto_measure_iInter_atTop
      (μ := P.prod P) (fun k => (ma k).nullMeasurableSet) am ⟨0, measure_ne_top _ _⟩) ?_
    simp only [Function.comp_def, ta]
    split
    · rename_i h
      simp only [h, one_pow]
      exact tendsto_const_nhds
    · rename_i h
      exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (lt_of_le_of_ne (C3 p).2.1 h)

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs
