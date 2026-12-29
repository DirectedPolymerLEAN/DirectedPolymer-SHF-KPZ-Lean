module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u v w
namespace DirectedPolymer.Internal.Spine.Proofs
public section

/-- Complement events belong to the same independent sigma algebras as the successes. -/
theorem probability_no_success_eq_prod : (
∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  {ι : Type v} [Fintype ι] (A : ι → Set Ω)
  (hA : ∀ i, NullMeasurableSet (A i) P) (hIndep : iIndepSet A P),
  P.real (⋂ i, (A i)ᶜ) = ∏ i, (1 - P.real (A i))
) := by
  intro Ω _ P _ ι _ A hA hIndep
  have hmeas (i : ι) : MeasurableSet[MeasurableSpace.comap (· ∈ A i) ⊤] (A i)ᶜ :=
    ⟨{p : Prop | ¬p}, MeasurableSpace.measurableSet_top, rfl⟩
  rw [measureReal_def, hIndep.iIndep_comap_mem.meas_iInter hmeas, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => probReal_compl_eq_one_sub₀ (hA i)

/-- Retain the individual success probabilities in the exponent. -/
theorem probability_no_success_le_exp_neg_sum : (
∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  {ι : Type v} [Fintype ι] (A : ι → Set Ω)
  (hA : ∀ i, NullMeasurableSet (A i) P) (hIndep : iIndepSet A P),
  P.real (⋂ i, (A i)ᶜ) ≤ Real.exp (-(∑ i, P.real (A i)))
) := by
  intro Ω _ P _ ι _ A hA hIndep
  rw [probability_no_success_eq_prod P A hA hIndep, ← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr measureReal_le_one)
    (fun _ _ => Real.one_sub_le_exp_neg _)

/-- A common lower bound controls each factor, even without identical laws. -/
theorem probability_no_success_le_pow_and_exp : (
∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  {ι : Type v} [Fintype ι] (A : ι → Set Ω)
  (hA : ∀ i, NullMeasurableSet (A i) P) (hIndep : iIndepSet A P)
  (p : ℝ) (hp : ∀ i, p ≤ P.real (A i)),
  P.real (⋂ i, (A i)ᶜ) ≤ (1 - p) ^ Fintype.card ι ∧
  (1 - p) ^ Fintype.card ι ≤ Real.exp (-(Fintype.card ι : ℝ) * p)
) := by
  intro Ω _ P _ ι _ A hA hIndep p hp
  rw [probability_no_success_eq_prod P A hA hIndep]
  have hprod : (1 - p) ^ Fintype.card ι = ∏ _i : ι, (1 - p) := by simp
  rw [hprod]
  constructor
  · exact Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr measureReal_le_one)
      (fun i _ => sub_le_sub_left (hp i) 1)
  · calc
      _ ≤ ∏ _i : ι, Real.exp (-p) :=
        Finset.prod_le_prod₀ (fun i _ => sub_nonneg.mpr ((hp i).trans measureReal_le_one))
          (fun _ _ => Real.one_sub_le_exp_neg p)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul, mul_neg, neg_mul]

/-- Only trials within a fixed test must be independent. -/
theorem probability_some_target_missed_le_card_mul_exp : (
∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  {ι : Type v} [Fintype ι] {κ : Type w} [Fintype κ] (A : κ → ι → Set Ω)
  (hA : ∀ j i, NullMeasurableSet (A j i) P)
  (hIndep : ∀ j, iIndepSet (A j) P)
  (p : ℝ) (hp : ∀ j i, p ≤ P.real (A j i)),
  P.real (⋃ j, ⋂ i, (A j i)ᶜ) ≤
    (Fintype.card κ : ℝ) * Real.exp (-(Fintype.card ι : ℝ) * p)
) := by
  intro Ω _ P _ ι _ κ _ A hA hIndep p hp
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc
    _ ≤ ∑ _j : κ, Real.exp (-(Fintype.card ι : ℝ) * p) := by
      refine Finset.sum_le_sum fun j _ => ?_
      obtain ⟨h₁, h₂⟩ := probability_no_success_le_pow_and_exp P (A j) (hA j) (hIndep j) p (hp j)
      exact h₁.trans h₂
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Integrate over the independent target after bounding each test on its good section.
The same tuple of candidates serves all the tests. -/
theorem probability_some_target_missed_by_independent_samples : (
∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
  {κ : Type w} [Fintype κ] (A : κ → Set (X × Y)) (hA : ∀ j, MeasurableSet (A j))
  (k : ℕ) (b : ℝ),
  (μ.prod (Measure.pi (fun _ : Fin k => ν))).real
    {z | ∃ j, ∀ i, (z.1, z.2 i) ∉ A j} ≤
    (∑ j, μ.real {x | ν.real {y | (x, y) ∈ A j} ≤ b}) +
      (Fintype.card κ : ℝ) * Real.exp (-(k : ℝ) * b)
) := by
  intro X Y _ _ μ _ ν _ κ _ A hA k b
  let samples := Measure.pi (fun _ : Fin k => ν)
  let miss (j : κ) : Set (X × (Fin k → Y)) := {z | ∀ i, (z.1, z.2 i) ∉ A j}
  have oneTest (j : κ) :
      (μ.prod samples).real (miss j) ≤
        μ.real {x | ν.real {y | (x, y) ∈ A j} ≤ b} + Real.exp (-(k : ℝ) * b) := by
    let success (x : X) := Prod.mk x ⁻¹' A j
    let exceptional := {x | ν.real (success x) ≤ b}
    let goodMiss := miss j ∩ Prod.fst ⁻¹' exceptionalᶜ
    have hgood : MeasurableSet goodMiss := by
      have hm : MeasurableSet (miss j) := by
        unfold miss
        rw [Set.ofPred_forall]
        refine MeasurableSet.iInter fun i => ?_
        exact ((hA j).preimage
          (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).compl
      have he : MeasurableSet exceptional := measurableSet_le
        (measurable_measure_prodMk_left (ν := ν) (hA j)).ennreal_toReal measurable_const
      exact hm.inter (he.compl.preimage measurable_fst)
    have hbound : (μ.prod samples).real goodMiss ≤ Real.exp (-(k : ℝ) * b) := by
      apply ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _)
      rw [Measure.prod_apply hgood]
      refine le_trans (lintegral_mono (g := fun _ => ENNReal.ofReal
        (Real.exp (-(k : ℝ) * b))) ?_) (by rw [lintegral_const, measure_univ, mul_one])
      intro x
      change samples (Prod.mk x ⁻¹' goodMiss) ≤ ENNReal.ofReal (Real.exp (-(k : ℝ) * b))
      by_cases hx : x ∈ exceptional
      · have rem : Prod.mk x ⁻¹' goodMiss = ∅ := Set.eq_empty_of_forall_notMem
          fun _ hy => hy.2 hx
        rw [rem, measure_empty]
        exact bot_le
      have hb : b ≤ ν.real (success x) := le_of_not_ge hx
      have hsec : Prod.mk x ⁻¹' goodMiss ⊆ Set.pi Set.univ (fun _ : Fin k => (success x)ᶜ) :=
        fun _ hy i _ => hy.1 i
      refine (measure_mono hsec).trans ?_
      apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top samples _) (Real.exp_nonneg _)).2
      unfold samples
      rw [Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      have hs : MeasurableSet (success x) := (hA j).preimage measurable_prodMk_left
      change ν.real (success x)ᶜ ^ k ≤ _
      rw [probReal_compl_eq_one_sub hs, neg_mul, ← mul_neg, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (sub_nonneg.mpr measureReal_le_one)
        ((sub_le_sub_left hb 1).trans (Real.one_sub_le_exp_neg b)) k
    have hsub : miss j ⊆ (exceptional ×ˢ Set.univ) ∪ goodMiss := by
      intro z hz
      by_cases hx : z.1 ∈ exceptional
      · exact Or.inl ⟨hx, Set.mem_univ _⟩
      · exact Or.inr ⟨hz, hx⟩
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    rw [measureReal_prod_prod, probReal_univ, mul_one]
    exact add_le_add le_rfl hbound
  change (μ.prod samples).real {z | ∃ j, z ∈ miss j} ≤ _
  rw [Set.ofPred_exists]
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum
    (fun j _ => oneTest j)).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end
end DirectedPolymer.Internal.Spine.Proofs
