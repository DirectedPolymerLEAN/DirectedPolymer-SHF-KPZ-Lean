module

public import DirectedPolymer.RenewalCounts.Proofs.Estimates.GapMoment
public import Mathlib.MeasureTheory.Constructions.Pi
public import DirectedPolymer.Frozen.FractionalMoments.FinitePowerSum
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-! Adapted from the author’s independently reviewed Path Overlap renewal-decay
formalization (6 December 2026). Source and implementation credit are recorded
in docs/SOURCES.md.
No paper module is imported.

 Fractional moments of the actual first-m gap sum under a finite iid law. -/

open scoped BigOperators Classical ENNReal
open MeasureTheory

namespace DirectedPolymer.Internal.RenewalCounts.Estimates
public section

/-- Sum the coordinates with index below m. For m ≤ n these are the first m gaps;
for m > n this sums all n available gaps. -/
@[expose] noncomputable def gapPrefixSum {n : ℕ}
    (r : Fin n → ℕ+) (m : ℕ) : ℕ :=
  ∑ j : Fin n, if j.val < m then (r j : ℕ) else 0

theorem gap_prefix_sum_cast {n : ℕ} (r : Fin n → ℕ+) (m : ℕ) :
    (gapPrefixSum r m : ℝ) =
      ∑ j : Fin n, if j.val < m then (r j : ℝ) else 0 := by
  simp only [gapPrefixSum, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]

theorem finite_rpow_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ q ≤ ∑ i ∈ s, (f i) ^ q := by
  have h := DirectedPolymer.rpow_sum_abs_le_sum_rpow_abs s f q hq0 hq1
  have hleft : (∑ i ∈ s, |f i|) = ∑ i ∈ s, f i :=
    Finset.sum_congr rfl (fun i hi => abs_of_nonneg (hf i hi))
  have hright : (∑ i ∈ s, Real.rpow |f i| q) = ∑ i ∈ s, Real.rpow (f i) q :=
    Finset.sum_congr rfl (fun i hi => congrArg (fun x : ℝ => Real.rpow x q)
      (abs_of_nonneg (hf i hi)))
  rw [hleft, hright] at h
  exact h

theorem gap_prefix_power_le {n : ℕ} (r : Fin n → ℕ+) (m : ℕ)
    (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (gapPrefixSum r m : ℝ) ^ q ≤
      ∑ j : Fin n, if j.val < m then (r j : ℝ) ^ q else 0 := by
  rw [gap_prefix_sum_cast]
  have hs := finite_rpow_sum_le Finset.univ
    (fun j : Fin n => if j.val < m then (r j : ℝ) else 0) q hq0 hq1
    (by intro j _; split_ifs <;> positivity)
  apply hs.trans_eq
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val < m
  · simp only [hj, ite_true]
  · simp only [hj, ite_false, Real.zero_rpow hq0.ne']

theorem coordinate_gap_power_integrable (K : PMF ℕ+) (q : ℝ) (n : ℕ) :
    letI : MeasurableSpace ℕ+ := ⊤
    Integrable (fun n : ℕ+ => (n : ℝ) ^ q) K.toMeasure →
    ∀ j : Fin n,
      Integrable (fun r : Fin n → ℕ+ => (r j : ℝ) ^ q)
        (Measure.pi (fun _ : Fin n => K.toMeasure)) := by
  let : MeasurableSpace ℕ+ := ⊤
  intro hi j
  have hp := measurePreserving_eval (μ := fun _ : Fin n => K.toMeasure) j
  exact hp.integrable_comp_of_integrable hi

theorem coordinate_gap_power_integral (K : PMF ℕ+) (q : ℝ) (n : ℕ)
    (j : Fin n) :
    letI : MeasurableSpace ℕ+ := ⊤
    Integrable (fun n : ℕ+ => (n : ℝ) ^ q) K.toMeasure →
    (∫ r : Fin n → ℕ+, (r j : ℝ) ^ q
      ∂Measure.pi (fun _ : Fin n => K.toMeasure)) =
        ∫ n : ℕ+, (n : ℝ) ^ q ∂K.toMeasure := by
  let : MeasurableSpace ℕ+ := ⊤
  intro hi
  have hp := measurePreserving_eval (μ := fun _ : Fin n => K.toMeasure) j
  have hmeas : AEStronglyMeasurable (fun n : ℕ+ => (n : ℝ) ^ q)
      (Measure.map (Function.eval j) (Measure.pi (fun _ : Fin n => K.toMeasure))) := by
    rw [hp.map_eq]
    exact hi.aestronglyMeasurable
  have he := integral_map hp.measurable.aemeasurable hmeas
  rw [hp.map_eq] at he
  exact he.symm

theorem prefix_filter_card_le (n m : ℕ) :
    (Finset.univ.filter (fun j : Fin n => j.val < m)).card ≤ m := by
  let s := Finset.univ.filter (fun j : Fin n => j.val < m)
  have hsub : s.image Fin.val ⊆ Finset.range m := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  calc
    s.card = (s.image Fin.val).card :=
      (Finset.card_image_of_injective s Fin.val_injective).symm
    _ ≤ (Finset.range m).card := Finset.card_le_card hsub
    _ = m := Finset.card_range m

theorem gap_prefix_fractional_moment (K : PMF ℕ+) (q : ℝ)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (n m : ℕ) :
    letI : MeasurableSpace ℕ+ := ⊤
    Integrable (fun n : ℕ+ => (n : ℝ) ^ q) K.toMeasure →
      Integrable (fun r : Fin n → ℕ+ => (gapPrefixSum r m : ℝ) ^ q)
        (Measure.pi (fun _ : Fin n => K.toMeasure)) ∧
      (∫ r : Fin n → ℕ+, (gapPrefixSum r m : ℝ) ^ q
          ∂Measure.pi (fun _ : Fin n => K.toMeasure)) ≤
        (m : ℝ) * (∫ n : ℕ+, (n : ℝ) ^ q ∂K.toMeasure) := by
  let : MeasurableSpace ℕ+ := ⊤
  intro hi
  let μ := Measure.pi (fun _ : Fin n => K.toMeasure)
  let s := Finset.univ.filter (fun j : Fin n => j.val < m)
  let F (r : Fin n → ℕ+) := (gapPrefixSum r m : ℝ) ^ q
  let G (r : Fin n → ℕ+) := ∑ j ∈ s, (r j : ℝ) ^ q
  have hcoord (j : Fin n) : Integrable (fun r : Fin n → ℕ+ => (r j : ℝ) ^ q) μ :=
    coordinate_gap_power_integrable K q n hi j
  have hcoordint (j : Fin n) :
      (∫ r : Fin n → ℕ+, (r j : ℝ) ^ q ∂μ) =
        ∫ n : ℕ+, (n : ℝ) ^ q ∂K.toMeasure :=
    coordinate_gap_power_integral K q n j hi
  have hG : Integrable G μ := integrable_finsetSum s (fun j _ => hcoord j)
  have hFG (r : Fin n → ℕ+) : F r ≤ G r := by
    simpa only [G, s, Finset.sum_filter] using gap_prefix_power_le r m q hq0 hq1
  have hF : Integrable F μ := hG.mono'
    (measurable_of_countable _).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun r => by
      simpa only [F, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) q)] using hFG r))
  refine ⟨hF, ?_⟩
  calc
    (∫ r, F r ∂μ) ≤ ∫ r, G r ∂μ := integral_mono hF hG hFG
    _ = (s.card : ℝ) * (∫ n : ℕ+, (n : ℝ) ^ q ∂K.toMeasure) := by
      rw [show G = fun r => ∑ j ∈ s, (r j : ℝ) ^ q from rfl,
        integral_finsetSum s (fun j _ => hcoord j)]
      simp only [hcoordint, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) * (∫ n : ℕ+, (n : ℝ) ^ q ∂K.toMeasure) := by
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast prefix_filter_card_le n m
      · exact integral_nonneg (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) q)

end
end DirectedPolymer.Internal.RenewalCounts.Estimates
