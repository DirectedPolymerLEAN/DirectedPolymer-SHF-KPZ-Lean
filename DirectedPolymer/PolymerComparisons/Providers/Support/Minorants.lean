module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.PolymerComparisons.Providers.Support.OrderBasic
public import Mathlib.Analysis.Convex.Approximation
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

open DirectedPolymer.Internal.PolymerComparisons.Order

lemma positive_support_line {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (x : ℝ) (hx : x ∈ Set.Ioi (0:ℝ)) (a : ℝ) (ha : a < f x) :
    ∃ b k : ℝ, (∀ y ∈ Set.Ioi (0:ℝ), b + k * y ≤ f y) ∧ a < b + k * x := by
  change 0 < x at hx
  let S := {r : ℝ | ∃ y : ℝ, 0 < y ∧ y < x ∧ r = (f x - f y) / (x-y)}
  have hne : S.Nonempty :=
    ⟨_, x/2, half_pos hx, half_lt_self hx, rfl⟩
  have hu (z : ℝ) (hz : x < z) : (f z - f x) / (z-x) ∈ upperBounds S := by
    rintro _ ⟨y, hy, hyx, rfl⟩
    exact hf.slope_mono_adjacent hy (hx.trans hz) hyx hz
  have hb : BddAbove S := ⟨_, hu (x+1) (by linarith)⟩
  refine ⟨f x - sSup S * x, sSup S, ?_, by linarith⟩
  intro y hy
  rcases lt_trichotomy y x with hl | rfl | hr
  · have h := (div_le_iff₀ (sub_pos.mpr hl)).mp
      (le_csSup hb (show (f x - f y) / (x-y) ∈ S from ⟨y,hy,hl,rfl⟩))
    linarith
  · linarith
  · have h := (le_div_iff₀ (sub_pos.mpr hr)).mp (csSup_le hne (hu y hr))
    linarith

lemma closed_support_line {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    (hc : Continuous f) (x : ℝ) (hx : x ∈ Set.Ici (0:ℝ)) (a : ℝ) (ha : a < f x) :
    ∃ b k : ℝ, (∀ y ∈ Set.Ici (0:ℝ), b + k * y ≤ f y) ∧ a < b + k * x := by
  obtain ⟨z,hz,hz'⟩ := exists_between ha
  obtain ⟨k, b, hb, he⟩ := hf.exists_affine_le_of_lt_real hx hz' isClosed_Ici
    hc.continuousOn.lowerSemicontinuousOn
  exact ⟨b,k,fun y hy => by rw [add_comm]; exact hb y hy, by rw [add_comm, he]; exact hz⟩

lemma convex_approximants {S : Set ℝ} (hs : (1:ℝ) ∈ S) {f : ℝ → ℝ}
    (hl : ∀ x ∈ S, ∀ a < f x, ∃ b k : ℝ, (∀ y ∈ S, b + k*y ≤ f y) ∧ a < b + k*x) :
    ∃ g : ℕ → ℝ → ℝ, (∀ n, ConvexOn ℝ Set.univ (g n)) ∧
      (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], Integrable (id : ℝ → ℝ) μ →
        ∀ n, Integrable (g n) μ) ∧
      (∀ x, Monotone fun n => g n x) ∧ (∀ x ∈ S, ∀ n, g n x ≤ f x) ∧
      (∀ x ∈ S, Tendsto (fun n => g n x) atTop (𝓝 (f x))) := by
  let T := {p : ℝ × ℝ // ∀ y ∈ S, p.1 + p.2 * y ≤ f y}
  obtain ⟨b, k, hb, _⟩ := hl 1 hs (f 1 - 1) (by linarith)
  have : Nonempty T := ⟨⟨(b,k),hb⟩⟩
  let t := TopologicalSpace.denseSeq T
  let u := fun i => (t i).val.1
  let L := fun i => (t i).val.2 • ContinuousLinearMap.id ℝ ℝ
  let g := fun n x => (Finset.range (n+1)).sup' Finset.nonempty_range_add_one
    (fun i => u i + L i x)
  have hm (x : ℝ) : Monotone fun n => g n x :=
    fun _ _ h => Finset.sup'_mono _ (Finset.range_mono (Nat.add_le_add_right h 1)) _
  have hle (x : ℝ) (hx : x ∈ S) (n : ℕ) : g n x ≤ f x :=
    (Finset.sup'_le_iff _ _).mpr fun i _ => (t i).property x hx
  refine ⟨g,fun n => convexOn_finset_sup'_affine _ _ u L, ?_,hm,hle,?_⟩
  · intro μ hμ h n
    exact integrable_finset_sup'_affine h _ _ u L
  intro x hx
  refine tendsto_order.mpr ⟨?_, fun a ha => Eventually.of_forall fun n => (hle x hx n).trans_lt ha⟩
  intro a ha
  obtain ⟨b',k',hb',ha'⟩ := hl x hx a ha
  have ho : IsOpen {p : T | a < p.val.1 + p.val.2 * x} :=
    isOpen_lt continuous_const (by fun_prop)
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq T).exists_mem_open ho
    ⟨⟨(b',k'),hb'⟩,ha'⟩
  have ha'' : a < u i + L i x := hi
  filter_upwards [eventually_ge_atTop i] with n hn
  exact ha''.trans_le (Finset.le_sup' (fun j => u j + L j x) (Finset.mem_range.mpr (by omega : i < n+1)))

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
