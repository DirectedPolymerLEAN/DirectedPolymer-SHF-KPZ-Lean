module

public import DirectedPolymer.PredictiveOverlapAndSecondMoments
public import DirectedPolymer.OverlapAndLayerRemoval
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FiniteVolume.Identities
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Martingale.OptionalStopping

public import DirectedPolymer.EndpointOverlapAndWeakDisorder.Providers.Support.MartOrth
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
@[expose] public section


variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Center a square-integrable variable and multiply by a bounded
predictable coefficient. Orthogonality can only decrease the square integral. -/
theorem weighted_center (F : Filtration ℕ mΩ) (n : ℕ) (t D I : Ω → ℝ)
    (ht : Measurable[F n] t) (htb : ∀ η, t η ∈ Set.Icc (0:ℝ) 1)
    (hm : Measurable[F (n+1)] D) (hL : MemLp D 2 P)
    (hi : Measurable[F n] I) (hb : ∀ η, I η ∈ Set.Icc (0:ℝ) 1)
    (B : ℝ) (h : ∀ᵐ η ∂P, P[fun ξ => D ξ ^ 2 | F n] η ≤ B * I η) :
    let X := fun η => t η * (D η - P[D | F n] η)
    Measurable[F (n+1)] X ∧ MemLp X 2 P ∧ (P[X | F n] =ᵐ[P] 0) ∧
      Integrable (fun η => t η^2 * I η) P ∧
      (∫ η, X η ^ 2 ∂P) ≤ B * (∫ η, t η^2 * I η ∂P) := by
  intro X
  let d := P[D | F n]
  have hd : Measurable[F n] d := stronglyMeasurable_condExp.measurable
  have ht' := ht.mono (F.le n) le_rfl
  have hwt : MemLp t ∞ P := MemLp.of_bound ht'.aestronglyMeasurable 1
    (Eventually.of_forall fun η => by rw [Real.norm_of_nonneg (htb η).1]; exact (htb η).2)
  have hD : MemLp (t * D) 2 P := hwt.mul hL
  have hd' : MemLp (t * d) 2 P := hwt.mul (hL.condExp (by norm_num))
  have he : X = t * D - t * d := funext fun η => mul_sub _ _ _
  have hf : StronglyMeasurable[F n] (t * d) := (ht.mul hd).stronglyMeasurable
  have hE : P[t * D | F n] =ᵐ[P] t * d :=
    condExp_mul_of_stronglyMeasurable_left ht.stronglyMeasurable (hD.integrable (by norm_num))
      (hL.integrable (by norm_num))
  have hq : Integrable (fun η => t η^2 * I η) P := by
    apply (integrable_const (1:ℝ)).mono'
      (((ht'.pow_const 2).mul (hi.mono (F.le n) le_rfl)).aestronglyMeasurable)
    refine Eventually.of_forall fun η => ?_
    change ‖t η ^ 2 * I η‖ ≤ 1
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hb η).1)]
    exact (mul_le_of_le_one_left (hb η).1 (pow_le_one₀ (htb η).1 (htb η).2)).trans (hb η).2
  refine ⟨(ht.mono (F.mono (Nat.le_succ n)) le_rfl).mul
    (hm.sub (hd.mono (F.mono (Nat.le_succ n)) le_rfl)),he.symm ▸ hD.sub hd',?_,hq,?_⟩
  · rw [he]
    refine (condExp_sub (hD.integrable (by norm_num)) (hd'.integrable (by norm_num)) _).trans ?_
    rw [condExp_of_stronglyMeasurable (F.le n) hf (hd'.integrable (by norm_num))]
    filter_upwards [hE] with η hη
    simp only [Pi.sub_apply,hη,sub_self,Pi.zero_apply]
  have hle := square_sub_integral F n hd' hD hf hE
  rw [he]
  refine (le_add_of_nonneg_right (integral_nonneg (fun η => sq_nonneg ((t*d) η)))).trans
    (hle.le.trans ?_)
  have heq : (fun η => (t * D) η ^ 2) = (fun η => t η ^ 2) * (fun η => D η ^ 2) :=
    funext fun _ => mul_pow _ _ _
  have hE' := condExp_mul_of_stronglyMeasurable_left (ht.pow_const 2).stronglyMeasurable
    (show Integrable ((fun η => t η ^ 2) * (fun η => D η ^ 2)) P by rw [← heq]; exact hD.integrable_sq)
    hL.integrable_sq
  rw [← integral_condExp (F.le n), ← integral_const_mul]
  apply integral_mono_ae integrable_condExp (hq.const_mul B)
  filter_upwards [h,heq.symm ▸ hE'] with η hη heη
  rw [heη]
  simp only [Pi.mul_apply]
  linarith only [mul_le_mul_of_nonneg_left hη (sq_nonneg (t η))]


theorem sum_predictable_weights (I : ℕ → ℝ) (hn : ∀ i, 0 ≤ I i) (N : ℕ) :
    (∑ n ∈ Finset.range N, ((1 + ∑ i ∈ Finset.range (n+1), I i)⁻¹)^2 * I n) ≤ 1 := by
  let d := fun n => 1 + ∑ i ∈ Finset.range n, I i
  have hd n : 0 < d n := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => hn i)
  have hstep n : ((d (n+1))⁻¹)^2 * I n ≤ (d n)⁻¹ - (d (n+1))⁻¹ := by
    have E : d (n+1) = d n + I n := by dsimp only [d]; rw [Finset.sum_range_succ,add_assoc]
    have ha := hd n
    have hb := hd (n+1)
    field_simp
    rw [E]
    nlinarith only [sq_nonneg (I n)]
  refine (Finset.sum_le_sum fun n _ => hstep n).trans ?_
  rw [Finset.sum_range_sub']
  exact (sub_le_self _ (inv_pos.mpr (hd N)).le).trans (by simp [d])

/-- Use the new cumulative overlap in the denominator: it is already
known just before the new disorder is sampled. -/
theorem normalized_convergence (F : Filtration ℕ mΩ) (D I : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable[F (n+1)] (D n)) (hL : ∀ n, MemLp (D n) 2 P)
    (hi : ∀ n, Measurable[F n] (I n)) (hb : ∀ n η, I n η ∈ Set.Icc (0:ℝ) 1)
    (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ n, ∀ᵐ η ∂P, P[fun ξ => D n ξ ^ 2 | F n] η ≤ B * I n η) :
    let X := fun n η => D n η - P[D n | F n] η
    let t := fun (n : ℕ) η => (1 + ∑ i ∈ Finset.range (n+1), I i η)⁻¹
    ∀ᵐ η ∂P, Summable (fun n => (t n η * X n η)^2) ∧
      ∃ L : ℝ, Tendsto (fun N => ∑ n ∈ Finset.range N, t n η * X n η) atTop (𝓝 L) := by
  intro X t
  have ht n : Measurable[F n] (t n) := by
    let : MeasurableSpace Ω := F n
    exact (measurable_const.add (Finset.measurable_fun_sum _ fun i h' =>
      (hi i).mono (F.mono (Nat.le_of_lt_succ (Finset.mem_range.mp h'))) le_rfl)).inv
  have htb n η : t n η ∈ Set.Icc (0:ℝ) 1 := by
    have hn : 0 ≤ ∑ i ∈ Finset.range (n+1), I i η := Finset.sum_nonneg fun i _ => (hb i η).1
    exact ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩
  have hw n := weighted_center F n (t n) (D n) (I n) (ht n) (htb n) (hm n) (hL n)
    (hi n) (hb n) B (h n)
  apply convergent_differences F (fun n η => t n η * X n η) (fun n => (hw n).1)
    (fun n => (hw n).2.1) (fun n => (hw n).2.2.1) (B := B)
  intro N
  refine (Finset.sum_le_sum fun n _ => (hw n).2.2.2.2).trans ?_
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun n _ => (hw n).2.2.2.1)]
  apply mul_le_of_le_one_right hB
  have hle : (∫ η, ∑ n ∈ Finset.range N, t n η ^ 2 * I n η ∂P) ≤ ∫ _ : Ω, (1:ℝ) ∂P :=
    integral_mono (integrable_finsetSum _ (fun n _ => (hw n).2.2.2.1))
      (integrable_const _) (fun η => sum_predictable_weights _ (fun n => (hb n η).1) N)
  simpa only [integral_const,probReal_univ,one_smul] using hle

end
end DirectedPolymer.Internal.EndpointOverlapAndWeakDisorder
