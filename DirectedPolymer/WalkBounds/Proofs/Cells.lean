module
public import DirectedPolymer.Spine.Proofs.BlockConditional
public import DirectedPolymer.ReferenceWalkEstimates.Proofs.WalkIdentities
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import DirectedPolymer.ReferenceWalk.CoarseLatticeCell
public import DirectedPolymer.WalkBounds.Proofs.Displacement
public import DirectedPolymer.ShortBlockTails.Proofs.Spatial
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.WalkBounds.Proofs
public section
open DirectedPolymer.Internal.Spine.Proofs

/-- Starting at an arbitrary offset costs at most one cell in the displacement. -/
theorem cell_distance {d : ℕ+} {l : ℕ+} {u y x z : LatticeSite d}
    (hx : x ∈ coarseLatticeCell l u) (hz : z ∈ coarseLatticeCell l (u+y)) :
    (l.val : ℝ) * max (‖y‖ - 1) 0 ≤ ‖z - x‖ := by
  let : Nonempty (Fin d.val) := ⟨⟨0,d.property⟩⟩
  obtain ⟨b, hb⟩ := (IsGreatest.pi_norm y).1
  change ‖y b‖ = ‖y‖ at hb
  rw [← hb, Int.norm_eq_abs]
  apply le_trans _ (norm_le_pi_norm (z-x) b)
  rw [Int.norm_eq_abs, Pi.sub_apply, Int.cast_sub]
  have h₁ : (l.val : ℝ) * (u b : ℝ) ≤ (x b : ℝ) := by exact_mod_cast (hx b).1
  have h₂ : (x b : ℝ) < (l.val : ℝ) * ((u b : ℝ) + 1) := by exact_mod_cast (hx b).2
  have h₃ : (l.val : ℝ) * ((u b : ℝ) + y b) ≤ z b := by exact_mod_cast (hz b).1
  have h₄ : (z b : ℝ) < (l.val : ℝ) * ((u b : ℝ) + y b + 1) := by exact_mod_cast (hz b).2
  rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_zero]
  refine max_le ?_ (abs_nonneg _)
  rcases le_total 0 (y b : ℝ) with h|h
  · rw [abs_of_nonneg h]
    apply le_trans _ (le_abs_self _)
    linarith only [h₂,h₃]
  · rw [abs_of_nonpos h]
    apply le_trans _ (neg_le_abs _)
    linarith only [h₁,h₄]

theorem referenceWalk_probability_coarseLatticeCell_le : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (c : ℝ≥0) (hc : 0 < c)
  (hSub : ∀ b : Fin d.val,
    HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
  (l n : ℕ+) (hn : n.val ≤ l.val ^ 2)
  (u y x : LatticeSite d) (hx : x ∈ coarseLatticeCell l u),
  let μ := Measure.pi (fun _ : Fin (n.val - 0) => p.toMeasure)
  μ.real {a | pathPosition 0 n.val x a ⟨n.val, Nat.zero_le _, le_rfl⟩ ∈
      coarseLatticeCell l (u + y)} ≤
    2 * (d.val : ℝ) *
      Real.exp (-((max (‖y‖ - 1) 0) ^ 2) / (2 * (c : ℝ)))
) := by
  intro d p c hc hSub l n hn u y x hx
  let i : Set.Icc 0 n.val := ⟨0,le_rfl,Nat.zero_le _⟩
  let j : Set.Icc 0 n.val := ⟨n.val,Nat.zero_le _,le_rfl⟩
  let s := max (‖y‖ - 1) 0
  have h := referenceWalk_displacement_le_of_subgaussian p c hc hSub 0 n.val x i j
    n.property ((l.val : ℝ) * s) (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
  apply le_trans _ (h.trans _)
  · refine measureReal_mono ?_
    intro a ha
    have h₀ : pathPosition 0 n.val x a i = x := by simp [i, pathPosition]
    change _ ≤ ‖pathPosition 0 n.val x a j - pathPosition 0 n.val x a i‖
    rw [h₀]
    exact cell_distance hx ha
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    change -(((l.val : ℝ) * s)^2) / (2 * (c : ℝ) * (n.val : ℝ)) ≤
      -(s^2) / (2 * (c : ℝ))
    have hc' : (0 : ℝ) < c := by exact_mod_cast hc
    have hn' : (0 : ℝ) < n.val := by exact_mod_cast n.property
    have hle : (n.val : ℝ) ≤ (l.val : ℝ)^2 := by exact_mod_cast hn
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hle (sq_nonneg s)]

/-- A single polynomial majorant works sufficiently far from the starting cell. -/
theorem eventual_cell_estimate (d : ℕ+) (c θ : ℝ) (hc : 0 < c) (hθ : 0 < θ) :
    ∀ᶠ s : ℝ in atTop,
      (2 * (d.val : ℝ) * Real.exp (-((max (s-1) 0)^2) / (2*c))) ^ θ ≤
        (1+s) ^ (-((d.val : ℝ)+2)) := by
  have hd : 0 < (d.val : ℝ) := by exact_mod_cast d.property
  have hC : 0 < (2 * (d.val : ℝ)) ^ θ := by positivity
  have hsmall := (isLittleO_exp_neg_mul_rpow_atTop
    (a := θ / (2*c)) (by positivity) (-((d.val : ℝ)+2))).bound (inv_pos.mpr hC)
  have ht : Tendsto (fun s : ℝ => 1 + s) atTop atTop :=
    tendsto_atTop_mono (fun s => le_add_of_nonneg_left zero_le_one) tendsto_id
  filter_upwards [eventually_ge_atTop (3 : ℝ), ht.eventually hsmall] with s hs hx
  have hp : 0 < 1+s := by linarith
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.rpow_pos_of_pos hp _)] at hx
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, mul_comm,
    ← le_div_iff₀ hC, div_eq_inv_mul _ ((2 * (d.val : ℝ)) ^ θ)]
  apply le_trans _ hx
  apply Real.exp_le_exp.mpr
  rw [max_eq_left (by linarith : 0 ≤ s-1)]
  have hle : 1+s ≤ (s-1)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ s by linarith) (show 0 ≤ s - 3 by linarith)]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hle hθ.le, hle]

theorem referenceWalk_coarseLatticeCell_fractional_moment_tail : (
∀ (d : ℕ+) (c : ℝ≥0) (hc : 0 < c)
  (θ ε : ℝ) (hθ : 0 < θ) (hε : 0 < ε),
  ∃ R : ℕ, 0 < R ∧
    ∀ (p : PMF (LatticeSite d))
      (hSub : ∀ b : Fin d.val,
        HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
      (l n : ℕ+) (hn : n.val ≤ l.val ^ 2) (u : LatticeSite d),
      let μ := Measure.pi (fun _ : Fin (n.val - 0) => p.toMeasure)
      (∑' y : {y : LatticeSite d // (R : ℝ) ≤ ‖y‖},
        (⨆ x : ↥(coarseLatticeCell l u),
          μ {a | pathPosition 0 n.val x.val a ⟨n.val, Nat.zero_le _, le_rfl⟩ ∈
            coarseLatticeCell l (u + y.val)}) ^ θ) ≤ ENNReal.ofReal ε
) := by
  intro d c hc θ ε hθ hε
  let f (z : LatticeSite d) := (1+‖z‖) ^ (-((d.val : ℝ)+2))
  have hs : Summable f := ShortBlockTails.Proofs.summable_spatial_weight d
  have hf : (∑' z, ENNReal.ofReal (f z)) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => by unfold f; positivity) hs]
    exact ENNReal.ofReal_ne_top
  obtain ⟨F,hF⟩ := ((ENNReal.tendsto_tsum_compl_atTop_zero hf).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  obtain ⟨M,hM⟩ := (F.finite_toSet.image (fun y => ‖y‖)).bddAbove
  obtain ⟨S,hS⟩ := eventually_atTop.1
    (eventual_cell_estimate d c θ (by exact_mod_cast hc) hθ)
  obtain ⟨R,hR⟩ := exists_nat_gt (max (max M S) 0)
  have rp := (le_max_right (max M S) 0).trans_lt hR
  have rm := (le_max_left M S).trans_lt ((le_max_left _ _).trans_lt hR)
  have rs := (le_max_right M S).trans_lt ((le_max_left _ _).trans_lt hR)
  refine ⟨R, by exact_mod_cast rp, ?_⟩
  intro p hSub l n hn u
  let D := {y : LatticeSite d // (R : ℝ) ≤ ‖y‖}
  have hout (y : D) : y.val ∉ F := by
    intro h
    exact ((rm.trans_le y.property).not_ge (hM ⟨y.val,h,rfl⟩))
  let incl (y : D) : {y : LatticeSite d // y ∉ F} := ⟨y.val,hout y⟩
  have hi : Function.Injective incl := fun _ _ h => Subtype.ext (congrArg (fun z : {y : LatticeSite d // y ∉ F} => z.val) h)
  refine le_trans ?_ ((ENNReal.tsum_comp_le_tsum_of_injective hi
    (fun z => ENNReal.ofReal (f z.val))).trans hF.le)
  refine ENNReal.tsum_le_tsum fun y => ?_
  let A := 2 * (d.val : ℝ) *
    Real.exp (-((max (‖y.val‖-1) 0)^2) / (2*(c : ℝ)))
  have hA : 0 ≤ A := by unfold A; positivity
  apply le_trans _ (ENNReal.ofReal_le_ofReal (hS ‖y.val‖ (rs.le.trans y.property)))
  rw [← ENNReal.ofReal_rpow_of_nonneg hA hθ.le]
  refine ENNReal.rpow_le_rpow (iSup_le fun x => ?_) hθ.le
  apply (ENNReal.le_ofReal_iff_toReal_le (by finiteness) hA).mpr
  exact referenceWalk_probability_coarseLatticeCell_le p c hc hSub l n hn u y.val x.val x.property

end
end DirectedPolymer.Internal.WalkBounds.Proofs
