module
public import DirectedPolymer.L2AndConcentration.Proofs.Squares
import Mathlib.Tactic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.L2AndConcentration
public section

/-- With uniformly bounded second moments, conditional expectation at every
finite time gives the exact square error against the almost sure limit. -/
theorem martingale_L2_limit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : Martingale f ℱ P) (hg : AEStronglyMeasurable g P)
    (hlim : ∀ᵐ η ∂P, Tendsto (fun k => f k η) atTop (𝓝 (g η)))
    (hb : (⨆ k, eLpNorm (f k) 2 P ^ 2) < ⊤) :
    (∀ k, MemLp (f k) 2 P) ∧ MemLp g 2 P ∧
    Tendsto (fun k => eLpNorm (f k - g) 2 P) atTop (𝓝 0) ∧
    eLpNorm g 2 P ^ 2 = (⨆ k, eLpNorm (f k) 2 P ^ 2) ∧
    ∀ k, eLpNorm (g - f k) 2 P ^ 2 + eLpNorm (f k) 2 P ^ 2 =
      (⨆ j, eLpNorm (f j) 2 P ^ 2) := by
  let M : ℕ → ℝ≥0∞ := fun k => eLpNorm (f k) 2 P ^ 2
  let S := ⨆ k, M k
  let C := S ^ (((2 : ℕ) : ℝ)⁻¹)
  have hC : C < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity) hb.ne
  have hCsq : C ^ 2 = S := ENNReal.rpow_inv_natCast_pow (by decide) S
  have hfc (k : ℕ) : eLpNorm (f k) 2 P ≤ C := by
    have h := ENNReal.rpow_le_rpow (show M k ≤ S from le_iSup M k)
      (by positivity : (0 : ℝ) ≤ ((2 : ℕ) : ℝ)⁻¹)
    dsimp only [M] at h
    rwa [ENNReal.pow_rpow_inv_natCast (by decide)] at h
  have hf2 (k : ℕ) : MemLp (f k) 2 P := (hfc k).trans_lt hC
  have hm (k : ℕ) := (hf2 k).aestronglyMeasurable
  have hgc : eLpNorm g 2 P ≤ C :=
    (Lp.eLpNorm_lim_le_liminf_eLpNorm hm g hg hlim).trans
      (liminf_le_of_frequently_le (Eventually.of_forall hfc).frequently)
  have hg2 : MemLp g 2 P := hgc.trans_lt hC
  have hui := CollisionSecondMoments.uniformIntegrable_of_uniform_eLpNorm_two_bound
    P f hm C hC.ne hfc
  have hgl : g =ᵐ[P] ℱ.limitProcess f P := by
    filter_upwards [hlim, hf.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hui]
      with η hη h'η
    exact tendsto_nhds_unique hη h'η
  have hdist (k : ℕ) : eLpNorm (g - f k) 2 P ^ 2 + M k = eLpNorm g 2 P ^ 2 :=
    square_distance_add ℱ k (hf2 k) hg2 (hf.stronglyAdapted k)
      ((condExp_congr_ae hgl).trans (hf.ae_eq_condExp_limitProcess hui k).symm)
  have hexact : eLpNorm g 2 P ^ 2 = S := by
    refine le_antisymm ((pow_le_pow_left₀ bot_le hgc 2).trans_eq hCsq)
      (iSup_le fun k => ?_)
    exact le_add_self.trans_eq (hdist k)
  have hmono : Monotone M := by
    intro k j hkj
    exact le_add_self.trans_eq (square_distance_add ℱ k (hf2 k) (hf2 j)
      (hf.stronglyAdapted k) (hf.condExp_ae_eq hkj))
  refine ⟨hf2, hg2, ?_, hexact, fun k => (hdist k).trans hexact⟩
  have hsub : Tendsto (fun k => S - M k) atTop (𝓝 (S - S)) :=
    ENNReal.Tendsto.sub tendsto_const_nhds (tendsto_atTop_iSup hmono) (Or.inl hb.ne)
  rw [tsub_self] at hsub
  have ht := hsub.ennrpow_const (((2 : ℕ) : ℝ)⁻¹)
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at ht
  apply ht.congr'
  refine Eventually.of_forall fun k => ?_
  have hmk : M k ≠ ⊤ := ((le_iSup M k).trans_lt hb).ne
  dsimp only
  rw [ENNReal.sub_eq_of_eq_add hmk ((hdist k).trans hexact).symm,
    ENNReal.pow_rpow_inv_natCast (by decide), eLpNorm_sub_comm]

end
end DirectedPolymer.Internal.L2AndConcentration
