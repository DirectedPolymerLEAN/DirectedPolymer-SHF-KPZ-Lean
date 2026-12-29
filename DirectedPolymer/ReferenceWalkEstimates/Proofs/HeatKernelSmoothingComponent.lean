module

public import DirectedPolymer.ReferenceWalkEstimates.Proofs.HeatKernelFiniteKernelEmbedding
public import DirectedPolymer.ReferenceWalkEstimates.Proofs.HeatKernelSupportGeometry
public import DirectedPolymer.ReferenceWalkEstimates.Proofs.HeatKernelCoordinateProduct
public import DirectedPolymer.ReferenceWalkEstimates.Proofs.HeatKernelSmoothingDecay
import Mathlib.Tactic

/-! Extract a finite positive smoothing component from an arbitrary increment law.
Only finitely many strictly positive supported atoms are used; no jump moment or
finite-support assumption is imposed on the original probability distribution. -/

open scoped BigOperators ENNReal Classical
namespace DirectedPolymer.ReferenceWalkEstimates
public section

@[expose] noncomputable def twoPointKernel {G : Type*} [AddCommGroup G]
    (a b : G) : FiniteKernel G :=
  (1/2 : ℝ) • (AddMonoidAlgebra.single (a+a) 1 + AddMonoidAlgebra.single (b+b) 1)

theorem twoPointKernel_nonneg {G : Type*} [AddCommGroup G] (a b : G) :
    ∀ z, 0 ≤ (twoPointKernel a b).coeff z := by
  apply finiteKernel_smul_nonneg _ (by norm_num)
  apply finiteKernel_add_nonneg
  · exact finiteKernel_single_nonneg _ zero_le_one
  · exact finiteKernel_single_nonneg _ zero_le_one

theorem twoPointKernel_weighted {G : Type*} [AddCommGroup G] (a b : G) (u : ℝ) :
    (2*u^2) • twoPointKernel a b =
      (AddMonoidAlgebra.single a u : FiniteKernel G)^2 +
        (AddMonoidAlgebra.single b u : FiniteKernel G)^2 := by
  rw [twoPointKernel, smul_smul]
  have h : (2*u^2) * (1/2 : ℝ) = u^2 := by ring
  rw [h, smul_add]
  simp only [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one,
    AddMonoidAlgebra.single_pow, two_nsmul]

theorem convolutionKernel_ofFiniteKernel_congr {G : Type*} [AddCommGroup G]
    (f g : FiniteKernel G) (hf : ∀ z, 0 ≤ f.coeff z) (hg : ∀ z, 0 ≤ g.coeff z)
    (h : f=g) : ConvolutionKernel.ofFiniteKernel f hf =
      ConvolutionKernel.ofFiniteKernel g hg := by
  ext z
  simp only [ConvolutionKernel.coeff_ofFiniteKernel]
  rw [h]

theorem twoPointKernel_weighted_le {d : ℕ+} (p : PMF (LatticeSite d))
    (a b : LatticeSite d) (hab : a ≠ b) (u : ℝ) (hu : 0 ≤ u)
    (ha : u ≤ (p a).toReal) (hb : u ≤ (p b).toReal) :
    ConvolutionKernel.single 0 (ENNReal.ofReal (2*u^2)) *
      ConvolutionKernel.ofFiniteKernel (twoPointKernel a b) (twoPointKernel_nonneg a b) ≤
      (ConvolutionKernel.ofFunction p)^2 := by
  let A : ConvolutionKernel (LatticeSite d) := ConvolutionKernel.single a (ENNReal.ofReal u)
  let B : ConvolutionKernel (LatticeSite d) := ConvolutionKernel.single b (ENNReal.ofReal u)
  have ha' : ENNReal.ofReal u ≤ p a := by
    rw [← ENNReal.ofReal_toReal (p.apply_ne_top a)]
    exact ENNReal.ofReal_le_ofReal ha
  have hb' : ENNReal.ofReal u ≤ p b := by
    rw [← ENNReal.ofReal_toReal (p.apply_ne_top b)]
    exact ENNReal.ofReal_le_ofReal hb
  have hbase : A+B ≤ ConvolutionKernel.ofFunction p := by
    intro z
    simp only [A, B, ConvolutionKernel.coeff_add, ConvolutionKernel.coeff_single,
      ConvolutionKernel.coeff_ofFunction]
    by_cases hza : z=a
    · subst z
      simpa only [ite_true, hab, ite_false, add_zero] using ha'
    · by_cases hzb : z=b
      · subst z
        simpa only [hza, ite_false, ite_true, zero_add] using hb'
      · simp only [hza,hzb,ite_false,add_zero,zero_le]
  have hdiag : A^2+B^2 ≤ (A+B)^2 := by
    have h : (A+B)^2 = (A^2+B^2)+(A*B+B*A) := by ring
    rw [h]
    intro z
    simp only [ConvolutionKernel.coeff_add]
    exact le_add_of_nonneg_right zero_le
  have hweighted :
      ConvolutionKernel.single 0 (ENNReal.ofReal (2*u^2)) *
        ConvolutionKernel.ofFiniteKernel (twoPointKernel a b) (twoPointKernel_nonneg a b) =
      A^2+B^2 := by
    rw [← ConvolutionKernel.ofFiniteKernel_smul (2*u^2) (by positivity)
      (twoPointKernel a b) (twoPointKernel_nonneg a b)]
    let fa : FiniteKernel (LatticeSite d) := AddMonoidAlgebra.single a u
    let fb : FiniteKernel (LatticeSite d) := AddMonoidAlgebra.single b u
    have hfa : ∀ z, 0 ≤ fa.coeff z := finiteKernel_single_nonneg a hu
    have hfb : ∀ z, 0 ≤ fb.coeff z := finiteKernel_single_nonneg b hu
    have hfp := finiteKernel_add_nonneg (fa^2) (fb^2)
      (finiteKernel_pow_nonneg fa hfa 2) (finiteKernel_pow_nonneg fb hfb 2)
    trans ConvolutionKernel.ofFiniteKernel (fa^2+fb^2) hfp
    · exact convolutionKernel_ofFiniteKernel_congr _ _ _ _ (twoPointKernel_weighted a b u)
    · rw [ConvolutionKernel.ofFiniteKernel_add (fa^2) (fb^2)
          (finiteKernel_pow_nonneg fa hfa 2) (finiteKernel_pow_nonneg fb hfb 2),
        ConvolutionKernel.ofFiniteKernel_pow fa hfa 2,
        ConvolutionKernel.ofFiniteKernel_pow fb hfb 2,
        ConvolutionKernel.ofFiniteKernel_single a u hu,
        ConvolutionKernel.ofFiniteKernel_single b u hu]
  rw [hweighted]
  exact hdiag.trans (ConvolutionKernel.pow_mono hbase 2)

theorem convolutionKernel_prod_mono {G ι : Type*} [AddCommGroup G]
    (s : Finset ι) (f g : ι → ConvolutionKernel G)
    (h : ∀ i ∈ s, f i ≤ g i) : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, le_refl]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact ConvolutionKernel.mul_mono (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem convolutionKernel_single_zero_prod {G ι : Type*} [AddCommGroup G]
    (s : Finset ι) (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) :
    (∏ i ∈ s, ConvolutionKernel.single (0:G) (ENNReal.ofReal (q i))) =
      ConvolutionKernel.single 0 (ENNReal.ofReal (∏ i ∈ s, q i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, ENNReal.ofReal_one, ConvolutionKernel.single_zero_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ih,
      ConvolutionKernel.single_mul_single, zero_add, ENNReal.ofReal_mul (hq i)]

theorem twoPointKernel_eq_mapped_axis {d : ℕ+} {k : ℕ}
    (a₀ : LatticeSite d) (a : Fin k → LatticeSite d) (i : Fin k) :
    AddMonoidAlgebra.single (a i+a₀) (1:ℝ) *
      kernelMap (directionMap (fun j => a j-a₀)) (axisKernel i) =
      twoPointKernel a₀ (a i) := by
  rw [axisKernel, kernelMap_smul, map_add, kernelMap_single, kernelMap_single]
  simp only [directionMap_single, one_zsmul, neg_one_zsmul]
  rw [mul_smul_comm, mul_add]
  simp only [AddMonoidAlgebra.single_mul_single, one_mul]
  have hplus : a i+a₀+(a i-a₀) = a i+a i := by abel
  have hminus : a i+a₀+ -(a i-a₀) = a₀+a₀ := by abel
  rw [hplus,hminus,twoPointKernel,add_comm]

/-- A finite translated product walk occurs with positive mass in a fixed
block of the original walk, even when its increment support is infinite. -/
theorem exists_smoothing_component {d : ℕ+} (p : PMF (LatticeSite d)) :
    let k := stepDistributionSupportAffineDimension p
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ ∃ ν : ConvolutionKernel (LatticeSite d),
      ConvolutionKernel.mass ν = 1 ∧
      (∀ (n : ℕ) (z : LatticeSite d),
        (ν^n).coeff z ≤ ENNReal.ofReal (normalizedCentralBinomial (n/2)^k)) ∧
      ConvolutionKernel.single 0 (ENNReal.ofReal q)*ν ≤
        (ConvolutionKernel.ofFunction p)^(2*k) := by
  classical
  dsimp only
  let k := stepDistributionSupportAffineDimension p
  obtain ⟨a₀,a,ha₀,ha,hli⟩ := exists_supported_independent_differences p
  let φ : (Fin k → ℤ) →+ LatticeSite d := directionMap (fun i => a i-a₀)
  have hφ : Function.Injective φ := directionMap_injective _ hli
  let c : Fin k → LatticeSite d := fun i => a i+a₀
  let b : LatticeSite d := ∑ i, c i
  let f : FiniteKernel (LatticeSite d) := smoothingKernel φ b
  have hf : ∀ z, 0 ≤ f.coeff z := smoothingKernel_nonneg φ hφ b
  let ν := ConvolutionKernel.ofFiniteKernel f hf
  have hνmass : ConvolutionKernel.mass ν = 1 := by
    rw [ConvolutionKernel.mass_ofFiniteKernel f hf, smoothingKernel_mass, ENNReal.ofReal_one]
  have hνbound (n : ℕ) (z : LatticeSite d) :
      (ν^n).coeff z ≤ ENNReal.ofReal (normalizedCentralBinomial (n/2)^k) := by
    change ((ConvolutionKernel.ofFiniteKernel f hf)^n).coeff z ≤ _
    rw [← ConvolutionKernel.ofFiniteKernel_pow f hf n]
    exact ConvolutionKernel.ofFiniteKernel_coeff_le (f^n) (finiteKernel_pow_nonneg f hf n) _
      (smoothingKernel_pow_le φ hφ b n) z
  let u : Fin k → ℝ := fun i => min ((p a₀).toReal) ((p (a i)).toReal)
  have hu (i : Fin k) : 0 < u i :=
    lt_min (ENNReal.toReal_pos (p.mem_support_iff a₀ |>.1 ha₀) (p.apply_ne_top a₀))
      (ENNReal.toReal_pos (p.mem_support_iff (a i) |>.1 (ha i)) (p.apply_ne_top (a i)))
  have hne (i : Fin k) : a₀ ≠ a i := by
    intro heq
    apply LinearIndependent.ne_zero i hli
    simp only [←heq,sub_self,map_zero]
  let qi : Fin k → ℝ := fun i => 2*(u i)^2
  have hqi (i : Fin k) : 0 < qi i := mul_pos (by norm_num) (pow_pos (hu i) 2)
  let q : ℝ := ∏ i : Fin k, qi i
  have hq : 0 < q := Finset.prod_pos (fun i _ => hqi i)
  have hpair (i : Fin k) :
      ConvolutionKernel.single 0 (ENNReal.ofReal (qi i)) *
        ConvolutionKernel.ofFiniteKernel (twoPointKernel a₀ (a i))
          (twoPointKernel_nonneg a₀ (a i)) ≤ (ConvolutionKernel.ofFunction p)^2 :=
    twoPointKernel_weighted_le p a₀ (a i) (hne i) (u i) (hu i).le
      (min_le_left _ _) (min_le_right _ _)
  have hprodEq : (∏ i : Fin k, twoPointKernel a₀ (a i)) = f := by
    calc
      _ = ∏ i : Fin k, AddMonoidAlgebra.single (c i) (1:ℝ) * kernelMap φ (axisKernel i) := by
        apply Finset.prod_congr rfl
        intro i _
        exact (twoPointKernel_eq_mapped_axis a₀ a i).symm
      _ = f := smoothingKernel_product φ c
  have hprodNonneg : ∀ z, 0 ≤ (∏ i : Fin k, twoPointKernel a₀ (a i)).coeff z :=
    finiteKernel_prod_nonneg Finset.univ (fun i => twoPointKernel a₀ (a i))
      (fun i _ => twoPointKernel_nonneg a₀ (a i))
  have hνprod : ν = ∏ i : Fin k,
      ConvolutionKernel.ofFiniteKernel (twoPointKernel a₀ (a i))
        (twoPointKernel_nonneg a₀ (a i)) := by
    calc
      _ = ConvolutionKernel.ofFiniteKernel (∏ i : Fin k, twoPointKernel a₀ (a i))
            hprodNonneg := convolutionKernel_ofFiniteKernel_congr _ _ _ _ hprodEq.symm
      _ = _ := ConvolutionKernel.ofFiniteKernel_prod Finset.univ
        (fun i => twoPointKernel a₀ (a i)) (fun i => twoPointKernel_nonneg a₀ (a i))
  have hdom : ConvolutionKernel.single 0 (ENNReal.ofReal q)*ν ≤
      (ConvolutionKernel.ofFunction p)^(2*k) := by
    have h := convolutionKernel_prod_mono Finset.univ
      (fun i : Fin k => ConvolutionKernel.single 0 (ENNReal.ofReal (qi i)) *
        ConvolutionKernel.ofFiniteKernel (twoPointKernel a₀ (a i))
          (twoPointKernel_nonneg a₀ (a i)))
      (fun _ : Fin k => (ConvolutionKernel.ofFunction p)^2) (fun i _ => hpair i)
    rw [Finset.prod_mul_distrib, convolutionKernel_single_zero_prod Finset.univ qi
      (fun i => (hqi i).le), ←hνprod] at h
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ←pow_mul] using h
  have hpMass : ConvolutionKernel.mass (ConvolutionKernel.ofFunction p) = 1 := by
    simpa only [ConvolutionKernel.mass, ConvolutionKernel.coeff_ofFunction] using p.tsum_coe
  have hqle : q ≤ 1 := by
    apply ENNReal.ofReal_le_one.mp
    have h := ConvolutionKernel.mass_mono hdom
    simpa only [ConvolutionKernel.mass_mul, ConvolutionKernel.mass_single,
      hνmass, ConvolutionKernel.mass_pow, hpMass, mul_one, one_pow] using h
  exact ⟨q,hq,hqle,ν,hνmass,hνbound,hdom⟩

end
end DirectedPolymer.ReferenceWalkEstimates
