# Theorem 18.3 · Second moment at a fixed degree of the polymer expansion

[Numbered index](../numbers.html#n18.3) · [DP, Theorem 18.3]

Reader’s guide · Polynomial chaos and the polymer expansion · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.PolymerChaos.PC6_3
#check DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.html) · [Text](../maps/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md) · [Data](../maps/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.json)

## Mathematical statement

**Assumptions**

Use independent copies of a disorder with admissible β and finite variance of the normalized weight.

The free endpoint component of degree k has second moment (σ(β)²)^k times the cumulative k-fold convolution of the meeting probabilities through n − m. Summing these contributions above K gives the mean squared truncation error.

## Comparison with the literature

**Deduction**

Orthogonality reduces the second moment at a fixed degree to a product of meeting probabilities for the successive positive gaps.

[Compare by topic](../comparisons.html#n18.3)

## Setting and notation

- G is the expected number of meetings at positive times for two independent reference walks started together. The variance of one normalized weight is σ(β)².
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- The degree counts distinct marked arrival times. The walk starts at the given site and the endpoint is free.
- The convolution uses strictly positive gaps. The degree zero term contributes one.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.PolymerChaos.PC6_3

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.PolymerChaos.PC6_3
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPointToPlane_chaos_order_second_moment : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hσ : normalizedDisorderWeightVariance ν β hExp < ⊤)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ i, IdentDistrib (ω i) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d),
  let ξ := fun i η => (normalizedDisorderWeight ν β hExp (ω i η)).val - 1
  let σSq := (normalizedDisorderWeightVariance ν β hExp).toReal
  let Z := fun x η => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun i => ω i η) m n hmn x
  let u := fun r => (referenceWalkCollisionProbability p r).toReal
  let b := fun (k t : ℕ) => ∑ r ∈ Finset.range (t + 1),
    renewalKernelConvolution (fun _ j => u (j : ℕ)) k 0 r (Nat.zero_le r)
  let ψ := referenceWalkVisitWeight p m n hmn x (fun _ => 1)
  let ψk := fun (k : ℕ) (A : Finset (ℕ+ × LatticeSite d)) =>
    if A.card = k then ψ A else 0
  ∃ Y : ℕ → Ω → ℝ,
    (∀ k, HasPolynomialChaos P ξ (ψk k) (Y k)) ∧
    ((fun η => (Z x η).toReal) =ᵐ[P] fun η => ∑ k ∈ Finset.range (n - m + 1), Y k η) ∧
    (∀ k, HasSum (fun A => (ψk k A) ^ 2) (b k (n - m)) ∧
      (∫ η, Y k η ^ 2 ∂P) = σSq ^ k * b k (n - m)) ∧
    ∀ K : ℕ, (∫ η, ((Z x η).toReal - ∑ k ∈ Finset.range (K + 1), Y k η) ^ 2 ∂P) =
      ∑ k ∈ Finset.Ioc K (n - m), σSq ^ k * b k (n - m)
)
```

## Related results

- [Theorem 18.2 · Polynomial chaos expansion of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md) · Polynomial chaos and the polymer expansion
- [Definition 18.1 · Polynomial chaos in mean square](../results/DirectedPolymer.HasPolynomialChaos.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.13 · Decomposition into homogeneous components](../results/DirectedPolymer.HasPolynomialChaos.exists_homogeneous.md) · Polynomial chaos and the polymer expansion
- [Theorem 13.13 · Renewal representation of the second moment](../results/DirectedPolymer.normalizedPointToPlane_second_moments_eq_renewal_sums.md) · Spatial covariance and meetings of two paths
- [Definition 9.4 · Convolution with a prescribed number of gaps](../results/DirectedPolymer.renewalKernelConvolution.md) · Renewal equations and second moments

## Cite this result

[DP, Theorem 18.3] · `\cite[Theorem~18.3]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 18.3 in the bibliography](../bibliography.html?q=18.3)

- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · Proof of Theorem 3.8, equations (7.4)–(7.5) (CSZ17a)](../bibliography.html#CSZ17a-r2)
- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · Equation (2.7) and the expansion in Section 4 (CSZ17b)](../bibliography.html#CSZ17b-r2)
- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · Equations (3.15), (A.9) and (A.11) (CSZ19b)](../bibliography.html#CSZ19b-r1)

For a free endpoint, summing squared transition probabilities over positions gives the meeting probability for each positive gap. The total of the gaps cannot exceed the duration. Orthogonality gives the exact truncation error by adding the second moments of the omitted degrees.

**Second moment by degree** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Universality in marginally relevant disordered systems](https://doi.org/10.1214/17-aap1276) · [The Annals of Applied Probability 27(5) (2017), 3050–3112](https://doi.org/10.1214/17-aap1276) · Published text · [arXiv 1510.06287v3](https://arxiv.org/pdf/1510.06287v3)

Published version · (2.7), p. 3057, (4.1)–(4.3), pp. 3069–3070, after (5.7), p. 3075, and (6.4), p. 3082 · arXiv 1510.06287v3 · (2.7), p. 7, (4.1)–(4.2), p. 16, (4.3), p. 17, after (5.7), p. 21, and (6.4), p. 27 · Equation (4.3) is on p. 17 of the preprint. The estimate using unit variance in (6.4) concerns the enlarged sum. The variance convention after (5.7) is needed to interpret it.

The paper controls the tail in degree in the subcritical scaling. The library computes the exact second moment at a fixed duration using the actual site variance. The positive time gaps must have total at most the duration. It gives the exact error from dropping higher degrees.

**Free endpoint second moment** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [The Dickman subordinator, renewal theorems, and disordered systems](https://doi.org/10.1214/19-EJP353) · [Electronic Journal of Probability 24 (2019), paper 101, 1–40](https://doi.org/10.1214/19-EJP353) · Published text · [arXiv 1805.01465v4](https://arxiv.org/pdf/1805.01465v4)

Published version · (3.15), p. 11, (A.9), p. 31, and (A.10)–(A.11) in §A.2, p. 32 · arXiv 1805.01465v4 · (3.15), p. 11, (A.9), p. 32, and (A.10)–(A.11) in §A.2, p. 33 · In (A.11) the last marked time runs through the duration of the partition function. Formula (A.9) uses the same duration on both sides. The asymptotic estimates of Proposition A.2 are separate.

For the planar simple walk, summing the squared transition probabilities in (A.11) gives (A.9) by (3.15). The library uses the meeting probability for arbitrary lattice increments and gives the exact mean squared error after truncation.

**Comparison** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Polynomial chaos and scaling limits of disordered systems](https://doi.org/10.4171/jems/660) · [Journal of the European Mathematical Society 19(1) (2017), 1–65](https://doi.org/10.4171/jems/660) · [Article text](https://ems.press/content/serial-article-files/32169)

§7, proof of Theorem 3.8, Step 2, (7.4)–(7.5), pp. 46–47

The polymer expansion has a conditioned endpoint. Equations (3.3)–(3.4) concern pinning.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Caravenna, Sun and Zygouras · Caravenna, Cottini and Rossi · Alberts, Khanin and Quastel**. Directed polymer expansions. Caravenna, Sun and Zygouras, Universality, (4.1)–(4.3), pp. 3069–3070, and after (5.7), p. 3075 · Polynomial chaos, §7, (7.4)–(7.5), pp. 46–47, with (3.3)–(3.4) on p. 20 for pinning · Caravenna, Cottini and Rossi, (2.2), p. 2609, and (3.4), p. 2612 · Alberts, Khanin and Quastel, (4)–(6), pp. 1217–1218, and proof of Proposition 5.4, pp. 1241–1242 · Caravenna, Sun and Zygouras, The Dickman subordinator, (3.15), p. 11, and (A.9)–(A.11), pp. 31–32. Comparison from the recorded source review. The first article expands the free endpoint sum. In the second, Section 7 conditions on the endpoint. In the third the walk starts at time zero even when the disorder acts later. The library can instead fix the position at the left boundary and include a function of the endpoint. The modified product in (6) gives the exponential model after substitution of the normalized weight from Proposition 5.4. The Dickman article sums squared coefficients for the planar simple walk.

- Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Universality in marginally relevant disordered systems](https://doi.org/10.1214/17-aap1276) · [The Annals of Applied Probability 27(5) (2017), 3050–3112](https://doi.org/10.1214/17-aap1276) · [arXiv 1510.06287v3](https://arxiv.org/pdf/1510.06287v3) · [Passage](https://doi.org/10.1214/17-aap1276)

- Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Polynomial chaos and scaling limits of disordered systems](https://doi.org/10.4171/jems/660) · [Journal of the European Mathematical Society 19(1) (2017), 1–65](https://doi.org/10.4171/jems/660) · [arXiv 1312.3357v3](https://arxiv.org/pdf/1312.3357v3) · [Article text](https://ems.press/content/serial-article-files/32169) · [Passage](https://ems.press/content/serial-article-files/32169#page=46)

- Francesco Caravenna, Francesca Cottini, Maurizia Rossi · [Quasi-critical fluctuations for 2D directed polymers](https://doi.org/10.1214/25-aap2182) · [The Annals of Applied Probability 35(4) (2025), 2604–2643](https://doi.org/10.1214/25-aap2182) · [arXiv 2307.02453v3](https://arxiv.org/pdf/2307.02453v3) · [Passage](https://doi.org/10.1214/25-aap2182)

- Tom Alberts, Konstantin Khanin, Jeremy Quastel · [The intermediate disorder regime for directed polymers in dimension 1+1](https://doi.org/10.1214/13-AOP858) · [The Annals of Probability 42(3) (2014), 1212–1256](https://doi.org/10.1214/13-AOP858) · [arXiv 1202.4398v3](https://arxiv.org/pdf/1202.4398v3) · [Passage](https://doi.org/10.1214/13-AOP858)

- Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [The Dickman subordinator, renewal theorems, and disordered systems](https://doi.org/10.1214/19-EJP353) · [Electronic Journal of Probability 24 (2019), paper 101, 1–40](https://doi.org/10.1214/19-EJP353) · [arXiv 1805.01465v4](https://arxiv.org/pdf/1805.01465v4) · [Passage](https://doi.org/10.1214/19-EJP353)

## Proof idea

By orthogonality, the second moment at a fixed degree is the sum of squared visit coefficients multiplied by the variance of the normalized site weight raised to that degree. Squaring a visit probability amounts to requiring two independent walks to visit the prescribed marks. Summing over sites and successive time gaps gives the convolution of meeting probabilities. Different degrees are orthogonal, so the omitted second moments add to the mean squared error.

## Lean implementation

The polymer coefficients use the general polynomial chaos formalization and the reference walk calculations.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/polynomial.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.json)
