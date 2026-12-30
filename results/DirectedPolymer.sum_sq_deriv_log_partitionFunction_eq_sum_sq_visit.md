# Theorem 1.29 · Squared derivatives of the log partition function and visit probabilities

[Numbered index](../numbers.html#n1.29) · [DP, Theorem 1.29]

Reader’s guide · Paths and partition functions · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.sum_sq_deriv_log_partitionFunction_eq_sum_sq_visit
```

[Dependency map](../maps/DirectedPolymer.sum_sq_deriv_log_partitionFunction_eq_sum_sq_visit.html) · [Text](../maps/DirectedPolymer.sum_sq_deriv_log_partitionFunction_eq_sum_sq_visit.md) · [Data](../maps/DirectedPolymer.sum_sq_deriv_log_partitionFunction_eq_sum_sq_visit.json)

## Mathematical statement

**Assumptions**

Use Gibbs weights and a positive finite partition function under the selected terminal condition. When a coordinate varies all other coordinates and the observable stay fixed.

Take all sites and a nonempty interval of arrival times. At each time the sum over sites of the squared derivatives of the log partition function converges. Summing over the interval gives β² times the expected number of meetings there of two independent paths from the same polymer measure, with the same endpoint condition.

## Comparison with the literature

**Deduction**

Squaring the site derivatives and summing expresses the squared gradient through visit probabilities. The observation interval can be specified separately.

[Compare by topic](../comparisons.html#n1.29)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- For times m ≤ n, a path starting at x at time m collects the weights of its arrivals at times m + 1 through n. A free endpoint means summing over all terminal sites.

## Scope

- Derivative sums concern arrival times. An overlap interval in the separate definition may also include the initial time.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.PolymerAndWalkIdentities.A6

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.PolymerAndWalkIdentities
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem sum_sq_deriv_log_partitionFunction_eq_sum_sq_visit : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (β : ℝ) (ω : ℕ+ × LatticeSite d → ℝ)
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
    (hp : 0 < partitionFunctionWithTerminalCondition p (gibbsFactor β ω) m N hmN x v)
    (hf : partitionFunctionWithTerminalCondition p (gibbsFactor β ω) m N hmN x v ≠ ∞)
    (a b : ℕ) (hma : m < a) (hab : a ≤ b) (hbN : b ≤ N),
  let μ := polymerMeasureWithTerminalCondition p (gibbsFactor β ω) m N hmN x v hp hf
  let time := fun k : ↥(Finset.Icc a b) =>
    (⟨k.val, lt_of_le_of_lt (Nat.zero_le m)
      (hma.trans_le (Finset.mem_Icc.mp k.property).1)⟩ : ℕ+)
  let partialDerivative := fun (k : ↥(Finset.Icc a b)) (y : LatticeSite d) =>
    deriv (fun r : ℝ => Real.log
      (partitionFunctionWithTerminalCondition p
        (gibbsFactor β (Function.update ω (time k, y) r)) m N hmN x v).toReal)
      (ω (time k, y))
  (∀ k, Summable (fun y => (partialDerivative k y) ^ 2)) ∧
  (∑ k : ↥(Finset.Icc a b), ∑' y : LatticeSite d, (partialDerivative k y) ^ 2) =
    β ^ 2 * ∑ k : ↥(Finset.Icc a b), ∑' y : LatticeSite d,
      ((PMF.map (fun z => pathPosition m N x z
        ⟨k.val, hma.le.trans (Finset.mem_Icc.mp k.property).1,
          (Finset.mem_Icc.mp k.property).2.trans hbN⟩) μ y).toReal) ^ 2
)
```

## Related results

- [Theorem 1.24 · Effect of one site weight on the partition function](../results/DirectedPolymer.partitionFunction_mul_site_weight.md) · Paths and partition functions
- [Definition 5.13 · Expected overlap on a time interval](../results/DirectedPolymer.expectedIntervalOverlap.md) · Free energy and critical points
- [Theorem 5.19 · Interval overlap of two independent polymer paths](../results/DirectedPolymer.expectedIntervalOverlap_eq_two_independent_polymer_paths.md) · Free energy and critical points
- [Theorem 1.28 · Single-site derivative of a polymer expectation](../results/DirectedPolymer.hasDerivAt_polymerExpectation_update_site.md) · Paths and partition functions
- [Theorem 1.30 · Squared derivatives of the log partition function and expected interval overlap](../results/DirectedPolymer.sum_sq_deriv_log_pointToPlane_eq_expectedIntervalOverlap.md) · Paths and partition functions

## Cite this result

[DP, Theorem 1.29] · `\cite[Theorem~1.29]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 1.29 in the bibliography](../bibliography.html?q=1.29)

- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · Proof of Lemma 3.3, after (3.22) (CSZ20)](../bibliography.html#CSZ20-r1)
- [Philippe Carmona, Yueyun Hu · Proof of Theorem 1.5, after (4.3), pp. 443–444 (CH02)](../bibliography.html#CH02-sb)
- [Sourav Chatterjee · Proofs of Lemmas 2.6 and 2.7 (Cha19)](../bibliography.html#Cha19-r2)

Compare Chatterjee’s site differentiation and the squared-gradient calculation of Caravenna, Sun and Zygouras. The library separates the deterministic path calculation from averaging over a particular disorder law.

**Squared visit probabilities** · Sourav Chatterjee · [Proof of the Path Localization Conjecture for Directed Polymers](https://doi.org/10.1007/s00220-019-03533-1) · [Communications in Mathematical Physics 370(2) (2019), 703–717](https://doi.org/10.1007/s00220-019-03533-1) · Published text · [arXiv 1806.04220v2](https://arxiv.org/pdf/1806.04220v2)

Published version · §2, p. 711, before (2.2), and proof of Lemma 2.6, p. 712 · arXiv 1806.04220v2 · §2, p. 9, before (2.2), and proof of Lemma 2.6, p. 11 · The visit derivative alone is not the squared gradient of the logarithm.

At a fixed time the sum of squared visit probabilities is a meeting probability. Using the separate derivative of the logarithm gives the library identity over an interval of arrival times, also for a bridge.

**Two paths in one environment** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [The two-dimensional KPZ equation in the entire subcritical regime](https://doi.org/10.1214/19-aop1383) · [The Annals of Probability 48(3) (2020), 1086–1127](https://doi.org/10.1214/19-aop1383) · Published text · [arXiv 1812.03911v3](https://arxiv.org/pdf/1812.03911v3)

Published version · (2.1), p. 1092, (3.5)–(3.6), p. 1096, and proof of Lemma 3.3, display after (3.22), p. 1098 · arXiv 1812.03911v3 · (2.1), p. 7, (3.5)–(3.6), p. 11, and proof of Lemma 3.3, display after (3.22), p. 14 · The calculation is unnumbered in both versions. Equation (3.22) itself bounds a probability.

The squared gradient counts meetings at active sites, with the square of the inverse temperature as factor. To observe fewer times under the full law, retain all weights and sum only the selected derivatives. The library also allows a bridge and proves summability over sites.

**Earlier comparison for Gaussian disorder** · Philippe Carmona, Yueyun Hu · [On the partition function of a directed polymer in a Gaussian random environment](https://doi.org/10.1007/s004400200213) · [Probability Theory and Related Fields 124(3) (2002), 431–457](https://doi.org/10.1007/s004400200213) · [Article text](https://link.springer.com/content/pdf/10.1007/s004400200213.pdf#page=13)

Proof of Theorem 1.5, after (4.3), pp. 443–444

Carmona and Hu bound a change of environment by Cauchy–Schwarz using the expected meeting count of two paths. The squared visit probabilities enter this bound over the whole duration. The derivative identity on a chosen interval requires a separate calculation.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**S. Chatterjee**. Proof of the Path Localization Conjecture for Directed Polymers. Communications in Mathematical Physics 370 · Definition 1.1 and (1.1), p. 704 · Proposition 1.4, p. 705, proof pp. 707–708 · Lemmas 2.5–2.7, pp. 711–713. Passage checked. Chatterjee compares the overlap of two independent paths with the best fixed target for a law on finite nearest-neighbor paths. The library also handles countable path spaces and shorter observation intervals. The derivative in the proof of Lemma 2.6 concerns a visit probability. The library treats fixed bounded observables and the logarithm of the partition function separately.

- Sourav Chatterjee · [Proof of the Path Localization Conjecture for Directed Polymers](https://doi.org/10.1007/s00220-019-03533-1) · [Communications in Mathematical Physics 370(2) (2019), 703–717](https://doi.org/10.1007/s00220-019-03533-1) · [arXiv 1806.04220v2](https://arxiv.org/pdf/1806.04220v2) · [Passage](https://doi.org/10.1007/s00220-019-03533-1)

**F. Caravenna, R. Sun and N. Zygouras**. The two-dimensional KPZ equation in the entire subcritical regime. (1.21)–(1.22), p. 1091 · (2.1), p. 1092 · (3.5)–(3.6), p. 1096 · proof of Lemma 3.3, display after (3.22), p. 1098. Passage checked. Caravenna, Sun and Zygouras count meetings at the sites where disorder acts. To observe only part of a path under the full law, keep every weight and select the gradient components in the interval. The squared gradient sum gives the expected meeting count times the square of the inverse temperature. Divide the count by the number of times to obtain the expected fraction.

- Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [The two-dimensional KPZ equation in the entire subcritical regime](https://doi.org/10.1214/19-aop1383) · [The Annals of Probability 48(3) (2020), 1086–1127](https://doi.org/10.1214/19-aop1383) · [arXiv 1812.03911v3](https://arxiv.org/pdf/1812.03911v3) · [Passage](https://doi.org/10.1214/19-aop1383)

## Proof idea

Substitute the single-site derivative formula and square it. At each time the squared visit probabilities are summable because each is bounded by the corresponding probability. Sum over the observation times.

## Lean implementation

The library combines its finite-path, conditioning and collision arguments. The forward and backward formulas use the same reference step law.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/paths.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.sum_sq_deriv_log_partitionFunction_eq_sum_sq_visit.json)
