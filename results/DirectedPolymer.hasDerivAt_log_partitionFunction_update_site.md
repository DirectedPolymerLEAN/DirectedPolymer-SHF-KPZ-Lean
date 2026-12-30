# Theorem 1.27 · Single-site derivative of the log partition function

[Numbered index](../numbers.html#n1.27) · [DP, Theorem 1.27]

Reader’s guide · Paths and partition functions · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.hasDerivAt_log_partitionFunction_update_site
```

[Dependency map](../maps/DirectedPolymer.hasDerivAt_log_partitionFunction_update_site.html) · [Text](../maps/DirectedPolymer.hasDerivAt_log_partitionFunction_update_site.md) · [Data](../maps/DirectedPolymer.hasDerivAt_log_partitionFunction_update_site.json)

## Mathematical statement

**Assumptions**

Use Gibbs weights and a positive finite partition function under the selected terminal condition. When a coordinate varies all other coordinates and the observable stay fixed.

Differentiate with respect to the disorder value at one site and time, keeping all other values fixed. At the original value the derivative is β times the visit probability there. The formula includes sites visited with probability zero or one.

## Comparison with the literature

**Related argument**

The differentiation in the cited work concerns the Gibbs weights. Here the dependence on a single disorder variable is isolated before any averaging.

[Compare by topic](../comparisons.html#n1.27)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- For times m ≤ n, a path starting at x at time m collects the weights of its arrivals at times m + 1 through n. A free endpoint means summing over all terminal sites.

## Scope

- Derivative sums concern arrival times. An overlap interval in the separate definition may also include the initial time.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.PolymerAndWalkIdentities.A4

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.PolymerAndWalkIdentities
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem hasDerivAt_log_partitionFunction_update_site : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (β : ℝ) (ω : ℕ+ × LatticeSite d → ℝ)
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
    (hp : 0 < partitionFunctionWithTerminalCondition p (gibbsFactor β ω) m N hmN x v)
    (hf : partitionFunctionWithTerminalCondition p (gibbsFactor β ω) m N hmN x v ≠ ∞)
    (k : ℕ+) (hmk : m < (k : ℕ)) (hkN : (k : ℕ) ≤ N) (y : LatticeSite d),
  let μ := polymerMeasureWithTerminalCondition p (gibbsFactor β ω) m N hmN x v hp hf
  let hit := fun a : PathIncrements d (N - m) =>
    pathPosition m N x a ⟨k.val, hmk.le, hkN⟩ = y
  let q := ∑' a, if hit a then (μ a).toReal else 0
  let w := fun r : ℝ => gibbsFactor β (Function.update ω (k, y) r)
  HasDerivAt (fun r => Real.log
    (partitionFunctionWithTerminalCondition p (w r) m N hmN x v).toReal)
    (β * q) (ω (k, y))
)
```

## Related results

- [Theorem 1.24 · Effect of one site weight on the partition function](../results/DirectedPolymer.partitionFunction_mul_site_weight.md) · Paths and partition functions
- [Definition 5.13 · Expected overlap on a time interval](../results/DirectedPolymer.expectedIntervalOverlap.md) · Free energy and critical points
- [Theorem 5.19 · Interval overlap of two independent polymer paths](../results/DirectedPolymer.expectedIntervalOverlap_eq_two_independent_polymer_paths.md) · Free energy and critical points
- [Theorem 1.26 · Visit probability after changing the disorder at one site](../results/DirectedPolymer.polymerVisitProbability_update_site_from_zero.md) · Paths and partition functions
- [Theorem 1.28 · Single-site derivative of a polymer expectation](../results/DirectedPolymer.hasDerivAt_polymerExpectation_update_site.md) · Paths and partition functions

## Cite this result

[DP, Theorem 1.27] · `\cite[Theorem~1.27]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 1.27 in the bibliography](../bibliography.html?q=1.27)

- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · Proof of Lemma 3.3, after (3.22) (CSZ20)](../bibliography.html#CSZ20-r1)
- [Sourav Chatterjee · Proofs of Lemmas 2.6 and 2.7 (Cha19)](../bibliography.html#Cha19-r2)

The logarithmic derivative gives the visit probability times the inverse temperature. A derivative of the probability itself is a different quantity.

**Site differentiation** · Sourav Chatterjee · [Proof of the Path Localization Conjecture for Directed Polymers](https://doi.org/10.1007/s00220-019-03533-1) · [Communications in Mathematical Physics 370(2) (2019), 703–717](https://doi.org/10.1007/s00220-019-03533-1) · Published text · [arXiv 1806.04220v2](https://arxiv.org/pdf/1806.04220v2)

Published version · §1.2, p. 705, proof of Lemma 2.6, pp. 712–713, and proof of Lemma 2.7, p. 713 · arXiv 1806.04220v2 · §1.2, p. 3, proof of Lemma 2.6, p. 11, and proof of Lemma 2.7, p. 12 · The displayed visit derivative appears in the proof of Lemma 2.6.

Differentiating the logarithm of the partition function gives the visit probability times the inverse temperature. Chatterjee differentiates the visit probability itself. The library starts from the one-site ratio and treats the free endpoint and bridges.

**Differentiation at one site** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [The two-dimensional KPZ equation in the entire subcritical regime](https://doi.org/10.1214/19-aop1383) · [The Annals of Probability 48(3) (2020), 1086–1127](https://doi.org/10.1214/19-aop1383) · Published text · [arXiv 1812.03911v3](https://arxiv.org/pdf/1812.03911v3)

Published version · (2.1), p. 1092, and proof of Lemma 3.3, display after (3.22), p. 1098 · arXiv 1812.03911v3 · (2.1), p. 7, and proof of Lemma 3.3, display after (3.22), p. 14 · The calculation is unnumbered in both versions. Equation (3.22) itself bounds a probability.

At an active arrival, the log derivative is the inverse temperature times the visit probability under the law with those active sites. At an inactive site it vanishes. The library treats a fixed environment and also permits a prescribed endpoint.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**S. Chatterjee**. Proof of the Path Localization Conjecture for Directed Polymers. Communications in Mathematical Physics 370 · Definition 1.1 and (1.1), p. 704 · Proposition 1.4, p. 705, proof pp. 707–708 · Lemmas 2.5–2.7, pp. 711–713. Passage checked. Chatterjee compares the overlap of two independent paths with the best fixed target for a law on finite nearest-neighbor paths. The library also handles countable path spaces and shorter observation intervals. The derivative in the proof of Lemma 2.6 concerns a visit probability. The library treats fixed bounded observables and the logarithm of the partition function separately.

- Sourav Chatterjee · [Proof of the Path Localization Conjecture for Directed Polymers](https://doi.org/10.1007/s00220-019-03533-1) · [Communications in Mathematical Physics 370(2) (2019), 703–717](https://doi.org/10.1007/s00220-019-03533-1) · [arXiv 1806.04220v2](https://arxiv.org/pdf/1806.04220v2) · [Passage](https://doi.org/10.1007/s00220-019-03533-1)

**F. Caravenna, R. Sun and N. Zygouras**. The two-dimensional KPZ equation in the entire subcritical regime. (1.21)–(1.22), p. 1091 · (2.1), p. 1092 · (3.5)–(3.6), p. 1096 · proof of Lemma 3.3, display after (3.22), p. 1098. Passage checked. Caravenna, Sun and Zygouras count meetings at the sites where disorder acts. To observe only part of a path under the full law, keep every weight and select the gradient components in the interval. The squared gradient sum gives the expected meeting count times the square of the inverse temperature. Divide the count by the number of times to obtain the expected fraction.

- Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [The two-dimensional KPZ equation in the entire subcritical regime](https://doi.org/10.1214/19-aop1383) · [The Annals of Probability 48(3) (2020), 1086–1127](https://doi.org/10.1214/19-aop1383) · [arXiv 1812.03911v3](https://arxiv.org/pdf/1812.03911v3) · [Passage](https://doi.org/10.1214/19-aop1383)

## Proof idea

Vary the disorder value at one site. Only paths visiting it contribute to the derivative of the partition function. Dividing by the partition function gives the logarithmic derivative and turns the visiting mass into a probability.

## Lean implementation

The library combines its finite-path, conditioning and collision arguments. The forward and backward formulas use the same reference step law.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/paths.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.hasDerivAt_log_partitionFunction_update_site.json)
