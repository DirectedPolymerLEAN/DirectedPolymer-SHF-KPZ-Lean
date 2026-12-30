# Theorem 1.26 · Visit probability after changing the disorder at one site

[Numbered index](../numbers.html#n1.26) · [DP, Theorem 1.26]

Reader’s guide · Paths and partition functions · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.polymerVisitProbability_update_site_from_zero
```

[Dependency map](../maps/DirectedPolymer.polymerVisitProbability_update_site_from_zero.html) · [Text](../maps/DirectedPolymer.polymerVisitProbability_update_site_from_zero.md) · [Data](../maps/DirectedPolymer.polymerVisitProbability_update_site_from_zero.json)

## Mathematical statement

**Assumptions**

Use Gibbs weights and a positive finite partition function under the selected terminal condition. When a coordinate varies all other coordinates and the observable stay fixed.

First set the disorder at (k,y) to zero and call the resulting visit probability α. Replacing that value by r gives the probability α exp(βr) divided by 1 − α + α exp(βr). Here r is the disorder value itself. The new Gibbs weight at that site is exp(βr).

## Comparison with the literature

**Deduction · Manuscript comparison**

Split according to the visit to obtain the new probability before averaging over disorder.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n1.26)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- For times m ≤ n, a path starting at x at time m collects the weights of its arrivals at times m + 1 through n. A free endpoint means summing over all terminal sites.

## Scope

- Derivative sums concern arrival times. An overlap interval in the separate definition may also include the initial time.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.PolymerAndWalkIdentities.A3

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.PolymerAndWalkIdentities
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem polymerVisitProbability_update_site_from_zero : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (β : ℝ) (ω : ℕ+ × LatticeSite d → ℝ)
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
    (hp : 0 < partitionFunctionWithTerminalCondition p (gibbsFactor β ω) m N hmN x v)
    (hf : partitionFunctionWithTerminalCondition p (gibbsFactor β ω) m N hmN x v ≠ ∞)
    (k : ℕ+) (hmk : m < (k : ℕ)) (hkN : (k : ℕ) ≤ N) (y : LatticeSite d),
  let w := fun r : ℝ => gibbsFactor β (Function.update ω (k, y) r)
  let hit := fun a : PathIncrements d (N - m) =>
    pathPosition m N x a ⟨k.val, hmk.le, hkN⟩ = y
  ∃ (hp' : ∀ r : ℝ, 0 < partitionFunctionWithTerminalCondition p (w r) m N hmN x v)
    (hf' : ∀ r : ℝ, partitionFunctionWithTerminalCondition p (w r) m N hmN x v ≠ ∞),
    let μ := fun r : ℝ =>
      polymerMeasureWithTerminalCondition p (w r) m N hmN x v (hp' r) (hf' r)
    let Q := fun r : ℝ => ∑' a, if hit a then (μ r a).toReal else 0
    ∀ r : ℝ, Q r = Q 0 * Real.exp (β * r) / (1 - Q 0 + Q 0 * Real.exp (β * r))
)
```

## Related results

- [Theorem 1.24 · Effect of one site weight on the partition function](../results/DirectedPolymer.partitionFunction_mul_site_weight.md) · Paths and partition functions
- [Definition 5.13 · Expected overlap on a time interval](../results/DirectedPolymer.expectedIntervalOverlap.md) · Free energy and critical points
- [Theorem 5.19 · Interval overlap of two independent polymer paths](../results/DirectedPolymer.expectedIntervalOverlap_eq_two_independent_polymer_paths.md) · Free energy and critical points
- [Theorem 1.27 · Single-site derivative of the log partition function](../results/DirectedPolymer.hasDerivAt_log_partitionFunction_update_site.md) · Paths and partition functions

## Cite this result

[DP, Theorem 1.26] · `\cite[Theorem~1.26]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 1.26 in the bibliography](../bibliography.html?q=1.26)

- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · (1.21)–(1.22), p. 1091, and (2.1), p. 1092 and proof of Lemma 3.3, display after (3.22), p. 1098 (CSZ20)](../bibliography.html#CSZ20-sb)
- [Sourav Chatterjee · §1.2, p. 705, and proof of Lemma 2.5, pp. 711–712 (Cha19)](../bibliography.html#Cha19-sb)
- [Path Overlap submission · Equations (2.5)–(2.6), p. 8, and (2.9), p. 9 (MS)](../bibliography.html#ms-ref-1-26)

Compare Chatterjee’s site differentiation and the squared-gradient calculation of Caravenna, Sun and Zygouras. The library separates the deterministic path calculation from averaging over a particular disorder law.

Li, Sun, Wei and Zhang, submission copy, Equations (2.5)–(2.6), p. 8, and (2.9), p. 9. Restoring the one disorder value gives (2.5) even when the site is unreachable. The conditional density and the ratio in (2.9) require a positive visit probability.

**Changing site weights** · Sourav Chatterjee · [Proof of the Path Localization Conjecture for Directed Polymers](https://doi.org/10.1007/s00220-019-03533-1) · [Communications in Mathematical Physics 370(2) (2019), 703–717](https://doi.org/10.1007/s00220-019-03533-1) · Published text · [arXiv 1806.04220v2](https://arxiv.org/pdf/1806.04220v2)

Published version · §1.2, p. 705, and proof of Lemma 2.5, pp. 711–712 · arXiv 1806.04220v2 · §1.2, p. 3, and proof of Lemma 2.5, p. 10 · Lemma 2.5 changes all sites at one time. The library identities here change one site.

Here the starting value is zero at one site. Restoring that value multiplies the weights of visiting paths alone. The formula also covers probabilities zero and one.

**Changing one weight** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [The two-dimensional KPZ equation in the entire subcritical regime](https://doi.org/10.1214/19-aop1383) · [The Annals of Probability 48(3) (2020), 1086–1127](https://doi.org/10.1214/19-aop1383) · Published text · [arXiv 1812.03911v3](https://arxiv.org/pdf/1812.03911v3)

Published version · (1.21)–(1.22), p. 1091, and (2.1), p. 1092 and proof of Lemma 3.3, display after (3.22), p. 1098 · arXiv 1812.03911v3 · (1.21)–(1.22), p. 6, and (2.1), p. 7 and proof of Lemma 3.3, display after (3.22), p. 14 · The calculation is unnumbered in both versions. Equation (3.22) itself bounds a probability.

Starting with disorder zero at the chosen site, a replacement changes its weight by an exponential factor. Normalizing the contributions of visiting and nonvisiting paths gives the finite update. The paper computes an infinitesimal change.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**S. Chatterjee**. Proof of the Path Localization Conjecture for Directed Polymers. Communications in Mathematical Physics 370 · Definition 1.1 and (1.1), p. 704 · Proposition 1.4, p. 705, proof pp. 707–708 · Lemmas 2.5–2.7, pp. 711–713. Passage checked. Chatterjee compares the overlap of two independent paths with the best fixed target for a law on finite nearest-neighbor paths. The library also handles countable path spaces and shorter observation intervals. The derivative in the proof of Lemma 2.6 concerns a visit probability. The library treats fixed bounded observables and the logarithm of the partition function separately.

- Sourav Chatterjee · [Proof of the Path Localization Conjecture for Directed Polymers](https://doi.org/10.1007/s00220-019-03533-1) · [Communications in Mathematical Physics 370(2) (2019), 703–717](https://doi.org/10.1007/s00220-019-03533-1) · [arXiv 1806.04220v2](https://arxiv.org/pdf/1806.04220v2) · [Passage](https://doi.org/10.1007/s00220-019-03533-1)

**F. Caravenna, R. Sun and N. Zygouras**. The two-dimensional KPZ equation in the entire subcritical regime. (1.21)–(1.22), p. 1091 · (2.1), p. 1092 · (3.5)–(3.6), p. 1096 · proof of Lemma 3.3, display after (3.22), p. 1098. Passage checked. Caravenna, Sun and Zygouras count meetings at the sites where disorder acts. To observe only part of a path under the full law, keep every weight and select the gradient components in the interval. The squared gradient sum gives the expected meeting count times the square of the inverse temperature. Divide the count by the number of times to obtain the expected fraction.

- Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [The two-dimensional KPZ equation in the entire subcritical regime](https://doi.org/10.1214/19-aop1383) · [The Annals of Probability 48(3) (2020), 1086–1127](https://doi.org/10.1214/19-aop1383) · [arXiv 1812.03911v3](https://arxiv.org/pdf/1812.03911v3) · [Passage](https://doi.org/10.1214/19-aop1383)

## Proof idea

Start with disorder value zero at the site. Changing that value multiplies the mass of paths visiting the site by the corresponding exponential factor. Divide this new mass by the sum of the changed and unchanged masses.

## Lean implementation

The library combines its finite-path, conditioning and collision arguments. The forward and backward formulas use the same reference step law.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/paths.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.polymerVisitProbability_update_site_from_zero.json)
