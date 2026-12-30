# Theorem 1.25 · Effect of one site weight on a polymer expectation

[Numbered index](../numbers.html#n1.25) · [DP, Theorem 1.25]

Reader’s guide · Paths and partition functions · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.polymerExpectation_mul_site_weight
```

[Dependency map](../maps/DirectedPolymer.polymerExpectation_mul_site_weight.html) · [Text](../maps/DirectedPolymer.polymerExpectation_mul_site_weight.md) · [Data](../maps/DirectedPolymer.polymerExpectation_mul_site_weight.json)

## Mathematical statement

**Assumptions**

Select a free or fixed endpoint. For probabilities and reweighting assume the selected total mass is positive and finite and the site is at an arrival time.

Keep the same fixed bounded function of the path. Multiply its contribution on paths visiting the chosen site by r > 0, leave the other contributions unchanged and divide the resulting expectation by 1 − q + rq, where q is the original probability of visiting the site. This gives its expectation under the changed law.

## Comparison with the literature

**Deduction**

Splitting the paths according to whether they visit the chosen site gives the change of weight formula directly.

[Compare by topic](../comparisons.html#n1.25)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- For times m ≤ n, a path starting at x at time m collects the weights of its arrivals at times m + 1 through n. A free endpoint means summing over all terminal sites.

## Scope

- The calculation is deterministic. No distribution of the environment is needed.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.PolymerAndWalkIdentities.A2

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.PolymerAndWalkIdentities
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem polymerExpectation_mul_site_weight : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d) (v : Option (LatticeSite d))
    (hp : 0 < partitionFunctionWithTerminalCondition p w m N hmN x v)
    (hf : partitionFunctionWithTerminalCondition p w m N hmN x v ≠ ∞)
    (k : ℕ+) (hmk : m < (k : ℕ)) (hkN : (k : ℕ) ≤ N) (y : LatticeSite d) (r : ℝ) (hr : 0 < r)
    (F : PathIncrements d (N - m) → ℝ) (hF : ∃ C : ℝ, ∀ a, |F a| ≤ C),
  let w' := Function.update w (k, y)
    (⟨r * (w (k, y)).val, mul_pos hr (w (k, y)).property⟩ : {z : ℝ // 0 < z})
  let μ := polymerMeasureWithTerminalCondition p w m N hmN x v hp hf
  let hit := fun a : PathIncrements d (N - m) =>
    pathPosition m N x a ⟨k.val, hmk.le, hkN⟩ = y
  let q := ∑' a, if hit a then (μ a).toReal else 0
  ∃ (hp' : 0 < partitionFunctionWithTerminalCondition p w' m N hmN x v)
    (hf' : partitionFunctionWithTerminalCondition p w' m N hmN x v ≠ ∞),
    let μ' := polymerMeasureWithTerminalCondition p w' m N hmN x v hp' hf'
    (∑' a, (μ' a).toReal * F a) =
      ((∑' a, (μ a).toReal * F a) +
        (r - 1) * ∑' a, if hit a then (μ a).toReal * F a else 0) /
          (1 - q + r * q)
)
```

## Related results

- [Theorem 1.26 · Visit probability after changing the disorder at one site](../results/DirectedPolymer.polymerVisitProbability_update_site_from_zero.md) · Paths and partition functions
- [Theorem 1.27 · Single-site derivative of the log partition function](../results/DirectedPolymer.hasDerivAt_log_partitionFunction_update_site.md) · Paths and partition functions
- [Definition 6.7 · Polymer bridge between two specified sites](../results/DirectedPolymer.pointToPointPolymerMeasure.md) · Visits and overlap
- [Theorem 1.24 · Effect of one site weight on the partition function](../results/DirectedPolymer.partitionFunction_mul_site_weight.md) · Paths and partition functions

## Cite this result

[DP, Theorem 1.25] · `\cite[Theorem~1.25]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 1.25 in the bibliography](../bibliography.html?q=1.25)

- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · (1.21)–(1.22), p. 1091, and (2.1), p. 1092 and proof of Lemma 3.3, display after (3.22), p. 1098 (CSZ20)](../bibliography.html#CSZ20-sb)
- [Sourav Chatterjee · §1.2, p. 705, and proof of Lemma 2.5, pp. 711–712 (Cha19)](../bibliography.html#Cha19-sb)

The comparison with polymer localization concerns the Gibbs law. The identities for a change at one site follow by splitting the sum into paths that visit that site and paths that do not. They allow the terminal condition displayed here.

**Changing site weights** · Sourav Chatterjee · [Proof of the Path Localization Conjecture for Directed Polymers](https://doi.org/10.1007/s00220-019-03533-1) · [Communications in Mathematical Physics 370(2) (2019), 703–717](https://doi.org/10.1007/s00220-019-03533-1) · Published text · [arXiv 1806.04220v2](https://arxiv.org/pdf/1806.04220v2)

Published version · §1.2, p. 705, and proof of Lemma 2.5, pp. 711–712 · arXiv 1806.04220v2 · §1.2, p. 3, and proof of Lemma 2.5, p. 10 · Lemma 2.5 changes all sites at one time. The library identities here change one site.

Split both the weighted sum of the observable and the partition function into paths that visit the site and paths that miss it. This gives the library identity for a fixed bounded observable under either endpoint condition.

**Changing one weight** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [The two-dimensional KPZ equation in the entire subcritical regime](https://doi.org/10.1214/19-aop1383) · [The Annals of Probability 48(3) (2020), 1086–1127](https://doi.org/10.1214/19-aop1383) · Published text · [arXiv 1812.03911v3](https://arxiv.org/pdf/1812.03911v3)

Published version · (1.21)–(1.22), p. 1091, and (2.1), p. 1092 and proof of Lemma 3.3, display after (3.22), p. 1098 · arXiv 1812.03911v3 · (1.21)–(1.22), p. 6, and (2.1), p. 7 and proof of Lemma 3.3, display after (3.22), p. 14 · The calculation is unnumbered in both versions. Equation (3.22) itself bounds a probability.

Apply the visit and nonvisit decomposition to both the weighted observable and the partition function. The paper’s derivative calculation motivates this comparison. The finite change for a fixed bounded observable requires the additional division by the changed partition function.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**S. Chatterjee**. Proof of the Path Localization Conjecture for Directed Polymers. Communications in Mathematical Physics 370 · Definition 1.1 and (1.1), p. 704 · Proposition 1.4, p. 705, proof pp. 707–708 · Lemmas 2.5–2.7, pp. 711–713. Passage checked. Chatterjee compares the overlap of two independent paths with the best fixed target for a law on finite nearest-neighbor paths. The library also handles countable path spaces and shorter observation intervals. The derivative in the proof of Lemma 2.6 concerns a visit probability. The library treats fixed bounded observables and the logarithm of the partition function separately.

- Sourav Chatterjee · [Proof of the Path Localization Conjecture for Directed Polymers](https://doi.org/10.1007/s00220-019-03533-1) · [Communications in Mathematical Physics 370(2) (2019), 703–717](https://doi.org/10.1007/s00220-019-03533-1) · [arXiv 1806.04220v2](https://arxiv.org/pdf/1806.04220v2) · [Passage](https://doi.org/10.1007/s00220-019-03533-1)

**F. Caravenna, R. Sun and N. Zygouras**. The two-dimensional KPZ equation in the entire subcritical regime. (1.21)–(1.22), p. 1091 · (2.1), p. 1092 · (3.5)–(3.6), p. 1096 · proof of Lemma 3.3, display after (3.22), p. 1098. Passage checked. Caravenna, Sun and Zygouras count meetings at the sites where disorder acts. To observe only part of a path under the full law, keep every weight and select the gradient components in the interval. The squared gradient sum gives the expected meeting count times the square of the inverse temperature. Divide the count by the number of times to obtain the expected fraction.

- Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [The two-dimensional KPZ equation in the entire subcritical regime](https://doi.org/10.1214/19-aop1383) · [The Annals of Probability 48(3) (2020), 1086–1127](https://doi.org/10.1214/19-aop1383) · [arXiv 1812.03911v3](https://arxiv.org/pdf/1812.03911v3) · [Passage](https://doi.org/10.1214/19-aop1383)

## Proof idea

Split the weighted sum of the observable according to the visit event. Multiply only the visiting contribution by the new factor, then divide by the changed total mass.

## Lean implementation

The library combines its finite-path, conditioning and collision arguments. The forward and backward formulas use the same reference step law.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/paths.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.polymerExpectation_mul_site_weight.json)
