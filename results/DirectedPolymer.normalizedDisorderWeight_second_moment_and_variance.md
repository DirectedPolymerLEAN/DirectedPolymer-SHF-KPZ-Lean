# Theorem 4.9 · Finiteness of the variance of a normalized site weight

[Numbered index](../numbers.html#n4.9) · [DP, Theorem 4.9]

Reader’s guide · Second moments and convergence · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.CollisionSecondMoments
#check DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance
```

[Dependency map](../maps/DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance.html) · [Text](../maps/DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance.md) · [Data](../maps/DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance.json)

## Mathematical statement

**Assumptions**

Use the single-site law and exponential moment at β stated in the setting.

E[Y²] = 1 + σ(β)². This is finite exactly when E[exp(2βω)] is finite. In that case σ(β)² = exp(λ(2β) − 2λ(β)) − 1.

## Comparison with the literature

**Deduction**

Independence identifies the meeting probability, and the second moment of a normalized site weight uses the exponential moment at twice the inverse temperature.

[Compare by topic](../comparisons.html#n4.9)

## Setting and notation

- For real β assume E[exp(βω)] is finite at a single site. Define λ(β) = log E[exp(βω)], Y = exp(βω − λ(β)) and σ(β)² = E[(Y − 1)²], allowing infinite variance.

## Scope

- When the doubled moment is infinite, use the first equality in the extended nonnegative reals.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.CollisionSecondMoments.NormalizedDisorderWeightVariance

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.CollisionSecondMoments
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedDisorderWeight_second_moment_and_variance : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν),
  (∫⁻ r, (ENNReal.ofReal (normalizedDisorderWeight ν β hExp r).val) ^ 2 ∂ν) =
    1 + normalizedDisorderWeightVariance ν β hExp ∧
  (normalizedDisorderWeightVariance ν β hExp ≠ ⊤ ↔
    Integrable (fun r : ℝ => Real.exp ((2 * β) * r)) ν) ∧
  ∀ hExpTwo : Integrable (fun r : ℝ => Real.exp ((2 * β) * r)) ν,
    normalizedDisorderWeightVariance ν β hExp =
      ENNReal.ofReal (Real.exp (cgf id ν (2 * β) - 2 * cgf id ν β) - 1)
)
```

## Related results

- [Definition 4.7 · Variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeightVariance.md) · Second moments and convergence
- [Theorem 4.10 · Second moment from the collision count](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment.md) · Second moments and convergence
- [Theorem 4.1 · Sharp second-moment criterion](../results/DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.md) · Second moments and convergence

## Cite this result

[DP, Theorem 4.9] · `\cite[Theorem~4.9]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 4.9 in the bibliography](../bibliography.html?q=4.9)

- [Francis Comets, Nobuo Yoshida · Theorem A and (6.3) (CY06)](../bibliography.html#r-sec)
- [Stefan Junk, Hubert Lacoin · (2)–(4), pp. 89–91, Lemmas 3.2–3.3, pp. 96–97, and §4.3 (JL26a)](../bibliography.html#JL26a-sb)
- [Yakov G. Sinai · Assumption (1), Theorems 1 and 3, pp. 175–176 (Sin95)](../bibliography.html#Sin95-sc)

Independence of two reference walks gives the sum of squared transition probabilities. Squaring a single normalized site weight doubles its exponential parameter. These identities explain the two factors in the collision criterion.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

(6.3), p. 1765

Check the simple symmetric reference law and the moment assumptions before transferring a result.

**Comparison** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

(2)–(4), pp. 89–91, Lemmas 3.2–3.3, pp. 96–97, and §4.3

Check the walk law, moment assumptions and strictness of the threshold in the indicated passage.

**Earlier argument** · Yakov G. Sinai · [A remark concerning random walks with random potentials](https://doi.org/10.4064/fm-147-2-173-180) · [Fundamenta Mathematicae 147(2) (1995), 173–180](https://doi.org/10.4064/fm-147-2-173-180) · [Article text](https://matwbn.icm.edu.pl/ksiazki/fm/fm147/fm14725.pdf)

Assumption (1), Theorems 1 and 3, pp. 175–176

The proof sums squared norms over selected meeting times for simple walk.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**F. Comets and Q. Liu**. Rate of convergence for polymers in a weak disorder. Comets and Liu, journal §§1.2–2.1, pp. 314–317 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (17)–(19). Pilot comparison. Their simple symmetric walk in d ≥ 3 collects weights at times 0 through n − 1. At length n + 1 their partition function is Wₙ here times an independent initial weight of mean one. Both the second moment and the mean squared error acquire a factor 1 + σ(β)². For their rate comparison the additional restriction λ(2β) − 2λ(β) < (2/d) log(1/π_(d)) is important. Here π_(d) is the positive return probability of the simple walk.

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

**S. Junk and H. Lacoin**. Coincidence of critical points for directed polymers for general environments and random walks. Journal, (4), p. 91, Lemma 3.3, p. 97, (25)–(26), p. 98, and §4.3, starting on p. 99. Pilot comparison. The meeting sum starts at one for a general step law. Their definition of the critical parameter takes a supremum over β ≥ 0 using a non-strict inequality. At a fixed β where the product equals one the geometric series diverges. The library considers admissible real β individually, without requiring all exponential moments.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

## Proof idea

Normalize the first and second moments separately and center at the mean one.

## Lean implementation

The collision identities and two-path integration are part of the library’s own development. The geometric estimate is reused in the sharp criterion.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/second-moments.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance.json)
