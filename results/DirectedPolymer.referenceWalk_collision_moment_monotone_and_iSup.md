# Theorem 4.12 · Exact limit of the collision generating function

[Numbered index](../numbers.html#n4.12) · [DP, Theorem 4.12]

Reader’s guide · Second moments and convergence · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.SharpSecondMoments
#check DirectedPolymer.referenceWalk_collision_moment_monotone_and_iSup
```

[Dependency map](../maps/DirectedPolymer.referenceWalk_collision_moment_monotone_and_iSup.html) · [Text](../maps/DirectedPolymer.referenceWalk_collision_moment_monotone_and_iSup.md) · [Data](../maps/DirectedPolymer.referenceWalk_collision_moment_monotone_and_iSup.json)

## Mathematical statement

**Assumptions**

Take any extended nonnegative reward t.

The walk expectation of (1 + t) raised to Lₙ is nondecreasing in n. Its supremum equals 1/(1 − tG) when tG < 1 and infinity otherwise.

## Comparison with the literature

**Choice of convention**

The geometric series counts positive meetings only. The strict inequality for a finite sum differs from the non-strict condition used to define the threshold.

[Compare by topic](../comparisons.html#n4.12)

## Setting and notation

- The walk has independent increments with common law p on the integer lattice in dimension d ≥ 1.
- Two independent reference walks with law p start together at the origin. Write rⱼ for the probability they meet at time j and G for the sum of rⱼ over j ≥ 1. Thus G excludes the initial meeting and may be infinite.
- Lₙ counts the meetings at times 1 through n.

## Scope

- The theorem states monotonicity and the supremum. Convergence follows by monotonicity. Its reward t is an arbitrary parameter, with no environment required. In the extended nonnegative reals, 0 · ∞ = 0. With zero reward the generating function is identically one even if the expected total number of meetings is infinite.
- In the Lean declaration χ denotes the arbitrary reward t.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.SharpSecondMoments.Walk

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.SharpSecondMoments
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem referenceWalk_collision_moment_monotone_and_iSup : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (χ : ℝ≥0∞),
  let M : ℕ → ℝ≥0∞ := fun n =>
    ∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
      referencePathProbability p a * referencePathProbability p b *
        (1 + χ) ^ pathCollisionLocalTime n a b
  Monotone M ∧ (⨆ n : ℕ, M n) = (1 - χ * referenceWalkCollisionGreenFunction p)⁻¹
)
```

## Related results

- [Definition 4.4 · Collision count at positive times](../results/DirectedPolymer.pathCollisionLocalTime.md) · Second moments and convergence
- [Definition 4.6 · Collision Green function](../results/DirectedPolymer.referenceWalkCollisionGreenFunction.md) · Second moments and convergence
- [Theorem 4.11 · Geometric bound on exponential moments of the collision count](../results/DirectedPolymer.referenceWalk_collision_moment_le_of_variance_mul_green_lt_one.md) · Second moments and convergence
- [Theorem 4.1 · Sharp second-moment criterion](../results/DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.md) · Second moments and convergence

## Cite this result

[DP, Theorem 4.12] · `\cite[Theorem~4.12]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 4.12 in the bibliography](../bibliography.html?q=4.12)

- [Stefan Junk, Hubert Lacoin · (2)–(4), pp. 89–91, and the discussion immediately after (4) (JL26a)](../bibliography.html#JL26a-sa)
- [Yakov G. Sinai · Theorems 1 and 3 (Sin95)](../bibliography.html#Sin95-r1)
- [Renming Song, Xian Yin Zhou · Return-probability identity (2), p. 281. For the sufficient condition and second-moment estimate see Lemma 1 and its proof, pp. 282–283. (SZ96)](../bibliography.html#SZ96-sa)

The successive positive gaps between selected meetings give a geometric series. The fixed-parameter bound requires a strict inequality. The non-strict inequality defining a supremum in the literature has a different purpose.

**Earlier argument** · Yakov G. Sinai · [A remark concerning random walks with random potentials](https://doi.org/10.4064/fm-147-2-173-180) · [Fundamenta Mathematicae 147(2) (1995), 173–180](https://doi.org/10.4064/fm-147-2-173-180) · [Article text](https://matwbn.icm.edu.pl/ksiazki/fm/fm147/fm14725.pdf)

Definition of the meeting sum, p. 174, (1) and Theorem 1, p. 175, and proof, p. 176

Sinai uses two independent simple walks, sums over positive meeting times and obtains a convergent geometric series under a strict inequality. The library also evaluates the divergent case and allows infinite nonnegative weights.

**Background on the sufficient condition** · Renming Song, Xian Yin Zhou · [A remark on diffusion of directed polymers in random environments](https://doi.org/10.1007/bf02175566) · [Journal of Statistical Physics 85(1-2) (1996), 277–289](https://doi.org/10.1007/bf02175566) · Published text

Return-probability identity (2), p. 281. For the sufficient condition and second-moment estimate see Lemma 1 and its proof, pp. 282–283.

The argument gives a sufficient bound for simple symmetric walk in dimension greater than two. The library also evaluates the divergent case of the geometric series.

**Comparison** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

(2)–(4), pp. 89–91, and the discussion immediately after (4)

The threshold is a supremum defined with a non-strict inequality. The fixed-parameter calculation uses a strict inequality, except that a constant normalized weight always has bounded second moments. The library allows restricted exponential moment domains.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**F. Comets and Q. Liu**. Rate of convergence for polymers in a weak disorder. Comets and Liu, journal §§1.2–2.1, pp. 314–317 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (17)–(19). Pilot comparison. Their simple symmetric walk in d ≥ 3 collects weights at times 0 through n − 1. At length n + 1 their partition function is Wₙ here times an independent initial weight of mean one. Both the second moment and the mean squared error acquire a factor 1 + σ(β)². For their rate comparison the additional restriction λ(2β) − 2λ(β) < (2/d) log(1/π_(d)) is important. Here π_(d) is the positive return probability of the simple walk.

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

**S. Junk and H. Lacoin**. Coincidence of critical points for directed polymers for general environments and random walks. Journal, (4), p. 91, Lemma 3.3, p. 97, (25)–(26), p. 98, and §4.3, starting on p. 99. Pilot comparison. The meeting sum starts at one for a general step law. Their definition of the critical parameter takes a supremum over β ≥ 0 using a non-strict inequality. At a fixed β where the product equals one the geometric series diverges. The library considers admissible real β individually, without requiring all exponential moments.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

## Proof idea

Expand the product of meeting factors and group terms by the first meeting selected in the expansion. The resulting recursion gives monotonicity by induction. Write S for the supremum of the expectations over all durations. At duration n + b, keep the terms for the first b possible times of the selected meeting. Each leaves at least n steps. Taking suprema over n and b gives S ≥ 1 + tGS. Iterating this inequality bounds every partial geometric sum by S. The upper bound follows from the same recursion when tG < 1. When tG ≥ 1, the partial sums have infinite supremum.

## Lean implementation

The sharp walk calculation reuses the library’s collision recurrence. The polymer argument adapts earlier work in the library on measurable versions of the random field.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/second-moments.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.referenceWalk_collision_moment_monotone_and_iSup.json)
