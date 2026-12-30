# Theorem 4.11 · Geometric bound on exponential moments of the collision count

[Numbered index](../numbers.html#n4.11) · [DP, Theorem 4.11]

Reader’s guide · Second moments and convergence · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.CollisionSecondMoments
#check DirectedPolymer.referenceWalk_collision_moment_le_of_variance_mul_green_lt_one
```

[Dependency map](../maps/DirectedPolymer.referenceWalk_collision_moment_le_of_variance_mul_green_lt_one.html) · [Text](../maps/DirectedPolymer.referenceWalk_collision_moment_le_of_variance_mul_green_lt_one.md) · [Data](../maps/DirectedPolymer.referenceWalk_collision_moment_le_of_variance_mul_green_lt_one.json)

## Mathematical statement

Use an extended nonnegative reward t satisfying tG < 1. For every n, the walk expectation of (1 + t) raised to Lₙ is at most 1/(1 − tG).

## Comparison with the literature

**Choice of convention**

The geometric series counts positive meetings only. The strict inequality for a finite sum differs from the non-strict condition used to define the threshold.

[Compare by topic](../comparisons.html#n4.11)

## Setting and notation

- The walk has independent increments with common law p on the integer lattice in dimension d ≥ 1.
- Two independent reference walks with law p start together at the origin. Write rⱼ for the probability they meet at time j and G for the sum of rⱼ over j ≥ 1. Thus G excludes the initial meeting and may be infinite.
- Lₙ counts the meetings at times 1 through n.

## Scope

- The same bound works for all n. No environment is needed.
- The Lean parameter χ is an arbitrary reward t, independent of any polymer model.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.CollisionSecondMoments.UniformCollisionMomentBound

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.CollisionSecondMoments
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem referenceWalk_collision_moment_le_of_variance_mul_green_lt_one : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (χ : ℝ≥0∞)
  (hSmall : χ * referenceWalkCollisionGreenFunction p < 1) (n : ℕ),
  (∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
    referencePathProbability p a * referencePathProbability p b *
      (1 + χ) ^ pathCollisionLocalTime n a b) ≤
    (1 - χ * referenceWalkCollisionGreenFunction p)⁻¹
)
```

## Related results

- [Definition 4.6 · Collision Green function](../results/DirectedPolymer.referenceWalkCollisionGreenFunction.md) · Second moments and convergence
- [Theorem 4.13 · Weak disorder under the second-moment condition](../results/DirectedPolymer.normalizedPointToPlane_second_moment_bound_and_weakDisorder.md) · Second moments and convergence
- [Theorem 4.12 · Exact limit of the collision generating function](../results/DirectedPolymer.referenceWalk_collision_moment_monotone_and_iSup.md) · Second moments and convergence

## Cite this result

[DP, Theorem 4.11] · `\cite[Theorem~4.11]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 4.11 in the bibliography](../bibliography.html?q=4.11)

- [Matthias Birkner · Proposition 1 and following paragraph, p. 23, and (4)–(5) (Bir04)](../bibliography.html#Bir04-sa)
- [Francis Comets, Quansheng Liu · §1.2, (3)–(5), (7)–(11), pp. 314–315, and Remark 1.2, p. 316 (CL17)](../bibliography.html#CL17-sc)
- [Yakov G. Sinai · Assumption (1), Theorems 1 and 3, pp. 175–176 (Sin95)](../bibliography.html#Sin95-sc)

Sum the geometric series in the number of positive meetings. Adjust the initial-time convention before comparing the result with Comets and Liu.

**Second moment comparison** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · §1.2, (3)–(5), (7)–(11), pp. 314–315, and Remark 1.2, p. 316 · arXiv 1605.05108v2 · pp. 2–6 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (18)–(19) · The article and the earlier copy agree on the time convention. The initial meeting is counted in both.

The paper uses simple symmetric walk in dimension at least three. For duration n in the library take duration n + 1 there and divide the second moment by 1 + σ(β)². The initial weight is independent. The display after (10) includes divergence at equality.

**Comparison** · Matthias Birkner · [A Condition for Weak Disorder for Directed Polymers in Random Environment](https://doi.org/10.1214/ecp.v9-1104) · [Electronic Communications in Probability 9 (2004), 22–25](https://doi.org/10.1214/ecp.v9-1104) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1104/1104-3654-1-PB.pdf#page=2)

Proposition 1 and following paragraph, p. 23, and (4)–(5)

The conditional criterion and the ordinary second-moment criterion have different hypotheses.

**Earlier argument** · Yakov G. Sinai · [A remark concerning random walks with random potentials](https://doi.org/10.4064/fm-147-2-173-180) · [Fundamenta Mathematicae 147(2) (1995), 173–180](https://doi.org/10.4064/fm-147-2-173-180) · [Article text](https://matwbn.icm.edu.pl/ksiazki/fm/fm147/fm14725.pdf)

Assumption (1), Theorems 1 and 3, pp. 175–176

The proof sums squared norms over selected meeting times for simple walk.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**F. Comets and Q. Liu**. Rate of convergence for polymers in a weak disorder. Comets and Liu, journal §§1.2–2.1, pp. 314–317 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (17)–(19). Pilot comparison. Their simple symmetric walk in d ≥ 3 collects weights at times 0 through n − 1. At length n + 1 their partition function is Wₙ here times an independent initial weight of mean one. Both the second moment and the mean squared error acquire a factor 1 + σ(β)². For their rate comparison the additional restriction λ(2β) − 2λ(β) < (2/d) log(1/π_(d)) is important. Here π_(d) is the positive return probability of the simple walk.

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

**M. Birkner**. A condition for weak disorder for directed polymers in random environment. Electronic Communications in Probability 9 (2004), 22–25 · p. 23, discussion following Proposition 1 · DOI 10.1214/ECP.v9-1104. Comparison with the journal article. For a transient difference walk, the paragraph after Proposition 1 gives the ordinary second-moment criterion in terms of positive-time meetings. Proposition 1 itself conditions on one of the two walks and gives a sufficient condition for weak disorder. Birkner uses a translation-invariant irreducible walk and assumes all real exponential moments of the disorder are finite. If the normalized weight is constant, the second moment is one even for a recurrent difference walk.

- Matthias Birkner · [A Condition for Weak Disorder for Directed Polymers in Random Environment](https://doi.org/10.1214/ecp.v9-1104) · [Electronic Communications in Probability 9 (2004), 22–25](https://doi.org/10.1214/ecp.v9-1104) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1104/1104-3654-1-PB.pdf) · [Passage](https://doi.org/10.1214/ECP.v9-1104)

## Proof idea

Expand the product of meeting factors. Group the nonconstant terms by the first time at which a meeting was selected in the expansion. The walks may also have met earlier, so the factor at this time uses the ordinary meeting probability. Apply induction to the remaining duration and bound the sum of the meeting probabilities by G. The geometric bound follows since tG < 1.

## Lean implementation

The collision identities and two-path integration are part of the library’s own development. The geometric estimate is reused in the sharp criterion.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/second-moments.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.referenceWalk_collision_moment_le_of_variance_mul_green_lt_one.json)
