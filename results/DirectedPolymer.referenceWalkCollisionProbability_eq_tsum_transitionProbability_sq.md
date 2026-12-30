# Theorem 4.8 · Meeting probability from transition probabilities

[Numbered index](../numbers.html#n4.8) · [DP, Theorem 4.8]

Reader’s guide · Second moments and convergence · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.CollisionSecondMoments
#check DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq
```

[Dependency map](../maps/DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.html) · [Text](../maps/DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.md) · [Data](../maps/DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.json)

## Mathematical statement

**Assumptions**

Any step law p and n ≥ 0. Write pₙ(z) for the probability of position z at time n from the origin.

At each time n, rₙ is the sum over sites z of pₙ(z)².

## Comparison with the literature

**Deduction**

Independence identifies the meeting probability, and the second moment of a normalized site weight uses the exponential moment at twice the inverse temperature.

[Compare by topic](../comparisons.html#n4.8)

## Setting and notation

- The walk has independent increments with common law p on the integer lattice in dimension d ≥ 1.
- Two independent reference walks with law p start together at the origin. Write rⱼ for the probability they meet at time j and G for the sum of rⱼ over j ≥ 1. Thus G excludes the initial meeting and may be infinite.

## Scope

- For a nonsymmetric walk the meeting probability need not equal the probability that one walk returns at time 2n.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.CollisionSecondMoments.CollisionProbabilityIdentity

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.CollisionSecondMoments
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (n : ℕ),
  referenceWalkCollisionProbability p n =
    ∑' z : LatticeSite d,
      (referenceWalkTransitionProbability p 0 n (Nat.zero_le n) 0 z) ^ 2
)
```

## Related results

- [Definition 4.5 · Meeting probability at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability.md) · Second moments and convergence
- [Definition 4.6 · Collision Green function](../results/DirectedPolymer.referenceWalkCollisionGreenFunction.md) · Second moments and convergence
- [Theorem 4.12 · Exact limit of the collision generating function](../results/DirectedPolymer.referenceWalk_collision_moment_monotone_and_iSup.md) · Second moments and convergence

## Cite this result

[DP, Theorem 4.8] · `\cite[Theorem~4.8]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 4.8 in the bibliography](../bibliography.html?q=4.8)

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

**S. Junk and H. Lacoin**. Coincidence of critical points for directed polymers for general environments and random walks. Journal, (4), p. 91, Lemma 3.3, p. 97, (25)–(26), p. 98, and §4.3, starting on p. 99. Pilot comparison. The meeting sum starts at one for a general step law. Their definition of the critical parameter takes a supremum over β ≥ 0 using a non-strict inequality. At a fixed β where the product equals one the geometric series diverges. The library considers admissible real β individually, without requiring all exponential moments.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

**M. Birkner**. A condition for weak disorder for directed polymers in random environment. Electronic Communications in Probability 9 (2004), 22–25 · p. 23, discussion following Proposition 1 · DOI 10.1214/ECP.v9-1104. Comparison with the journal article. For a transient difference walk, the paragraph after Proposition 1 gives the ordinary second-moment criterion in terms of positive-time meetings. Proposition 1 itself conditions on one of the two walks and gives a sufficient condition for weak disorder. Birkner uses a translation-invariant irreducible walk and assumes all real exponential moments of the disorder are finite. If the normalized weight is constant, the second moment is one even for a recurrent difference walk.

- Matthias Birkner · [A Condition for Weak Disorder for Directed Polymers in Random Environment](https://doi.org/10.1214/ecp.v9-1104) · [Electronic Communications in Probability 9 (2004), 22–25](https://doi.org/10.1214/ecp.v9-1104) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1104/1104-3654-1-PB.pdf) · [Passage](https://doi.org/10.1214/ECP.v9-1104)

## Proof idea

Write pₙ(z) for the probability that one walk is at z at time n. For a fixed site z, independence gives probability pₙ(z)² that both walks are at z at time n. The events for different sites are disjoint. Sum over z.

## Lean implementation

The collision identities and two-path integration are part of the library’s own development. The geometric estimate is reused in the sharp criterion.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/second-moments.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.json)
