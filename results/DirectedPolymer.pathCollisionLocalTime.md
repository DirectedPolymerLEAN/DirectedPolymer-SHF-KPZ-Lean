# Definition 4.4 · Collision count at positive times

[Numbered index](../numbers.html#n4.4) · [DP, Definition 4.4]

Reader’s guide · Second moments and convergence · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer.CollisionSecondMoments
#check DirectedPolymer.pathCollisionLocalTime
```

[Dependency map](../maps/DirectedPolymer.pathCollisionLocalTime.html) · [Text](../maps/DirectedPolymer.pathCollisionLocalTime.md) · [Data](../maps/DirectedPolymer.pathCollisionLocalTime.json)

## Mathematical statement

**Assumptions**

Two paths with n increments each, both starting at the origin.

Lₙ counts the times j from 1 to n at which the positions agree. In particular L₀ = 0.

## Setting and notation

- Each path is given by a sequence of lattice increments in the same dimension d ≥ 1.

## Scope

- Counting the initial meeting would add one to Lₙ.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.ReferenceWalk.PathCollisionLocalTime

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.CollisionSecondMoments
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
noncomputable def pathCollisionLocalTime {d : ℕ+} (n : ℕ)
    (a b : PathIncrements d n) : ℕ :=
  ∑ j : Fin n,
    if pathPosition 0 n 0 a ⟨j.val + 1, Nat.zero_le _, Nat.succ_le_of_lt j.isLt⟩ =
       pathPosition 0 n 0 b ⟨j.val + 1, Nat.zero_le _, Nat.succ_le_of_lt j.isLt⟩
    then 1 else 0
```

## Related results

- [Definition 4.5 · Meeting probability at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability.md) · Second moments and convergence
- [Theorem 4.10 · Second moment from the collision count](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment.md) · Second moments and convergence
- [Theorem 4.12 · Exact limit of the collision generating function](../results/DirectedPolymer.referenceWalk_collision_moment_monotone_and_iSup.md) · Second moments and convergence

## Cite this result

[DP, Definition 4.4] · `\cite[Definition~4.4]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 4.4 in the bibliography](../bibliography.html?q=4.4)

- [Francis Comets, Nobuo Yoshida · Theorem A and (6.3) (CY06)](../bibliography.html#d-collision)
- [Stefan Junk, Hubert Lacoin · (2)–(4), pp. 89–91, Lemmas 3.2–3.3, pp. 96–97, and §4.3 (JL26a)](../bibliography.html#JL26a-sb)
- [Yakov G. Sinai · Assumption (1), Theorems 1 and 3, pp. 175–176 (Sin95)](../bibliography.html#Sin95-sc)

The two-walk identity uses meetings strictly after the start. The variance of one normalized weight is the excess factor at a meeting. Sinai uses this factor for simple walk. Junk and Lacoin use a positive-time sum for more general walks.

**Convention** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

(6.3), p. 1765

Check the simple symmetric reference law and the moment assumptions before transferring a result.

**Convention** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

(2)–(4), pp. 89–91, Lemmas 3.2–3.3, pp. 96–97, and §4.3

Check the walk law, moment assumptions and strictness of the threshold in the indicated passage.

**Earlier argument** · Yakov G. Sinai · [A remark concerning random walks with random potentials](https://doi.org/10.4064/fm-147-2-173-180) · [Fundamenta Mathematicae 147(2) (1995), 173–180](https://doi.org/10.4064/fm-147-2-173-180) · [Article text](https://matwbn.icm.edu.pl/ksiazki/fm/fm147/fm14725.pdf)

Assumption (1), Theorems 1 and 3, pp. 175–176

The proof sums squared norms over selected meeting times for simple walk.

## Other comparisons for the topic

Convention. Compare the settings before attributing a full Lean statement to a cited work.

**F. Comets and N. Yoshida**. Directed Polymers in Random Environment are Diffusive at Weak Disorder. Journal, (2.3)–(2.4) and Proposition 3.1, pp. 1751–1752, (3.8), Theorem 3.2 and Lemma 3.3, pp. 1753–1754, and (6.3), p. 1765. Pilot comparison. The two-path calculation in (6.3) counts the times 1 through n. Proposition 3.1 identifies uniform integrability with weak disorder in their model. The comparison is for the simple random walk and an environment with all exponential moments. The library also handles arbitrary step laws and the two-path identity with extended values.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

**F. Comets and Q. Liu**. Rate of convergence for polymers in a weak disorder. Comets and Liu, journal §§1.2–2.1, pp. 314–317 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (17)–(19). Pilot comparison. Their simple symmetric walk in d ≥ 3 collects weights at times 0 through n − 1. At length n + 1 their partition function is Wₙ here times an independent initial weight of mean one. Both the second moment and the mean squared error acquire a factor 1 + σ(β)². For their rate comparison the additional restriction λ(2β) − 2λ(β) < (2/d) log(1/π_(d)) is important. Here π_(d) is the positive return probability of the simple walk.

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

## Construction

Compare positions after each increment.

## Lean implementation

The collision identities and two-path integration are part of the library’s own development. The geometric estimate is reused in the sharp criterion.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/second-moments.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.pathCollisionLocalTime.json)
