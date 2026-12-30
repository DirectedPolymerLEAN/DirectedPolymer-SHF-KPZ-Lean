# Theorem 17.8 · Harris inequality on a countable product

[Numbered index](../numbers.html#n17.8) · [DP, Theorem 17.8]

Reader’s guide · Invariance principles and Brownian motion · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.integral_mul_ge_of_monotone_infinitePi
```

[Dependency map](../maps/DirectedPolymer.integral_mul_ge_of_monotone_infinitePi.html) · [Text](../maps/DirectedPolymer.integral_mul_ge_of_monotone_infinitePi.md) · [Data](../maps/DirectedPolymer.integral_mul_ge_of_monotone_infinitePi.json)

## Mathematical statement

**Assumptions**

Both increasing functions are nonnegative and measurable. Require integrability of the functions and their product.

On a countable product of real probability spaces, two nonnegative measurable increasing functions have nonnegative covariance if each function and their product are integrable. The coordinate laws may differ.

## Comparison with the literature

**Deduction**

Esary, Proschan and Walkup treat finite independent families. Last, Szekli and Yogeshwaran give the passage to countably many coordinates. Truncation then covers the nonnegative functions here.

**Outstanding reference question**

- Compare Harris and Preston directly with the respective claims. The countable-product statement has a separate proof.
- Check the binary example and its historical reference in the journal edition.

[Compare by topic](../comparisons.html#n17.8)

## Setting and notation

- The coordinates are independent real random variables on a countable product.

## Scope

- This is a general correlation inequality. Its application to weighted path integrals is a separate step.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.InvariancePrinciple.A1

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Donsker
import DirectedPolymer.AlmostSureInvariance
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem integral_mul_ge_of_monotone_infinitePi : (
∀ {ι : Type u} [Countable ι] (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
  (f g : (ι → ℝ) → ℝ) (hf : Measurable f) (hg : Measurable g)
  (hfm : Monotone f) (hgm : Monotone g)
  (hfn : ∀ y, 0 ≤ f y) (hgn : ∀ y, 0 ≤ g y),
  let P := Measure.infinitePi μ
  Integrable f P → Integrable g P → Integrable (fun y => f y * g y) P →
    (∫ y, f y ∂P) * (∫ y, g y ∂P) ≤ ∫ y, f y * g y ∂P
)
```

## Related results

- [Theorem 17.9 · Averaging a weighted path expectation over disorder](../results/DirectedPolymer.integrable_weightedPathExpectation_and_integral.md) · Invariance principles and Brownian motion
- [Theorem 17.1 · Finite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.2 · Infinite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion

## Cite this result

[DP, Theorem 17.8] · `\cite[Theorem~17.8]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 17.8 in the bibliography](../bibliography.html?q=17.8)

- [J. D. Esary, F. Proschan, D. W. Walkup · Definition 1.1 and Theorem 2.1 (EPW67)](../bibliography.html#EPW67-r1)
- [T. E. Harris · Harris’s inequality as cited by Riordan and Warnke (Har60)](../bibliography.html#Har60-r1)
- [Hubert Lacoin · Lemma 2.1 (Lac25)](../bibliography.html#Lac25-r3)
- [Günter Last, Ryszard Szekli, D. Yogeshwaran · Theorem 3.3 (LSY20)](../bibliography.html#LSY20-r1)
- [C. J. Preston · Theorem 3 as cited by Lacoin (Pre74)](../bibliography.html#Pre74-r1)
- [Oliver Riordan, Lutz Warnke · Equations (1)–(2) (RW15)](../bibliography.html#RW15-r1)

First use positive association for finite independent families, then pass to countably many coordinates. For unbounded nonnegative functions, truncate both at the same positive level. As the level tends to infinity the two truncations and their product increase to their limits. Monotone convergence gives the covariance inequality under the stated integrability assumptions.

**Association of finite independent families** · J. D. Esary, F. Proschan, D. W. Walkup · [Association of Random Variables, with Applications](https://doi.org/10.1214/aoms/1177698701) · [Annals of Mathematical Statistics 38(5) (1967), 1466–1474](https://doi.org/10.1214/aoms/1177698701) · [Article text](https://stat.cmu.edu/~brian/720/week02/esary-proschan-walkup-1967.pdf#page=3)

Definition 1.1 and Theorem 2.1, pp. 1466–1467

Independent real variables form an associated family. The marginal laws may differ. Apply this result to every finite subfamily.

**Passage to a countable family** · Günter Last, Ryszard Szekli, D. Yogeshwaran · [Some remarks on associated random fields, random measures and point processes](https://doi.org/10.30757/ALEA.v17-14) · [ALEA 17 (2020), 355–374](https://doi.org/10.30757/ALEA.v17-14) · [Article text](https://alea.impa.br/articles/v17/17-14.pdf#page=4)

Definition 3.1(ii), (3.2), p. 358, and Theorem 3.3, p. 359

Positive association of all finite subfamilies suffices for a countable family. The real line with its usual order meets the ordered Polish space assumptions. Apply the result to bounded measurable increasing functions before truncation is removed.

**Proof method** · Hubert Lacoin · [A short proof of diffusivity for the directed polymers in the weak disorder phase](https://doi.org/10.1214/25-ecp693) · [Electronic Communications in Probability 30 (2025), paper 42, 1–6](https://doi.org/10.1214/25-ecp693) · Published text · [arXiv 2410.07068v2](https://arxiv.org/pdf/2410.07068v2)

Published version · §2.1, Lemma 2.1, (2.1)–(2.5), p. 4, and reference [9], p. 6 · arXiv 2410.07068v2 · §2.1, Lemma 2.1, (3)–(4), p. 3 · The journal gives the conditional correlation step in (2.5) on p. 4.

Lacoin conditions on the earlier layers and applies positive association to functions increasing in the remaining weights. He calls this the Harris/FKG inequality and refers to Preston, Theorem 3, for a continuous setting.

**Historical lead** · T. E. Harris · [A lower bound for the critical probability in a certain percolation process](https://doi.org/10.1017/S0305004100034241) · [Proceedings of the Cambridge Philosophical Society 56(1) (1960), 13–20](https://doi.org/10.1017/S0305004100034241) · Indirect reference · original passage unverified

Through Oliver Riordan, Lutz Warnke · arXiv 1203.1024v2, example after (1)–(2), p. 1, and [4], p. 5

Riordan and Warnke attribute positive correlation of increasing events on a binary product space to Harris. Check the original formulation before extending that historical credit to functions of real coordinates.

**Historical lead** · C. J. Preston · [A generalization of the FKG inequalities](https://doi.org/10.1007/BF01645981) · [Communications in Mathematical Physics 36(3) (1974), 233–241](https://doi.org/10.1007/BF01645981) · Indirect reference · original passage unverified

Through Hubert Lacoin · Proof of Lemma 2.1, (2.5), p. 4, and [9], p. 6

Lacoin points to Preston’s Theorem 3 for a continuous setting. The precise index set, marginal laws and integrability conditions in that theorem still need checking.

**Historical account of positive association** · Oliver Riordan, Lutz Warnke · [The Janson inequalities for general up-sets](https://doi.org/10.1002/rsa.20506) · [Random Structures & Algorithms 46(2) (2015), 391–395](https://doi.org/10.1002/rsa.20506) · [Passage checked in arXiv 1203.1024v2](https://arxiv.org/pdf/1203.1024v2)

(1)–(2) and the following example, p. 1, and references [4] and [9], p. 5 · The locations refer to arXiv 1203.1024v2. The published numbering has not been checked.

Positive association is an assumption in (1). The authors identify Harris’s lemma for increasing events on binary product spaces. The library proves the correlation inequality for nonnegative increasing functions of countably many independent real coordinates.

**Source status** · The preprint locations have been checked in the indicated versions. Published numbering is unconfirmed for those passages. The earlier results marked indirect are described through the cited accounts.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Lacoin · Berger · Comets and Yoshida**. Transferring reference walk limits. Lacoin, journal, Theorem 1.1, Proposition 1.2 and Lemma 2.1, pp. 2–4 · Berger, Theorem 2.24 and Lemma 2.25, printed p. 36 (PDF pp. 40–41, including the proof). See Assumption 2.23 · Comets and Yoshida, Theorem 5.1, (5.2)–(5.3), p. 1759. Comparison from the recorded source review. Lacoin bounds the mean absolute discrepancy uniformly over fixed future events and terminal times. The suprema in (1.7) come after expectation. His almost sure conclusion concerns a subsequence. The general transfer uses the stated replacement hypothesis and a reference limit in the given topology.

- Hubert Lacoin · [A short proof of diffusivity for the directed polymers in the weak disorder phase](https://doi.org/10.1214/25-ecp693) · [Electronic Communications in Probability 30 (2025), paper 42, 1–6](https://doi.org/10.1214/25-ecp693) · [arXiv 2410.07068v2](https://arxiv.org/pdf/2410.07068v2) · [Passage](https://doi.org/10.1214/25-ecp693)

- Q. Berger · [Random polymers in random environment: an introduction to disordered systems](https://www.math.univ-paris13.fr/~quentin.berger/documents/Disordered-Polymers.pdf) · [Lecture notes of 16 April 2026](https://www.math.univ-paris13.fr/~quentin.berger/documents/Disordered-Polymers.pdf) · [Passage](https://www.math.univ-paris13.fr/~quentin.berger/documents/Disordered-Polymers.pdf#page=40)

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

## Proof idea

Truncate each function from above at the same positive integer. The truncations remain increasing, so the bounded Harris inequality applies. The original functions dominate their truncations and the original product dominates the product of the truncations. Dominated convergence gives the inequality for the three expectations.

## Lean implementation

The product correlation estimate uses the general Harris inequality retained from Critical2DKPZ, with earlier Lattice-Probability credit to Ahmed Bou-Rabee and the formal-math contributors.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/paths-limit.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.integral_mul_ge_of_monotone_infinitePi.json)
