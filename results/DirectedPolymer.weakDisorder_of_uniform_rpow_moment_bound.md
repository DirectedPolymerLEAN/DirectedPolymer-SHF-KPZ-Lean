# Theorem 10.12 · Weak disorder from a uniform moment bound of order greater than one

[Numbered index](../numbers.html#n10.12) · [DP, Theorem 10.12]

Reader’s guide · Collision and entropy criteria · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.HigherMoments.WeakDisorderCriterion
#check DirectedPolymer.weakDisorder_of_uniform_rpow_moment_bound
```

[Dependency map](../maps/DirectedPolymer.weakDisorder_of_uniform_rpow_moment_bound.html) · [Text](../maps/DirectedPolymer.weakDisorder_of_uniform_rpow_moment_bound.md) · [Data](../maps/DirectedPolymer.weakDisorder_of_uniform_rpow_moment_bound.json)

## Mathematical statement

**Assumptions**

Use the given walk law, an independent environment of common law ν and an admissible β. Fix the starting site unless the bound explicitly ranges over starts. Use one fixed order greater than one.

For an arbitrary walk with independent, identically distributed disorder at admissible β, fix a starting site at time zero. A finite bound on the moment of one fixed order q > 1 of the normalized point-to-plane partition function, uniform over all durations, implies weak disorder at that site.

## Comparison with the literature

**Deduction · Manuscript comparison**

A uniform bound of some order above one gives uniform integrability. The simple walk consequences also use the boundary moment estimate.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n10.12)

## Setting and notation

- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- The bound must hold over every duration. A finite moment at each duration separately is insufficient.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.HigherMoments.WeakDisorderCriterion

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.HigherMoments.WeakDisorderCriterion
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem weakDisorder_of_uniform_rpow_moment_bound : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (q : ℝ) (_hq : 1 < q)
  (C : ℝ≥0∞) (_hC : C ≠ ∞),
  (∀ N : ℕ, (∫⁻ z,
    (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j z) 0 N (Nat.zero_le N) x) ^ q ∂P) ≤ C) →
    WeakDisorder p ν β hExp P ω x
)
```

## Related results

- [Theorem 10.13 · A uniform moment bound of some order above one up to the L² boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one.md) · Collision and entropy criteria
- [Theorem 10.3 · Weak disorder up to the second-moment boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md) · Collision and entropy criteria
- [Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md) · Crossings and moments in weak disorder
- [Theorem 11.16 · Weak disorder and integrability of the all-time supremum of Wₙ](../results/DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top.md) · Convex order and disorder phases
- [Theorem 12.2 · Weak disorder criterion via a uniform negative moment bound](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md) · Crossings and moments in weak disorder
- [Theorem 10.1 · Recurrent collisions imply strong disorder for nonconstant disorder and admissible β ≠ 0](../results/DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.md) · Collision and entropy criteria
- [Theorem 10.2 · Entropy criterion for strong disorder](../results/DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv.md) · Collision and entropy criteria

## Cite this result

[DP, Theorem 10.12] · `\cite[Theorem~10.12]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 10.12 in the bibliography](../bibliography.html?q=10.12)

- [Francis Comets, Nobuo Yoshida · Proposition 3.1 and Theorem 3.2 (CY06)](../bibliography.html#r-phases)
- [Path Overlap submission · Proof of Proposition 1.1, p. 29, paragraph before (A.5) (MS)](../bibliography.html#ms-ref-9-30)

A uniform moment of order greater than one gives uniform integrability. Use the weak-disorder criterion of Comets and Yoshida in its library form. This implication does not require a pinning comparison.

Li, Sun, Wei and Zhang, submission copy, Proof of Proposition 1.1, p. 29, paragraph before (A.5). A uniform bound on moments of one fixed order above one gives the uniform integrability used in the paper. This is a sufficient condition for general walks.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

§2, pp. 1750–1751 and Proposition 3.1, p. 1751

Check the simple symmetric reference law and the moment assumptions before transferring a result.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Birkner · Birkner and Sun · Berger and Toninelli · Junk and Lacoin**. Moments at the second-moment boundary. Birkner (2004), p. 23, Proposition 1 and (4)–(5), and the random walk pinning comparisons of Birkner and Sun (p. 420) and of Berger and Toninelli (Theorem 2.8) · Junk and Lacoin, 2402.02562v3, Theorem B, p. 6, and Appendix A (71)–(73), pp. 28–29. Comparison from the recorded source review. The ordinary strict second-moment criterion leaves the phase at equality undecided. Birkner compares the conditional and ordinary thresholds under the extra hypotheses preceding (4). The preprint uses simple symmetric walk, nonnegative inverse temperature and disorder with all exponential moments. Junk and Lacoin use a random walk pinning argument in dimension three and refer to Birkner and Sun in higher dimensions. In the decomposition by the last meeting, time zero accounts for paths with no later meeting. This adds a finite term to the upper bound. The uniform choice depending only on dimension is part of the extension. A general moment criterion uses uniform integrability alone.

- Matthias Birkner · [A Condition for Weak Disorder for Directed Polymers in Random Environment](https://doi.org/10.1214/ecp.v9-1104) · [Electronic Communications in Probability 9 (2004), 22–25](https://doi.org/10.1214/ecp.v9-1104) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1104/1104-3654-1-PB.pdf) · [Passage](https://doi.org/10.1214/ECP.v9-1104)

- Matthias Birkner, Rongfeng Sun · [Annealed vs quenched critical points for a random walk pinning model](https://doi.org/10.1214/09-aihp319) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 46(2) (2010), 414–441](https://doi.org/10.1214/09-aihp319) · [arXiv 0807.2752v2](https://arxiv.org/pdf/0807.2752v2) · [Article text](https://www.numdam.org/article/AIHPB_2010__46_2_414_0.pdf) · [Passage](https://doi.org/10.1214/09-aihp319)

- Quentin Berger, Fabio Toninelli · [On the Critical Point of the Random Walk Pinning Model in Dimension d=3](https://doi.org/10.1214/ejp.v15-761) · [Electronic Journal of Probability 15 (2010), paper 21, 654–683](https://doi.org/10.1214/ejp.v15-761) · [arXiv 0911.1661v2](https://arxiv.org/pdf/0911.1661v2) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/761/761-2593-1-PB.pdf) · [Passage](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/761/761-2593-1-PB.pdf#page=5)

- Stefan Junk, Hubert Lacoin · [Strong disorder and very strong disorder are equivalent for directed polymers](https://doi.org/10.24033/asens.002649) · [Annales scientifiques de l’École normale supérieure 59(4) (2026), 827–865](https://doi.org/10.24033/asens.002649) · [arXiv 2402.02562v3](https://arxiv.org/pdf/2402.02562v3) · [Passage](https://arxiv.org/pdf/2402.02562v3#page=6)

## Proof idea

A uniform bound on a moment of fixed order greater than one makes the normalized partition functions uniformly integrable. Apply the characterization of weak disorder by uniform integrability. Passing to a measurable version of the disorder leaves the moment bounds unchanged.

## Lean implementation

The proof uses the library’s martingale limit and disorder phase criteria. The uniform integrability argument adapts the Path Overlap companion to the manuscript by Zi’an Li, Rongfeng Sun, Ran Wei and Hang Zhang. It uses Mathlib’s estimate on a restricted measure and allows an arbitrary index set, a finite measure and extended absolute moments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/phases-more.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.weakDisorder_of_uniform_rpow_moment_bound.json)
