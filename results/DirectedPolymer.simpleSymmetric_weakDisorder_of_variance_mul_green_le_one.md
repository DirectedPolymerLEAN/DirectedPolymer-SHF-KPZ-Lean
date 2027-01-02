# Theorem 10.3 · Weak disorder up to the second-moment boundary for simple symmetric walk

[Numbered index](../numbers.html#n10.3) · [DP, Theorem 10.3]

Reader’s guide · Collision and entropy criteria · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.HigherMoments.SimpleSymmetricWeakDisorder
#check DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one
```

[Dependency map](../maps/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.html) · [Text](../maps/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md) · [Data](../maps/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.json)

## Mathematical statement

**Assumptions**

Use simple symmetric walk in dimension at least three and independent disorder at admissible β.

For simple symmetric walk in dimension at least three, if σ(β)² G ≤ 1, weak disorder holds at every fixed starting site.

## Comparison with the literature

**Deduction · Manuscript comparison**

A uniform bound of some order above one gives uniform integrability. The simple walk consequences also use the boundary moment estimate.

**Outstanding reference question**

- Compare the relevant passage with the complete Annales de l’ENS article. The publisher’s sample covers only pp. 827–829.

[Compare by topic](../comparisons.html#n10.3)

## Setting and notation

- G is the expected number of meetings at positive times for two independent reference walks started together. The variance of one normalized weight is σ(β)².
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- The hypothesis includes the boundary σ(β)² G = 1.
- At equality the second moments diverge. Weak disorder here follows from a uniform moment of an order strictly between one and two.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.HigherMoments.SimpleSymmetricWeakDisorder

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.HigherMoments.SimpleSymmetricWeakDisorder
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem simpleSymmetric_weakDisorder_of_variance_mul_green_le_one : (
∀ {d : ℕ+} (_hd3 : 3 ≤ (d : ℕ))
  {Ω : Type u} [MeasurableSpace Ω]
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  normalizedDisorderWeightVariance ν β hExp *
    referenceWalkCollisionGreenFunction (simpleSymmetricStepDistribution d) ≤ 1 →
    WeakDisorder (simpleSymmetricStepDistribution d) ν β hExp P ω x
)
```

## Related results

- [Theorem 10.1 · Recurrent collisions imply strong disorder for nonconstant disorder and admissible β ≠ 0](../results/DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.md) · Collision and entropy criteria
- [Theorem 10.7 · Collision criterion for vanishing critical inverse temperatures](../results/DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.md) · Collision and entropy criteria
- [Theorem 10.8 · Affine dimension criterion for recurrent collisions with finite step variance](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_eq_top_iff_of_memLp.md) · Collision and entropy criteria
- [Theorem 10.2 · Entropy criterion for strong disorder](../results/DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv.md) · Collision and entropy criteria
- [Theorem 10.13 · A uniform moment bound of some order above one up to the L² boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one.md) · Collision and entropy criteria
- [Theorem 10.14 · Necessary condition for strong disorder of simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_one_lt_variance_mul_green_of_strongDisorder.md) · Collision and entropy criteria
- [Theorem 4.2 · Bounded second moments and convergence in L²](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_bounded_second_moments_iff_tendsto_L2.md) · Second moments and convergence
- [Definition 5.34 · Critical inverse temperature for bounded second moments](../results/DirectedPolymer.l2CriticalInverseTemperature.md) · Free energy and critical points

## Cite this result

[DP, Theorem 10.3] · `\cite[Theorem~10.3]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 10.3 in the bibliography](../bibliography.html?q=10.3)

- [Quentin Berger, Fabio Toninelli · Theorem 2.8 and Remark 2.11 (BT10)](../bibliography.html#BT10-r1)
- [Matthias Birkner · Lemma 1, p. 24 (Bir04)](../bibliography.html#Bir04-sd)
- [Matthias Birkner, Rongfeng Sun · Theorem 1.3 (BS10)](../bibliography.html#BS10-r1)
- [Stefan Junk, Hubert Lacoin · Theorem B (JL26b)](../bibliography.html#JL26b-r1)
- [Path Overlap submission · Proof of Proposition 1.1, p. 29, paragraph before (A.5) (MS)](../bibliography.html#ms-ref-9-30)

The uniform bound on a moment of order greater than one gives uniform integrability, including at the boundary. The mean-one limit and the disorder dichotomy give weak disorder.

Li, Sun, Wei and Zhang, arXiv:2612.47175v1, Proof of Proposition 1.1, p. 29, paragraph before (A.5). The paper separates the strict criterion from equality, where it uses uniform integrability. The library treats both by a uniform moment estimate of order greater than one for simple symmetric walk in dimension at least three.

**Proof method** · Matthias Birkner · [A Condition for Weak Disorder for Directed Polymers in Random Environment](https://doi.org/10.1214/ecp.v9-1104) · [Electronic Communications in Probability 9 (2004), 22–25](https://doi.org/10.1214/ecp.v9-1104) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1104/1104-3654-1-PB.pdf#page=3)

Lemma 1, p. 24

The path replacement gives the law of the biased field. Conditional independence concerns the field given the path.

**Comparison** · Matthias Birkner, Rongfeng Sun · [Annealed vs quenched critical points for a random walk pinning model](https://doi.org/10.1214/09-aihp319) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 46(2) (2010), 414–441](https://doi.org/10.1214/09-aihp319) · [Article text](https://www.numdam.org/article/AIHPB_2010__46_2_414_0.pdf)

Theorem 1.3, p. 416, and §1.4, pp. 419–420, especially the argument following (1.21) on p. 420

Theorem 1.3 separates two pinning thresholds in dimension four and higher. Consider simple symmetric walk with independent, identically distributed nonconstant disorder having finite exponential moments at all nonnegative parameters. For a finite polymer second-moment threshold, the size-bias argument following (1.21) gives weak disorder at some inverse temperatures above that threshold. The library includes dimension three and proves weak disorder at each admissible parameter satisfying the stated collision inequality, including equality.

**Proof method** · Quentin Berger, Fabio Toninelli · [On the Critical Point of the Random Walk Pinning Model in Dimension d=3](https://doi.org/10.1214/ejp.v15-761) · [Electronic Journal of Probability 15 (2010), paper 21, 654–683](https://doi.org/10.1214/ejp.v15-761) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/761/761-2593-1-PB.pdf#page=5) · [arXiv 0911.1661v2](https://arxiv.org/pdf/0911.1661v2)

Published version · Assumption 2.1, p. 656, Theorem 2.8, p. 658, and Remark 2.11, p. 660 · arXiv 0911.1661v2 · Theorem 2.8 and discussion of the three-dimensional pinning model · The theorem number agrees. The remark about periodicity matters for the application.

In dimension three the quenched pinning critical point strictly exceeds the annealed one. The two independent walks have symmetric independent, identically distributed increments with finite fourth moments and nonsingular covariance, under the aperiodicity assumption. The authors explicitly include the simple random walk case after the theorem. The polymer moment estimate needs an additional argument.

**Weak disorder at the boundary** · Stefan Junk, Hubert Lacoin · [Strong disorder and very strong disorder are equivalent for directed polymers](https://doi.org/10.24033/asens.002649) · [Annales scientifiques de l’École normale supérieure 59(4) (2026), 827–865](https://doi.org/10.24033/asens.002649) · [Passage checked in arXiv 2402.02562v3](https://arxiv.org/pdf/2402.02562v3)

§3.2, (12) and Theorem B with the preceding paragraph, p. 6, and Appendix A (71), p. 28 · These numbers refer to arXiv 2402.02562v3. The published excerpt ends on p. 829.

In dimension at least three, the strict second-moment bound gives weak disorder below the boundary. For a finite boundary the paper uses the strict separation of the two thresholds. The library proves weak disorder at equality by a uniform moment of order greater than one.

**Source status** · For the proof of Proposition 1.1, see [arXiv:2612.47175v1, p. 29](https://arxiv.org/pdf/2612.47175v1#page=29), immediately before (A.5). The preprint locations have been checked in the indicated versions. Published numbering is unconfirmed for those passages.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Birkner · Birkner and Sun · Berger and Toninelli · Junk and Lacoin**. Moments at the second-moment boundary. Birkner (2004), p. 23, Proposition 1 and (4)–(5), and the random walk pinning comparisons of Birkner and Sun (p. 420) and of Berger and Toninelli (Theorem 2.8) · Junk and Lacoin, 2402.02562v3, Theorem B, p. 6, and Appendix A (71)–(73), pp. 28–29. Comparison from the recorded source review. The ordinary strict second-moment criterion leaves the phase at equality undecided. Birkner compares the conditional and ordinary thresholds under the extra hypotheses preceding (4). The preprint uses simple symmetric walk, nonnegative inverse temperature and disorder with all exponential moments. Junk and Lacoin use a random walk pinning argument in dimension three and refer to Birkner and Sun in higher dimensions. In the decomposition by the last meeting, time zero accounts for paths with no later meeting. This adds a finite term to the upper bound. The uniform choice depending only on dimension is part of the extension. A general moment criterion uses uniform integrability alone.

- Matthias Birkner · [A Condition for Weak Disorder for Directed Polymers in Random Environment](https://doi.org/10.1214/ecp.v9-1104) · [Electronic Communications in Probability 9 (2004), 22–25](https://doi.org/10.1214/ecp.v9-1104) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1104/1104-3654-1-PB.pdf) · [Passage](https://doi.org/10.1214/ECP.v9-1104)

- Matthias Birkner, Rongfeng Sun · [Annealed vs quenched critical points for a random walk pinning model](https://doi.org/10.1214/09-aihp319) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 46(2) (2010), 414–441](https://doi.org/10.1214/09-aihp319) · [arXiv 0807.2752v2](https://arxiv.org/pdf/0807.2752v2) · [Article text](https://www.numdam.org/article/AIHPB_2010__46_2_414_0.pdf) · [Passage](https://doi.org/10.1214/09-aihp319)

- Quentin Berger, Fabio Toninelli · [On the Critical Point of the Random Walk Pinning Model in Dimension d=3](https://doi.org/10.1214/ejp.v15-761) · [Electronic Journal of Probability 15 (2010), paper 21, 654–683](https://doi.org/10.1214/ejp.v15-761) · [arXiv 0911.1661v2](https://arxiv.org/pdf/0911.1661v2) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/761/761-2593-1-PB.pdf) · [Passage](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/761/761-2593-1-PB.pdf#page=5)

- Stefan Junk, Hubert Lacoin · [Strong disorder and very strong disorder are equivalent for directed polymers](https://doi.org/10.24033/asens.002649) · [Annales scientifiques de l’École normale supérieure 59(4) (2026), 827–865](https://doi.org/10.24033/asens.002649) · [arXiv 2402.02562v3](https://arxiv.org/pdf/2402.02562v3) · [Passage](https://arxiv.org/pdf/2402.02562v3#page=6)

## Proof idea

The higher moment estimate for simple symmetric walk holds even at equality in the collision bound. It gives a moment of order strictly between one and two bounded uniformly over all durations. This implies uniform integrability of the normalized partition functions and hence weak disorder.

## Lean implementation

The critical-moment formalization adapts the Path Overlap companion calculations, including changes for signed temperatures. Earlier walk and pinning contributions retain their credits. The uniform integrability argument adapts the Path Overlap companion to the manuscript by Zi’an Li, Rongfeng Sun, Ran Wei and Hang Zhang. It uses Mathlib’s estimate on a restricted measure and allows an arbitrary index set, a finite measure and extended absolute moments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/phases-more.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.json)
