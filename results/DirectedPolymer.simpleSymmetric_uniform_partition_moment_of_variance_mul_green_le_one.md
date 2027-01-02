# Theorem 10.13 · A uniform moment bound of some order above one up to the L² boundary for simple symmetric walk

[Numbered index](../numbers.html#n10.13) · [DP, Theorem 10.13]

Reader’s guide · Collision and entropy criteria · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.HigherMoments.SimpleSymmetricCriticalMoment
#check DirectedPolymer.simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one
```

[Dependency map](../maps/DirectedPolymer.simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one.html) · [Text](../maps/DirectedPolymer.simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one.md) · [Data](../maps/DirectedPolymer.simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one.json)

## Mathematical statement

**Assumptions**

Use simple symmetric walk in dimension at least three and independent disorder at admissible β.

For simple symmetric walk in dimension at least three, if σ(β)² G ≤ 1, a moment of order 1 + γ of the normalized partition function is bounded for some 0 < γ < 1. Both γ and the bound can be chosen using only the dimension, uniformly over admissible models, starting times, starting sites and durations.

## Comparison with the literature

**Uniformity · Manuscript comparison**

The paper uses uniform integrability at equality. The library proves more. For simple symmetric walk in dimension at least three, both the moment order above one and the bound can be chosen using only the dimension.

**Outstanding reference question**

- Compare the relevant passage with the complete Annales de l’ENS article. The publisher’s sample covers only pp. 827–829.

[Compare by topic](../comparisons.html#n10.13)

## Setting and notation

- G is the expected number of meetings at positive times for two independent reference walks started together. The variance of one normalized weight is σ(β)².
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- The hypothesis includes the boundary σ(β)² G = 1.
- At equality the second moments diverge. Weak disorder here follows from a uniform moment of an order strictly between one and two.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.HigherMoments.SimpleSymmetricCriticalMoment

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.HigherMoments.SimpleSymmetricCriticalMoment
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one : (
∀ (d : ℕ+) (_hd3 : 3 ≤ (d : ℕ)),
  ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
      (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν),
      normalizedDisorderWeightVariance ν β hExp *
        referenceWalkCollisionGreenFunction (simpleSymmetricStepDistribution d) ≤ 1 →
      ∀ (Ω : Type u) [MeasurableSpace Ω]
        (P : Measure Ω) [IsProbabilityMeasure P]
        (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
        (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
        (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d),
        Integrable (fun z => Real.rpow
          ((normalizedPointToPlanePartitionFunction (simpleSymmetricStepDistribution d)
            ν β hExp (fun j => ω j z) m N hmN x).toReal)
          (1 + γ)) P ∧
        (∫ z, Real.rpow
          ((normalizedPointToPlanePartitionFunction (simpleSymmetricStepDistribution d)
            ν β hExp (fun j => ω j z) m N hmN x).toReal)
          (1 + γ) ∂P) ≤ C
)
```

## Related results

- [Theorem 10.3 · Weak disorder up to the second-moment boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md) · Collision and entropy criteria
- [Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md) · Crossings and moments in weak disorder
- [Theorem 10.12 · Weak disorder from a uniform moment bound of order greater than one](../results/DirectedPolymer.weakDisorder_of_uniform_rpow_moment_bound.md) · Collision and entropy criteria
- [Theorem 11.16 · Weak disorder and integrability of the all-time supremum of Wₙ](../results/DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top.md) · Convex order and disorder phases
- [Theorem 12.2 · Weak disorder criterion via a uniform negative moment bound](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md) · Crossings and moments in weak disorder
- [Theorem 10.14 · Necessary condition for strong disorder of simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_one_lt_variance_mul_green_of_strongDisorder.md) · Collision and entropy criteria
- [Theorem 4.2 · Bounded second moments and convergence in L²](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_bounded_second_moments_iff_tendsto_L2.md) · Second moments and convergence
- [Theorem 10.1 · Recurrent collisions imply strong disorder for nonconstant disorder and admissible β ≠ 0](../results/DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.md) · Collision and entropy criteria

## Cite this result

[DP, Theorem 10.13] · `\cite[Theorem~10.13]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 10.13 in the bibliography](../bibliography.html?q=10.13)

- [Quentin Berger, Fabio Toninelli · Theorem 2.8 and Remark 2.11 (BT10)](../bibliography.html#BT10-r1)
- [Matthias Birkner · Lemma 1, p. 24 (Bir04)](../bibliography.html#Bir04-sd)
- [Matthias Birkner, Rongfeng Sun · Theorem 1.3 (BS10)](../bibliography.html#BS10-r1)
- [Stefan Junk, Hubert Lacoin · Theorem B (JL26b)](../bibliography.html#JL26b-r1)
- [Path Overlap submission · Proof of Proposition 1.1, p. 29, paragraph before (A.5) (MS)](../bibliography.html#ms-ref-9-30)

The boundary argument combines Birkner’s size bias with Birkner and Sun in dimension at least four and Berger and Toninelli in dimension three. Obtaining both an exponent and a bound depending only on dimension takes an additional argument. The phase deductions use this bound.

Li, Sun, Wei and Zhang, arXiv:2612.47175v1, Proof of Proposition 1.1, p. 29, paragraph before (A.5). In the author version of Junk and Lacoin, p. 28, the display after (71) omits one normalization factor per collision. Each of the two weights contributes one factor. Use the log moment at twice the inverse temperature minus twice the log moment at the original inverse temperature, as on p. 6 and in the sentence recalling (12) on p. 28. The full journal text has not been checked.

**Proof method** · Matthias Birkner · [A Condition for Weak Disorder for Directed Polymers in Random Environment](https://doi.org/10.1214/ecp.v9-1104) · [Electronic Communications in Probability 9 (2004), 22–25](https://doi.org/10.1214/ecp.v9-1104) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1104/1104-3654-1-PB.pdf#page=3)

Lemma 1, p. 24

The path replacement gives the law of the biased field. Conditional independence concerns the field given the path.

**Comparison** · Matthias Birkner, Rongfeng Sun · [Annealed vs quenched critical points for a random walk pinning model](https://doi.org/10.1214/09-aihp319) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 46(2) (2010), 414–441](https://doi.org/10.1214/09-aihp319) · [Article text](https://www.numdam.org/article/AIHPB_2010__46_2_414_0.pdf)

Theorem 1.3, p. 416, and §1.4, pp. 419–420, especially the argument following (1.21) on p. 420

For simple symmetric walk in dimension at least four, assume nonconstant, independent, identically distributed disorder with finite exponential moments at all nonnegative parameters. Assume that the polymer second-moment threshold is finite. After (1.21), Birkner and Sun use (4.5), p. 428, and conditional Jensen’s inequality to bound a moment of order 1 + γ for some positive γ, uniformly in the duration at some parameter above that threshold. In 10.13, both γ and the bound can be chosen using only the dimension. They work for every admissible model satisfying the stated collision inequality, including equality. The result also holds in dimension three.

**Proof method** · Quentin Berger, Fabio Toninelli · [On the Critical Point of the Random Walk Pinning Model in Dimension d=3](https://doi.org/10.1214/ejp.v15-761) · [Electronic Journal of Probability 15 (2010), paper 21, 654–683](https://doi.org/10.1214/ejp.v15-761) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/761/761-2593-1-PB.pdf#page=5) · [arXiv 0911.1661v2](https://arxiv.org/pdf/0911.1661v2)

Published version · Assumption 2.1, p. 656, Theorem 2.8, p. 658, and Remark 2.11, p. 660 · arXiv 0911.1661v2 · Theorem 2.8 and discussion of the three-dimensional pinning model · The theorem number agrees. The remark about periodicity matters for the application.

In dimension three the quenched pinning critical point strictly exceeds the annealed one. The two independent walks have symmetric independent, identically distributed increments with finite fourth moments and nonsingular covariance, under the aperiodicity assumption. The authors explicitly include the simple random walk case after the theorem. The polymer moment estimate needs an additional argument.

**Pinning comparison at the second-moment threshold** · Stefan Junk, Hubert Lacoin · [Strong disorder and very strong disorder are equivalent for directed polymers](https://doi.org/10.24033/asens.002649) · [Annales scientifiques de l’École normale supérieure 59(4) (2026), 827–865](https://doi.org/10.24033/asens.002649) · [Passage checked in arXiv 2402.02562v3](https://arxiv.org/pdf/2402.02562v3)

§3.2, (12) and Theorem B, p. 6, Lemma 3.3, p. 8, and Appendix A, (71)–(73), pp. 28–29 · These numbers refer to arXiv 2402.02562v3. The published excerpt ends on p. 829.

Junk and Lacoin explain the change of measure by size bias and the pinning estimate in dimension three. They refer to Birkner and Sun in higher dimensions. The library chooses both the exponent and the bound using only the dimension. It includes equality and all admissible disorder laws satisfying the variance condition.

**Source status** · For the proof of Proposition 1.1, see [arXiv:2612.47175v1, p. 29](https://arxiv.org/pdf/2612.47175v1#page=29), immediately before (A.5). The preprint locations have been checked in the indicated versions. Published numbering is unconfirmed for those passages.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Birkner · Birkner and Sun · Berger and Toninelli · Junk and Lacoin**. Moments at the second-moment boundary. Birkner (2004), p. 23, Proposition 1 and (4)–(5), and the random walk pinning comparisons of Birkner and Sun (p. 420) and of Berger and Toninelli (Theorem 2.8) · Junk and Lacoin, 2402.02562v3, Theorem B, p. 6, and Appendix A (71)–(73), pp. 28–29. Comparison from the recorded source review. The ordinary strict second-moment criterion leaves the phase at equality undecided. Birkner compares the conditional and ordinary thresholds under the extra hypotheses preceding (4). The preprint uses simple symmetric walk, nonnegative inverse temperature and disorder with all exponential moments. Junk and Lacoin use a random walk pinning argument in dimension three and refer to Birkner and Sun in higher dimensions. In the decomposition by the last meeting, time zero accounts for paths with no later meeting. This adds a finite term to the upper bound. The uniform choice depending only on dimension is part of the extension. A general moment criterion uses uniform integrability alone.

- Matthias Birkner · [A Condition for Weak Disorder for Directed Polymers in Random Environment](https://doi.org/10.1214/ecp.v9-1104) · [Electronic Communications in Probability 9 (2004), 22–25](https://doi.org/10.1214/ecp.v9-1104) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1104/1104-3654-1-PB.pdf) · [Passage](https://doi.org/10.1214/ECP.v9-1104)

- Matthias Birkner, Rongfeng Sun · [Annealed vs quenched critical points for a random walk pinning model](https://doi.org/10.1214/09-aihp319) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 46(2) (2010), 414–441](https://doi.org/10.1214/09-aihp319) · [arXiv 0807.2752v2](https://arxiv.org/pdf/0807.2752v2) · [Article text](https://www.numdam.org/article/AIHPB_2010__46_2_414_0.pdf) · [Passage](https://doi.org/10.1214/09-aihp319)

- Quentin Berger, Fabio Toninelli · [On the Critical Point of the Random Walk Pinning Model in Dimension d=3](https://doi.org/10.1214/ejp.v15-761) · [Electronic Journal of Probability 15 (2010), paper 21, 654–683](https://doi.org/10.1214/ejp.v15-761) · [arXiv 0911.1661v2](https://arxiv.org/pdf/0911.1661v2) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/761/761-2593-1-PB.pdf) · [Passage](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/761/761-2593-1-PB.pdf#page=5)

- Stefan Junk, Hubert Lacoin · [Strong disorder and very strong disorder are equivalent for directed polymers](https://doi.org/10.24033/asens.002649) · [Annales scientifiques de l’École normale supérieure 59(4) (2026), 827–865](https://doi.org/10.24033/asens.002649) · [arXiv 2402.02562v3](https://arxiv.org/pdf/2402.02562v3) · [Passage](https://arxiv.org/pdf/2402.02562v3#page=6)

## Proof idea

Size bias accounts for one power of the normalized partition function. Conditioning on the selected walk and using concavity for the remaining fractional power bounds the moment by a fractional moment of the walk pinning partition function. The collision inequality bounds the reward by its threshold value. The pinning estimate there depends only on the dimension, and shifting the environment preserves its law.

## Lean implementation

The critical-moment formalization adapts the Path Overlap companion calculations, including changes for signed temperatures. Earlier walk and pinning contributions retain their credits.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/phases-more.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one.json)
