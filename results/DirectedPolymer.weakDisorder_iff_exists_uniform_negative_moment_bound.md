# Theorem 12.2 · Weak disorder criterion via a uniform negative moment bound

[Numbered index](../numbers.html#n12.2) · [DP, Theorem 12.2]

Reader’s guide · Crossings and moments in weak disorder · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.NegativeMomentsAndCollisions.A4
#check DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound
```

[Dependency map](../maps/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.html) · [Text](../maps/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md) · [Data](../maps/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.json)

## Mathematical statement

**Assumptions**

The disorder variables at the space-time sites are independent and have the same law.

Fix the walk law, disorder law, admissible inverse temperature and starting site. Fix q > 0 and suppose that the normalized site weight has a finite negative moment of order −q. Weak disorder holds if and only if, for some 0 < r < q, the negative moment of order −r of the normalized partition function is bounded uniformly over all durations.

After all arguments are supplied, h.mpr gives weak disorder from the existence of the required uniform negative moment. The converse uses h.mp.

### Compare statements and assumptions

- [Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md)



## Comparison with the literature

**Weaker assumptions · Different setting**

Compared with Junk’s implication for disorder bounded below at positive inverse temperature, one finite negative moment of the normalized site weight suffices. The resulting order lies strictly between the assumed negative order and zero.

[Junk (2022) · Theorem 1.1(iii)](https://doi.org/10.1007/s00220-021-04259-9)

At positive inverse temperature Junk assumes that the disorder is bounded below. A normalized site weight then has all negative moments. Here a single finite negative moment suffices for arbitrary lattice increments. In weak disorder one obtains a bound over all durations at some negative order closer to zero. See also the distinct hypotheses and conclusions of the other comparisons below.

**Outstanding reference question**

- For works marked “publication unconfirmed”, the references identify the preprint versions used. The search on 28 December 2026 did not establish a published version.
- Compare the hypotheses and both bounds in Theorem 1.2 with the published article when available. Retain the preprint numbering meanwhile.

[Compare by topic](../comparisons.html#n12.2)

## Setting and notation

- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- The uniform bound is over durations for a fixed model and start. The order of the negative moment obtained lies strictly between −q and zero.
- One finite negative moment of a normalized site weight is the additional hypothesis in this extension of the stopping argument.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.NegativeMomentsAndCollisions.A4

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.NegativeMomentsAndCollisions.A4
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem weakDisorder_iff_exists_uniform_negative_moment_bound : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
  (q : ℝ) (hq : 0 < q)
  (hNeg : Integrable (fun y => (normalizedDisorderWeight ν β hExp y).val ^ (-q)) ν),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  WeakDisorder p ν β hExp P ω x ↔
    ∃ r : ℝ, 0 < r ∧ r < q ∧ (⨆ n : ℕ, ∫⁻ ζ, (W n ζ) ^ (-r) ∂P) < ∞
)
```

## Related results

- [Theorem 10.13 · A uniform moment bound of some order above one up to the L² boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one.md) · Collision and entropy criteria
- [Theorem 10.3 · Weak disorder up to the second-moment boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md) · Collision and entropy criteria
- [Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md) · Crossings and moments in weak disorder
- [Theorem 10.12 · Weak disorder from a uniform moment bound of order greater than one](../results/DirectedPolymer.weakDisorder_of_uniform_rpow_moment_bound.md) · Collision and entropy criteria
- [Theorem 11.16 · Weak disorder and integrability of the all-time supremum of Wₙ](../results/DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top.md) · Convex order and disorder phases
- [Theorem 12.3 · First downward crossing criterion for a fixed negative moment](../results/DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment.md) · Crossings and moments in weak disorder
- [Definition 3.1 · Weak disorder](../results/DirectedPolymer.WeakDisorder.md) · Martingales and disorder phases

## Cite this result

[DP, Theorem 12.2] · `\cite[Theorem~12.2]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

### Citing the comparison

For the implication from weak disorder we use [DP, Theorem 12.2], assuming a single finite negative moment of the normalized site weight. Compare the lower bound on the disorder in Junk (2022, Theorem 1.1(iii)).

~~~tex
For the implication from weak disorder we use~\cite[Theorem~12.2]{DirectedPolymer010}, assuming a single finite negative moment of the normalized site weight. Compare the lower bound on the disorder in Junk~\cite[Theorem 1.1(iii)]{Junk2022}.
~~~

[Paper and library BibTeX](../citations/theorem-12.2.bib)

## Mathematical sources

[Find Theorem 12.2 in the bibliography](../bibliography.html?q=12.2)

- [Rodrigo Bazaes, Chiranjib Mukherjee · Theorem 1.1 (BM22)](../bibliography.html#BM22-r1)
- [Ryoki Fukushima, Stefan Junk · Theorem 2.1 and Remark 2.3 (FJ23)](../bibliography.html#FJ23-r1)
- [Stefan Junk · Theorem 1.1(iii) (Jun22)](../bibliography.html#Jun22-r3)
- [Stefan Junk, Shuta Nakajima · Theorem 1.2 (JN25)](../bibliography.html#JN25-r1)

Junk proves existence for disorder bounded below. Here one finite negative moment of the normalized weight suffices for arbitrary lattice increments. A separate stopping argument controls the value at the first downward crossing. The resulting negative order is closer to zero than the order assumed at a single site.

**Negative moment comparison** · Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · Published text · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1)

Published version · Theorem 1.1(iii), (6), p. 1090, Theorem 2.1(iv), (8), (13)–(14), pp. 1091–1092, and proof p. 1095 · arXiv 2105.03107v1 · Theorem 1.1(ii), (6), p. 3, Theorem 2.1(iv), (8), (13)–(14), p. 4, and proof p. 6 · The negative moment implication moves from (ii) to (iii) in Theorem 1.1. The martingale version remains Theorem 2.1(iv).

The published polymer implication assumes disorder bounded below. The library uses a finite moment of positive order of the reciprocal of a single normalized weight and controls the actual downward crossing. Weak disorder is equivalent to a uniform bound on a moment of the reciprocal of the normalized partition function at some strictly smaller positive order. The bound is uniform over durations for the fixed model and start.

**Negative tail comparison** · Ryoki Fukushima, Stefan Junk · [Moment characterization of the weak disorder phase for directed polymers in a class of unbounded environments](https://doi.org/10.1214/23-ecp545) · [Electronic Communications in Probability 28 (2023), paper 41, 1–9](https://doi.org/10.1214/23-ecp545) · Published text · [arXiv 2303.01918v1](https://arxiv.org/pdf/2303.01918v1)

Published version · (1.1), p. 1, Condition 1, (2.1), Theorem 2.1 and Remark 2.3, p. 2, and Lemma 3.1(i), p. 3 · arXiv 2303.01918v1 · (1.1), p. 1, Condition 1, (2.1), Theorem 2.1 and Remark 2.3, p. 2 · In (2.1) the journal uses twice the inverse temperature in both exponents. The preprint uses the inverse temperature itself. Remark 2.3 remains a suggestion about the negative tail.

For simple random walk the theorem concerns positive powers under an upper tail condition. The remark suggests the corresponding negative tail condition for negative moments. The library assumes one finite negative moment of the site weight and obtains a uniform bound over durations at a negative order closer to zero for a fixed model and starting site.

**Statement comparison** · Rodrigo Bazaes, Chiranjib Mukherjee · [Positive and negative moments for directed polymers in random environment in weak disorder](https://arxiv.org/pdf/2212.06029v1) · Preprint · publication unconfirmed as of 2026-12-27 · [arXiv 2212.06029v1](https://arxiv.org/pdf/2212.06029v1)

(1.1)–(1.3), p. 1, Theorem 1.1, p. 2, and §2.2, especially the step after (2.13), pp. 5–6 · After (2.10) and (2.13), summability at exponent one alone does not justify taking the limit in the sum as the exponent increases to one from below. This issue concerns the proof. The library gives separate proofs of the two moment criteria.

For simple symmetric walk in dimension at least three, positive inverse temperature and disorder whose absolute value has all positive exponential moments, Bazaes and Mukherjee state that weak disorder gives moments bounded uniformly in the duration for orders in an interval just below zero. Theorem 12.2 uses a separate proof with one finite negative moment of the normalized site weight.

**Stronger lower tail under additional assumptions** · Stefan Junk, Shuta Nakajima · [Equivalence of fluctuations of discretized SHE and KPZ equations in the subcritical weak disorder regime](https://doi.org/10.2140/pmp.2025.6.819) · [Probability and Mathematical Physics 6(3) (2025), 819–856](https://doi.org/10.2140/pmp.2025.6.819) · [Passage checked in arXiv 2410.06801v3](https://arxiv.org/pdf/2410.06801v3)

§1.2, (1.4), p. 2, walk and normalization (1.5), p. 3, (SWD), (CONC) and Theorem 1.2, (1.7)–(1.8), p. 4 · The journal lists Stefan Junk and Shuta Nakajima. The locations are in the accepted manuscript, arXiv 2410.06801v3, which lists Shuta Nakajima first. The journal numbering remains unchecked.

For simple random walk the authors assume all absolute exponential moments of the disorder, concentration for convex 1-Lipschitz functions and an integrability exponent strictly greater than one plus two divided by the dimension. The lower tail estimate is uniform in duration. For each positive integer order and each ε > 0, the moment of the supremum of the reciprocal over all durations and a finite set of starting sites is at most a constant times the size of the set to the power ε. The equivalence here requires only one negative moment of the site weight and gives a uniform bound at a negative order closer to zero under weak disorder.

**Source status** · The preprint locations have been checked in the indicated versions. Published numbering is unconfirmed for those passages. At least one cited work is available here as a preprint with publication status unconfirmed.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Junk · Fukushima and Junk · Comets and Liu**. Negative moments and collisions. Junk, Theorem 1.1(iii), p. 1090, and Theorem 2.1(iv), pp. 1091–1092 · Fukushima and Junk, Condition 1 and Remark 2.3, p. 2 · Comets and Liu, Proposition 2.1. Comparison from the recorded source review. Junk assumes disorder bounded below. Fukushima and Junk suggest an analogous condition on the negative tail. Here a single finite negative moment of the normalized weight suffices for the weak disorder criterion. The collision bounds have additional hypotheses.

- Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1) · [Passage](https://doi.org/10.1007/s00220-021-04259-9)

- Ryoki Fukushima, Stefan Junk · [Moment characterization of the weak disorder phase for directed polymers in a class of unbounded environments](https://doi.org/10.1214/23-ecp545) · [Electronic Communications in Probability 28 (2023), paper 41, 1–9](https://doi.org/10.1214/23-ecp545) · [arXiv 2303.01918v1](https://arxiv.org/pdf/2303.01918v1) · [Passage](https://doi.org/10.1214/23-ecp545)

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

## Proof idea

In weak disorder the partition functions converge to a positive limit, so the probability of ever crossing a sufficiently low level is less than one. At that level the reciprocal at the first crossing, set to zero if there is no crossing, has a finite moment of order q by the single-site assumption and the crossing estimate. As the positive order decreases to zero, its moment tends to the crossing probability. Some order below q therefore satisfies the fixed-order criterion. Conversely, a uniform negative moment bound passes to the limit and rules out a zero limit.

## Lean implementation

The proof combines the downward crossing estimate, the fixed-order criterion and the negative moment limit in the library.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/crossings.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.json)
