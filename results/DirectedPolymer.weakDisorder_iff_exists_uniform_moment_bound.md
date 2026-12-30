# Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2

[Numbered index](../numbers.html#n12.1) · [DP, Theorem 12.1]

Reader’s guide · Crossings and moments in weak disorder · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.StoppedMoments.C3
#check DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound
```

[Dependency map](../maps/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.html) · [Text](../maps/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md) · [Data](../maps/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.json)

## Mathematical statement

Fix the starting site of a lattice walk with independent, identically distributed increments. The disorder variables at the space-time sites are independent and have the same law. Write ω for the disorder at one site. Fix a real inverse temperature β such that E[exp(2βω)] < ∞.

Let W_N be the normalized partition function of a polymer of length N with a free endpoint. Weak disorder holds if and only if there exists an exponent 1 < p < 2 such that

$$
\sup_{N\ge 0}\mathbb{E}[W_{N}^{p}] < \infty
$$

The expectation is over the disorder. The same exponent p and the same bound must work for every N.

Once the model and assumptions have been supplied, let h denote the equivalence. Use h.mp to deduce the moment bound from weak disorder and h.mpr for the converse.

## Comparison with the literature

### Which exponential moments of the disorder are needed?

Fix β > 0. Both results allow arbitrary lattice increment laws. The difference lies in the hypothesis used to deduce the moment bound from weak disorder.

**[Junk and Lacoin (2025)](https://doi.org/10.1007/s00220-025-05246-0)** · Assumption (2.3), p. 3, and Corollary 2.20(i), p. 11

The paper assumes E[exp(tω)] < ∞ for every t ≥ 0.

**In the library**

It suffices to assume E[exp(2βω)] < ∞ at the chosen inverse temperature.

For the converse, the moment bound implies uniform integrability. The limit of the normalized partition functions then has mean one. By the zero-one law for weak disorder, it is strictly positive almost surely.

### Compare statements and assumptions

- [Theorem 12.2 · Weak disorder criterion via a uniform negative moment bound](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md)



Junk and Lacoin assume all nonnegative exponential moments. At a fixed positive inverse temperature the implication from weak disorder uses only the moment at twice that parameter here.

[All comparisons](../comparisons.html#n12.1)

**Outstanding reference question**

- Publication of the Bazaes and Mukherjee preprint was unconfirmed in the search of 28 December 2026. Its numbering refers to arXiv 2212.06029v1.

## Setting and notation

- Weak disorder means that the normalized partition function converges almost surely to a finite, strictly positive limit as the duration tends to infinity.
- The assumption at 2β ensures that the exponential moment at β is finite, so the partition function can be normalized.

## Scope

- The exponent and the bound may depend on the walk law, the disorder law, β and the starting site.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.StoppedMoments.C3

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.StoppedMoments.C3
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem weakDisorder_iff_exists_uniform_moment_bound : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExpTwo : Integrable (fun y : ℝ => Real.exp ((2 * β) * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d),
  let hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν :=
    (le_total 0 β).elim
      (fun h => integrable_exp_mul_of_nonneg_of_le (X := id) hExpTwo h
        ((le_add_of_nonneg_right h).trans (two_mul β).symm.le))
      (fun h => integrable_exp_mul_of_nonpos_of_ge (X := id) hExpTwo h
        ((two_mul β).le.trans (add_le_of_nonpos_right h)))
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  WeakDisorder p ν β hExp P ω x ↔
    ∃ r : ℝ, 1 < r ∧ r < 2 ∧ (⨆ N : ℕ, ∫⁻ ζ, (W N ζ) ^ r ∂P) < ∞
)
```

## Related results

- [Theorem 10.13 · A uniform moment bound of some order above one up to the L² boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one.md) · Collision and entropy criteria
- [Theorem 10.3 · Weak disorder up to the second-moment boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md) · Collision and entropy criteria
- [Theorem 10.12 · Weak disorder from a uniform moment bound of order greater than one](../results/DirectedPolymer.weakDisorder_of_uniform_rpow_moment_bound.md) · Collision and entropy criteria
- [Theorem 11.16 · Weak disorder and integrability of the all-time supremum of Wₙ](../results/DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top.md) · Convex order and disorder phases
- [Theorem 12.2 · Weak disorder criterion via a uniform negative moment bound](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md) · Crossings and moments in weak disorder
- [Theorem 12.11 · Finite-time moment bound from a single site](../results/DirectedPolymer.normalizedPointToPlane_moment_le_single_site_moment_pow.md) · Crossings and moments in weak disorder
- [Definition 3.1 · Weak disorder](../results/DirectedPolymer.WeakDisorder.md) · Martingales and disorder phases
- [Theorem 12.3 · First downward crossing criterion for a fixed negative moment](../results/DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment.md) · Crossings and moments in weak disorder

## Cite this result

Library version 0.1.0 · DOI 10.5281/zenodo.25719403.

[DP, Theorem 12.1].

### With the published comparison

Let W_N be the normalized partition function for a polymer of length N. Junk and Lacoin (2025, Corollary 2.20(i)) show that in weak disorder there exists p > 1 such that E[W_N^p] is bounded uniformly in N. Their assumption (2.3) requires finite exponential moments of the disorder at every nonnegative parameter. For fixed β > 0, it suffices to assume a finite exponential moment at 2β. See [DP, Theorem 12.1].

~~~tex
Let \(W_{N}\) be the normalized partition function for a polymer of length \(N\). Junk and Lacoin~\cite[Corollary~2.20(i)]{JunkLacoin2025} show that in weak disorder there exists \(p > 1\) such that \(\mathbb{E}[W_{N}^{p}]\) is bounded uniformly in \(N\). Their assumption~(2.3) requires finite exponential moments of the disorder at every nonnegative parameter. For fixed \(\beta > 0\), it suffices to assume a finite exponential moment at \(2\beta\). See \cite[Theorem~12.1]{DirectedPolymer010}.
~~~

[Download the bibliography](../citations/moments.bib) · [Machine-readable citation and LaTeX](./DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.json)

## Mathematical sources

[Find Theorem 12.1 in the bibliography](../bibliography.html?q=12.1)

- [Rodrigo Bazaes, Chiranjib Mukherjee · Theorem 1.1 (BM22)](../bibliography.html#BM22-r1)
- [Stefan Junk · Theorem 1.1(ii) (Jun22)](../bibliography.html#Jun22-r2)
- [Stefan Junk, Hubert Lacoin · Proposition 2.19 and Corollary 2.20(i) (JL25)](../bibliography.html#JL25-r2)

Junk and Lacoin treat arbitrary independent identically distributed lattice increments in Corollary 2.20(i). Their argument uses an integrable maximum and a lower bound on the crossing probability. The library controls a stopped second moment directly.

**Positive moments** · Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · Published text · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1)

Published version · Theorem 1.1(ii), (4), p. 1089, Theorem 2.1(ii), (8), (10)–(11), pp. 1091–1092, and (20), p. 1094 · arXiv 2105.03107v1 · Theorem 1.1(i), (4), p. 2, Theorem 2.1(ii), (8), (10)–(11), p. 4, and (20), p. 6 · The positive moment conclusion moves from (i) to (ii) in Theorem 1.1. The bound on the running maximum is separate in print.

Junk controls the overshoot by a deterministic upper bound on the one-step ratio. The library instead estimates the stopped second moment under a finite exponential moment at twice the inverse temperature. It gets an order strictly between one and two, uniformly over durations for the fixed model and start.

**Positive moments in weak disorder** · Stefan Junk, Hubert Lacoin · [The Tail Distribution of the Partition Function for Directed Polymers in the Weak Disorder Phase](https://doi.org/10.1007/s00220-025-05246-0) · [Communications in Mathematical Physics 406(3) (2025), article 48](https://doi.org/10.1007/s00220-025-05246-0) · Published text · [arXiv 2405.04335v3](https://arxiv.org/pdf/2405.04335v3)

Published version · (2.3), p. 3, §2.7, (2.29) and Proposition 2.19, p. 10, Corollary 2.20(i), p. 11, and Remark 3.3, p. 16 · arXiv 2405.04335v3 · (2.3), p. 3, §2.7, (2.29), Proposition 2.19 and Corollary 2.20(i), p. 9, and Remark 3.3, p. 14 · Corollary 2.20(i) keeps its number. The library controls an unconditional stopped second moment. The paper’s conditional overshoot bound in Proposition 2.3 is a different estimate.

For independent identically distributed lattice increments, weak disorder gives an exponent above one under all nonnegative exponential moments. The library needs only the exponential moment at twice the inverse temperature. It obtains some order strictly between one and two, uniformly over durations for the fixed model and start. The converse follows by uniform integrability.

**Comparison with the positive moment statement** · Rodrigo Bazaes, Chiranjib Mukherjee · [Positive and negative moments for directed polymers in random environment in weak disorder](https://arxiv.org/pdf/2212.06029v1) · arXiv 2212.06029v1

(1.1)–(1.3), p. 1, Theorem 1.1, p. 2, and §2.1, especially the step after (2.10), pp. 4–6

For simple symmetric walk in dimension at least three, positive inverse temperature and disorder whose absolute value has all positive exponential moments, Bazaes and Mukherjee state that weak disorder gives moments bounded uniformly in the duration for orders in an interval just above one. Theorem 12.1 allows arbitrary lattice increments and assumes a finite exponential moment at twice the inverse temperature.

After (2.10) and (2.13), summability at exponent one alone does not justify taking the limit in the sum as the exponent increases to one from below. This issue concerns the proof. The library gives separate proofs of the two moment criteria.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Junk and Lacoin · Junk**. First crossings and positive moments. Junk and Lacoin (2025), (2.3), p. 3, Corollary 2.20(i), p. 11, (3.12), p. 13, and Remark 3.3, p. 16 · Junk (2022), Theorem 1.1(i)–(ii), p. 1089, (8)–(11), pp. 1091–1092, and (20), p. 1094. Comparison from the recorded source review. Junk’s martingale theorem gives an integrable maximum under the product assumption. Junk and Lacoin allow arbitrary independent identically distributed lattice increments and assume all nonnegative exponential moments of the disorder. The library bounds the stopped second moment directly and needs only the exponential moment at twice the inverse temperature.

- Stefan Junk, Hubert Lacoin · [The Tail Distribution of the Partition Function for Directed Polymers in the Weak Disorder Phase](https://doi.org/10.1007/s00220-025-05246-0) · [Communications in Mathematical Physics 406(3) (2025), article 48](https://doi.org/10.1007/s00220-025-05246-0) · [arXiv 2405.04335v3](https://arxiv.org/pdf/2405.04335v3) · [Passage](https://doi.org/10.1007/s00220-025-05246-0)

- Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1) · [Passage](https://doi.org/10.1007/s00220-021-04259-9)

## Proof idea

In weak disorder the supremum of the normalized partition functions over all durations is integrable, so the mean contribution at a sufficiently high first crossing is small. The exponential moment at twice the inverse temperature controls the stopped second moment. Together these bounds give a moment of some order strictly between one and two, uniformly in the duration. Conversely, a uniform bound of order greater than one gives uniform integrability.

## Lean implementation

The local proof uses first crossings and the partition function comparison estimates. The uniform integrability argument adapts the Path Overlap companion to the manuscript by Zi’an Li, Rongfeng Sun, Ran Wei and Hang Zhang. It uses Mathlib’s estimate on a restricted measure and allows an arbitrary index set, a finite measure and extended absolute moments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/crossings.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.json)
