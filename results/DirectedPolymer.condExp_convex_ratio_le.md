# Theorem 11.14 · Conditional expectation of a convex function of the partition function ratio

[Numbered index](../numbers.html#n11.14) · [DP, Theorem 11.14]

Reader’s guide · Convex order and disorder phases · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.NegativeMoments.A3
#check DirectedPolymer.condExp_convex_ratio_le
```

[Dependency map](../maps/DirectedPolymer.condExp_convex_ratio_le.html) · [Text](../maps/DirectedPolymer.condExp_convex_ratio_le.md) · [Data](../maps/DirectedPolymer.condExp_convex_ratio_le.json)

## Mathematical statement

**Assumptions**

Use the given walk law, an independent environment of common law ν and an admissible β. Fix the starting site unless the bound explicitly ranges over starts. Fix deterministic times m ≤ N. Use measurable environment coordinates and the function convex on the open positive half-line, integrable at duration N − m, specified below.

For m ≤ N the convex function evaluated at the ratio of the normalized partition functions at N and m is integrable. Its conditional mean given the disorder through m is almost surely bounded above by its unconditional mean for a normalized partition function over a new time interval of length N − m.

## Comparison with the literature

**Different setting**

Junk’s conditioning argument uses the endpoint distribution. The sum over endpoints here can be countably infinite.

[Compare by topic](../comparisons.html#n11.14)

## Setting and notation

- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- The conditioning is at a deterministic time. A stopping time requires an additional argument.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.PolymerComparisons.C1

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.NegativeMoments.A3
import DirectedPolymer.Frozen.StoppedMoments.C3
import DirectedPolymer.Frozen.NegativeMomentsAndCollisions.A4
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem condExp_convex_ratio_le : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hMeas : ∀ j, Measurable (ω j)) (x : LatticeSite d)
  (m N : ℕ) (hmN : m ≤ N) (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ioi 0) f)
  (hint : Integrable f (normalizedPointToPlanePartitionFunctionLaw p ν β hExp (N - m))),
  let W := fun n : ℕ => fun ζ => (normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x).toReal
  let R := fun ζ => W N ζ / W m ζ
  Integrable (f ∘ R) P ∧
    ∀ᵐ ζ ∂P, (P[f ∘ R | disorderFiltration ω hMeas m]) ζ ≤
      ∫ w, f w ∂normalizedPointToPlanePartitionFunctionLaw p ν β hExp (N - m)
)
```

## Related results

- [Theorem 11.16 · Weak disorder and integrability of the all-time supremum of Wₙ](../results/DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top.md) · Convex order and disorder phases
- [Theorem 12.2 · Weak disorder criterion via a uniform negative moment bound](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md) · Crossings and moments in weak disorder
- [Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md) · Crossings and moments in weak disorder
- [Theorem 11.13 · Convex order of normalized partition functions under convolution of step laws](../results/DirectedPolymer.convexOrder_of_convolution.md) · Convex order and disorder phases
- [Theorem 11.1 · Convex order by excess above a threshold](../results/DirectedPolymer.convexOrder_iff_integral_posPart_le.md) · Convex order and disorder phases
- [Theorem 11.2 · Convex order of normalized partition functions as inverse temperature varies](../results/DirectedPolymer.convexOrder_of_inverseTemperature_le.md) · Convex order and disorder phases
- [Theorem 11.3 · Transfer of disorder phases by convex order](../results/DirectedPolymer.disorderPhases_of_convexOrder.md) · Convex order and disorder phases

## Cite this result

[DP, Theorem 11.14] · `\cite[Theorem~11.14]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 11.14 in the bibliography](../bibliography.html?q=11.14)

- [Stefan Junk · Theorem 2.1, condition (8) and the stopping argument (Jun22)](../bibliography.html#Jun22-r4)
- [Hubert Lacoin · §5.2, (5.7)–(5.8), p. 15, and Lemmas 5.1–5.2, p. 16 (Lac26)](../bibliography.html#Lac26-sb)

The polymer case of Junk’s martingale comparison uses conditioning on the endpoint and convexity. The lattice increment law here can have countably many possible steps.

**Conditional convex comparison** · Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · Published text · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1)

Published version · Theorem 2.1, (8), p. 1091, and proof of Theorem 1.1, p. 1096 · arXiv 2105.03107v1 · Theorem 2.1, (8), p. 4, and proof of Theorem 1.1, (21), pp. 6–7 · The polymer calculation on p. 1096 is unnumbered in print.

Equation (8) is a hypothesis for a general martingale. Junk verifies it by conditioning on the current endpoint, using convexity and a fresh block of disorder. The library allows arbitrary lattice increments and a convex function on the positive half-line integrable under the fresh law.

**Comparison** · Hubert Lacoin · [The localization transition for the directed polymer in a random environment is smooth](https://doi.org/10.5802/pmihes.28) · [Publications Mathématiques de l’IHÉS, online first (2026), 1–27](https://doi.org/10.5802/pmihes.28) · [Article text](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf#page=16) · [arXiv 2505.13382v2](https://arxiv.org/pdf/2505.13382v2)

Published version · §5.2, (5.7)–(5.8), p. 15, and Lemmas 5.1–5.2, p. 16 · arXiv 2505.13382v2 · §5.2, (30)–(31) and Lemmas 5.1–5.2, pp. 16–17 · The equations were renumbered. The lemma numbers agree.

Lacoin compares integrable laws with the same mean by expectations of the excess above each threshold. Lemma 5.1 compares independent pairs for functions convex in each coordinate. Lemma 5.2 orders normalized site weights and finite partition functions as the nonnegative inverse temperature increases.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Lacoin · Junk (2020, 2022)**. Convex order and comparison of polymer laws. Lacoin, §5.2, (5.7)–(5.8), p. 15, and Lemmas 5.1–5.2, p. 16 · Junk (2020), Theorem 1 and Corollary 1, p. 99, and Corollary 2, p. 101 · Junk (2022), Theorem 1.1(i), p. 1089, and (8), p. 1091. Comparison from the recorded source review. Lacoin compares site weights. Junk compares walks by adding an independent walk. These are different ways to order partition functions. The criterion for an all-time maximum has separate hypotheses.

- Hubert Lacoin · [The localization transition for the directed polymer in a random environment is smooth](https://doi.org/10.5802/pmihes.28) · [Publications Mathématiques de l’IHÉS, online first (2026), 1–27](https://doi.org/10.5802/pmihes.28) · [arXiv 2505.13382v2](https://arxiv.org/pdf/2505.13382v2) · [Article text](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf) · [Passage](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf#page=16)

- Stefan Junk · [Comparison of partition functions in a space–time random environment](https://doi.org/10.1007/s10955-020-02566-4) · [Journal of Statistical Physics 181(1) (2020), 95–115](https://doi.org/10.1007/s10955-020-02566-4) · [arXiv 1811.03684v1](https://arxiv.org/pdf/1811.03684v1) · [Passage](https://doi.org/10.1007/s10955-020-02566-4)

- Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1) · [Passage](https://doi.org/10.1007/s00220-021-04259-9)

## Proof idea

Split at the conditioning time and divide by the partition function up to that time. The ratio is an average of continuation partition functions weighted by the current endpoint distribution. Apply Jensen’s inequality, then use independence of the future layers and equality of the continuation laws.

## Lean implementation

The implementation combines Mathlib convexity with local partition function and conditional expectation arguments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/comparisons.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.condExp_convex_ratio_le.json)
