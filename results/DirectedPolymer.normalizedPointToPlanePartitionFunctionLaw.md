# Definition 11.10 · Law of the normalized partition function

[Numbered index](../numbers.html#n11.10) · [DP, Definition 11.10]

Reader’s guide · Convex order and disorder phases · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.PolymerComparisons.A3
#check DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw.html) · [Text](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw.md) · [Data](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw.json)

## Mathematical statement

**Assumptions**

Use a fixed increment law and a fixed disorder law at an admissible inverse temperature.

The law at a fixed duration is the distribution of the normalized point-to-plane partition function from the origin under independent site disorder with the specified common law.

## Setting and notation

- A smaller law in convex order has smaller or equal expectation for every admissible convex function. The two means agree.

## Scope

- The comparisons are between distributions at a common fixed duration and do not require a coupling of the two environments.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.PolymerComparisons.NormalizedPointToPlanePartitionFunctionLaw

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.PolymerComparisons.A3
import DirectedPolymer.Frozen.PolymerComparisons.A1
import DirectedPolymer.Frozen.PolymerComparisons.A2
import DirectedPolymer.Frozen.PolymerComparisons.A4
import DirectedPolymer.Frozen.PolymerComparisons.A5
import DirectedPolymer.Frozen.PolymerComparisons.A6
import DirectedPolymer.Frozen.StoppedMoments.B3
import DirectedPolymer.Frozen.FirstCrossings.A1
import DirectedPolymer.Frozen.FirstCrossings.A2
import DirectedPolymer.Frozen.FirstCrossings.A3
import DirectedPolymer.Frozen.NegativeMoments.B3
import DirectedPolymer.Frozen.NegativeMoments.B4
import DirectedPolymer.Frozen.PolymerComparisons.B1
import DirectedPolymer.Frozen.PolymerComparisons.B2
import DirectedPolymer.Frozen.PolymerComparisons.B5
import DirectedPolymer.Frozen.PolymerComparisons.B4
import DirectedPolymer.Frozen.PolymerComparisons.B6
import DirectedPolymer.Frozen.PolymerComparisons.C6
import DirectedPolymer.Frozen.PolymerComparisons.B3
import DirectedPolymer.Frozen.PolymerComparisons.C7
import DirectedPolymer.Frozen.NegativeMoments.A3
import DirectedPolymer.Frozen.StoppedMoments.C3
import DirectedPolymer.Frozen.NegativeMomentsAndCollisions.A4
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
noncomputable def normalizedPointToPlanePartitionFunctionLaw {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (n : ℕ) : Measure ℝ :=
  (Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)).map
    (fun η => (normalizedPointToPlanePartitionFunction p ν β hExp η 0 n (Nat.zero_le n) 0).toReal)
```

## Related results

- [Theorem 11.11 · Independence of the partition function law from the starting point](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw_eq_map_and_mean.md) · Convex order and disorder phases
- [Theorem 11.1 · Convex order by excess above a threshold](../results/DirectedPolymer.convexOrder_iff_integral_posPart_le.md) · Convex order and disorder phases
- [Theorem 11.2 · Convex order of normalized partition functions as inverse temperature varies](../results/DirectedPolymer.convexOrder_of_inverseTemperature_le.md) · Convex order and disorder phases
- [Theorem 11.3 · Transfer of disorder phases by convex order](../results/DirectedPolymer.disorderPhases_of_convexOrder.md) · Convex order and disorder phases

## Cite this result

[DP, Definition 11.10] · `\cite[Definition~11.10]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 11.10 in the bibliography](../bibliography.html?q=11.10)

- [Francis Comets, Nobuo Yoshida · §§ 1–2 · (1.1)–(1.3) (CY06)](../bibliography.html#d-model)
- [Hubert Lacoin · §5.2, (5.7)–(5.8), p. 15, and Lemmas 5.1–5.2, p. 16 (Lac26)](../bibliography.html#Lac26-sb)

Lacoin compares the distributions of finite partition functions. These entries specify the law for a general step distribution and how to realize it in an independent environment.

**Convention** · Hubert Lacoin · [The localization transition for the directed polymer in a random environment is smooth](https://doi.org/10.5802/pmihes.28) · [Publications Mathématiques de l’IHÉS, online first (2026), 1–27](https://doi.org/10.5802/pmihes.28) · [Article text](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf#page=16) · [arXiv 2505.13382v2](https://arxiv.org/pdf/2505.13382v2)

Published version · §5.2, (5.7)–(5.8), p. 15, and Lemmas 5.1–5.2, p. 16 · arXiv 2505.13382v2 · §5.2, (30)–(31) and Lemmas 5.1–5.2, pp. 16–17 · The equations were renumbered. The lemma numbers agree.

Lacoin compares integrable laws with the same mean by expectations of the excess above each threshold. Lemma 5.1 compares independent pairs for functions convex in each coordinate. Lemma 5.2 orders normalized site weights and finite partition functions as the nonnegative inverse temperature increases.

**Convention** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

§2, pp. 1750–1751, (3.8) and Theorem 3.2, pp. 1753–1754

Check the simple symmetric reference law and the moment assumptions before transferring a result.

## Other comparisons for the topic

Definition and convention. Compare the settings before attributing a full Lean statement to a cited work.

**Lacoin · Junk (2020, 2022)**. Convex order and comparison of polymer laws. Lacoin, §5.2, (5.7)–(5.8), p. 15, and Lemmas 5.1–5.2, p. 16 · Junk (2020), Theorem 1 and Corollary 1, p. 99, and Corollary 2, p. 101 · Junk (2022), Theorem 1.1(i), p. 1089, and (8), p. 1091. Comparison from the recorded source review. Lacoin compares site weights. Junk compares walks by adding an independent walk. These are different ways to order partition functions. The criterion for an all-time maximum has separate hypotheses.

- Hubert Lacoin · [The localization transition for the directed polymer in a random environment is smooth](https://doi.org/10.5802/pmihes.28) · [Publications Mathématiques de l’IHÉS, online first (2026), 1–27](https://doi.org/10.5802/pmihes.28) · [arXiv 2505.13382v2](https://arxiv.org/pdf/2505.13382v2) · [Article text](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf) · [Passage](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf#page=16)

- Stefan Junk · [Comparison of partition functions in a space–time random environment](https://doi.org/10.1007/s10955-020-02566-4) · [Journal of Statistical Physics 181(1) (2020), 95–115](https://doi.org/10.1007/s10955-020-02566-4) · [arXiv 1811.03684v1](https://arxiv.org/pdf/1811.03684v1) · [Passage](https://doi.org/10.1007/s10955-020-02566-4)

- Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1) · [Passage](https://doi.org/10.1007/s00220-021-04259-9)

## Lean implementation

The implementation combines Mathlib convexity with local partition function and conditional expectation arguments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/comparisons.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw.json)
