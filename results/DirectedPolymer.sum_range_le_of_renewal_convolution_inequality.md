# Theorem 9.30 · Bound on partial sums of a renewal inequality

[Numbered index](../numbers.html#n9.30) · [DP, Theorem 9.30]

Reader’s guide · Renewal equations and second moments · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Renewal.Equations
#check DirectedPolymer.sum_range_le_of_renewal_convolution_inequality
```

[Dependency map](../maps/DirectedPolymer.sum_range_le_of_renewal_convolution_inequality.html) · [Text](../maps/DirectedPolymer.sum_range_le_of_renewal_convolution_inequality.md) · [Data](../maps/DirectedPolymer.sum_range_le_of_renewal_convolution_inequality.json)

## Mathematical statement

**Assumptions**

For the renewal mass use positive gaps and m ≤ n. In a homogeneous convolution inequality, the value at j is compared with earlier values weighted by q at gaps from 1 through j.

Under the renewal inequality with nonnegative terms, summable forcing and summable gap weights of total mass less than one, every partial sum is bounded by the total forcing divided by one minus that mass.

## Comparison with the literature

**Deduction · Manuscript comparison**

First-gap and last-gap decompositions yield bounds for the renewal inequalities with the indicated dependence on the starting time.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n9.30)

## Setting and notation

- A positive gap r takes the starting time m to m + r. Homogeneous weights depend only on r. Renewal mass includes the empty sequence at zero elapsed time.

## Scope

- Comparison needs nonnegative convolution weights. The final summability bound also uses nonnegative sequences and a strictly defective kernel.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.RenewalEquations.PartialSums

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Renewal.Equations
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem sum_range_le_of_renewal_convolution_inequality : (
∀ (a b : ℕ → ℝ) (q : ℕ+ → ℝ),
  (∀ n, 0 ≤ a n) → (∀ n, 0 ≤ b n) → (∀ r, 0 ≤ q r) →
  Summable b → Summable q → (∑' r : ℕ+, q r) < 1 →
  (∀ n, a n ≤ b n +
    ∑ j : Fin n, q ⟨j.val + 1, Nat.succ_pos j.val⟩ * a (n - (j.val + 1))) →
  ∀ M : ℕ, (∑ n ∈ Finset.range M, a n) ≤
    (∑' n : ℕ, b n) / (1 - ∑' r : ℕ+, q r)
)
```

## Related results

- [Theorem 7.10 · Uniform bound for a convolution inequality](../results/DirectedPolymer.le_div_one_sub_tsum_of_renewal_convolution_inequality.md) · Changes of measure and coarse graining
- [Definition 9.1 · Renewal mass between two times](../results/DirectedPolymer.renewalMassFunction.md) · Renewal equations and second moments
- [Theorem 9.2 · Total renewal mass for a defective renewal law](../results/DirectedPolymer.renewalMassFunction_summable_and_tsum_of_tsum_lt_one.md) · Renewal equations and second moments
- [Theorem 9.29 · Comparing two renewal inequalities](../results/DirectedPolymer.le_of_renewal_convolution_inequalities.md) · Renewal equations and second moments
- [Theorem 9.31 · Summability from a renewal inequality](../results/DirectedPolymer.summable_and_tsum_le_of_renewal_convolution_inequality.md) · Renewal equations and second moments

## Cite this result

[DP, Theorem 9.30] · `\cite[Theorem~9.30]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 9.30 in the bibliography](../bibliography.html?q=9.30)

- [Matthias Birkner, Rongfeng Sun · (4.8)–(4.9), p. 429, and Proposition A.1, p. 440 (BS10)](../bibliography.html#BS10-sc)
- [S. P. Lalley · §1 and §4.1, equation (13), PDF pp. 1 and 6 (Lal)](../bibliography.html#Lal-sa)
- [Path Overlap submission · Proof of Proposition 1.1, p. 29, paragraph before (A.5) (MS)](../bibliography.html#ms-ref-9-30)

The first-gap and last-gap decompositions are the relevant renewal arguments. Dependence on the start and defective kernels require the explicit inequalities in the library. The transform comparison alone does not give them.

Li, Sun, Wei and Zhang, submission copy, Proof of Proposition 1.1, p. 29, paragraph before (A.5). The paper cites a pinning argument at the second-moment boundary. The finite partial-sum estimate for a renewal inequality is an auxiliary result of the formalization.

**Comparison** · S. P. Lalley · [Renewal Theory](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf) · [University of Chicago course notes, copy cited in the guide](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf)

§1 and §4.1, equation (13), PDF pp. 1 and 6

The starting comparison uses an ordinary renewal law. A kernel of total mass below one requires a separate bound.

**Comparison** · Matthias Birkner, Rongfeng Sun · [Annealed vs quenched critical points for a random walk pinning model](https://doi.org/10.1214/09-aihp319) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 46(2) (2010), 414–441](https://doi.org/10.1214/09-aihp319) · [Article text](https://www.numdam.org/article/AIHPB_2010__46_2_414_0.pdf)

(4.8)–(4.9), p. 429, and Proposition A.1, p. 440

The paper uses a renewal estimate in a pinning model. The present renewal argument permits time-dependent weights with the stated bounds. The paper provides context for this application.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**S. P. Lalley**. Renewal Theory. University of Chicago notes · §1 and §4.1, equation (13), PDF pp. 1 and 6. Passage checked. The scalar renewal equation convolves a forcing term and a homogeneous interarrival law on positive gaps. Compare the first-gap decomposition. The library also admits dependence on the starting time, defective kernels, comparison inequalities and an explicit finite partial-sum bound. These require additional arguments.

- S. P. Lalley · [Renewal Theory](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf) · [University of Chicago course notes, copy cited in the guide](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf) · [Passage](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf#page=6)

**M. Birkner and R. Sun**. Annealed vs Quenched Critical Points for a Random Walk Pinning Model. Journal, (4.8)–(4.9), p. 429, (4.14), p. 430, (4.16)–(4.17), p. 431, and Proposition A.1, (A.1)–(A.3), pp. 440–441. Passage checked. Birkner and Sun use a change of law in (4.14). Formula (4.17) counts positive renewal times. Proposition A.1 counts the renewal at zero too. For penalty a this multiplies the transform by exp(−a). That factor tends to one for the decreasing penalties in the proposition. The library also gives explicit finite-time bounds. The paper assumes mass asymptotic to a constant times r⁻². The library also handles a quadratic upper bound. The continuous version is outside this comparison.

- Matthias Birkner, Rongfeng Sun · [Annealed vs quenched critical points for a random walk pinning model](https://doi.org/10.1214/09-aihp319) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 46(2) (2010), 414–441](https://doi.org/10.1214/09-aihp319) · [arXiv 0807.2752v2](https://arxiv.org/pdf/0807.2752v2) · [Article text](https://www.numdam.org/article/AIHPB_2010__46_2_414_0.pdf) · [Passage](https://doi.org/10.1214/09-aihp319)

## Proof idea

Sum the inequality up to a fixed horizon. Bound the convolution contribution by the total gap mass times the same partial sum. Move this term to the left and use that the total gap mass is strictly less than one.

## Lean implementation

The library uses the earlier convolution identities. The finite partial-sum argument for summability adapts an earlier companion proof.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/renewals.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.sum_range_le_of_renewal_convolution_inequality.json)
