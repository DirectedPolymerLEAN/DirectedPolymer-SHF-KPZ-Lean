# Theorem 9.29 · Comparing two renewal inequalities

[Numbered index](../numbers.html#n9.29) · [DP, Theorem 9.29]

Reader’s guide · Renewal equations and second moments · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Renewal.Equations
#check DirectedPolymer.le_of_renewal_convolution_inequalities
```

[Dependency map](../maps/DirectedPolymer.le_of_renewal_convolution_inequalities.html) · [Text](../maps/DirectedPolymer.le_of_renewal_convolution_inequalities.md) · [Data](../maps/DirectedPolymer.le_of_renewal_convolution_inequalities.json)

## Mathematical statement

**Assumptions**

For the renewal mass use positive gaps and m ≤ n. In a homogeneous convolution inequality, the value at j is compared with earlier values weighted by q at gaps from 1 through j.

Suppose a ≤ b + q ∗ a and c ≥ b + q ∗ c, where the convolution uses nonnegative weights q on positive gaps. Then a ≤ c at every time. The sequences a, b and c can have either sign.

## Comparison with the literature

**Deduction**

Splitting at a first or last gap gives the renewal equations. Nonnegative products and induction give the comparisons.

[Compare by topic](../comparisons.html#n9.29)

## Setting and notation

- A positive gap r takes the starting time m to m + r. Homogeneous weights depend only on r. Renewal mass includes the empty sequence at zero elapsed time.

## Scope

- Comparison needs nonnegative convolution weights. The final summability bound also uses nonnegative sequences and a strictly defective kernel.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.RenewalEquations.InequalityComparison

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Renewal.Equations
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem le_of_renewal_convolution_inequalities : (
∀ (q : ℕ+ → ℝ), (∀ r, 0 ≤ q r) →
  ∀ (b a c : ℕ → ℝ),
    (∀ n, a n ≤ b n +
      ∑ j : Fin n, q ⟨j.val + 1, Nat.succ_pos j.val⟩ * a (n - (j.val + 1))) →
    (∀ n, b n +
      ∑ j : Fin n, q ⟨j.val + 1, Nat.succ_pos j.val⟩ * c (n - (j.val + 1)) ≤ c n) →
    ∀ n, a n ≤ c n
)
```

## Related results

- [Theorem 7.10 · Uniform bound for a convolution inequality](../results/DirectedPolymer.le_div_one_sub_tsum_of_renewal_convolution_inequality.md) · Changes of measure and coarse graining
- [Definition 9.1 · Renewal mass between two times](../results/DirectedPolymer.renewalMassFunction.md) · Renewal equations and second moments
- [Theorem 9.2 · Total renewal mass for a defective renewal law](../results/DirectedPolymer.renewalMassFunction_summable_and_tsum_of_tsum_lt_one.md) · Renewal equations and second moments
- [Theorem 9.28 · Comparison of renewal masses](../results/DirectedPolymer.renewalMassFunction_mono.md) · Renewal equations and second moments
- [Theorem 9.30 · Bound on partial sums of a renewal inequality](../results/DirectedPolymer.sum_range_le_of_renewal_convolution_inequality.md) · Renewal equations and second moments

## Cite this result

[DP, Theorem 9.29] · `\cite[Theorem~9.29]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 9.29 in the bibliography](../bibliography.html?q=9.29)

- [Matthias Birkner, Rongfeng Sun · (4.8)–(4.9), p. 429, and Proposition A.1, p. 440 (BS10)](../bibliography.html#BS10-sc)
- [S. P. Lalley · §1 and §4.1, equation (13), PDF pp. 1 and 6 (Lal)](../bibliography.html#Lal-sa)

Split the gap sequence at the first or the last gap. The empty sequence contributes one at the starting time. Comparison follows by multiplying nonnegative factors or by induction over strictly earlier times.

**Comparison** · S. P. Lalley · [Renewal Theory](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf) · [University of Chicago course notes, copy cited in the guide](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf)

§1 and §4.1, equation (13), PDF pp. 1 and 6

The starting comparison uses an ordinary renewal law. A kernel of total mass below one requires a separate bound.

**Comparison** · Matthias Birkner, Rongfeng Sun · [Annealed vs quenched critical points for a random walk pinning model](https://doi.org/10.1214/09-aihp319) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 46(2) (2010), 414–441](https://doi.org/10.1214/09-aihp319) · [Article text](https://www.numdam.org/article/AIHPB_2010__46_2_414_0.pdf)

(4.8)–(4.9), p. 429, and Proposition A.1, p. 440

The paper uses a renewal estimate in a pinning model. The present renewal argument permits time-dependent weights with the stated bounds. The paper provides context for this application.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**S. P. Lalley**. Renewal Theory. University of Chicago notes · §1 and §4.1, equation (13), PDF pp. 1 and 6. Passage checked. The scalar renewal equation convolves a forcing term and a homogeneous interarrival law on positive gaps. Compare the first-gap decomposition. The library also admits dependence on the starting time, defective kernels, comparison inequalities and an explicit finite partial-sum bound. These require additional arguments.

- S. P. Lalley · [Renewal Theory](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf) · [University of Chicago course notes, copy cited in the guide](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf) · [Passage](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf#page=6)

**M. Birkner and R. Sun**. Annealed vs Quenched Critical Points for a Random Walk Pinning Model. Journal, (4.8)–(4.9), p. 429, (4.14), p. 430, (4.16)–(4.17), p. 431, and Proposition A.1, (A.1)–(A.3), pp. 440–441. Passage checked. Birkner and Sun use a change of law in (4.14). Formula (4.17) counts positive renewal times. Proposition A.1 counts the renewal at zero too. For penalty a this multiplies the transform by exp(−a). That factor tends to one for the decreasing penalties in the proposition. The library also gives explicit finite-time bounds. The paper assumes mass asymptotic to a constant times r⁻². The library also handles a quadratic upper bound. The continuous version is outside this comparison.

- Matthias Birkner, Rongfeng Sun · [Annealed vs quenched critical points for a random walk pinning model](https://doi.org/10.1214/09-aihp319) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 46(2) (2010), 414–441](https://doi.org/10.1214/09-aihp319) · [arXiv 0807.2752v2](https://arxiv.org/pdf/0807.2752v2) · [Article text](https://www.numdam.org/article/AIHPB_2010__46_2_414_0.pdf) · [Passage](https://doi.org/10.1214/09-aihp319)

## Proof idea

Use induction on time. Every gap is strictly positive, so the terms inside the convolution have earlier indices. The gap weights are nonnegative, which preserves the comparison even when the sequences have negative terms.

## Lean implementation

The library uses the earlier convolution identities. The finite partial-sum argument for summability adapts an earlier companion proof.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/renewals.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.le_of_renewal_convolution_inequalities.json)
