# Theorem 7.10 · Uniform bound for a convolution inequality

[Numbered index](../numbers.html#n7.10) · [DP, Theorem 7.10]

Reader’s guide · Changes of measure and coarse graining · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.FractionalMoments
#check DirectedPolymer.le_div_one_sub_tsum_of_renewal_convolution_inequality
```

[Dependency map](../maps/DirectedPolymer.le_div_one_sub_tsum_of_renewal_convolution_inequality.html) · [Text](../maps/DirectedPolymer.le_div_one_sub_tsum_of_renewal_convolution_inequality.md) · [Data](../maps/DirectedPolymer.le_div_one_sub_tsum_of_renewal_convolution_inequality.json)

## Mathematical statement

**Assumptions**

Index time by nonnegative integers and take a nonnegative forcing bound. The coefficient controlling the previous values must be strictly less than one.

If a sequence is bounded above by a constant B ≥ 0 plus its convolution with nonnegative weights of total mass less than one, each term is at most B divided by one minus that mass.

## Comparison with the literature

**Deduction**

The convolution is bounded using the running maximum and the total kernel mass. In the delayed recursion the initial segment is bounded separately.

[Compare by topic](../comparisons.html#n7.10)

## Setting and notation

- Use the scalar type and summability assumptions of the displayed Lean declaration. A sum over a finite set and a series have different hypotheses.

## Scope

- One recursion sums weighted earlier values. The other takes a maximum after a prescribed delay.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.FractionalMoments.UniformConvolutionBound

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.FractionalMoments
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem le_div_one_sub_tsum_of_renewal_convolution_inequality : (
∀ (a : ℕ → ℝ) (q : ℕ+ → ℝ) (B : ℝ),
  0 ≤ B → (∀ r, 0 ≤ q r) → Summable q → (∑' r : ℕ+, q r) < 1 →
  (∀ n, a n ≤ B +
    ∑ j : Fin n, q ⟨j.val + 1, Nat.succ_pos j.val⟩ * a (n - (j.val + 1))) →
  ∀ n, a n ≤ B / (1 - ∑' r : ℕ+, q r)
)
```

## Related results

- [Theorem 9.31 · Summability from a renewal inequality](../results/DirectedPolymer.summable_and_tsum_le_of_renewal_convolution_inequality.md) · Renewal equations and second moments
- [Theorem 9.29 · Comparing two renewal inequalities](../results/DirectedPolymer.le_of_renewal_convolution_inequalities.md) · Renewal equations and second moments
- [Theorem 9.30 · Bound on partial sums of a renewal inequality](../results/DirectedPolymer.sum_range_le_of_renewal_convolution_inequality.md) · Renewal equations and second moments
- [Theorem 7.11 · Uniform bound for a delayed recursion](../results/DirectedPolymer.le_div_one_sub_of_finite_block_recursion.md) · Changes of measure and coarse graining

## Cite this result

[DP, Theorem 7.10] · `\cite[Theorem~7.10]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 7.10 in the bibliography](../bibliography.html?q=7.10)

- [Matthias Birkner, Rongfeng Sun · Equations (4.8)–(4.9) (BS10)](../bibliography.html#BS10-r2)
- [S. P. Lalley · Section 4.1, equation (13) (Lal)](../bibliography.html#Lal-r1)

Compare the contraction in Birkner and Sun, (4.8)–(4.9). Bound the convolution by the running maximum times its total mass. In the delayed version first bound the initial segment. The sequence itself need not be nonnegative.

**Comparison** · S. P. Lalley · [Renewal Theory](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf) · [University of Chicago course notes, copy cited in the guide](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf)

§1 and §4.1, equation (13), PDF pp. 1 and 6

The starting comparison uses an ordinary renewal law. A kernel of total mass below one requires a separate bound.

**Comparison** · Matthias Birkner, Rongfeng Sun · [Annealed vs quenched critical points for a random walk pinning model](https://doi.org/10.1214/09-aihp319) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 46(2) (2010), 414–441](https://doi.org/10.1214/09-aihp319) · [Article text](https://www.numdam.org/article/AIHPB_2010__46_2_414_0.pdf)

(4.8)–(4.9), p. 429

The contraction argument can be adapted to a nonnegative summable kernel with mass below one.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**M. Birkner and R. Sun**. Annealed vs Quenched Critical Points for a Random Walk Pinning Model. Journal, (4.8)–(4.9), p. 429, (4.14), p. 430, (4.16)–(4.17), p. 431, and Proposition A.1, (A.1)–(A.3), pp. 440–441. Passage checked. Birkner and Sun use a change of law in (4.14). Formula (4.17) counts positive renewal times. Proposition A.1 counts the renewal at zero too. For penalty a this multiplies the transform by exp(−a). That factor tends to one for the decreasing penalties in the proposition. The library also gives explicit finite-time bounds. The paper assumes mass asymptotic to a constant times r⁻². The library also handles a quadratic upper bound. The continuous version is outside this comparison.

- Matthias Birkner, Rongfeng Sun · [Annealed vs quenched critical points for a random walk pinning model](https://doi.org/10.1214/09-aihp319) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 46(2) (2010), 414–441](https://doi.org/10.1214/09-aihp319) · [arXiv 0807.2752v2](https://arxiv.org/pdf/0807.2752v2) · [Article text](https://www.numdam.org/article/AIHPB_2010__46_2_414_0.pdf) · [Passage](https://doi.org/10.1214/09-aihp319)

**S. P. Lalley**. Renewal Theory. University of Chicago notes · §1 and §4.1, equation (13), PDF pp. 1 and 6. Passage checked. The scalar renewal equation convolves a forcing term and a homogeneous interarrival law on positive gaps. Compare the first-gap decomposition. The library also admits dependence on the starting time, defective kernels, comparison inequalities and an explicit finite partial-sum bound. These require additional arguments.

- S. P. Lalley · [Renewal Theory](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf) · [University of Chicago course notes, copy cited in the guide](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf) · [Passage](https://galton.uchicago.edu/~lalley/Courses/383/Renewal.pdf#page=6)

## Proof idea

Induct on time. Each gap is positive, so every term in the convolution already satisfies the proposed bound. Multiply that bound by the total gap mass and add the forcing bound to recover the same upper bound.

## Lean implementation

The proofs use earlier results on paths, fractional moments, changes of measure and sums in Mathlib. The short-block deduction uses the library’s construction along a distinguished path.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/changes-of-measure.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.le_div_one_sub_tsum_of_renewal_convolution_inequality.json)
