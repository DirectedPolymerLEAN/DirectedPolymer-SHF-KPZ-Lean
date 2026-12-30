# Theorem 4.20 · Tail of a defective renewal measure

[Numbered index](../numbers.html#n4.20) · [DP, Theorem 4.20]

Reader’s guide · Second moments and convergence · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.MeanSquareConvergenceRate
#check DirectedPolymer.tendsto_renewalMassFunction_tail_div_gap_tail
```

[Dependency map](../maps/DirectedPolymer.tendsto_renewalMassFunction_tail_div_gap_tail.html) · [Text](../maps/DirectedPolymer.tendsto_renewalMassFunction_tail_div_gap_tail.md) · [Data](../maps/DirectedPolymer.tendsto_renewalMassFunction_tail_div_gap_tail.json)

## Mathematical statement

Take nonnegative summable gap weights qⱼ, j ≥ 1, of total mass b < 1. Let Qₙ sum qⱼ over j > n. Assume Qₙ₊₁/Qₙ tends to 1 and Q at the integer part of n/2 is eventually at most C Qₙ for some C > 0. Write Uₖ for the renewal mass at distance k from m, including U₀ = 1. The sum of Uₖ over k > n divided by Qₙ tends to 1/(1 − b)² as n tends to infinity.

## Comparison with the literature

**Deduction**

Normalize the defective gap law and sum a geometric number of gaps to apply the two cited tail estimates.

[Compare by topic](../comparisons.html#n4.20)

## Setting and notation

- The gaps qⱼ are indexed by strictly positive integers. The starting time m is fixed as n tends to infinity.

## Scope

- The tails exclude n. The ratio hypothesis rules out an eventually zero tail. The result applies to each m. The gap mass b is denoted by ρ in the declaration.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.MeanSquareConvergenceRate.Renewal

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.MeanSquareConvergenceRate
```

## Apply the renewal theorem with a shifted start

Use a strict tail. The first term at cutoff n is q at n + 1.

```lean
import DirectedPolymer.MeanSquareConvergenceRate

open MeasureTheory ProbabilityTheory Filter DirectedPolymer
open scoped ENNReal Topology

example (q : ℕ+ → ℝ) (hq : ∀ j, 0 ≤ q j) (hs : Summable q)
    (hρ : (∑' j, q j) < 1) (m : ℕ) :
    let Q := fun n : ℕ => ∑' k : ℕ, q ⟨n + k + 1, Nat.succ_pos _⟩
    Tendsto (fun n => Q (n + 1) / Q n) atTop (𝓝 1) →
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, Q (n / 2) ≤ C * Q n) →
    let U := fun k : ℕ =>
      renewalMassFunction (fun _ j => q j) m (m + k) (Nat.le_add_right m k)
    Tendsto (fun n : ℕ => (∑' k : ℕ, U (n + k + 1)) / Q n)
      atTop (𝓝 ((1 - ∑' j, q j) ^ 2)⁻¹) := by
  intro Q hshift hhalf
  exact tendsto_renewalMassFunction_tail_div_gap_tail q hq hs hρ hshift hhalf m
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem tendsto_renewalMassFunction_tail_div_gap_tail : (
∀ (q : ℕ+ → ℝ), (∀ j, 0 ≤ q j) → Summable q →
  let ρ := ∑' j : ℕ+, q j
  let Q : ℕ → ℝ := fun n => ∑' k : ℕ, q ⟨n + k + 1, Nat.succ_pos _⟩
  ρ < 1 →
  Tendsto (fun n : ℕ => Q (n + 1) / Q n) atTop (𝓝 1) →
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Q (n / 2) ≤ C * Q n) →
  ∀ m : ℕ,
    let U : ℕ → ℝ := fun k =>
      renewalMassFunction (fun _ j => q j) m (m + k) (Nat.le_add_right m k)
    Tendsto (fun n : ℕ => (∑' k : ℕ, U (n + k + 1)) / Q n)
      atTop (𝓝 ((1 - ρ) ^ 2)⁻¹)
)
```

## Related results

- [Theorem 9.2 · Total renewal mass for a defective renewal law](../results/DirectedPolymer.renewalMassFunction_summable_and_tsum_of_tsum_lt_one.md) · Renewal equations and second moments
- [Theorem 9.25 · Renewal mass at the starting time](../results/DirectedPolymer.renewalMassFunction_self.md) · Renewal equations and second moments
- [Definition 9.3 · Laplace transform of the renewal count](../results/DirectedPolymer.renewalCountLaplaceTransform.md) · Renewal equations and second moments
- [Theorem 4.21 · Asymptotic ratio of the mean squared error to the tail sum of collision probabilities](../results/DirectedPolymer.normalizedPointToPlane_tendsto_mean_square_error_div_collision_tail.md) · Second moments and convergence
- [Theorem 4.22 · Two-sided power bounds for the mean squared error](../results/DirectedPolymer.normalizedPointToPlane_mean_square_error_two_sided_of_memLp.md) · Second moments and convergence

## Cite this result

[DP, Theorem 4.20] · `\cite[Theorem~4.20]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 4.20 in the bibliography](../bibliography.html?q=4.20)

- [Sergey Foss, Dmitry Korshunov, Stan Zachary · Theorems 3.29(i) and 3.37 (FKZ13)](../bibliography.html#FKZ13-r1)

This is a deduction from the two cited results on heavy tails. Normalize the defective gap law and use an independent geometric number of gaps. The strict tail and the normalization factor both matter for the constant.

**Random sum comparison** · Sergey Foss, Dmitry Korshunov, Stan Zachary · [An Introduction to Heavy-Tailed and Subexponential Distributions](https://doi.org/10.1007/978-1-4614-7101-1) · [Springer, 2nd edition (2013)](https://doi.org/10.1007/978-1-4614-7101-1) · Book

Second edition, Theorem 3.29(i), p. 57, (3.42) and Theorem 3.37, (3.43), pp. 69–70 (PDF pp. 69, 81–82)

Normalize the positive gap weights by their total mass. The unit-shift and half-argument tail bounds give a long tail and dominated variation. The resulting gap law is subexponential. An independent geometric number of gaps, starting at one, has a finite exponential moment. The strict renewal tail follows after restoring the geometric normalization. The proof in the library uses a renewal equation.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**S. Foss, D. Korshunov and S. Zachary**. An Introduction to Heavy-Tailed and Subexponential Distributions. Second edition, Theorem 3.29(i), p. 57, and (3.42)–(3.43) with Theorem 3.37, pp. 69–70 (PDF pp. 69, 81–82). Pilot comparison. A derivation from the two theorems is needed. Normalize the gaps to probabilities qⱼ/b. The tail assumptions give long-tailedness and dominated variation, hence subexponentiality by Theorem 3.29(i). For independent gaps with that law take an independent K with P(K=k) = (1−b)b^(k−1) for k ≥ 1. It has an exponential moment. By Theorem 3.37 the probability that their sum through K exceeds n is asymptotic to Qₙ/[b(1−b)]. The strict renewal tail is b/(1−b) times this probability. The library proves the result by a recurrence.

- Sergey Foss, Dmitry Korshunov, Stan Zachary · [An Introduction to Heavy-Tailed and Subexponential Distributions](https://doi.org/10.1007/978-1-4614-7101-1) · [Springer, 2nd edition (2013)](https://doi.org/10.1007/978-1-4614-7101-1) · [Passage](https://doi.org/10.1007/978-1-4614-7101-1)

## Proof idea

Divide the equation for the tail of the renewal measure by the gap tail Qₙ. Gaps longer than n give the constant 1/(1 − b). Split the remaining sum at half the duration. The contribution from gaps longer than half the duration and at most n tends to zero. For gaps of length at most half the duration, the coefficients multiplying earlier tail ratios sum to a quantity tending to b < 1. The resulting contraction gives convergence to the solution of L = 1/(1 − b) + bL, namely 1/(1 − b)².

## Lean implementation

The library uses a recurrence and a contraction estimate. Earlier renewal code includes adaptations of convolution arguments from Google DeepMind’s formal-papers project.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/second-moments.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.tendsto_renewalMassFunction_tail_div_gap_tail.json)
