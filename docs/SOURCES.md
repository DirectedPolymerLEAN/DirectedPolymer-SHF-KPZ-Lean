# Selected mathematical sources and Lean proof credits

[Project credits](../CREDITS.md) · [Notice index](NOTICES.md) · [Mathlib licence](upstream/Mathlib/LICENSE)

The name “Directed Polymer” in earlier source comments refers to an earlier stage of this library. This note identifies the earlier work used in the proofs listed below. The file headers give further details. When citing a theorem, credit its mathematical source separately from the Lean implementation.

## Earlier Lean work on Gaussian convexity, concentration and renewal theory

The concentration argument follows Liu and Watbled (2009). The table below identifies the earlier Lean proofs and distinguishes adapting a proof from using a result proved by an adaptation. Each link in the second column identifies the exact upstream version.

Scott Armstrong [describes](https://raw.githubusercontent.com/scottnarmstrong/Critical2DKPZ/f1c98dacb2a83737096bd976019dfa2c5986ee5a/README.md) how AI assistants wrote the Critical2DKPZ proofs under his supervision. Please cite that formalization, the paper and the accompanying note as requested in the [original citation file](upstream/Critical2DKPZ/CITATION.cff). Its funding acknowledgement concerns Armstrong’s work on Critical2DKPZ.

Google DeepMind [describes its formalizations](https://raw.githubusercontent.com/google-deepmind/formal-papers/91adefe6461210c45db016e24d90cbff62062886/README.md) in the formal-papers project as AI-generated. The library adapts proofs from that project for concentration bounds, convolution and exponential tilting.

[Critical2DKPZ licence](upstream/Critical2DKPZ/LICENSE) · [formal-papers licence](upstream/formal-papers/LICENSE)

| Local file | Earlier Lean source | Relationship |
| --- | --- | --- |
| [LogMGFRatio.lean](../DirectedPolymer/GaussianConvexity/Critical2DKPZ/Definitions/LogMGFRatio.lean) | [Critical2DKPZ · LogMGFRatio.lean](https://github.com/scottnarmstrong/Critical2DKPZ/blob/f1c98dacb2a83737096bd976019dfa2c5986ee5a/Critical2DKPZ/Definitions/LogMGFRatio.lean) | No changes recorded in the source inventory. |
| [Normal.lean](../DirectedPolymer/GaussianConvexity/Critical2DKPZ/GaussianConvexity/Normal.lean) | [Critical2DKPZ · Normal.lean](https://github.com/scottnarmstrong/Critical2DKPZ/blob/f1c98dacb2a83737096bd976019dfa2c5986ee5a/Critical2DKPZ/GaussianConvexity/Normal.lean) | Qualified local module imports under DirectedPolymer.GaussianConvexity. |
| [CumulantConvexity.lean](../DirectedPolymer/GaussianConvexity/Critical2DKPZ/GaussianConvexity/CumulantConvexity.lean) | [Critical2DKPZ · CumulantConvexity.lean](https://github.com/scottnarmstrong/Critical2DKPZ/blob/f1c98dacb2a83737096bd976019dfa2c5986ee5a/Critical2DKPZ/GaussianConvexity/CumulantConvexity.lean) | No changes recorded in the source inventory. |
| [StrictCumulant.lean](../DirectedPolymer/GaussianConvexity/Critical2DKPZ/GaussianConvexity/StrictCumulant.lean) | [Critical2DKPZ · StrictCumulant.lean](https://github.com/scottnarmstrong/Critical2DKPZ/blob/f1c98dacb2a83737096bd976019dfa2c5986ee5a/Critical2DKPZ/GaussianConvexity/StrictCumulant.lean) | Qualified local module imports under DirectedPolymer.GaussianConvexity. |
| [Convolution.lean](../DirectedPolymer/BasicRenewalEstimates/Convolution.lean) | [formal-papers · DiscreteKernel.lean](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Probability/Renewal/DiscreteKernel.lean) | Adapted argument |
| [NonpositiveTilt.lean](../DirectedPolymer/BasicRenewalEstimates/Providers/NonpositiveTilt.lean) | [formal-papers · DiscreteTilt.lean](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Probability/Renewal/DiscreteTilt.lean) | Adapted argument |
| [TiltedKernelProbability.lean](../DirectedPolymer/BasicRenewalEstimates/Providers/TiltedKernelProbability.lean) | [formal-papers · DiscreteTilt.lean](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Probability/Renewal/DiscreteTilt.lean) | Adapted argument |
| [FiniteCoordinates.lean](../DirectedPolymer/FreeEnergy/LimitProofs/Monotonicity/FiniteCoordinates.lean) | [formal-papers · Concentration.lean](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Probability/StatisticalMechanics/DirectedPolymer/Concentration.lean) | Further adaptation of the finite-product comparison |
| [Chernoff.lean](../DirectedPolymer/FreeEnergy/Proofs/Concentration/Chernoff.lean) | [formal-papers · Concentration.lean](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Probability/StatisticalMechanics/DirectedPolymer/Concentration.lean) | Adapted argument |
| [Constants.lean](../DirectedPolymer/FreeEnergy/Proofs/Concentration/Constants.lean) | [formal-papers · Concentration.lean](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Probability/StatisticalMechanics/DirectedPolymer/Concentration.lean) | Adapted argument |
| [FinitePathTransfer.lean](../DirectedPolymer/FreeEnergy/Proofs/Concentration/FinitePathTransfer.lean) | [formal-papers · Concentration.lean](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Probability/StatisticalMechanics/DirectedPolymer/Concentration.lean) | Local transfer and normalization using the adapted concentration theorem |
| [FinitePaths.lean](../DirectedPolymer/FreeEnergy/Proofs/Concentration/FinitePaths.lean) | [formal-papers · Concentration.lean](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Probability/StatisticalMechanics/DirectedPolymer/Concentration.lean) | Adapted argument |
| [FiniteProduct.lean](../DirectedPolymer/FreeEnergy/Proofs/Concentration/FiniteProduct.lean) | [formal-papers · Concentration.lean](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Probability/StatisticalMechanics/DirectedPolymer/Concentration.lean) | Adapted argument |
| [SingleSlice.lean](../DirectedPolymer/FreeEnergy/Proofs/Concentration/SingleSlice.lean) | [formal-papers · Concentration.lean](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Probability/StatisticalMechanics/DirectedPolymer/Concentration.lean) | Adapted argument |
| [ExponentialTilting.lean](../DirectedPolymer/Renewal/Providers/ExponentialTilting.lean) | [formal-papers · DiscreteTilt.lean](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Probability/Renewal/DiscreteTilt.lean) | Adapted argument |

## Renewal equations and counts

The convolution proofs keep track of the absolute starting time. The tilting identity uses a scalar exponent for each gap and permits arbitrary forward endpoints. The positive-gap normalization and the allowable exponential parameters are specified in the individual statements. [Convolution totals](../DirectedPolymer/BasicRenewalEstimates/ConvolutionTotals.lean) uses Mathlib’s Cauchy product and geometric series.

For the estimates below, see Birkner and Sun, [Annealed vs quenched critical points for a random walk pinning model](https://doi.org/10.1214/09-AIHP319), Appendix, Proposition A.1 and equations (A.2)–(A.3). The printed count includes time zero. Our count includes only positive renewal times. For a Laplace parameter \(a\), counting time zero multiplies the transform by \(e^{-a}\). The factor tends to one as \(a\) tends to zero. Some of the library bounds apply under more general hypotheses than the printed asymptotic.

Twelve library files adapt earlier proofs from the full-path overlap formalization by Zi'an Li, Rongfeng Sun, Ran Wei and Hang Zhang. The first column links to the library implementation. The second gives the earlier source in `Full-Path-Overlap-Lean`. These credits describe the Lean proofs. The mathematical reference above concerns the renewal estimates.

| Library file | Companion source under `LeanPractice/PathOverlap/Internal/` | How the arguments are related |
| --- | --- | --- |
| [CountCombinatorics](../DirectedPolymer/RenewalCounts/Proofs/Basic/CountCombinatorics.lean) | `RenewalComparison/CountCombinatorics.lean` | A finite sequence of gaps is decomposed according to its first gap. |
| [CountIntegral](../DirectedPolymer/RenewalCounts/Proofs/Basic/CountIntegral.lean) | `RenewalComparison/CountIntegral.lean` | The integral over a finite product reduces to the initial coordinates. The library also compares penalties for real parameters. |
| [Count](../DirectedPolymer/RenewalCounts/Proofs/Basic/Count.lean) | `PathConcatenation.lean` and `RenewalComparison/Count.lean` | The Laplace transform uses finite coordinates. The correspondence between time indices also adapts the argument in `PathConcatenation`. |
| [CountRecurrence](../DirectedPolymer/RenewalCounts/Proofs/Basic/CountRecurrence.lean) | `RenewalComparison/CountRecurrence.lean` and `RenewalComparison/ConstrainedComparison.lean` | Conditioning on the first positive gap gives the recurrence. The library treats a zero time horizon separately. The lemma `pmf_real_hasSum` states that the real masses of a probability mass function on the positive integers sum to one. The same proof occurs in `ConstrainedComparison.lean`. |
| [TailOrder](../DirectedPolymer/RenewalCounts/Proofs/Basic/TailOrder.lean) | `RenewalComparison/TailOrder.lean` | Finite summation by parts compares the gap laws using stochastic order. |
| [Comparison](../DirectedPolymer/RenewalCounts/Proofs/Basic/Comparison.lean) | `RenewalComparison/ConstrainedComparison.lean` | The paper compares a constrained walk with a renewal process. The library adapts the recurrence and uses a new induction for homogeneous gap laws. |
| [CountEstimate](../DirectedPolymer/RenewalCounts/Proofs/Estimates/CountEstimate.lean) | `RenewalDecay/CountEstimate.lean` | Split according to the number of renewals and apply a fractional moment bound to a gap. |
| [GapMoment](../DirectedPolymer/RenewalCounts/Proofs/Estimates/GapMoment.lean) | `RenewalDecay/GapMoment.lean` | A global power bound on the gap probabilities suffices for the fractional moment estimate. |
| [PartialSums](../DirectedPolymer/RenewalCounts/Proofs/Estimates/PartialSums.lean) | `RenewalDecay/PartialSums.lean` | The proof integrates powers of finite partial sums using the library’s fractional moment inequality. |
| [ScalarLimits](../DirectedPolymer/RenewalCounts/Proofs/Estimates/ScalarLimits.lean) | `RenewalDecay/ScalarLimits.lean` | Intermediate powers control the integer parts and the scalar limits. |
| [StretchedExponential](../DirectedPolymer/RenewalCounts/Proofs/Estimates/StretchedExponential.lean) | `StretchedExponential.lean` | The library uses only the decay of a power times a stretched exponential. |
| [Decay](../DirectedPolymer/RenewalCounts/Proofs/Estimates/Decay.lean) | `RenewalDecay/Decay.lean` | The limiting estimate starts from a quadratic upper bound on the gap probabilities. |

The [capped gap estimate](../DirectedPolymer/RenewalCounts/Proofs/Estimates/CappedGapEstimate.lean) also uses the method of splitting the event according to the renewal count from `RenewalDecay/CountEstimate.lean`. It caps each gap and keeps the contribution from gaps longer than the horizon. Four lines of a finite sum calculation agree with `RenewalDecay/PartialSums.lean`. We record this method separately from the twelve adaptations.

## Countable sums and the critical inverse temperature

The [truncated integral comparison](../DirectedPolymer/CriticalInverseTemperature/Providers/Support/CapComparison.lean) follows the directed finite-sum argument of Mario Carneiro and Johannes Hölzl in Mathlib’s [lintegral_tsum](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Integral/Lebesgue/Add.lean#L362-L373). In this proof the minimum with a fixed upper bound is taken both before the integral and in every finite approximation. The [upstream notice](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Integral/Lebesgue/Add.lean#L1-L5) reads “Copyright (c) 2018 Mario Carneiro. All rights reserved.” The file names Mario Carneiro and Johannes Hölzl as authors. See the [Apache 2.0 licence](upstream/Mathlib/LICENSE).

The [comparison of normalized weights](../DirectedPolymer/CriticalInverseTemperature/Providers/Support/CapScalar.lean), passage to finite products and comparison of phases also draw on the earlier full-path overlap formalization.

## Meetings of two walks

The [lower bound on collision probabilities](../DirectedPolymer/ReferenceWalkExtensions/Proofs/CollisionTwoSided.lean) uses the concentration and Cauchy–Schwarz idea from Ahmed Bou-Rabee’s [Lattice-Probability estimate for simple symmetric walk](https://github.com/nitromannitol/Lattice-Probability/blob/22677ece398a7f064de9d76424a64e118ff97f79/LatticeProb/Walk/SimpleRandomWalkKernels/SRWDiag.lean#L393-L405). The proof here centers at the mean and counts sites in the affine span of the increment support. The credit concerns the idea. The library implementation uses its own walk estimates and Mathlib.

## Further work shared with the companion

These sources concern the implementation. The library builds without the companion.

| Library file | Companion source under `LeanPractice/PathOverlap/Internal/` | How the arguments are related |
| --- | --- | --- |
| [HeatKernelBinomialBounds](../DirectedPolymer/ReferenceWalkEstimates/Proofs/HeatKernelBinomialBounds.lean) | `RandomWalkBinomialBounds.lean` | The proof adapts the recurrence and the bound on normalized central binomial coefficients. |
| [HeatKernelBinomialMoments](../DirectedPolymer/ReferenceWalkEstimates/Proofs/HeatKernelBinomialMoments.lean) | `SimpleWalkHeatKernel/BinomialMoments.lean` | The scalar estimate uses binomial moments and a bound on weighted central coefficients. |
| [HeatKernelCoordinateProduct](../DirectedPolymer/ReferenceWalkEstimates/Proofs/HeatKernelCoordinateProduct.lean) | `SimpleWalkHeatKernel/CoordinateProduct.lean`, `FiniteWalkKernels.lean` and `ThreeCoordinateWalk.lean` | The library extends the product in `CoordinateProduct.lean` from coordinates indexed by `Fin d` to any finite index type. The kernel for a single coordinate and its nonnegativity proof also appear in `FiniteWalkKernels.lean`. The calculation of its powers and the bound by the normalized central binomial coefficient follow `ThreeCoordinateWalk.lean`. |
| [HeatKernelFiniteKernels](../DirectedPolymer/ReferenceWalkEstimates/Proofs/HeatKernelFiniteKernels.lean) | `FiniteProbabilityKernels.lean` | The finite kernel calculations supply nonnegativity and multiplication rules. |
| [HeatKernelMixtures](../DirectedPolymer/ReferenceWalkEstimates/Proofs/HeatKernelMixtures.lean) | `FiniteKernelMixtures.lean` | The library uses the method of mixing finite kernels. It constructs a component of positive mass separately for general increments. |
| [HeatKernelSmoothingComponent](../DirectedPolymer/ReferenceWalkEstimates/Proofs/HeatKernelSmoothingComponent.lean) | `FiniteWalkKernels.lean` | Four lines about nonnegativity agree. The origin of that short calculation remains unresolved. |
| [PmfSums](../DirectedPolymer/FiniteVolume/OverlapProofs/PmfSums.lean) | `FinitePolymerOverlap.lean` | The paper uses finite visit sums. The library proves summability and the identities for a countable probability mass function. |
| [Moments](../DirectedPolymer/PredictiveOverlapAndSecondMoments/Proofs/Moments.lean) | `TemperatureMonotonicity/MomentContinuity.lean` | The proof adapts domination at the endpoint and continuity of the cumulant at zero. The deduction for small ratios is separate. |
| [Summability](../DirectedPolymer/RenewalEquations/Summability.lean) | `DefectiveConvolution.lean` | The first three estimates adapt the convolution argument on the natural numbers. The library then converts it to strictly positive gaps. |

The block argument in [HeatKernelBlocking](../DirectedPolymer/ReferenceWalkEstimates/Proofs/HeatKernelBlocking.lean) is related to the method in `SimpleWalkHeatKernelUpper.lean`. For the simple walk, the companion groups steps into blocks of length equal to the dimension and uses a product over the coordinates. The library allows any fixed positive block length for which the hypotheses on the smoothing component hold. This credit concerns the method.

The earlier arguments for exponential tilts appear in the companion’s `LowTemperature` directory. [NearZero](../DirectedPolymer/EnvironmentTilts/Proofs/LocalCumulants/NearZero.lean) adapts `NearZeroCumulants.lean`. [Taylor](../DirectedPolymer/EnvironmentTilts/Proofs/LocalCumulants/Taylor.lean) uses the estimate from `CumulantBounds.lean` and keeps the first derivative. [Products](../DirectedPolymer/EnvironmentTilts/Proofs/Products.lean) draws on `SingleSiteTilt.lean` and Mathlib. This attribution does not imply permission to distribute the earlier source.

The full-path overlap proofs also informed finite path sums, martingale limits, the change of measure along a path and free energy. For example, [spatial resampling](../DirectedPolymer/FreeEnergy/Proofs/SpatialLaw.lean) adapts `IidEnvironment.lean`, and the [positive superadditive limit](../DirectedPolymer/FreeEnergy/Proofs/Expected/PositiveSuperadditiveLimit.lean) adapts `PositiveSuperadditiveLimit.lean` with Mathlib’s version of Fekete’s lemma.

The [endpoint event calculation](../DirectedPolymer/CoarseGraining/Proofs/CellExpectation.lean) reuses an earlier library argument that groups the product measure on increments by the endpoint of a walk. The earlier proof integrated a power of displacement. Here the integrand is an indicator of a set, the initial site is arbitrary, and the proof then uses the first moment of the normalized point-to-point partition function.

In the other direction, the library’s [second-moment proof of uniform integrability](../DirectedPolymer/CollisionSecondMoments/UniformIntegrability.lean) informed the companion’s later proof for real exponents above one.

## Earlier software for the invariance principle

The [ATLAS project description](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/README.md) identifies the new code outside the archived v1 directory as Apache 2.0 and credits its generation to AutoformBot. The starting file is [Donsker.lean](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/MathlibExt/Probability/Donsker.lean), copyright Meta Platforms, Inc. and affiliates. Keep the [complete upstream licence and prefatory notice](verification/donsker-v1/ATLAS-LICENSE) with the adaptations. The prefatory notice addresses the use of that code for machine learning model development and evaluation.

The [scalar proof](../DirectedPolymer/Donsker/Providers/Support/Scalar.lean) adapts interpolation, block arguments and tightness. The [common constructions](../DirectedPolymer/Donsker/Providers/Support/Common.lean), [compactness argument](../DirectedPolymer/Donsker/Providers/Support/Tight.lean) and [block comparisons](../DirectedPolymer/Donsker/Providers/Support/Blocks.lean) use earlier project work based on the same source. The local changes include the imports, namespace, visibility of selected lemmas and passage to coordinates of vector-valued walks. The polymer limit also uses the library’s separate transfer argument. A reference to the classical invariance principle identifies a mathematical result. These credits identify software used in the proof.

The [tests of weak convergence](../DirectedPolymer/AlmostSureInvariance/Providers/Support/MeshTests.lean) adapt Kalle Kytölä’s [Portmanteau arguments in Mathlib](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Measure/Portmanteau.lean). The adaptation uses a countable collection of Lipschitz functions so that a common event works for these tests. Preserve the original copyright and [Mathlib licence](upstream/Mathlib/LICENSE).

## Concentration and convex order

The concentration argument follows Liu and Watbled (2009). The two additional implementations in [Layer](../DirectedPolymer/LogPartitionFunctionConcentration/Proofs/Layer.lean) and [Product](../DirectedPolymer/LogPartitionFunctionConcentration/Proofs/Product.lean) adapt the [formal-papers concentration proof](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Probability/StatisticalMechanics/DirectedPolymer/Concentration.lean) of The Formal Papers Authors. The proof was split into modules and adapted to local namespaces. The extension to the full parameter interval uses an independent copy in the one-layer argument. Keep the [corresponding upstream licence](verification/free-energy-v2-reuse/LICENSE.upstream.Apache-2.0.txt).

For convex order, [OrderBasic](../DirectedPolymer/PolymerComparisons/Providers/Support/OrderBasic.lean) and [OrderCallOption](../DirectedPolymer/PolymerComparisons/Providers/Support/OrderCallOption.lean) draw on [Basic](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Probability/ConvexOrder/Basic.lean) and [CallOption](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Probability/ConvexOrder/CallOption.lean) by The Formal Papers Authors. The revision differs from that used for concentration. The local code selects the real-law arguments, adjusts the namespace and imports, renames a mesh variable and updates notation for Mathlib 4.35.0. Retain the [upstream licence](review-packets/polymer-comparisons-v1-2026-12-18/PaperLib-LICENSE.txt).

## General Gaussian results

The [Gaussian convexity record](../DirectedPolymer/GaussianConvexity/Critical2DKPZ/README.md) explains the mathematical sources, Scott Armstrong’s formalization, the inherited credits and the import changes. The five adaptations in the local Gaussian convexity providers retain separate change notices and the [parent licence](../DirectedPolymer/GaussianConvexity/LICENSE). The [frozen declarations](../DirectedPolymer/Frozen/GaussianConvexity/LICENSE) also carry their licence. The [Harris inequality](../DirectedPolymer/GaussianCovariance/Critical2DKPZ/README.md) and the [logarithm of a sum of exponentials](../DirectedPolymer/GaussianPartitionFunction/Critical2DKPZ/README.md) are general tools. The appearance of an upstream project name in their paths identifies the source of the code.

## Later connections with the Path Overlap companion

For the mathematical source, credit the manuscript by Zi’an Li, Rongfeng Sun, Ran Wei and Hang Zhang. Its companion supplied earlier implementations used for the critical moments, comparison of the two maxima and restarting after an endpoint exceedance. File headers record earlier sources and local changes. The critical moment adaptation changes module names and namespaces, narrows some imports and allows signed inverse temperature in finite exponential-weight calculations where the proofs permit it. The [power-law tail construction](../DirectedPolymer/HigherMoments/Proofs/Critical/Source/Internal/RenewalComparison/PowerLaw.lean) uses the companion’s renewal comparison.

The direction of reuse matters for uniform integrability. First the library’s second-moment argument informed the companion. The companion used Mathlib’s estimate for a restricted measure to handle real exponents above one. The library’s [subsequent adaptation](../DirectedPolymer/HigherMoments/Proofs/UniformIntegrability.lean) allows arbitrary index sets and finite measures and uses extended absolute moments. The library builds independently of the companion.

## Reading the Path Overlap proof references

The equation and page numbers here refer to the 36-page submission copy of *Full-path overlap for directed polymers in strong disorder* by Zi’an Li, Rongfeng Sun, Ran Wei and Hang Zhang, checked on 29 December 2026. The [companion table](guide/companion.html) gives the corresponding Lean names. Page numbers may differ in a later version.

### The collision condition

For independent simple symmetric walks in dimension at least three, count collisions at positive times. The proof of Proposition 1.1, p. 29, just before (A.5), explains why strong disorder forces the product of the normalized weight variance and the expected collision count to exceed one. At equality the proof uses uniform integrability. [Theorem 10.13](guide/results/DirectedPolymer.simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one.md) supplies a stronger sufficient estimate. The exponent above one and the bound can be chosen using only the dimension. Equation (A.4) in this copy compares the expected maxima in Lemma A.1.

The normalization matters in the pinning argument. In [Junk and Lacoin, author version 2402.02562v3](https://arxiv.org/pdf/2402.02562v3#page=28), the display just after (71) on p. 28 subtracts the annealed log moment only once from the log moment at twice the inverse temperature. Each collision contributes two normalized weights. Subtract the annealed log moment twice, as in §3.2 on p. 6 and the sentence recalling (12) on p. 28. The last-meeting sum must also retain time zero for paths with no later collision. These observations concern the author version. We have not checked those displays in the complete journal edition.

### Restarting at an endpoint

The line range 2544–2603 in the six source comments below belongs to an earlier manuscript. The current proof is in Appendix A, pp. 29–30, in the proof of Proposition 1.1.

| Library proof | Passage in the submission copy |
| --- | --- |
| [From infinite expectation to a tail estimate](../DirectedPolymer/StrongDisorderGap/Providers/Support/RestartAnalytic.lean) | Paragraph leading to (A.5), p. 29. There are arbitrarily high levels at which the tail lower bound holds. |
| [Choice of a finite window](../DirectedPolymer/StrongDisorderGap/Providers/Support/RestartWindow.lean) | First paragraph after (A.6), p. 29. Choose one such level and a finite time window. |
| [Choice of a crossing site](../DirectedPolymer/StrongDisorderGap/Providers/Support/RestartAtoms.lean) | Before (A.7), p. 29. Stop at the first crossing and select an endpoint. The subsequent layers are independent of the past. |
| [Choice of the number of blocks](../DirectedPolymer/StrongDisorderGap/Providers/Support/RestartScales.lean) | Just after (A.7), p. 29. Choose the first power strictly above the target. Equality at the preceding power is allowed. |
| [Selection of a deterministic time](../DirectedPolymer/StrongDisorderGap/Providers/Support/RestartUnion.lean) | Top of p. 30. The union bound selects one duration for the given target. |
| [Iteration and the short-time bound](../DirectedPolymer/StrongDisorderGap/Providers/Support/ResultA4.lean) | Equations (A.6)–(A.7) and the argument immediately following them, pp. 29–30. The conclusion applies to every sufficiently high target. |

The short-time conclusion is compared with Junk and Lacoin, [*Coincidence of critical points for directed polymers for general environments and random walks*](https://doi.org/10.2140/om.2026.3.89), Proposition 4.2, (25), pp. 98–99, under their hypotheses. The detailed stopping and concatenation argument is in their earlier [*Strong disorder and very strong disorder are equivalent for directed polymers*](https://doi.org/10.24033/asens.002649), [author version, proof of Proposition 6.1, (29), pp. 12–13](https://arxiv.org/pdf/2402.02562v3#page=12). The manuscript starts the iteration from the weaker tail information in (A.5). The Lean source headers also credit the earlier companion implementations.
