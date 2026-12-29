# Theorem 17.12 · Error bound for replacing the first increments — dependency map

[Interactive map](DirectedPolymer.abs_weightedPathExpectation_sub_mean_le.html) · [Dependency data](DirectedPolymer.abs_weightedPathExpectation_sub_mean_le.json) · [Theorem 17.12 · Error bound for replacing the first increments](../results/DirectedPolymer.abs_weightedPathExpectation_sub_mean_le.md)

## Using the theorem

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.abs_weightedPathExpectation_sub_mean_le
```

One import loads the prerequisites. Use independent nonnegative, integrable site weights of mean one. Check the measurability and bounds on the functions of the path in the statement.

For independent nonnegative mean-one weights, a measurable function taking values in [0,1] and m ≤ N, compare its weighted expectation at N with its reference mean times the partition function at N. The mean absolute error is bounded by the mean absolute change in the partition function from m to N plus the mean absolute change in the function on replacing the first m increments independently.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“An error bound from replacing early increments” shares an internal proof step with “Comparing the change in two weighted path expectations”. The public counterpart is outside the dependency count.

“An error bound from replacing early increments” shares an internal proof step with “Averaging a weighted path expectation over disorder”. The public counterpart is outside the dependency count.

“An error bound from replacing early increments” uses “Weighted expectation of a function of the full increment sequence”.

“Weighted expectation of a function of the full increment sequence” uses “Reference law on infinite sequences of increments”.

## All indexed dependencies (3)

### Named in the type

- [Definition 17.4 · Reference law on infinite sequences of increments](../results/DirectedPolymer.referenceWalkIncrementLaw.md) · definition · `DirectedPolymer.referenceWalkIncrementLaw` · [map](DirectedPolymer.referenceWalkIncrementLaw.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 17.6 · Weighted expectation of a function of the full increment sequence](../results/DirectedPolymer.weightedPathExpectation.md) · definition · `DirectedPolymer.weightedPathExpectation` · [map](DirectedPolymer.weightedPathExpectation.md)

## Used by (10)

### Invariance principles and Brownian motion

- [Theorem 17.32 · Brownian limit with vanishing mean of the maximal error over terminal times](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup.md) · theorem · `DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup` · [map](DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup.md)
- [Theorem 17.30 · Maximal inequality for weighted expectations of a centered function of the increments](../results/DirectedPolymer.weightedPathExpectation_maximal_ineq.md) · theorem · `DirectedPolymer.weightedPathExpectation_maximal_ineq` · [map](DirectedPolymer.weightedPathExpectation_maximal_ineq.md)
- [Theorem 17.39 · Almost sure Brownian limit of infinite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · theorem · `DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment` · [map](DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)
- [Theorem 17.38 · Almost sure Brownian limit of finite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · theorem · `DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment` · [map](DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)
- [Theorem 17.34 · Almost sure Brownian limit of finite-volume polymer laws under a polynomial L¹ rate for Wₙ](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md) · theorem · `DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate` · [map](DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md)
- [Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · theorem · `DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment` · [map](DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)
- [Theorem 17.37 · Almost sure Brownian limit of infinite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · theorem · `DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment` · [map](DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)
- [Theorem 17.33 · Almost sure decay of the error in polymer expectations under summability assumptions](../results/DirectedPolymer.ae_polymerExpectation_sub_referenceWalk_of_summable.md) · theorem · `DirectedPolymer.ae_polymerExpectation_sub_referenceWalk_of_summable` · [map](DirectedPolymer.ae_polymerExpectation_sub_referenceWalk_of_summable.md)
- [Theorem 17.35 · Almost sure Brownian limit of infinite-volume polymer laws under a polynomial L¹ rate for Wₙ](../results/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md) · theorem · `DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_rate` · [map](DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md)
- [Theorem 17.31 · Vanishing expected supremum of the error in polymer expectations under weak disorder for bounded functions asymptotically insensitive in mean to initial increments](../results/DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_mean_sup.md) · theorem · `DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_mean_sup` · [map](DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_mean_sup.md)

## Common internal steps outside the counts

- [Theorem 17.9 · Averaging a weighted path expectation over disorder](../results/DirectedPolymer.integrable_weightedPathExpectation_and_integral.md) · theorem · `DirectedPolymer.integrable_weightedPathExpectation_and_integral` · [map](DirectedPolymer.integrable_weightedPathExpectation_and_integral.md)
- [Theorem 17.13 · Uniform comparison with the reference walk for future increments](../results/DirectedPolymer.polymerExpectation_future_increments_uniform.md) · theorem · `DirectedPolymer.polymerExpectation_future_increments_uniform` · [map](DirectedPolymer.polymerExpectation_future_increments_uniform.md)
- [Theorem 17.14 · Comparison of polymer and random walk expectations for functions insensitive to changes in the initial increments](../results/DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_uniform.md) · theorem · `DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_uniform` · [map](DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_uniform.md)
- [Theorem 17.10 · Monotonicity of the mean absolute change in weighted path expectations](../results/DirectedPolymer.weightedPathExpectation_increment_mono.md) · theorem · `DirectedPolymer.weightedPathExpectation_increment_mono` · [map](DirectedPolymer.weightedPathExpectation_increment_mono.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
