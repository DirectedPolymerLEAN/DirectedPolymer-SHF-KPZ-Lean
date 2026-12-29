# Theorem 1.17 · Finiteness of the point-to-point partition function for finitely supported steps — dependency map

[Interactive map](DirectedPolymer.pointToPointPartitionFunction_ne_top_of_finite_support.html) · [Dependency data](DirectedPolymer.pointToPointPartitionFunction_ne_top_of_finite_support.json) · [Theorem 1.17 · Finiteness of the point-to-point partition function for finitely supported steps](../results/DirectedPolymer.pointToPointPartitionFunction_ne_top_of_finite_support.md)

## Using the theorem

```lean
import DirectedPolymer.FiniteVolume
#check DirectedPolymer.pointToPointPartitionFunction_ne_top_of_finite_support
```

One import loads the prerequisites. A Gibbs factor uses a real field. The two finiteness results require a step distribution of finite support, without any integrability assumption on the environment.

For any finitely supported step distribution, the partition function with any fixed endpoint is finite. It can be zero.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Finiteness of the point-to-point partition function for finitely supported steps” uses “Summing path masses instead of endpoints”.

“Summing path masses instead of endpoints” uses “Partition function with a free endpoint”.

## All indexed dependencies (9)

### Named in the type

- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

### Additional ingredients in the proof

- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
