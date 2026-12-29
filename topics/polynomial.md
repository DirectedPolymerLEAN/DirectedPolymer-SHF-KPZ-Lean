# Polynomial chaos and the polymer expansion

Expand a square-integrable function in products of independent centered variables. For the polymer, read the coefficients as probabilities of visiting specified sites.

[Compare with the literature](../comparisons.html#topic-18) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Read in a browser](polynomial.html)

## Expansions and orthogonality

[Definition 18.4 · Monomial indexed by a finite set](../results/DirectedPolymer.chaosMonomial.md) · [JSON](../results/DirectedPolymer.chaosMonomial.json)

```lean
import DirectedPolymer.PolynomialChaos.ChaosMonomial
#check DirectedPolymer.chaosMonomial
```

[Definition 18.1 · Polynomial chaos in mean square](../results/DirectedPolymer.HasPolynomialChaos.md) · [JSON](../results/DirectedPolymer.HasPolynomialChaos.json)

```lean
import DirectedPolymer.PolynomialChaos.HasPolynomialChaos
#check DirectedPolymer.HasPolynomialChaos
```

[Theorem 18.5 · Orthogonality of monomials on different sets](../results/DirectedPolymer.integral_chaosMonomial_mul.md) · [JSON](../results/DirectedPolymer.integral_chaosMonomial_mul.json)

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC1_1
#check DirectedPolymer.integral_chaosMonomial_mul
```

[Theorem 18.6 · Weighted square-summability criterion for polynomial chaos](../results/DirectedPolymer.exists_hasPolynomialChaos_iff.md) · [JSON](../results/DirectedPolymer.exists_hasPolynomialChaos_iff.json)

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC1_2
#check DirectedPolymer.exists_hasPolynomialChaos_iff
```

[Theorem 18.7 · Mean and second moment from the coefficients](../results/DirectedPolymer.HasPolynomialChaos.moments.md) · [JSON](../results/DirectedPolymer.HasPolynomialChaos.moments.json)

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC1_3
#check DirectedPolymer.HasPolynomialChaos.moments
```

[Theorem 18.8 · Covariance for two fields coupled at each site](../results/DirectedPolymer.HasPolynomialChaos.integral_mul.md) · [JSON](../results/DirectedPolymer.HasPolynomialChaos.integral_mul.json)

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC1_4
#check DirectedPolymer.HasPolynomialChaos.integral_mul
```

[Theorem 18.9 · Uniqueness of coefficients for monomials with positive second moment](../results/DirectedPolymer.HasPolynomialChaos.ae_eq_iff.md) · [JSON](../results/DirectedPolymer.HasPolynomialChaos.ae_eq_iff.json)

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC1_5
#check DirectedPolymer.HasPolynomialChaos.ae_eq_iff
```

[Theorem 18.10 · Approximation by finite sets of coordinates](../results/DirectedPolymer.HasPolynomialChaos.tendsto_powerset.md) · [JSON](../results/DirectedPolymer.HasPolynomialChaos.tendsto_powerset.json)

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC1_6
#check DirectedPolymer.HasPolynomialChaos.tendsto_powerset
```

## Projection and resampling

[Theorem 18.11 · Projection onto a family of monomials](../results/DirectedPolymer.HasPolynomialChaos.restrict.md) · [JSON](../results/DirectedPolymer.HasPolynomialChaos.restrict.json)

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC2_1
#check DirectedPolymer.HasPolynomialChaos.restrict
```

[Theorem 18.12 · Conditional expectation given selected coordinates](../results/DirectedPolymer.HasPolynomialChaos.condExp.md) · [JSON](../results/DirectedPolymer.HasPolynomialChaos.condExp.json)

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC2_2
#check DirectedPolymer.HasPolynomialChaos.condExp
```

[Theorem 18.13 · Decomposition into homogeneous components](../results/DirectedPolymer.HasPolynomialChaos.exists_homogeneous.md) · [JSON](../results/DirectedPolymer.HasPolynomialChaos.exists_homogeneous.json)

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC2_3
#check DirectedPolymer.HasPolynomialChaos.exists_homogeneous
```

[Theorem 18.14 · Covariance after independent resampling](../results/DirectedPolymer.HasPolynomialChaos.resample.md) · [JSON](../results/DirectedPolymer.HasPolynomialChaos.resample.json)

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC2_4
#check DirectedPolymer.HasPolynomialChaos.resample
```

## Products indexed by sets

[Theorem 18.15 · Expansion of weighted sums of products](../results/DirectedPolymer.hasPolynomialChaos_sum_prod_one_add.md) · [JSON](../results/DirectedPolymer.hasPolynomialChaos_sum_prod_one_add.json)

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC3_1
#check DirectedPolymer.hasPolynomialChaos_sum_prod_one_add
```

[Theorem 18.16 · Weighted intersection identity for inclusion coefficients](../results/DirectedPolymer.sum_inclusion_mul_eq_sum_inter.md) · [JSON](../results/DirectedPolymer.sum_inclusion_mul_eq_sum_inter.json)

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC3_2
#check DirectedPolymer.sum_inclusion_mul_eq_sum_inter
```

[Theorem 18.17 · Expansion for a random set of bounded size](../results/DirectedPolymer.randomSet_partitionFunction_chaos.md) · [JSON](../results/DirectedPolymer.randomSet_partitionFunction_chaos.json)

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC3_3
#check DirectedPolymer.randomSet_partitionFunction_chaos
```

## Arrival sites and polymer coefficients

[Definition 18.18 · Arrival times and sites of a path](../results/DirectedPolymer.pathArrivalSites.md) · [JSON](../results/DirectedPolymer.pathArrivalSites.json)

```lean
import DirectedPolymer.PolymerChaos.PathArrivalSites
#check DirectedPolymer.pathArrivalSites
```

[Definition 18.19 · Weighted sum over paths with prescribed arrivals](../results/DirectedPolymer.referenceWalkVisitWeight.md) · [JSON](../results/DirectedPolymer.referenceWalkVisitWeight.json)

```lean
import DirectedPolymer.PolymerChaos.ReferenceWalkVisitWeight
#check DirectedPolymer.referenceWalkVisitWeight
```

[Theorem 18.20 · Support and bound for a visit coefficient](../results/DirectedPolymer.referenceWalkVisitWeight_support_and_bound.md) · [JSON](../results/DirectedPolymer.referenceWalkVisitWeight_support_and_bound.json)

```lean
import DirectedPolymer.Frozen.PolymerChaos.PC4_1
#check DirectedPolymer.referenceWalkVisitWeight_support_and_bound
```

[Theorem 18.21 · Visit coefficients from transition probabilities and the expected value of an endpoint function](../results/DirectedPolymer.referenceWalkVisitWeight_eq_prod_transition.md) · [JSON](../results/DirectedPolymer.referenceWalkVisitWeight_eq_prod_transition.json)

```lean
import DirectedPolymer.Frozen.PolymerChaos.PC4_2
#check DirectedPolymer.referenceWalkVisitWeight_eq_prod_transition
```

[Theorem 18.22 · Independence and moments of centered site weights](../results/DirectedPolymer.normalizedDisorderWeight_sub_one_independent_moments.md) · [JSON](../results/DirectedPolymer.normalizedDisorderWeight_sub_one_independent_moments.json)

```lean
import DirectedPolymer.Frozen.PolymerChaos.PC4_3
#check DirectedPolymer.normalizedDisorderWeight_sub_one_independent_moments
```

[Theorem 18.2 · Polynomial chaos expansion of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.json)

```lean
import DirectedPolymer.Frozen.PolymerChaos.PC4_4
#check DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos
```

[Theorem 18.3 · Second moment at a fixed degree of the polymer expansion](../results/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.json)

```lean
import DirectedPolymer.Frozen.PolymerChaos.PC6_3
#check DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment
```

## Related results from other topics

Each entry keeps its original number. Follow a title to read the assumptions and the full statement.

### Site weights in the polynomial expansion

- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · Paths and partition functions
- [Definition 4.7 · Variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeightVariance.md) · Second moments and convergence
- [Theorem 15.4 · Mixed centered moments at different inverse temperatures](../results/DirectedPolymer.normalizedDisorderWeight_mixed_centered_moment.md) · Site weights, Gaussian disorder and concentration

### Second moments via path meetings

- [Theorem 4.10 · Second moment from the collision count](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment.md) · Second moments and convergence
- [Theorem 13.13 · Renewal representation of the second moment](../results/DirectedPolymer.normalizedPointToPlane_second_moments_eq_renewal_sums.md) · Spatial covariance and meetings of two paths

### Further reading

- [Theorem 13.1 · Mixed second moment for unequal durations](../results/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md) · Spatial covariance and meetings of two paths
