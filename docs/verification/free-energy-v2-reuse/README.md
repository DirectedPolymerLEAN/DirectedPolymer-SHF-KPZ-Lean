# Source of the concentration argument

The mathematical argument follows Liu and Watbled (2009). The [library’s source notes](../../SOURCES.md) distinguish the estimate used here and the local extensions. The earlier Lean implementation is the [concentration file in Google DeepMind’s formal-papers](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Probability/StatisticalMechanics/DirectedPolymer/Concentration.lean). Keep the [upstream licence](LICENSE.upstream.Apache-2.0.txt) with these adaptations.

The file headers of [Layer](../../../DirectedPolymer/LogPartitionFunctionConcentration/Proofs/Layer.lean) and [Product](../../../DirectedPolymer/LogPartitionFunctionConcentration/Proofs/Product.lean) record the changes. They include the separation into modules, changes to namespaces and helper visibility, and further work on the interval of admissible parameters.
