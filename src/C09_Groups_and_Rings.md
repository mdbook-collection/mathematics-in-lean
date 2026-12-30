# Groups and Rings {#groups_and_ring}

We saw in [proving identities in algebraic structures](C02_Basics.md#proving_identities_in_algebraic_structures) how to reason about operations in groups and rings. Later, in [section algebraic structures](C07_Structures.md#section_algebraic_structures), we saw how to define abstract algebraic structures, such as group structures, as well as concrete instances such as the ring structure on the Gaussian integers. [Chapter hierarchies](C08_Hierarchies.md#hierarchies) explained how hierarchies of abstract structures are handled in Mathlib.

In this chapter we work with groups and rings in more detail. We won't be able to cover every aspect of the treatment of these topics in Mathlib, especially since Mathlib is constantly growing. But we will provide entry points to the library and show how the essential concepts are used. There is some overlap with the discussion of [Chapter hierarchies](C08_Hierarchies.md#hierarchies), but here we will focus on how to use Mathlib instead of the design decisions behind the way the topics are treated. So making sense of some of the examples may require reviewing the background from [Chapter hierarchies](C08_Hierarchies.md#hierarchies).

{{#include C09_Groups_and_Rings/_S01_Groups.md}}

{{#include C09_Groups_and_Rings/_S02_Rings.md}}
