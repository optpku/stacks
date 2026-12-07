# Cech-derived-completion proof debt

The `091V` owner keeps the extended Cech object, its projection, the internal-Hom functor, and
its unit as explicit data.  None of those declarations is defined by `sorry`. Their axiom audits
may inherit `sorryAx` from proposition-valued laws and comparison gates in existing canonical
owners; no carrier, map, or isomorphism is selected through a local `sorry`.

The following theorem bodies are exactly `:= sorry`.

1. `DerivedCategory.CechCompletion.obj_isDerivedComplete`
2. `DerivedCategory.CechCompletion.unit_bijective`
