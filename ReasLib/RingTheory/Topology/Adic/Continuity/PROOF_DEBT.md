# Continuity for adic topologies: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `RingHom.continuous_of_open_ideal_le_ker` | Gives the topology-level kernel criterion independently of adic hypotheses. |
| `RingHom.pow_le_ker_of_continuous_to_discrete_quotient` | Converts continuity into an ideal-power bound when the target is discrete. |
| `RingHom.AdicContinuous` | Defines the topology-independent algebraic core as existence of a source power mapping into the target ideal. |
| `RingHom.AdicContinuous.of` | Constructs the predicate from an explicit exponent and containment. |
| `RingHom.AdicContinuous.exists_pow_map_le` | Eliminates the existential without exposing the later noncomputable chosen exponent. |
| `RingHom.AdicContinuous.of_map_le` | Covers the common exponent-one case directly. |
| `RingHom.AdicContinuous.mono` | Records contravariance in the source ideal and covariance in the target ideal. |
| `RingHom.AdicContinuous.id` | Supplies the identity law. |
| `RingHom.AdicContinuous.comp` | Supplies the composition law needed by completion and functoriality APIs. |
| `RingHom.AdicContinuous.iff_forall_pow` | Upgrades one target-ideal containment to the cofinal family of all target powers. |
| `RingHom.AdicContinuous.iff_continuous` | Identifies the algebraic predicate with continuity after installing the two canonical adic topologies locally. |
| `RingHom.AdicContinuous.of_continuous` | Provides the topology-to-algebra direction without an iff rewrite. |
| `RingHom.AdicContinuous.continuous` | Provides the algebra-to-topology direction without an iff rewrite. |
| `RingHom.AdicContinuous.exponent` | Selects a noncomputable exponent only when downstream power arithmetic genuinely needs a stable numeral. |
| `RingHom.AdicContinuous.exponent_spec` | Ties the selected exponent back to its containment proof. |
| `RingHom.AdicContinuous.map_pow_le_pow` | Gives the multiplicative bound for multiples of the selected exponent. |
| `RingHom.AdicContinuous.continuous_iff_exists_pos` | Matches Lemma 15.36.2 with a positive exponent, excluding the vacuous zeroth power from the source-facing form. |
| `RingHom.continuous_adic_iff_exists_pow_map_le` | Offers an unbundled root-namespace bridge for callers that begin with continuity. |
| `Ideal.adicTopology_mono` | Records monotonicity of adic topologies directly in the lattice of topology structures. |

`AdicContinuous` does not require ambient topology instances. The topology
bridges install `I.adicTopology` and `J.adicTopology` with local `letI` bindings,
so callers cannot accidentally supply incoherent ambient topologies.

`AdicContinuous.exponent` is explicit `noncomputable` data obtained from the
proof argument `h`; it depends on classical choice but not on `sorryAx`. Clients
that do not need a stable choice should use `exists_pow_map_le` instead.

## Exact proof-unit manifest

The following seventeen declarations in
`ReasLib/RingTheory/Topology/Adic/Continuity.lean` have bodies exactly
`:= sorry`:

1. `RingHom.continuous_of_open_ideal_le_ker`
2. `RingHom.pow_le_ker_of_continuous_to_discrete_quotient`
3. `RingHom.AdicContinuous.of`
4. `RingHom.AdicContinuous.exists_pow_map_le`
5. `RingHom.AdicContinuous.of_map_le`
6. `RingHom.AdicContinuous.mono`
7. `RingHom.AdicContinuous.id`
8. `RingHom.AdicContinuous.comp`
9. `RingHom.AdicContinuous.iff_forall_pow`
10. `RingHom.AdicContinuous.iff_continuous`
11. `RingHom.AdicContinuous.of_continuous`
12. `RingHom.AdicContinuous.continuous`
13. `RingHom.AdicContinuous.exponent_spec`
14. `RingHom.AdicContinuous.map_pow_le_pow`
15. `RingHom.AdicContinuous.continuous_iff_exists_pos`
16. `RingHom.continuous_adic_iff_exists_pow_map_le`
17. `Ideal.adicTopology_mono`
