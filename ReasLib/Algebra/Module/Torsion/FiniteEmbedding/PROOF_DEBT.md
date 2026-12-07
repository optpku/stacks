# Finite torsion-free embeddings: API design and proof debt

## API design reason

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `Module.IsTorsionFree.iff_exists_injective_fin_fun` | 5/5 | The owner uses the canonical finite free model `Fin n -> R`, eliminating an existential target module and its instance package.  The rank and embedding remain under `Exists` because neither is canonical. | `:= sorry` |

`[Module.Finite R M]` is the precise finiteness input needed to clear finitely many denominators;
finite presentation, Noetherianity, and freeness of `M` are not required.  Injectivity is bundled
with the selected map as an explicit proposition.  Independent universes for `R` and `M` avoid a
chapter-only restriction without changing the finite free target.

## Exact proof-unit manifest

`Module.IsTorsionFree.iff_exists_injective_fin_fun` is declared in
`ReasLib/Algebra/Module/Torsion/FiniteEmbedding.lean` with body exactly `:= sorry`.  Choose a basis
after fraction-field localization and clear denominators in the forward direction; pull
torsion-freeness back along the injection for the reverse direction.  The theorem is
proposition-valued and defines no chosen embedding.
