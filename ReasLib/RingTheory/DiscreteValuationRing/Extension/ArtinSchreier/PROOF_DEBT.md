# Proof Debt: Artin--Schreier Ramification

This manifest covers the root classification owner for tag `09F0`.

| Declaration | Remaining proof route | Debt kind |
|---|---|---|
| `DVR.ArtinSchreier.Generator.spec` | Project the root equation and generation fields. | `:= sorry` proposition |
| `DVR.ArtinSchreier.Generator.finiteDimensional` | Use the monic Artin--Schreier equation and the simple-generation equality. | `:= sorry` proposition-valued class |
| `DVR.ArtinSchreier.ResidueCase.spec` | Unfold the existential residue alternative. | `:= sorry` proposition |
| `DVR.ArtinSchreier.classify` | Prove Galoisness, split degree `1`/`p`, and reduce the fundamental ramification identity to the unramified, totally ramified, or inseparable-residue cases. | `:= sorry` proposition |
| `DVR.ArtinSchreier.isGalois` | Project Galoisness from `classify`. | `:= sorry` proposition |
| `DVR.ArtinSchreier.ramificationAlternatives` | Project the four-way alternative from `classify`. | `:= sorry` proposition |
| `DVR.ArtinSchreier.of_mem` | Use the etale monogenic normalization for an integral parameter and eliminate the incompatible classification branches. | `:= sorry` proposition |
| `DVR.ArtinSchreier.totallyRamified` | Use the normalized pole-order calculation and `p ∤ n` to eliminate every non-totally-ramified branch. | `:= sorry` proposition |
| `DVR.ArtinSchreier.residueCase` | Scale the root for `p ∣ n`, reduce in the other three branches, and contradict the residue nonpower assumption. | `:= sorry` proposition |

## Dependency note

The detailed integral-parameter lemmas currently live in the child leaf
`ArtinSchreier.Normalization`, which imports this classification owner.  Filling `of_mem` must not
introduce the reverse import.  Either reproduce the short etale-normalization argument inside the
proof, or first move the common `Generator` data to a lower dependency leaf and then let both
classification and normalization import it.

## Data audit

`Generator` explicitly stores its root; its equation and generation fields are propositions.
`ResidueCase` is a source-faithful proposition whose existential DVR witness is itself a
proposition-valued class, not a carrier or map.  No field, root, ideal, or normalization is chosen
by a public data declaration with `sorry`; the bottom-of-file `#print axioms` commands audit both
owners.
