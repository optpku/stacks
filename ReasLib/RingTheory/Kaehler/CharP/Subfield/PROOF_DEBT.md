# Proof debt: prime-field Kähler maps through subfields

The linear map is explicit `KaehlerDifferential.map` data.  The scalar tower is constructed
definitionally from the canonical `ZMod` maps; no carrier or map is selected by `sorry`.

## API design

| Declaration | API reason |
|---|---|
| `KaehlerDifferential.CharP.SubfieldMap.tower` | Names the canonical `ZMod p -> k -> K` scalar tower because Mathlib deliberately does not install these `ZMod` algebra structures globally.  Keeping the tower in this owner removes repeated instance pins without exporting a competing global instance. |
| `KaehlerDifferential.CharP.SubfieldMap.map` | Owns the canonical linear map `Omega[K/ZMod p] -> Omega[K/k]` as explicit data.  The subfield is the only mathematical input, while the deliberately local algebra structures remain encapsulated in its type. |
| `KaehlerDifferential.CharP.SubfieldMap.map_D` | Exposes the computation rule needed by consumers, so they can reason about universal differentials without unfolding the local scalar-tower plumbing. |

The assumptions are the minimum needed to identify the prime field (`Fact p.Prime`, `CharP K p`)
and to form the Kähler modules.  No finiteness, p-basis, or directed-family hypothesis belongs in
this map-level owner.

## Proof-unit manifest

| Declaration | File | Intended proof unit |
|---|---|---|
| `KaehlerDifferential.CharP.SubfieldMap.map_D` | `ReasLib/RingTheory/Kaehler/CharP/Subfield.lean` | Unfold the concrete map and use `KaehlerDifferential.map_D`. |

`SubfieldMap.map` is the canonical Mathlib construction and contains no hidden choice or deferred
proof axiom; `tower` and `map` are deterministic data, and only the proposition-valued computation
law remains pending.
