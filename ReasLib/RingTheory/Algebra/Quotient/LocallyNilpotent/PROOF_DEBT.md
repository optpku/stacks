# Locally nilpotent quotient-surjectivity proof debt

Reuse assessment: `thin_bridge`: the bundled quotient theorem is an existing owner; the only new
public statement is the source-shaped `Ideal.Quotient.mkₐ` bridge, with no new quotient data.

| API | Proof obligation |
| --- | --- |
| `AlgHom.BaseIdeal.surjective_of_quotient_surjective` | Use finite type over a locally nilpotent base ideal to lift surjectivity from the canonical quotient algebra map. |
| `AlgHom.BaseIdeal.surjective_of_quotient_mk_surjective` | Rewrite the raw target quotient projection with `BaseIdeal.quotient_surjective_iff`, then apply the bundled quotient theorem. |

## API design reasons

- `surjective_of_quotient_surjective` is the canonical map-level owner and takes the bundled
  `quotientByBaseIdeal` map; it composes naturally with quotient algebra APIs.
- The `_quotient_mk_` bridge preserves the source-facing `Ideal.Quotient.mkₐ` shape used by
  Chapter 10 and several downstream proofs.  It adds no new data or assumptions.
- `AlgHom.BaseIdeal` owns both the quotient construction and its surjectivity consequences, so
  no chapter-root alias or duplicate quotient map is introduced.
- `I`, `f`, and the finite-type target are explicit only where they determine the quotient map;
  base/source types and algebra structures remain inferable parameters.
