# Content ideals in flat Mittag-Leffler modules: API design and proof debt

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `Module.MittagLeffler.exists_contentIdeal` | 5/5 | Returns existence as a proposition rather than choosing an ideal, matching the noncanonical supporting-submodule argument and keeping data free of choice. | `:= sorry` |
| `Module.MittagLeffler.existsUnique_contentIdeal` | 5/5 | Packages existence with `IsContentIdeal.unique`, which is the convenient interface for clients that need both clauses. | `:= sorry` |

Flatness and `MittagLeffler` remain separate canonical class assumptions: the
latter supplies a least tensor support, while flatness identifies ideal tensor
images with ideal multiples.  No finite-module or Noetherian assumption is
needed.

## Exact proof-unit manifest

Both declarations below are in
`ReasLib/Algebra/Module/ContentIdeal/MittagLeffler.lean` with body exactly
`:= sorry`:

1. `Module.MittagLeffler.exists_contentIdeal`
2. `Module.MittagLeffler.existsUnique_contentIdeal`

The existence proof was complete in the historical Lemma 15.24.4 file;
uniqueness is the new proposition-valued companion obtained from
`IsContentIdeal.unique`.
