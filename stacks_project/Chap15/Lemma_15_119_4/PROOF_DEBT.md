# API Rationale: Lemma 15.119.4

| Recalled API | Design reason |
|---|---|
| `Module.Determinant.SubmoduleTower.commutes` | The determinant isomorphisms for a nested submodule tower form a canonical commuting diagram. |
| `Submodule.Tower.quotientInclusion` | The inclusion between successive quotient terms is bundled map data for the associated short exact sequence. |
| `Submodule.Tower.quotientProjection` | The complementary quotient projection is named separately to make exactness and compositions explicit. |
| `Submodule.Tower.exact_quotientInclusion_quotientProjection` | Exactness is the structural fact connecting the two maps and driving the determinant tensor isomorphism. |
| `Module.Determinant.SubmoduleTower.leftIso` | The left parenthesization of determinant factors is a named isomorphism in the comparison diagram. |
| `Module.Determinant.SubmoduleTower.rightIso` | The right parenthesization is separated because associativity transport is not definitionally invisible. |
| `Module.Determinant.SubmoduleTower.totalIso` | The total module determinant comparison supplies the outer edge of the tower diagram. |
| `Module.Determinant.SubmoduleTower.quotientIso` | The quotient determinant comparison supplies the remaining edge. |
| `Module.Determinant.SubmoduleTower.commutes_apply` | The pointwise form removes categorical coercion overhead in concrete exterior-power calculations. |

All maps and isomorphisms are named because tensor associativity and quotient coercions are not
definitionally equal.  The final commutativity theorem is basis-free and depends only on the
canonical submodule tower.
