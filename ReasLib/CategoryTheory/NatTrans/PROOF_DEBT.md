# Proof debt: natural transformations as arrow and image functors

## API design

| Declaration family | API reason |
|---|---|
| `NatTrans.arrowFunctor` | A natural transformation already contains a functorial family of arrows; this generic owner prevents injective and projective constructions from each defining their own arrow functor. |
| `arrowFunctor.obj.hom`, `map.left`, `map.right`, `comp.left`, `comp.right` | The component and projection formulas hide the arrow-category packaging and make the derived functor usable by rewriting. |
| `NatTrans.imageFunctor`, `imageFunctor.obj`, `imageFunctor.map` | Componentwise categorical images form derived functor data whenever the category has images and image maps; object/map formulas expose the canonical choices. |
| `NatTrans.factorThruImage`, `factorThruImage.naturality`, `factorThruImage.app` | The source-to-image factorization is explicit canonical data, with naturality isolated as its proof field. |
| `NatTrans.image.ι`, `image.ι.naturality`, `image.ι.app` | The image-to-target inclusion is the symmetric explicit natural transformation. |
| `factorThruImage_comp_ι` | The factorization equation closes the public image API without asking clients to unfold either natural transformation. |

All functors and natural transformations are built from explicit components supplied by the input
transformation and the category's canonical image API. Reported `sorryAx` can only enter through
functor laws, naturality, or equality proofs; no image object or factor map is chosen independently
of the ambient `HasImages`/`HasImageMaps` owners.

## Proof-unit manifest

| Declaration family | File | Intended proof unit |
|---|---|---|
| `arrowFunctor` laws and its five formulas | `ReasLib/CategoryTheory/NatTrans/Arrow.lean` | Verify the component naturality squares and compute arrow projections. |
| `imageFunctor.obj`, `imageFunctor.map` | `ReasLib/CategoryTheory/NatTrans/Arrow.lean` | Unfold composition with the canonical image functor. |
| `factorThruImage.naturality`, `factorThruImage.app` | `ReasLib/CategoryTheory/NatTrans/Arrow.lean` | Apply the universal image-factorization square componentwise. |
| `image.ι.naturality`, `image.ι.app`, `factorThruImage_comp_ι` | `ReasLib/CategoryTheory/NatTrans/Arrow.lean` | Verify naturality of image inclusions and reconstruct the original transformation. |
