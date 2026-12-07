# Proof debt: injective objects in abelian categories

## API design

| Declaration | API reason |
|---|---|
| `CategoryTheory.injective_iff_exact_preadditiveYonedaObj` | Represented contravariant Hom exactness is the category-generic characterization; it belongs above `ModuleCat` and takes the tested object explicitly. |
| `CategoryTheory.injective_iff_shortExact_isSplitMono` | The short-exact splitting view is independent of Ext infrastructure and useful when a client already has a concrete short complex. |
| `CategoryTheory.injective_iff_ext_one_eq_zero` | The elementwise zero formulation matches source statements and avoids requiring callers to convert manually from Mathlib's `Subsingleton` criterion. |
| `CategoryTheory.injective_tfae` | The TFAE packages represented-Hom exactness, short-exact splitting, and Ext-one vanishing without declaring any one presentation to be definitional. |

All declarations are proposition-valued and use the ambient canonical `HasExt` instance where
needed. No extension representative, splitting morphism, or injective presentation is selected.

## Proof-unit manifest

| Declaration family | File | Intended proof unit |
|---|---|---|
| `injective_iff_exact_preadditiveYonedaObj`, `injective_iff_shortExact_isSplitMono` | `ReasLib/CategoryTheory/Abelian/Injective/Characterizations.lean` | Compare categorical injectivity with exact represented Hom and splitting of short exact sequences. |
| `injective_iff_ext_one_eq_zero`, `injective_tfae` | `ReasLib/CategoryTheory/Abelian/Injective/Ext.lean` | Convert Mathlib's Ext-one subsingleton criterion to pointwise zero and combine all characterizations. |
