# Proof debt: injective modules

## API design

| Declaration | API reason |
|---|---|
| `Module.injective_iff_exact_preadditiveYonedaObj` | This module-level specialization connects Mathlib's `Module.Injective R J` predicate to the generic categorical represented-Hom criterion. It lives in the `Module` namespace and keeps `R` and `J` explicit, since the module carrier alone does not determine a unique scalar ring. |
| `CategoryTheory.ModuleCat.injective_iff_idealQuotient_ext_one` | The direct iff is the ergonomic Baer/Ext interface: ideal quotients are the minimal test objects, and `Subsingleton` states vanishing without choosing a distinguished equality proof. |
| `CategoryTheory.ModuleCat.injective_idealQuotient_ext_tfae` | The TFAE packages categorical injectivity, ideal-quotient Ext vanishing, and module-theoretic Baer injectivity for clients that need to move among all three views. |

All three declarations are proposition-valued. They do not choose an extension, injective envelope,
Baer lift, or representative of an Ext class, and they use the canonical global `HasExt` instance
for `ModuleCat`.

## Proof-unit manifest

| Declaration | File | Intended proof unit |
|---|---|---|
| `Module.injective_iff_exact_preadditiveYonedaObj` | `ReasLib/Algebra/Category/ModuleCat/Injective/Characterizations.lean` | Combine the generic categorical theorem with `Module.injective_iff_injective_object`. |
| `CategoryTheory.ModuleCat.injective_iff_idealQuotient_ext_one` | `ReasLib/Algebra/Category/ModuleCat/Injective/Ext.lean` | Specialize the categorical Ext-one criterion to the quotients `R ⧸ I` and compare it with Baer's criterion. |
| `CategoryTheory.ModuleCat.injective_idealQuotient_ext_tfae` | `ReasLib/Algebra/Category/ModuleCat/Injective/Ext.lean` | Package the direct iff together with `Module.Baer.iff_injective` as a three-way equivalence. |
