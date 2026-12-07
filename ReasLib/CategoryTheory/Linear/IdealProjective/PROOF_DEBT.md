# Proof Debt: Ideal-Projective Objects

`idealProjective` is a transparent `ObjectProperty`; its `#print axioms` audit is clean.  The
factorisation midpoint remains explicit in `ObjectProperty.Factorisation`.  This directory adds
only proposition-valued detection and transport theorems.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `IdealProjective/Basic` | pointwise characterization, monotonicity, projective-object inclusion | Unfold the object property, restrict an ideal element along inclusion, and factor scalar endomorphisms through the object itself. |
| `IdealProjective/Ext` | positive-degree annihilation and the `Ext¹` converse | Rewrite source scalar multiplication as precomposition, kill positive Ext from projective midpoints, and use a projective presentation plus the extension-class lifting criterion for the converse. |
| `IdealProjective/ShortExact` | `idealProjective_X₁` | Apply the quotient's `Ext¹` annihilator condition to the short exact sequence's extension class, then use the symmetric lifting criterion to factor scalar endomorphisms of the kernel through the projective middle term. |

## API design

| API | Design reason |
| --- | --- |
| `CategoryTheory.idealProjective` | Abstract `ObjectProperty` for scalar endomorphisms factoring through projective objects; module ideals are a specialization. |
| `idealProjective_iff` | Explicit pointwise formulation over ideal elements. |
| `idealProjective_mono` | Restricts scalars along an ideal inclusion without changing factorisations. |
| `idealProjective_of_projective` | Uses the object itself as projective midpoint. |
| `idealProjective.le_annihilator_ext` | Forward annihilation in every positive Ext degree. |
| `idealProjective.le_annihilator_ext_one` | Degree-one convenience specialization. |
| `idealProjective.of_ext_one_annihilator` | Converse reconstruction, isolated behind `EnoughProjectives`. |
| `idealProjective.iff_ext_one_annihilator` | Symmetric atomic recognition theorem. |
| `ShortExact.idealProjective_X₁` | Generic syzygy transport in any linear abelian category; module ideal inclusions are downstream consequences. |

`idealProjective` is transparent and contains no selected data.  All other entries are
proposition-valued statement-stage proof units.
