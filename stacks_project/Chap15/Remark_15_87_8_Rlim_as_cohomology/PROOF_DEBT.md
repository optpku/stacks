# API Rationale: Remark 15.87.8

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedLimit.NaturalNumbersSite.GlobalSections.isoLimit` | Underived natural isomorphism between bottom-site global sections and sequential inverse limit. |
| `CategoryTheory.DerivedLimit.NaturalNumbersSite.Comparison.rightDerived_iso_cohomology` | Functor-level derived comparison specialized to the natural-number site. |
| `CategoryTheory.DerivedLimit.NaturalNumbersSite.Comparison.rightDerived_obj_iso_cohomology` | Objectwise isomorphism companion for direct calculations. |
| `CategoryTheory.Sheaf.globalSectionsExtZeroEquiv` | Degree-zero Ext/global-sections equivalence underlying sheaf cohomology. |
| `CategoryTheory.Sheaf.globalSectionsNatIsoExtZero` | Natural-isomorphism packaging of that degree-zero comparison. |
| `CategoryTheory.Sheaf.rightDerivedGlobalSections_isIsomorphic_functorH` | Generic site-level theorem identifying derived global sections with cohomology. |

The generic sheaf theorem is the root; natural-number-site functor and object views are thin
specializations.  Underived and derived comparisons remain distinct named natural isomorphisms.
