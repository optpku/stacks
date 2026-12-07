# Target hyper-Ext spectral sequences

This leaf owns the target-filtered hyper-Ext interfaces used by Stacks tags `0G1Y`, `0AVH`,
and `0AVI`.  It keeps the spectral sequence and filtered complex existential until a downstream
application explicitly needs a concrete realization.  All structures here are `Prop`-valued;
there is no theorem-selected spectral-sequence datum in the public API.

## API design

| API | Role | Reuse | Why this interface exists |
| --- | --- | --- | --- |
| `Target.Truncation.IsSpectralSequence` | canonical predicate | 5/5 | Packages the unrenumbered truncation model once, extending the generic realization predicate instead of duplicating its abutment fields.  The page-one formula and the two boundedness consequences are the target-specific additions. |
| `Target.Truncation.existsSpectralSequence` | existential constructor | 5/5 | Exposes the canonical truncation construction without selecting non-`Prop` data globally.  It only assumes Grothendieck abelianness at the point where the construction needs it. |
| `Target.Cohomology.IsSpectralSequence` | renumbering predicate | 5/5 | Records exactly the original truncation sequence and the canonical page/bidegree renumbering.  Page-two and convergence facts remain derived APIs, so their formulas cannot drift from the renumbering owner. |
| `Target.Cohomology.IsSpectralSequence.realizesViaRenumbering` | abutment bridge | 5/5 | Combines the inherited Ext realization with the renumbering relation.  Downstream users can retain both indices without reopening the truncation package. |
| `Target.Cohomology.IsSpectralSequence.bounded` | boundedness view | 5/5 | States boundedness directly for the displayed `E_2` sequence under the mathematically minimal `D^-`/`D^+` hypotheses. |
| `Target.Cohomology.IsSpectralSequence.convergesViaRenumbering` | indexed convergence core | 5/5 | This is the strongest convergence view: it retains the original sequence and its renumbering, which is needed when transporting page maps or filtrations. |
| `Target.Cohomology.IsSpectralSequence.convergesAfterRenumbering` | ergonomic convergence view | 4/5 | Projects the indexed convergence core to the renumbered sequence alone.  Textbook consumers normally mention only the displayed `E_2` sequence. |
| `Target.Cohomology.IsSpectralSequence.pageTwo` | textbook page bridge | 5/5 | Gives the stable formula `E_2^{i,j} = Ext^i(M,H^j(K))`; it is derived from renumbering rather than stored as another structure field. |
| `Target.Cohomology.existsSpectralSequence` | representation-independent existence | 5/5 | This is the canonical owner consumed by 15.68.0.1.  It exposes the filtered model, original sequence, and renumbered sequence existentially, avoiding arbitrary global choices. |
| `Target.Stupid.IsSpectralSequence` | termwise target predicate | 5/5 | Separates the stupid-filtration `E_1` presentation from the truncation presentation while sharing the generic Ext realization owner.  Its boundedness input is a concrete lower bound on the chosen cochain representative. |
| `Target.Stupid.existsSpectralSequence` | termwise existential constructor | 5/5 | This is the canonical owner consumed by 15.68.0.2.  It leaves boundedness as a later hypothesis because the underlying stupid filtration exists for every cochain complex. |

`IsBoundedAbove M` and `IsBoundedBelow K` are explicit propositions rather than instances:
different bounds are proof inputs to a convergence result, not canonical ambient structure.  The
Grothendieck hypothesis is an instance because it is structural category data used uniformly by
the existence construction.

## Proof-unit manifest

All theorem bodies below are statement-stage `:= sorry`.  The three structures contain only
`Prop` fields and have no local theorem-selected data, but their field types refer to the
upstream filtered/spectral-sequence owner and therefore inherit that owner's current
`sorryAx` dependency.

| Declaration | File | Kind |
| --- | --- | --- |
| `CategoryTheory.DerivedCategory.Ext.Target.Truncation.existsSpectralSequence` | `ReasLib/CategoryTheory/DerivedCategory/Ext/SpectralSequence/Target.lean` | existential theorem |
| `CategoryTheory.DerivedCategory.Ext.Target.Cohomology.IsSpectralSequence.realizesViaRenumbering` | `ReasLib/CategoryTheory/DerivedCategory/Ext/SpectralSequence/Target.lean` | proposition bridge |
| `CategoryTheory.DerivedCategory.Ext.Target.Cohomology.IsSpectralSequence.bounded` | `ReasLib/CategoryTheory/DerivedCategory/Ext/SpectralSequence/Target.lean` | proposition bridge |
| `CategoryTheory.DerivedCategory.Ext.Target.Cohomology.IsSpectralSequence.convergesViaRenumbering` | `ReasLib/CategoryTheory/DerivedCategory/Ext/SpectralSequence/Target.lean` | proposition bridge |
| `CategoryTheory.DerivedCategory.Ext.Target.Cohomology.IsSpectralSequence.convergesAfterRenumbering` | `ReasLib/CategoryTheory/DerivedCategory/Ext/SpectralSequence/Target.lean` | proposition bridge |
| `CategoryTheory.DerivedCategory.Ext.Target.Cohomology.IsSpectralSequence.pageTwo` | `ReasLib/CategoryTheory/DerivedCategory/Ext/SpectralSequence/Target.lean` | nonempty-isomorphism proposition |
| `CategoryTheory.DerivedCategory.Ext.Target.Cohomology.existsSpectralSequence` | `ReasLib/CategoryTheory/DerivedCategory/Ext/SpectralSequence/Target.lean` | existential theorem |
| `CategoryTheory.DerivedCategory.Ext.Target.Stupid.existsSpectralSequence` | `ReasLib/CategoryTheory/DerivedCategory/Ext/SpectralSequence/Target.lean` | existential theorem |

Current axiom audit: all three predicates and all theorems report `sorryAx`.  For the predicates
this dependency is inherited from the imported generic realization and spectral-sequence
interfaces; it is not introduced by a local data field or constructor body.  The theorems add
the explicit statement-stage proof debt listed above.  Every existence conclusion remains a
proposition, so no theorem-chosen filtered complex or spectral sequence is placed in a reusable
data definition.
