# Proof debt: J-ring owners

## API design

| Declaration | API reason |
|---|---|
| `IsJ0Ring` | Makes `J-0` a canonical ring property and extends `IsNoetherianRing`, so downstream theorems can recover Noetherianity by typeclass search.  Its field stores exactly the source condition: a nonempty open subset of the regular locus. |
| `IsJ0Ring.exists_nonempty_open_subset_regularLocus` | Exposes the defining witness as a projection instead of asking consumers to unfold the class. |
| `isJ0Ring_iff_exists_nonempty_open_subset_regularLocus` | Provides an explicit-Prop view for source statements and rewrites while keeping the class as the root owner. |
| `IsJ0Ring.of_isRegularRing` | Records the canonical implication from a nontrivial regular ring; `Nontrivial R` is necessary for the required nonempty open set. |
| `IsJ0Ring.exists_regularLocalization` | Packages the operational domain consequence used in generic-point arguments: a nonzero principal localization is regular.  The element remains existential because the mathematics asserts existence, not a canonical choice. |
| `IsJ1Ring` | Makes openness of the regular locus a canonical Noetherian ring property. |
| `IsJ1Ring.regularLocus_isOpen` | Gives direct access to the defining topological fact without unfolding the class. |
| `isJ1Ring_iff_regularLocus_isOpen` | Supplies the source-facing explicit characterization while avoiding a redundant alias for the class. |
| `IsJ2Ring` | Owns the universe-polymorphic condition that every finite type algebra is `J-1`, together with Noetherianity of the base. |
| `IsJ2Ring.isJ1Ring_of_finiteType` | Exposes the defining finite-type consequence.  It is deliberately not a global instance: the target algebra does not determine the hidden base ring or universe. |
| `isJ2Ring_iff_forall_finiteType_isJ1` | Gives an explicit quantified characterization for rewriting and source recall. |

All class fields are proposition-valued.  The classes and their projections are deterministic
logical owners and do not select rings, open sets, or localizations as public data.  Open-set and
localization witnesses occur only inside proposition-valued existence statements.

## Proof-unit manifest

| Declaration | File | Intended proof unit |
|---|---|---|
| `isJ0Ring_iff_exists_nonempty_open_subset_regularLocus` | `ReasLib/RingTheory/Regular/JRing.lean` | Unpack and rebuild the `IsJ0Ring` class under the explicit Noetherian hypothesis. |
| `IsJ0Ring.of_isRegularRing` | `ReasLib/RingTheory/Regular/JRing.lean` | Use that the whole spectrum of a nontrivial regular ring is a nonempty open subset of its regular locus. |
| `IsJ0Ring.exists_regularLocalization` | `ReasLib/RingTheory/Regular/JRing.lean` | Refine the nonempty regular open subset to a nonempty basic open and extract its nonzero generator. |
| `isJ1Ring_iff_regularLocus_isOpen` | `ReasLib/RingTheory/Regular/JRing.lean` | Unpack and rebuild the `IsJ1Ring` class. |
| `isJ2Ring_iff_forall_finiteType_isJ1` | `ReasLib/RingTheory/Regular/JRing.lean` | Unpack and rebuild the universe-indexed `IsJ2Ring` class. |

