# Proof debt: G-rings and permanence

## API design

| Declaration | API reason |
|---|---|
| `IsGRing` | A G-ring is a canonical property of a commutative ring, so it is a `Prop` class extending `IsNoetherianRing`.  Its single field exposes the primewise completion-map condition directly to typeclass consumers. |
| `isGRing_iff_forall_regular_localization_completion` | This unbundled criterion lets callers construct or eliminate `IsGRing R` while keeping Noetherianity as the ambient canonical instance. |
| `IsGRing.AdicCompletion.regularMap` | For a fixed G-ring and ideal the regularity fact is canonical, so it is a global named instance rather than an explicit proof argument. |
| `IsGRing.completeLocal` | Complete Noetherian local rings canonically satisfy `IsGRing`; an instance lets later permanence theorems use this classification without rebuilding it. |
| `IsGRing.of_essFiniteType` | The source algebra cannot be recovered from the target type, so the base `R` is explicit and the result is a theorem rather than a global instance. |
| `IsGRing.of_finiteType` | This is the common finite-type specialization of `of_essFiniteType`; it prevents consumers from repeatedly installing the implication from finite type to essentially finite type. |
| `IsGRing.field` | Being a G-ring is canonical for every field and has no hidden base choice, so an instance is appropriate. |
| `IsGRing.dedekindOfFractionRingCharZero` | The fraction-field characteristic assumption is the exact arithmetic input for the reusable Dedekind-domain case; the conclusion is again canonical and therefore an instance. |
| `IsGRing.AdicCompletion.exists_not_isGRing` | The source asserts genuine existence of a counterexample, not a canonical ring.  Keeping the witnesses existential avoids exporting arbitrary selected data. |

The base class and all permanence results stay in the intrinsic `IsGRing` namespace.  Formal-fiber
characterizations live in `FormalFiber/GRing` so importing the definition does not pull the larger
geometric-regularity stack into every consumer.

## Proof-unit manifest

| Declaration | File | Intended proof unit |
|---|---|---|
| `isGRing_iff_forall_regular_localization_completion` | `ReasLib/RingTheory/Regular/GRing.lean` | Package and unpack the sole G-ring field, using the ambient Noetherian instance. |
| `IsGRing.AdicCompletion.regularMap` | `ReasLib/RingTheory/Regular/GRing.lean` | Reduce an arbitrary adic completion map to the primewise completion condition. |
| `IsGRing.completeLocal` | `ReasLib/RingTheory/Regular/GRing/CompleteLocal.lean` | Identify each completed localization of a complete local ring and prove the resulting map regular. |
| `IsGRing.of_essFiniteType` | `ReasLib/RingTheory/Regular/GRing/EssentialFiniteness.lean` | Apply permanence of regular completion maps under essentially finite type extension. |
| `IsGRing.of_finiteType` | `ReasLib/RingTheory/Regular/GRing/EssentialFiniteness.lean` | Specialize `of_essFiniteType` via the canonical finite-type implication. |
| `IsGRing.field` | `ReasLib/RingTheory/Regular/GRing/Field.lean` | Reduce the only localization and completion of a field to an isomorphism. |
| `IsGRing.dedekindOfFractionRingCharZero` | `ReasLib/RingTheory/Regular/GRing/Dedekind.lean` | Use the characteristic-zero regularity of completed height-one localizations. |
| `IsGRing.AdicCompletion.exists_not_isGRing` | `ReasLib/RingTheory/Regular/GRing/AdicCompletion.lean` | Formalize the counterexample cited by Remark 15.50.11. |

