# Lemma 15.55.2 integration

This chapter recalls the existing extension-class/Ext-one classification and exact-sequence owners;
it introduces no local data or proof debt. The tagged `recall ExtensionClass.toExtAddHom` names the
canonical forward additive map; the checked companion APIs have the following separate roles.

| Recalled API | Design reason |
|---|---|
| `ExtensionClass.toExt_bijective` | Bijectivity is a Prop theorem separate from `toExtAddHom`, so the library proves classification without selecting an inverse or a representative extension as data. |
| `ExtensionClass.toExt_pullback` | The pullback formula owns contravariance in the first Ext variable and avoids unfolding representative-level short exact sequences. |
| `ExtensionClass.toExt_pushout` | The pushout formula independently owns covariance in the second Ext variable, keeping the two endpoint actions explicit and discoverable. |
| `contravariantSequence_exact` | Exactness is a Prop-level contract separated from the sequence construction, allowing proofs to consume it without unfolding the long-exact-sequence data. |
| `contravariantSequence` | The packaged sequence is the reusable data owner for all degrees, rather than a chapter-specific six-term tuple. |
| `mono_precomp_mk₀_of_epi` | The dedicated degree-zero monomorphism exposes the leading `0 -> Hom` part of the contravariant six-term display without forcing consumers to derive it from the full sequence. |
| `covariantSequence_exact` | The symmetric Prop theorem owns exactness in the covariant variable and remains independent of how callers display the first six terms. |
| `covariantSequence` | This is the reusable data owner for the covariant long exact sequence, paired with but not conflated with its exactness proof. |
| `mono_postcomp_mk₀_of_mono` | The degree-zero monomorphism directly represents the leading `0 -> Hom` term in the covariant display and avoids repeated categorical cancellation setup. |
| `addEquiv₀` | Degree-zero Ext is identified with Hom by a canonical additive equivalence shared by both sequence families, so no chapter-local conversion map is needed. |
