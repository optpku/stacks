# Proof Debt: Flat Derived Modules in One Degree

| API | Design reason |
|---|---|
| `flatInDegree_isClosedUnderIsomorphisms` | Registers the canonical isomorphism invariance required by `ObjectProperty`. |
| `hasTorAmplitudeLE_iff_isLE` | Identifies upper Tor-amplitude with the ordinary upper t-structure bound in a module category. |
| `hasTorAmplitudeIn_self_iff_isFlatInDegree` | Identifies a zero-width Tor-amplitude interval with a flat module placed in one degree. |
| `IsLE.hasTorAmplitudeLE` | Exposes the forward upper-bound implication without repeated iff projection. |
| `HasTorAmplitudeLE.isLE` | Exposes the reverse upper-bound implication without repeated iff projection. |
| `HasTorAmplitudeIn.isFlatInDegree` | Extracts the flat-degree property from zero-width amplitude. |
| `IsFlatInDegree.hasTorAmplitudeIn` | Supplies the zero-width amplitude from the flat-degree property. |

All seven deferred declarations in
`ReasLib/Algebra/Homology/DerivedCategory/TorAmplitude/Flat.lean` are
proposition-valued proofs or an `ObjectProperty` closure law.  The predicate `flatInDegree` itself
is explicit; its existential packaging is the mathematical property and is not a chosen public
module or isomorphism.
