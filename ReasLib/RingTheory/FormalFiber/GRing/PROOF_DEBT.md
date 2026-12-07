# Proof debt: formal-fiber criteria for G-rings

## API design

| Declaration | API reason |
|---|---|
| `IsGRing.QuasiFiniteAt.formalFiber` | This is the pointwise transfer primitive.  The four primes and the two `comap` equalities are explicit because they are geometric comparison data, while quasi-finiteness at the target prime is canonical local structure. |
| `IsGRing.QuasiFiniteAt.formalFibers` | This packages the pointwise transfer at one target prime into `HoldsOnFormalFibers`, which is the reusable interface used by P-ring permanence. |
| `IsGRing.iff_isPRing` | It identifies the intrinsic completion-map class with the generic P-ring machine for `geometricallyRegular`, allowing later theorems to reuse property-generic infrastructure. |
| `IsGRing.iff_holdsOnFormalFibers` | The local specialization removes prime-index bookkeeping while retaining exactly the Noetherian local assumptions needed by the source. |
| `IsGRing.iff_forall_primePair` | This is the source-facing global criterion.  It quantifies over `q ≤ p` directly, so consumers can apply it without constructing an intermediate P-ring witness. |
| `IsGRing.of_quasiFinite` | The source G-ring proof is explicit because the base ring is not determined by the target algebra; making it an instance would introduce hidden-base ambiguity. |
| `IsGRing.iff_forall_finiteFree_formalFibers` | Finite-free algebras are the actual test objects in Lemma 15.50.4.  Keeping the target universe independent avoids an artificial same-universe restriction. |
| `FieldExtension.PBasis.mixedPowerSeriesPolynomialRing.formalFiber_fractionRing_isGeometricallyRegular` | The theorem owns the concrete mixed power-series/polynomial computation.  The completion-algebra and right tensor-algebra `letI` bindings are documented definitional pins, not new public instances. |
| `IsCompleteLocalRing.polynomial_formalFiber_isGeometricallyRegular` | This preserves the exact nonzero prime-pair presentation used by Lemma 15.50.9 rather than hiding it behind a stronger whole-ring G-ring conclusion. |
| `IsGRing.localizationAtMaximal_iff_holdsOnFormalFibers` | This fixed-maximal-ideal equivalence is the fine-grained bridge between G-rings and the generic formal-fiber property. |
| `IsGRing.iff_forall_maximal_holdsOnFormalFibers` | This global criterion keeps the geometric formulation for consumers that already reason about formal fibers. |
| `IsGRing.localizationAtMaximal` | The forward direction is named separately because downstream proofs commonly need one localized G-ring. |
| `IsGRing.of_localizationsAtMaximal` | The converse is named separately so callers can assemble a global G-ring without first building an iff term. |
| `IsGRing.iff_forall_localizationAtMaximal` | This packages the two directional APIs into the most ergonomic maximal-local G-ring criterion. |
| `IsHenselizationOf.isGRing` | The source G-ring proof remains explicit because the target does not determine its base.  The same-universe signature follows the current generic P-ring henselization owner. |
| `IsStrictHenselizationOf.isGRing` | The strict-henselization companion is separate because its algebra and residue-field infrastructure differs, while its explicit-source design matches ordinary henselization. |

All statements are `Prop`-valued.  The only local instance binders occur in the mixed
power-series theorem, where comments identify the canonical completion action and the tensor-action
diamond they stabilize.  No chosen basis, inverse, prime, or counterexample data is exported.

## Proof-unit manifest

| Declaration | File | Intended proof unit |
|---|---|---|
| `IsGRing.QuasiFiniteAt.formalFiber` | `ReasLib/RingTheory/FormalFiber/GRing.lean` | Transfer geometric regularity along the quasi-finite residue-field/fiber comparison. |
| `IsGRing.QuasiFiniteAt.formalFibers` | `ReasLib/RingTheory/FormalFiber/GRing.lean` | Apply the pointwise transfer to every prime below the chosen target prime. |
| `IsGRing.iff_isPRing` | `ReasLib/RingTheory/FormalFiber/GRing.lean` | Compare regular completed-local maps with the P-ring formal-fiber criterion. |
| `IsGRing.iff_holdsOnFormalFibers` | `ReasLib/RingTheory/FormalFiber/GRing.lean` | Specialize `iff_isPRing` to a local ring. |
| `IsGRing.iff_forall_primePair` | `ReasLib/RingTheory/FormalFiber/GRing.lean` | Expand the P-ring criterion into the explicit pair-of-primes formulation. |
| `IsGRing.of_quasiFinite` | `ReasLib/RingTheory/FormalFiber/GRing.lean` | Apply quasi-finite permanence of the geometric-regularity P-ring property. |
| `IsGRing.iff_forall_finiteFree_formalFibers` | `ReasLib/RingTheory/FormalFiber/GRing/FiniteFree.lean` | Use finite-free detection for the geometric-regularity P-ring property. |
| `FieldExtension.PBasis.mixedPowerSeriesPolynomialRing.formalFiber_fractionRing_isGeometricallyRegular` | `ReasLib/RingTheory/FormalFiber/GRing/MixedPowerSeriesPolynomial.lean` | Compute the generic formal fiber using the mixed PBasis presentation and prove geometric regularity. |
| `IsCompleteLocalRing.polynomial_formalFiber_isGeometricallyRegular` | `ReasLib/RingTheory/FormalFiber/GRing/CompleteLocalPolynomial.lean` | Make the polynomial ring a G-ring and evaluate its prime-pair formal-fiber criterion. |
| `IsGRing.localizationAtMaximal_iff_holdsOnFormalFibers` | `ReasLib/RingTheory/FormalFiber/GRing/Maximal.lean` | Specialize the local formal-fiber equivalence at one maximal localization. |
| `IsGRing.iff_forall_maximal_holdsOnFormalFibers` | `ReasLib/RingTheory/FormalFiber/GRing/Maximal.lean` | Apply maximal-local detection of the P-ring property. |
| `IsGRing.localizationAtMaximal` | `ReasLib/RingTheory/FormalFiber/GRing/Maximal.lean` | Take the forward direction of maximal-local detection. |
| `IsGRing.of_localizationsAtMaximal` | `ReasLib/RingTheory/FormalFiber/GRing/Maximal.lean` | Assemble the global property from all maximal localizations. |
| `IsGRing.iff_forall_localizationAtMaximal` | `ReasLib/RingTheory/FormalFiber/GRing/Maximal.lean` | Combine the two directional maximal-local APIs. |
| `IsHenselizationOf.isGRing` | `ReasLib/RingTheory/FormalFiber/GRing/Henselization.lean` | Specialize P-ring permanence under henselization to geometric regularity. |
| `IsStrictHenselizationOf.isGRing` | `ReasLib/RingTheory/FormalFiber/GRing/Henselization.lean` | Specialize the strict-henselization P-ring theorem. |

