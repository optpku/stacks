# Projective Spectrum Support

This directory owns reusable infrastructure for `Proj` of a graded ring.  Chapter files should
import the smallest leaf that owns the operation they use; they should not recreate a map domain,
twist presentation, or tensor-product base-change map.

## Import layers

| Leaf | Owner surface | Typical consumers |
| --- | --- | --- |
| `StandardOpenCover.lean` | `Proj.StandardOpenCoverOf`, standard-open cover data with an index universe independent of the graded ring, its canonical `Finite` instance, and family/specification projections | affine charts, finite-cover arguments |
| `GradedSections.lean` | Direct-sum carrier for a truncated family of twist global sections | `Proj.truncatedTwistGlobalSections` |
| `Twist/Regularity.lean` | Cohomological regularity relative to chosen integral twists | `ProjTwistPresentation.IsMRegular` |
| `Map/Basic.lean` | `PositiveHomogeneous`, `projMapDomain`, basic-open map and cover API | any graded `Proj` map |
| `Twist/Presentation.lean` | `ProjTwistPresentation`, `actualTwist`, `tensorTwist`, and pullback/restriction helpers | integral twists and sheaf cohomology |
| `Twist/Coherent.lean` | coherence closure of `ProjTwistPresentation.tensorTwist` | coherent twists on locally Noetherian projective spectra |
| `Map/Twist.lean` | `ProjMap`, `projMap`, `theta` and compatibility specifications | maps that transport chosen twists |
| `Map/Composition.lean` | composition of `ProjMap` domains, maps, and twist comparisons | functoriality and naturality |
| `Map/OpenImmersion.lean` | standard-open immersion criteria | open-map specializations |
| `Map/ClosedImmersion.lean` | eventual-surjectivity closed-immersion criteria | quotient and finite-generation arguments |
| `Map/TensorProductBaseChange.lean` | tensor-product grading, graded map, full-domain transport, pullback square, and twist comparison | field/ring base change |

`Map.lean` is only an aggregation import.  It owns no additional declarations.

## API policy

The canonical map domain is `projMapDomain psi`; a full-domain specialization should expose the
equality to `⊤` and use the named inclusion/composition lemmas.  A chosen twist is represented by
`ProjTwistPresentation`, rather than by a projective-bundle witness or a hidden `Classical.choose`.
Comparison maps should expose their computation/specification and composition/naturality laws in
the leaf that owns them.  `ProjTwistPresentation` owns both the coherent actual-twist family and
the induced tensor twist; chapter-specific names may be bridges, but must not become competing
data owners.
