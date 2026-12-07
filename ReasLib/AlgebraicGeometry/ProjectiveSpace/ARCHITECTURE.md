# Projective space support

| File | Scope | Main API |
| --- | --- | --- |
| `Basic.lean` | Standard `Proj` model over an affine base, including its structure morphism and global sections | `ProjectiveSpace.{grading, scheme, degreeZeroC, degreeZeroRingEquiv, degreeZeroSpecIso, toSpec, globalSectionsComparison, toAffineOpen}` and the ordinary theorem `globalSectionsComparison.isIso`; `toAffineOpen` takes a bundled `S.affineOpens`, so no separate affine proof is threaded through downstream statements. `toAffineOpen_of_isAffineOpen` is only the unbundled compatibility bridge. No inverse is selected by typeclass search while that proof is deferred. Properness is intentionally not imported here. |
| `Over.lean` | Slice-category packaging of the standard projective-space morphism over an affine base | `ProjectiveSpace.{schemeOver, schemeOver_left, schemeOver_hom}`; the bundled object is an explicit `Over` datum and its two projections are the source-facing readouts. |
| `Proper.lean` | Properness of the standard affine-base projective-space structure morphism | `ProjectiveSpace.toSpec_isProper` is the sole properness owner; valuative-criterion consequences use the shared `UniversallyClosed.valuativeCriterion` API rather than a projective-space wrapper. |
| `Coordinate.lean` | Standard coordinate affine charts and localizations | `ProjectiveSpace.{coordinateBasicOpen, coordinateAway, affineChartHom}` and `ProjectiveSpace.CoordinateChart.{dehomogenization, ringEquiv, ringComparison, isoWith, comparisonWith, iso, comparison}` |
| `Line.lean` | Standard projective line, its two charts, distinguished sections and points, and infinitude of its point type over a field | `ProjectiveLine.{toSpec_isSeparated, chartXIso, chartXComparison, chartYIso, chartYComparison, zeroSection, infinitySection, oneSection, zeroPoint, infinityPoint, onePoint, infinite}`; global sections are inherited from the dimension-independent `ProjectiveSpace.globalSectionsComparison` owner. |
| `Line/Chart.lean` | Lightweight owners for the two standard chart rings, ratio coordinates, and actual section-ring identifications | `ProjectiveLine.XChart`/`YChart.{ring, coordinate, sectionsIso, sectionsComparison}`; comparisons are direct `Proj.awayToSection` maps, while `sectionsIso` supplies the inverse data. |
| `Line/Overlap.lean` | Common basic open of the two standard charts and its inverse coordinates | `ProjectiveLine.overlap`, `overlap_eq_chart_inf`, and `Overlap.{sectionsIso, sectionsComparison, xChartCoordinate, yChartCoordinate}`; the comparison is the direct `Proj.awayToSection` owner. |
| `Line/AwayOne.lean` | The affine complement `D₊(Y - X)`, its homogeneous-localization and affine-line section presentations, and its relation to the standard points | `ProjectiveLine.{awayOne, awayOneAffine, awayOne_eq_compl_onePoint}` and `AwayOne.{dehomogenization, ringEquiv, ringComparison, ringSectionsIso, sectionsIso, coordinateSection, affineLineComparison, iso}`; `ringSectionsComparison` is the direct `Proj.awayToSection` map. |
| `Line/AwayOne/Restriction.lean` | Generic indexed chart-part owner for the product basic opens, with source-facing X/Y bridges and chart restriction maps | `AwayOne.Part.{polynomial, polynomial_mem_grading_two, partOpen, partOpen_eq, ring, sectionsIso, sectionsComparison, fromAwayOneAlgHom, fromAwayOne, restrict, fromChartAlgHom, fromChart, restrictChart, fromAwayOne_sectionsComparison, fromChart_sectionsComparison}`, `AwayOne.{xPart, yPart, restrictX, restrictY}`, `AwayOne.XPart`/`YPart.{ring, sectionsIso, fromAwayOneAlgHom, fromAwayOne}` together with `fromXChartAlgHom`/`fromYChartAlgHom`, and `XChart`/`YChart.restrictAwayOne` |
| `Line/Gluing.lean` | Canonical gluing presentation attached to the indexed standard two-chart cover and its actual overlap restriction maps | `ProjectiveLine.{standardOpens, standardCover, glueData, fromGlued, gluedIso, restrictedCoordinates_mul}` and `XChart`/`YChart.{toOverlap, sectionsRestriction}` |
| `Line/Immersion.lean` | Morphism-theoretic consequences of the projective line's nonaffineness | `ProjectiveLine.no_immersion_to_affine` |
| `GradedPieces.lean` | Integer-indexed homogeneous polynomial pieces used by Chapter 30 projective-space cohomology | `ProjectiveSpace.gradedPiece` transparently specializes `DirectSum.Decomposition.natToIntGrading`; `ProjectiveSpace.{topCohomologyDual, mul_mem_gradedPiece, mulMap, topMulMap, mulDual}` provide the geometric dual and multiplication API. The canonical names are namespaced under `ProjectiveSpace`. |
| `Relative.lean` | Abstract relative projective-space model over an arbitrary scheme | `ProjectiveSpaceOver`, `ProjectiveSpaceOver.standardModule`, the explicit `ProjectiveSpaceOver.isProjectiveBundle` witness field, `ProjectiveSpaceOver.tautologicalSheaf`, and `ProjectiveSpaceOver.tautologicalSheaf_isInvertible`. The tautological module uses the structure's stored projective-bundle witness through the explicit chosen-representation bridge, while `standardModule` is the transparent `SheafOfModules.freeFin (n + 1)` specialization. The structure carries source tag `01NF`; the standard-module/projective-bundle presentation carries `01OE`. |

Chapter statements should use these owners directly. Whole-space module cohomology and induced
maps are owned separately by `RingedSpace.moduleCohomology` and
`RingedSpace.moduleCohomologyMap`.

The degree-zero constant embedding uses Mathlib's canonical homogeneity theorem for constants,
and the two directions of its ring equivalence are explicit data. Its inverse and
ring-homomorphism laws are separate proposition-valued statements, so the data owner can be
reused without embedding proof scripts in its construction.

Coordinate-chart APIs follow the same direction discipline. Substitution and dehomogenization are
explicit ring homomorphisms, `CoordinateChart.ringEquiv` packages those maps, and
`CoordinateChart.isoWith`/`iso` transport that explicit equivalence through `Spec`. Their inverse
and structure-map laws remain proposition-valued proof debt. `ringComparison`,
`comparisonWith`, and `comparison` are transparent directional readouts of those concrete
equivalences and isomorphisms, so their `IsIso` instances come from the standard categorical
API rather than separate proof units. No map is selected from an unfinished existence or
invertibility theorem. The projective-line zero, infinity, and one sections are
explicit composites through these chart isomorphisms, and the corresponding field-valued points
are their images of the canonical closed point. Predicates and `∃!` theorems are characterization
views of these data, not substitutes for them.

The ring-level reindexing parameter in `dehomogenizeAt`, `coordinateRatio`, `affineChartHom`, and
`CoordinateChart.ringEquiv`/`ringComparison` lives in a universe independent of the coefficient
ring. Only `isoWith` and `comparisonWith` specialize the index type to the scheme universe, where
both sides must be objects of the same scheme category.

The `AwayOne` leaf's non-coordinate affine chart `D₊(Y - X)` follows the same pattern. Its
dehomogenization sends `X` to `s`, `Y` to `s + 1`, and is descended explicitly through
`Localization.awayLift`.
`AwayOne.ringEquiv` packages this map with substitution by `X / (Y - X)`, while `AwayOne.iso`
transports that equivalence through the canonical `Proj` basic-open and affine-space
identifications. `AwayOne.ringComparison` and `affineLineComparison` are transparent inverse/hom
readouts of these concrete owners and inherit invertibility from them. `ringSectionsIso` retains
the raw homogeneous-localization source needed by restriction/naturality laws, while `sectionsIso`
composes it with the polynomial-coordinate equivalence for source-facing affine calculations.
The `AwayOne/Restriction` leaf has an indexed `AwayOne.Part` owner for the common product-basic-open,
its intersection formula, homogeneous-localization, section-isomorphism, and restriction-from-`D₊(Y-X)`
data. Its indexed sections-comparison law is the proof owner; the X/Y names are thin source-facing
bridges, while their chart-specific coordinate presentations and relations remain separate for readable
source formulas. The localization maps are owned as algebra homomorphisms over the degree-zero
homogeneous coordinate ring; the ring-hom names are transparent views, including in the fixed X/Y
namespaces. The leaf states coordinate relations before transporting them to actual sheaf
restrictions. Both overlap section maps are forward maps of explicit
`Proj.basicOpenIsoAway`-based isomorphisms; their comparison morphisms use the direct
`Proj.awayToSection` owner. The map
`globalSectionsComparison` names pullback along the structure morphism. Its invertibility is an
ordinary theorem endpoint; it is not registered as an `IsIso` instance while the proof is deferred,
so downstream code cannot select an inverse from unfinished proof data.

The gluing leaf does not create a second projective-line model. It applies Mathlib's canonical
`OpenCover.gluedCover` to the two standard opens of the existing `Proj` model. The comparison map,
chart maps, homogeneous-localization restriction maps, and sheaf restriction maps are explicit;
invertibility and transition compatibility remain proposition-valued laws.

The immersion obstruction is kept in a leaf module so importing the core projective-line data does
not also import the general immersion API.
