# Chapter 08 architecture

Chapter 08 is a source-facing recall layer.  Its Lean files preserve the Stacks Project labels and
the mathematical role of each entry, but they do not own a second hierarchy of definitions.  The
reusable declarations live in `ReasLib/CategoryTheory`, where they can be imported without
depending on a chapter file.

## Why the chapter files are recall blocks

Most entries in this chapter describe structures that recur well beyond the original exposition:
descent data, stacks, local equivalences, gerbes, inherited topologies, and pullback or
stackification constructions.  A numbered chapter definition is therefore represented by a
`#check` block (and, where useful, a small bridge statement) pointing to the neutral owner.  This
keeps the source label discoverable while making accidental textbook-specific aliases impossible.
The file-local import is intentionally the narrowest ReasLib leaf that supplies the checked API.

## Owner layers

| Chapter role | Reusable owner | Design reason |
| --- | --- | --- |
| Morphism and isomorphism presheaves | `Pseudofunctor.presheafHom`, `Pseudofunctor.isomSubpresheaf` | The construction is a property of a fiber pseudofunctor, not of a chosen site presentation. |
| Descent data and overlaps | [`Sites/Descent/ARCHITECTURE.md`](../../ReasLib/CategoryTheory/Sites/Descent/ARCHITECTURE.md), [`IndexedFunctor/ARCHITECTURE.md`](../../ReasLib/CategoryTheory/Sites/Descent/IndexedFunctor/ARCHITECTURE.md), `DescentDatum`, `SemiRepresentableFamily.Over.OverlapPresentation` | Canonical descent data is choice-free; indexed-functor transport reuses Mathlib's datum and only adds object/map transport and comparison layers. Overlap presentations are thin source-facing companions, with family-local pullback assumptions weaker than global `HasPullbacks`. |
| Stack conditions | `IsStack.OnSite`, `IsStack.InGroupoids`, `IsStack.InSetoids`, `IsStack.InSets`, [`InGroupoidsOver`](../../ReasLib/CategoryTheory/Fibered/Stack/InGroupoidsOver/ARCHITECTURE.md), [`InSetoidsOver`](../../ReasLib/CategoryTheory/Fibered/Stack/InSetoidsOver/ARCHITECTURE.md), [`InSetsOver`](../../ReasLib/CategoryTheory/Fibered/Stack/InSetsOver/ARCHITECTURE.md) | Stackness, fibre shape, and bundled full subcategories are separate layers. Concrete carrier/map data stays neutral; each specialization adds only its fibre-shape proof and projection/readout API. |
| Local equivalences and gerbes | `CartesianBasedFunctor.*`, [`Gerbe/ARCHITECTURE.md`](../../ReasLib/CategoryTheory/Fibered/Gerbe/ARCHITECTURE.md) | The heterogeneous owner avoids artificial common-universe assumptions; fixed-universe and stack views are bridges. Gerbe local conditions are fields of the canonical fiber-class predicate, not a source-shaped conjunction. |
| Inertia | [`Inertia/ARCHITECTURE.md`](../../ReasLib/CategoryTheory/Fibered/Inertia/ARCHITECTURE.md), [`Functoriality/ARCHITECTURE.md`](../../ReasLib/CategoryTheory/Fibered/Inertia/Functoriality/ARCHITECTURE.md), `BasedCategory.Inertia`, `FiberedCategoryOver.Inertia` | Inertia is built once at the based pseudo-comma layer; maps, relative comparisons, and strong transformations package that owner instead of defining new inertia objects. Cartesian, groupoid, setoid, and stack APIs are property-selected refinements with focused action/computation leaves. |
| Inherited topology | [`InheritedTopology/ARCHITECTURE.md`](../../ReasLib/CategoryTheory/Fibered/InheritedTopology/ARCHITECTURE.md), `Precoverage.stronglyCartesianTopology`, `Functor.inheritedTopology` | The arbitrary-precoverage construction is primary; Grothendieck-topology specializations only add genuine site facts and do not reintroduce global pullback assumptions. |
| Grothendieck topology versus covering families | `GrothendieckTopology` remains the sieve-level owner; `Precoverage.stronglyCartesianLift` and `stronglyCartesianTopology` are the generated-family layer | Wikipedia and nLab formulate a topology by covering sieves with pullback stability and local character, while covering families are a presentation. ReasLib keeps the precoverage input explicit and only closes it to a topology at the boundary, so a family-level theorem is not mistaken for a sieve-level definition. |
| Sheaves and categories of elements | `CategoryOfElements.isSheaf_iff_stackInSets`, `StackOver.Sets.sheafEquivalence`, `StackOver.Sets.ofSheaf` | The set-valued gluing baseline is the ordinary sheaf condition. The category-of-elements construction is canonical data and the stack-in-sets proof is a property bridge; no second “representable stack” carrier is introduced. |
| Pullback and two-fibre products | `FiberedCategoryOver.pullback`, `BasedCategory.PseudoPullback`, [`PseudoPullback/ARCHITECTURE.md`](../../ReasLib/CategoryTheory/Bicategory/Limits/PseudoPullback/ARCHITECTURE.md), [`Stack/Pullback/ARCHITECTURE.md`](../../ReasLib/CategoryTheory/Fibered/Stack/Pullback/ARCHITECTURE.md), [`Stack/TwoFibreProduct/ARCHITECTURE.md`](../../ReasLib/CategoryTheory/Fibered/Stack/TwoFibreProduct/ARCHITECTURE.md) | The data and its projection comparisons are useful independently of stack or groupoid hypotheses. Projection equivalences are owned at the generic bilimit layer; stack files add only closure, full-subbicategory lifts, and focused readouts. |
| Categorical-pullback cleavage | `Limits.CategoricalPullback.Cleavage.lift`, `Functor.Cleavage.ofRight`, `Limits.CategoricalPullback.Left.isFibered` | The explicit selected lift is retained below the property instance so fiber and coherence consumers use the same choice. |
| Stackification and inverse image | `IsStackification`, `Functor.IsFibered.Stackification.Presentation`, `Functor.IsFibered.InGroupoids.Stackification.Presentation`, `StackOver.InverseImage`, [`Stack/ARCHITECTURE.md`](../../ReasLib/CategoryTheory/Fibered/Stack/ARCHITECTURE.md), [`Stackification/ARCHITECTURE.md`](../../ReasLib/CategoryTheory/Fibered/Stack/Stackification/ARCHITECTURE.md), [`InverseImage/ARCHITECTURE.md`](../../ReasLib/CategoryTheory/Fibered/Stack/InverseImage/ARCHITECTURE.md) | Local equivalence, target stackness, and explicit projection choices are exposed as separate obligations; the neutral `Presentation` and its groupoid refinement package actual witnesses without hiding their comparisons. Global Hom choices are added only at the coherent pseudofunctor layer. |
| Abelian gerbe bands | `Functor.IsFibered.InGroupoids.Band.Comparison`, `Band.Choice`, `IsGerbe.bandChoice`, [`Gerbe/ARCHITECTURE.md`](../../ReasLib/CategoryTheory/Fibered/Gerbe/ARCHITECTURE.md) | The 8.11.8 owner is deliberately the abelian global-sheaf case. General nonabelian bands require outer local group-sheaf descent and are a separate future owner, not a duplicate wrapper here. |
| Representable and slice stacks | [`Representable/ARCHITECTURE.md`](../../ReasLib/CategoryTheory/Fibered/Representable/ARCHITECTURE.md), [`Stack/Slice/ARCHITECTURE.md`](../../ReasLib/CategoryTheory/Fibered/Stack/Slice/ARCHITECTURE.md), `StackOver.Localization` | The slice projection and represented presheaf are canonical data; sheaf proofs, strict-slice presentations, and localization comparisons are explicit companions rather than duplicate stack owners. |
| Site/topos comparison | [`Sites/Topos/ARCHITECTURE.md`](../../ReasLib/CategoryTheory/Sites/Topos/ARCHITECTURE.md) | A canonical comparison map, its `IsIso` fact, and a proof-carrying `ComparisonIso` are separate reuse routes; no wrapper is introduced only to mirror the textbook name. |

## Statement review policy

Every checked owner is reviewed against four questions:

1. Does the statement reuse an existing Mathlib/ReasLib notion instead of re-encoding the same
   predicate?
2. Are assumptions attached at the mathematically smallest layer (for example, fibredness on a
   cartesian owner, stackness only on a stack owner, and no spurious pullback instance)?
3. Are choices and computational data explicit, while only propositional laws remain proof debt?
4. Can a downstream consumer import one focused ReasLib leaf and use the object, its projections,
   and its comparison/specification lemmas without unfolding a chapter wrapper?

The answers are recorded in the architecture notes beside the relevant ReasLib owners.  In
particular, `ARCHITECTURE.md` files under `Fibered/Stack`, `Fibered/Gerbe`, `InheritedTopology`,
`Pushforward`, `Inertia`, `Cleavage`, `BasedCategory`, `Sites/Descent`, `Sites/Topos`, and
`Sites/Family` document why a boundary is intentional.

## Cross-source mathematical-wiki audit

The owner choices were checked not only against the Stacks Project but also against independent
natural-language formulations on nLab, Wikipedia, and the Encyclopedia of Mathematics.  The
result is a coverage map, not a request to copy any source's packaging literally:

| Cross-source mathematical meaning | ReasLib owner and reuse status | Boundary kept explicit |
| --- | --- | --- |
| A stack is a category-valued sheaf: fibredness plus effective descent, with the Hom part sheaf-like (Stacks 026F; Wikipedia Stack/Prestack) | `IsStack.OnSite` delegates descent to Mathlib's pseudofunctor stack predicate; `iff_stack`, `toPrestack`, and `IsPrestack.OnSite.sheafHom` expose the decomposition directly | Fibre-shape refinements (`InGroupoids`, `InSetoids`, `InSets`) remain properties, not duplicate carriers |
| Stackification is both completion by descent data and reflection into stacks (Stacks 02ZN/0435; Wikipedia Prestack; nLab stackification) | `IsStackification.homSheafification` and local essential image expose the local criterion; `lift`, `liftIsoUnique`, and `precomp_isEquivalence` expose the universal property | `Presentation` and `LiftChoice` are explicit noncanonical data boundaries; no incoherent global stackification functor is fabricated |
| Inertia parametrizes `(x, α)` with `α` an automorphism, and arrows intertwine the automorphisms (Wikipedia Inertia stack; nLab free-loop viewpoint) | Neutral `CategoryTheory.Inertia` and `RelativeInertia` own the carrier, intertwining equation, functoriality, and kernel specialization | Diagonal self-intersection and stack-level inertia are comparison/specialization layers, not new carriers |
| A gerbe is a stack in groupoids that is locally nonempty and locally connected; equivalently its sheaf of components is terminal (Stacks 06NZ; nLab Gerbe; Wikipedia Gerbe) | `IsGerbe` uses the choice-independent fibre-class presheaf owner; `locallyInhabited`, `locallyIsomorphic`, and `iff_coverwise` expose the traditional formulation | Local existence and connectedness stay independently reusable; no global object is assumed |
| An abelian `A`-gerbe has functorial identifications of `A` with local automorphism sheaves (Stacks 0CJY; nLab gerbe-as-stack) | `Band.Comparison`, `Band.Choice`, and `IsGerbe.bandChoice` cover the global abelian sheaf and its conjugation-compatible local comparisons | A general nonabelian band needs outer local group-sheaf data and descent coherence; it is intentionally not claimed here |
| Inverse image of sheaves is left Kan extension followed by sheafification and is the left-exact left adjoint in a geometric morphism (nLab inverse image; Mathlib sheaf pullback) | `IsMorphismOfSites.toMorphismOfTopoiIn` reuses Mathlib's sheaf pullback; `StackOver.InverseImage` lifts the same pattern to stackification of the localized pushforward | The sheaf-level canonical functor and the stack-level chosen target are not conflated |
| A morphism of sites is often representably flat and cover-preserving, while nLab's most general definition uses covering-flatness | `IsMorphismOfSites` intentionally owns the stronger continuous plus representably-flat convention; `iff_coverPreserving`, `coverPreserving`, and `of_coverPreserving` provide the fine-grained Mathlib coverage bridges | Covering-flatness has no current Mathlib/ReasLib owner and is strictly weaker in general, so the class is documented rather than unsafely generalized |
| Pointwise inverse-image equivalences do not by themselves supply pseudofunctor coherence (Stacks 04WS) | `PseudofunctorChoice` stores object/Hom choices; `CoherentPseudofunctorChoice` separately stores identity and composition comparisons | No global coherence is inferred from unrelated pointwise choices |

Primary chapter references remain [Stacks 02ZN](https://stacks.math.columbia.edu/tag/02ZN),
[0435](https://stacks.math.columbia.edu/tag/0435),
[026F](https://stacks.math.columbia.edu/tag/026F),
[04WJ](https://stacks.math.columbia.edu/tag/04WJ), and
[04WS](https://stacks.math.columbia.edu/tag/04WS).  Independent cross-checks are
[nLab: morphism of sites](https://ncatlab.org/nlab/show/morphism%2Bof%2Bsites),
[nLab: gerbe](https://ncatlab.org/nlab/show/gerbe),
[nLab: inverse image](https://ncatlab.org/nlab/show/inverse%2Bimage),
[nLab: stackification](https://ncatlab.org/nlab/show/stackification),
[Wikipedia: Stack](https://en.wikipedia.org/wiki/Stack_%28mathematics%29),
[Prestack](https://en.wikipedia.org/wiki/Prestack),
[Gerbe](https://en.wikipedia.org/wiki/Gerbe), and
[Inertia stack](https://en.wikipedia.org/wiki/Inertia_stack).  The
[Encyclopedia of Mathematics sheaf entry](https://encyclopediaofmath.org/wiki/Sheaf) supplies the
set-valued gluing baseline generalized by the stack API.  These links validate semantics; the Lean
owners remain the canonical interface.

## Naming and imports

Namespaces describe the mathematical role (`CartesianBasedFunctor`, `StackOver`, `DescentDatum`)
so declarations do not need chapter-number prefixes.  Lowercase dotted names own data and their
computations; uppercase names are reserved for structures, predicates, and induced categories.
Chapter files import ReasLib only in the direction

```text
Mathlib -> ReasLib -> Chap08
```

and never the reverse.  The `stacks` attribute is attached to ReasLib-owned declarations and to
the chapter recall when the declaration represents a source entry.  For canonical Mathlib
declarations, the chapter uses command-level `@[stacks TAG] #check` metadata because imported
docstrings are immutable in the current toolchain; the ReasLib bridge and computation declarations
still carry the semantic tag.  It may also identify the small owner chain that makes the result
usable, such as a selected lift and its computation lemmas; in that case it is a cross-reference
association, not permission to reproduce the chapter wording as another public declaration.
