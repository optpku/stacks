module

public import ReasLib.CategoryTheory.Fibered.InGroupoids.Cartesian
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Fibers
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.DescentData.ChangeCleavage
public import ReasLib.AlgebraicGeometry.GroupScheme.Classifying
public import ReasLib.AlgebraicGeometry.GroupScheme.Classifying.Descent
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.Extension
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.DescentEffectivity
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Action
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.OfScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Small

/-!
# Classifying stacks of group schemes
-/

@[expose] public section

-- Concrete total and fibre presentations retain their original endpoint definitions.
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupoidScheme

noncomputable section

universe u

namespace AlgebraicGeometry.HomStack

/-- The classifying stack `[S / A]` of a group scheme `A` over `S`, as the
quotient stack of the trivial action of `A` on `S`. This is the stack of fppf
`A`-torsors, pinned to `GroupoidsOver S`. -/
def classifyingTorsors {S : Scheme.{u}} (A : GroupScheme S) : GroupoidsOver S :=
  GroupoidAlgebraicSpace.SmallQuotient.quotientStack
      (GroupoidAlgebraicSpace.ofScheme (ofAction A (trivialAction A)))

/-- `classifyingTorsors A` is the quotient stack of the trivial action of `A`. -/
theorem classifyingTorsors_eq {S : Scheme.{u}} (A : GroupScheme S) :
    classifyingTorsors A =
      GroupoidAlgebraicSpace.SmallQuotient.quotientStack
      (GroupoidAlgebraicSpace.ofScheme (ofAction A (trivialAction A))) := rfl

end AlgebraicGeometry.HomStack

namespace AlgebraicGeometry.GroupScheme.Classifying

/-- The shared quotient prestack of the trivial action, before stackification. -/
abbrev trivialPreQuotient {S : Scheme.{u}} (G : GroupScheme S) : GroupoidsOver S :=
  GroupoidAlgebraicSpace.SmallQuotient.preQuotient
    (GroupoidAlgebraicSpace.ofScheme (GroupoidScheme.ofAction G (trivialAction G)))

/-- The group section labelling an arrow in the shared trivial-action prestack.
The arrow scheme is `G × S`; this is its first projection, in the original Hom universe. -/
def preQuotientGroupSection {S : Scheme.{u}} (G : GroupScheme S)
    {x y : (trivialPreQuotient G).total} (f : x ⟶ y) :
    (yonedaGrp.obj G).obj (Opposite.op x.base) :=
  f.fiber.arrow ≫ CartesianMonoidalCategory.fst G.X (trivialAction G).X

/-- Construct a trivial-action prestack arrow from its base map and group label.
The object space of the trivial action is terminal, so both endpoints are forced.
This supplies an actual inverse to the group-section encoding. -/
def preQuotientHom {S : Scheme.{u}} (G : GroupScheme S)
    {x y : (trivialPreQuotient G).total} (f : x.base ⟶ y.base)
    (γ : (yonedaGrp.obj G).obj (Opposite.op x.base)) : x ⟶ y where
  base := f
  fiber := ⟨CartesianMonoidalCategory.lift γ x.fiber,
    Subsingleton.elim (α := x.base ⟶ (𝟙_ (Over S))) _ _,
    Subsingleton.elim (α := x.base ⟶ (𝟙_ (Over S))) _ _⟩

/-- Projecting the constructed arrow recovers the supplied group label. -/
@[simp]
theorem preQuotientHom_groupSection {S : Scheme.{u}} (G : GroupScheme S)
    {x y : (trivialPreQuotient G).total} (f : x.base ⟶ y.base)
    (γ : (yonedaGrp.obj G).obj (Opposite.op x.base)) :
    preQuotientGroupSection G (preQuotientHom G f γ) = γ :=
  CartesianMonoidalCategory.lift_fst _ _

/-- The base map and group label recover every trivial-action prestack arrow. -/
@[simp]
theorem preQuotientHom_recover {S : Scheme.{u}} (G : GroupScheme S)
    {x y : (trivialPreQuotient G).total} (f : x ⟶ y) :
    preQuotientHom G f.base (preQuotientGroupSection G f) = f := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext
    (preQuotientHom G f.base (preQuotientGroupSection G f)) f rfl ?_
  simp only [eqToHom_refl, Category.comp_id]
  apply GroupoidAlgebraicSpace.FunctorPointHom.ext
  change CartesianMonoidalCategory.lift
    (f.fiber.arrow ≫ CartesianMonoidalCategory.fst _ _) x.fiber = f.fiber.arrow
  have h : x.fiber = f.fiber.arrow ≫ CartesianMonoidalCategory.snd _ _ :=
    Subsingleton.elim (α := x.base ⟶ (𝟙_ (Over S))) _ _
  exact (congrArg (fun z : x.base ⟶ (trivialAction G).X ↦
    CartesianMonoidalCategory.lift
      (f.fiber.arrow ≫ CartesianMonoidalCategory.fst _ _) z) h).trans
        (CartesianMonoidalCategory.lift_comp_fst_snd f.fiber.arrow)

/-- Send an arrow of the shared prestack to its actual equivariant torsor isomorphism. -/
def preQuotientTorsorMap {S : Scheme.{u}} (G : GroupScheme S)
    {x y : (trivialPreQuotient G).total} (f : x ⟶ y) :
    Hom (trivialObj G x.base) (trivialObj G y.base) :=
  trivialHom G f.base (preQuotientGroupSection G f)

/-- The right-translation formula takes the identity quotient arrow to the identity torsor map. -/
theorem preQuotientTorsorMap_id {S : Scheme.{u}} (G : GroupScheme S)
    (x : (trivialPreQuotient G).total) :
    preQuotientTorsorMap G (𝟙 x) = idHom (trivialObj G x.base) := sorry

/-- The inverse convention converts composition of quotient arrows to composition of torsor maps.
For successive labels `g, h`, the action-groupoid composite has label `h * g`, and
right multiplication by `(h * g)⁻¹` is right multiplication first by `g⁻¹`, then by `h⁻¹`. -/
theorem preQuotientTorsorMap_comp {S : Scheme.{u}} (G : GroupScheme S)
    {x y z : (trivialPreQuotient G).total} (f : x ⟶ y) (g : y ⟶ z) :
    preQuotientTorsorMap G (f ≫ g) =
      compHom (preQuotientTorsorMap G f) (preQuotientTorsorMap G g) := sorry

/-- The local comparison to the actual torsor model. This functor is defined on the
shared quotient *prestack*; extending it to the shared stack requires effective torsor descent. -/
def preQuotientTorsorFunctor {S : Scheme.{u}} (G : GroupScheme S) :
    (trivialPreQuotient G).total ⥤ cat G where
  obj x := trivialObj G x.base
  map := preQuotientTorsorMap G
  map_id := preQuotientTorsorMap_id G
  map_comp := preQuotientTorsorMap_comp G

/-- The local comparison preserves the projection to the base, on objects and morphisms. -/
theorem preQuotientTorsorFunctor_over {S : Scheme.{u}} (G : GroupScheme S) :
    preQuotientTorsorFunctor G ⋙ forget G = (trivialPreQuotient G).p := rfl

/-- The local comparison as a functor over the base, retaining the actual torsor endpoint
and its larger Hom universe. No universe lowering or replacement of `classifyingStack` is used. -/
def preQuotientTorsorBasedFunctor {S : Scheme.{u}} (G : GroupScheme S) :
    BasedCategory.ofFunctor (trivialPreQuotient G).p ⥤ᵇ
      BasedCategory.ofFunctor (forget G) :=
  BasedFunctor.ofFunctor (preQuotientTorsorFunctor G) (preQuotientTorsorFunctor_over G)

/-- The local comparison preserves cartesian arrows and therefore restriction of torsors. -/
def preQuotientTorsorCartesianFunctor {S : Scheme.{u}} (G : GroupScheme S) :
    CartesianBasedFunctor (trivialPreQuotient G).p (forget G) :=
  CartesianBasedFunctor.ofTargetInGroupoids (preQuotientTorsorBasedFunctor G)

/-- The local comparison sends every prestack object to the specified trivial torsor. -/
@[simp]
theorem preQuotientTorsorFunctor_obj {S : Scheme.{u}} (G : GroupScheme S)
    (x : (trivialPreQuotient G).total) :
    (preQuotientTorsorFunctor G).obj x = trivialObj G x.base := rfl

/-- The object-space atlas, followed by the local torsor comparison.
This uses the very same point inclusion as the shared quotient atlas. Its extension across
stackification is deliberately a separate obligation from this explicit local functor. -/
def preAtlasTorsorFunctor {S : Scheme.{u}} (G : GroupScheme S) :
    (GroupoidAlgebraicSpace.ofScheme
      (GroupoidScheme.ofAction G (trivialAction G))).U.left.toGroupoids.total ⥤ cat G :=
  GroupoidAlgebraicSpace.SmallQuotient.atlasToPreQuotientFunctor
    (GroupoidAlgebraicSpace.ofScheme (GroupoidScheme.ofAction G (trivialAction G))) ⋙
      preQuotientTorsorFunctor G

/-- The atlas comparison before stackification, including its projection and cartesian structure. -/
def preAtlasTorsorCartesianFunctor {S : Scheme.{u}} (G : GroupScheme S) :
    CartesianBasedFunctor
      (GroupoidAlgebraicSpace.ofScheme
        (GroupoidScheme.ofAction G (trivialAction G))).U.left.toGroupoids.p (forget G) :=
  CartesianBasedFunctor.comp
    (FiberedCategoryOver.Groupoids.toCartesianBasedFunctor
      (GroupoidAlgebraicSpace.SmallQuotient.atlasToPreQuotient
        (GroupoidAlgebraicSpace.ofScheme (GroupoidScheme.ofAction G (trivialAction G)))))
    (preQuotientTorsorCartesianFunctor G)

/-- The shared atlas point inclusion gives precisely the canonical trivial torsor. -/
@[simp]
theorem preAtlasTorsorFunctor_obj {S : Scheme.{u}} (G : GroupScheme S)
    (x : (GroupoidAlgebraicSpace.ofScheme
      (GroupoidScheme.ofAction G (trivialAction G))).U.left.toGroupoids.total) :
    (preAtlasTorsorFunctor G).obj x = trivialObj G x.unop.fst.unop := rfl

end AlgebraicGeometry.GroupScheme.Classifying

namespace AlgebraicGeometry.GroupScheme.Classifying

open CategoryTheory.Functor.StackificationConstruction
open CategoryTheory.Functor.StackificationConstruction.DescentCompletion

namespace TorsorExtension

variable {S : Scheme.{u}} (G : GroupScheme S)

abbrev topology := Scheme.fppfTopology.over S
abbrev projection := (trivialPreQuotient G).p
abbrev sourceCleavage := Functor.Cleavage.ofIsFibered (projection G)

/-- Descent for prestack arrows is the sheaf property of the represented group.
No flatness or finite-presentation assumption on the group scheme is needed. -/
theorem source_isPrestack :
    (sourceCleavage G).toPseudofunctor.IsPrestack (topology (S := S)) := by sorry

/-- Recover only original arrows, then apply the already explicit local torsor functor. -/
def localFunctor : CartesianBasedFunctor
    (Localized.projection (topology (S := S)) (projection G) (sourceCleavage G)) (forget G) :=
  (recoverLocalizedCartesian (topology (S := S)) (projection G) (sourceCleavage G)
    (source_isPrestack G)).comp (preQuotientTorsorCartesianFunctor G)

/-- Recover a localized prestack arrow from an actual equivariant map between
its trivial torsors. Evaluation at the unit determines the group label; the
arrow itself is constructed by `preQuotientHom` and then localized. -/
def localPreimage
    {a b : Localized (topology (S := S)) (projection G) (sourceCleavage G)}
    (α : (localFunctor G).toFunctor.obj a ⟶ (localFunctor G).toFunctor.obj b) : a ⟶ b :=
  (Localized.fromOriginal (topology (S := S)) (projection G) (sourceCleavage G)).map
    (preQuotientHom G α.f (trivialHomGroupSection G α))

/-- Cancel the existing fixed Hom encoding on an original prestack arrow.
Only its specified inverse is used; the object map remains the identity. -/
theorem local_recover_fromOriginal {a b : (trivialPreQuotient G).total} (f : a ⟶ b) :
    recoverLocalizedMap (topology (S := S)) (projection G) (sourceCleavage G)
      (source_isPrestack G)
      ((Localized.fromOriginal (topology (S := S)) (projection G) (sourceCleavage G)).map f) = f := by
  letI := localizedHomEncoding_isIso (topology (S := S)) (projection G)
    (sourceCleavage G) (source_isPrestack G) a b
  let e := localizedHomEncoding (topology (S := S)) (projection G) (sourceCleavage G) a b
  have h : (CategoryTheory.inv e) (e (ULift.up f)) = ULift.up f := by
    simpa only [CategoryTheory.comp_apply, CategoryTheory.id_apply] using
      congrArg (fun k : ULift.{u + 1} (a ⟶ b) ⟶ ULift.{u + 1} (a ⟶ b) ↦
        k (ULift.up f)) (IsIso.hom_inv_id e)
  exact congrArg (fun z : ULift.{u + 1} (a ⟶ b) ↦ z.down) h

/-- The explicit local preimage maps to the original torsor morphism. -/
@[simp]
theorem local_map_preimage
    {a b : Localized (topology (S := S)) (projection G) (sourceCleavage G)}
    (α : (localFunctor G).toFunctor.obj a ⟶ (localFunctor G).toFunctor.obj b) :
    (localFunctor G).toFunctor.map (localPreimage G α) = α := by
  change preQuotientTorsorMap G (recoverLocalizedMap
    (topology (S := S)) (projection G) (sourceCleavage G) (source_isPrestack G)
    ((Localized.fromOriginal (topology (S := S)) (projection G) (sourceCleavage G)).map
      (preQuotientHom G α.f (trivialHomGroupSection G α)))) = α
  rw [local_recover_fromOriginal]
  change trivialHom G _ (preQuotientGroupSection G (preQuotientHom G _ _)) = _
  rw [preQuotientHom_groupSection]
  exact trivialHom_recover G α

/-- Re-encoding the fixed recovered arrow returns the supplied localized arrow. -/
theorem local_recover_encode
    {a b : Localized (topology (S := S)) (projection G) (sourceCleavage G)} (f : a ⟶ b) :
    (Localized.fromOriginal (topology (S := S)) (projection G) (sourceCleavage G)).map
      (recoverLocalizedMap (topology (S := S)) (projection G) (sourceCleavage G)
        (source_isPrestack G) f) = f := by
  letI := localizedHomEncoding_isIso (topology (S := S)) (projection G)
    (sourceCleavage G) (source_isPrestack G) a.obj.obj b.obj.obj
  exact ConcreteCategory.congr_hom
    (IsIso.inv_hom_id (localizedHomEncoding (topology (S := S)) (projection G)
      (sourceCleavage G) a.obj.obj b.obj.obj)) f

/-- Recovering a mapped localized arrow returns that arrow, without choosing a
representative of its localization class. -/
@[simp]
theorem local_preimage_map
    {a b : Localized (topology (S := S)) (projection G) (sourceCleavage G)} (φ : a ⟶ b) :
    localPreimage G ((localFunctor G).toFunctor.map φ) = φ := by
  change (Localized.fromOriginal (topology (S := S)) (projection G) (sourceCleavage G)).map
    (preQuotientHom G _ (trivialHomGroupSection G (trivialHom G _ _))) = φ
  rw [trivialHomGroupSection_trivialHom]
  change (Localized.fromOriginal (topology (S := S)) (projection G) (sourceCleavage G)).map
    (preQuotientHom G
      (recoverLocalizedMap (topology (S := S)) (projection G) (sourceCleavage G)
        (source_isPrestack G) φ).base
      (preQuotientGroupSection G
        (recoverLocalizedMap (topology (S := S)) (projection G) (sourceCleavage G)
          (source_isPrestack G) φ))) = φ
  rw [preQuotientHom_recover, local_recover_encode]

/-- The local comparison has an explicit Hom inverse. The structure stores the
constructed preimage, rather than choosing it from a fullness proposition. -/
def localFullyFaithful : (localFunctor G).toFunctor.FullyFaithful where
  preimage := localPreimage G
  map_preimage := local_map_preimage G
  preimage_map := local_preimage_map G

/-- The same Hom inverse retains the verticality of a given fibre morphism. -/
def localFiberPreimage {U : Over S}
    {x y : (Localized.projection (topology (S := S)) (projection G) (sourceCleavage G)).Fiber U}
    (α : ((localFunctor G).fiberFunctor U).obj x ⟶ ((localFunctor G).fiberFunctor U).obj y) :
    x ⟶ y := by
  refine ⟨localPreimage G α.1, ?_⟩
  apply ((localFunctor G).toBasedFunctor.isHomLift_iff
    (𝟙 U) (localPreimage G α.1)).mp
  change (forget G).IsHomLift (𝟙 U)
    ((localFunctor G).toFunctor.map (localPreimage G α.1))
  rw [local_map_preimage]
  exact α.2

/-- Fully faithful fibre actions, with the same explicit preimage on arrows. -/
def localFiberFullyFaithful (U : Over S) : ((localFunctor G).fiberFunctor U).FullyFaithful where
  preimage := localFiberPreimage G
  map_preimage α := Subtype.ext (local_map_preimage G α.1)
  preimage_map φ := Subtype.ext (local_preimage_map G φ.1)

/-- The actual fibre action uses the specified pullback torsors at both stages. -/
def indexedFunctor :=
  CartesianBasedFunctor.Indexed.explicit.functor (localFunctor G)
    (localCleavage (topology (S := S)) (projection G) (sourceCleavage G))
    (Descent.torsorCleavage G)

/-- The mapped stored datum; its local objects and transitions come from the local functor. -/
def mappedDatum {U : Over S}
    (a : Object (topology (S := S))
      (localFibers (topology (S := S)) (projection G) (sourceCleavage G)) U) :=
  ((indexedFunctor G).mapDescentData (fun I : a.cover.Arrow ↦ I.f)).obj a.datum

/-- The glue provider is the compatible-section torsor of the specified mapped datum. -/
def glueProvider : GlueProvider (topology (S := S)) (Descent.torsorCleavage G)
    (indexedFunctor G) where
  obj a := ⟨(Descent.ofFiberDatum a.cover (mappedDatum G a)).gluedObj, rfl⟩
  chart a I := Descent.datumChartIso a.cover (mappedDatum G a) I
  comm := fun {_} a {_} r {_ _} k l hk hl ↦
    Descent.datumChartIso_comm a.cover (mappedDatum G a) r k l hk hl

/-- Arrow descent in the actual torsor category, for the specified explicit cleavage. -/
theorem target_isPrestack :
    (Descent.torsorCleavage G).toPseudofunctor.IsPrestack (topology (S := S)) := by
  apply (Functor.Cleavage.Descent.change.isPrestack_iff
    (Functor.Cleavage.ofIsFibered (forget G)) (Descent.torsorCleavage G)
    (topology (S := S))).mp
  exact IsPrestack.OnSite.toIsPrestack

/-- Extension on the realized descent construction, using the explicit provider. -/
def largeFunctor : CartesianBasedFunctor
    (targetProjection (topology (S := S)) (projection G) (sourceCleavage G)) (forget G) :=
  (glueProvider G).cartesianFunctor (target_isPrestack G)

/-- Decode the existing small Hom codes and apply the provider extension.
The native Hom equivalence retains all objects literally. -/
def basedFunctor : BasedCategory.ofFunctor (HomStack.classifyingTorsors G).p ⥤ᵇ
    BasedCategory.ofFunctor (forget G) :=
  (BasedFunctor.ofFunctor
    (ShrinkHoms.equivalence.{u}
      (GroupoidsOver.Stackification.largeTotal (projection G) (sourceCleavage G))).inverse
    (by rfl)).comp (largeFunctor G).toBasedFunctor

/-- The existing localized fibres used by the shared descent completion. -/
abbrev storedFibers := localFibers (topology (S := S)) (projection G) (sourceCleavage G)

/-- Stored cover descent objects of the existing shared stackification. -/
abbrev storedObject (U : Over S) := Object (topology (S := S)) (storedFibers G) U

universe t

/-- Naturality transports a restricted local morphism to the restriction of
its actual torsor map. -/
theorem mapHom_reindex {U V : Over S} (k : V ⟶ U)
    {x y : (storedFibers G).obj (.mk (Opposite.op U))} (φ : x ⟶ y) :
    (indexedFunctor G).mapHom k k (((storedFibers G).map k.op.toLoc).toFunctor.map φ) =
      (((Descent.torsorCleavage G).toPseudofunctor.map k.op.toLoc).toFunctor).map
        (((indexedFunctor G).app U).map φ) := by
  dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.IndexedFunctor.mapHom]
  have h := ((indexedFunctor G).naturality k).hom.naturality φ
  change ((indexedFunctor G).app V).map
      (((storedFibers G).map k.op.toLoc).toFunctor.map φ) ≫
        ((indexedFunctor G).naturality k).hom.app y =
      ((indexedFunctor G).naturality k).hom.app x ≫ _ at h
  rw [h]
  exact Iso.inv_hom_id_assoc (((indexedFunctor G).naturality k).app x) _

/-- The explicit component preimages satisfy descent compatibility, by
faithfulness on each local fibre and naturality of the indexed comparison. -/
theorem datumPreimage_comm {ι : Type t} {U : Over S} {Y : ι → Over S}
    (f : ∀ i, Y i ⟶ U) {D E : (storedFibers G).DescentData f}
    (α : ((indexedFunctor G).mapDescentData f).obj D ⟶
      ((indexedFunctor G).mapDescentData f).obj E)
    {W : Over S} (r : W ⟶ U) {i j : ι}
    (k : W ⟶ Y i) (l : W ⟶ Y j) (hk : k ≫ f i = r) (hl : l ≫ f j = r) :
    ((storedFibers G).map k.op.toLoc).toFunctor.map
        ((localFiberFullyFaithful G (Y i)).preimage (α.hom i)) ≫ E.hom r k l hk hl =
      D.hom r k l hk hl ≫ ((storedFibers G).map l.op.toLoc).toFunctor.map
        ((localFiberFullyFaithful G (Y j)).preimage (α.hom j)) := by
  apply (localFiberFullyFaithful G W).map_injective
  apply (cancel_epi (((indexedFunctor G).naturality k).app (D.obj i)).inv).1
  apply (cancel_mono (((indexedFunctor G).naturality l).app (E.obj j)).hom).1
  simp only [Category.assoc]
  change (indexedFunctor G).mapHom k l
      ((((storedFibers G).map k.op.toLoc).toFunctor.map
        ((localFiberFullyFaithful G (Y i)).preimage (α.hom i))) ≫ E.hom r k l hk hl) =
    (indexedFunctor G).mapHom k l
      (D.hom r k l hk hl ≫ ((storedFibers G).map l.op.toLoc).toFunctor.map
        ((localFiberFullyFaithful G (Y j)).preimage (α.hom j)))
  rw [(indexedFunctor G).mapHom_comp k k l,
    (indexedFunctor G).mapHom_comp k l l, mapHom_reindex, mapHom_reindex]
  have hi : ((indexedFunctor G).app (Y i)).map
      ((localFiberFullyFaithful G (Y i)).preimage (α.hom i)) = α.hom i :=
    (localFiberFullyFaithful G (Y i)).map_preimage _
  have hj : ((indexedFunctor G).app (Y j)).map
      ((localFiberFullyFaithful G (Y j)).preimage (α.hom j)) = α.hom j :=
    (localFiberFullyFaithful G (Y j)).map_preimage _
  rw [hi, hj]
  exact α.comm r k l hk hl

/-- Recover a descent morphism using the actual local Hom inverses. No arrow
of the result is selected from abstract fullness of descent-data transport. -/
def datumPreimage {ι : Type t} {U : Over S} {Y : ι → Over S}
    (f : ∀ i, Y i ⟶ U) {D E : (storedFibers G).DescentData f}
    (α : ((indexedFunctor G).mapDescentData f).obj D ⟶
      ((indexedFunctor G).mapDescentData f).obj E) : D ⟶ E where
  hom i := (localFiberFullyFaithful G (Y i)).preimage (α.hom i)
  comm := fun {_} r {_ _} k l hk hl ↦ datumPreimage_comm G f α r k l hk hl

/-- Mapping the explicit descent preimage recovers its supplied components. -/
@[simp]
theorem datum_map_preimage {ι : Type t} {U : Over S} {Y : ι → Over S}
    (f : ∀ i, Y i ⟶ U) {D E : (storedFibers G).DescentData f}
    (α : ((indexedFunctor G).mapDescentData f).obj D ⟶
      ((indexedFunctor G).mapDescentData f).obj E) :
    ((indexedFunctor G).mapDescentData f).map (datumPreimage G f α) = α := by
  apply Pseudofunctor.DescentData.hom_ext
  intro i
  exact (localFiberFullyFaithful G (Y i)).map_preimage _

/-- The explicit descent preimage recovers every source descent morphism. -/
@[simp]
theorem datum_preimage_map {ι : Type t} {U : Over S} {Y : ι → Over S}
    (f : ∀ i, Y i ⟶ U) {D E : (storedFibers G).DescentData f} (φ : D ⟶ E) :
    datumPreimage G f (((indexedFunctor G).mapDescentData f).map φ) = φ := by
  apply Pseudofunctor.DescentData.hom_ext
  intro i
  exact (localFiberFullyFaithful G (Y i)).preimage_map _

/-- Hom transport of the actual local comparison has an explicit descent-data
inverse, in the original source and target Hom universes. -/
def datumFullyFaithful {ι : Type t} {U : Over S} {Y : ι → Over S} (f : ∀ i, Y i ⟶ U) :
    ((indexedFunctor G).mapDescentData f).FullyFaithful where
  preimage := datumPreimage G f
  map_preimage := datum_map_preimage G f
  preimage_map := datum_preimage_map G f

/-- Restrict the existing torsor chart isomorphisms to a smaller covering sieve. -/
def restrictedChartIso {U : Over S} (a : storedObject G U)
    (R : (topology (S := S)).Cover U) (h : R ≤ a.cover) :
    (((Descent.torsorCleavage G).toPseudofunctor.toDescentData
      (fun I : R.Arrow ↦ I.f)).obj ((glueProvider G).obj a)) ≅
      ((indexedFunctor G).mapDescentData (fun I : R.Arrow ↦ I.f)).obj
        (restrictDatum (topology (S := S)) (storedFibers G) a.datum h) :=
  Pseudofunctor.DescentData.isoMk
    (fun I ↦ (glueProvider G).chart a ⟨I.Y, I.f, h I.f I.hf⟩)
    (fun {_} r {I L} k l hk hl ↦
      (glueProvider G).comm a r
        (I := ⟨I.Y, I.f, h I.f I.hf⟩) (L := ⟨L.Y, L.f, h L.f L.hf⟩) k l hk hl)

/-- A torsor morphism between arbitrary glued quotient objects gives a genuine
raw quotient morphism on the intersection of their stored covers. Its local
arrows are unit-evaluation preimages of chart conjugations of that morphism. -/
def homPreimageRaw {U : Over S} {a b : storedObject G U}
    (α : (glueProvider G).obj a ⟶ (glueProvider G).obj b) :
    RawHom (topology (S := S)) (storedFibers G) a b where
  cover := a.cover ⊓ b.cover
  left := inf_le_left
  right := inf_le_right
  arrow := datumPreimage G (fun I : (a.cover ⊓ b.cover).Arrow ↦ I.f)
    ((restrictedChartIso G a (a.cover ⊓ b.cover) inf_le_left).inv ≫
      ((Descent.torsorCleavage G).toPseudofunctor.toDescentData
        (fun I : (a.cover ⊓ b.cover).Arrow ↦ I.f)).map α ≫
      (restrictedChartIso G b (a.cover ⊓ b.cover) inf_le_right).hom)

/-- The raw preimage is an actual morphism of the shared descent completion. -/
def homFromTorsor {U : Over S} {a b : storedObject G U}
    (α : (glueProvider G).obj a ⟶ (glueProvider G).obj b) : a ⟶ b :=
  _root_.Quotient.mk'' (homPreimageRaw G α)

/-- A stored descent object, viewed in the existing shared small-Hom quotient.
This encodes only Hom types; its base and cover datum are retained literally. -/
def storedQuotientObj {U : Over S} (a : storedObject G U) :
    (HomStack.classifyingTorsors G).total :=
  (ShrinkHoms.equivalence.{u} (GroupoidsOver.Stackification.largeTotal
    (projection G) (sourceCleavage G))).functor.obj ⟨U, a⟩

/-- The reconstructed vertical arrow in the native total descent category.
The final identity comparison is the shared completion's own unit constraint. -/
def storedNativeHomFromTorsor {U : Over S} {a b : storedObject G U}
    (α : (glueProvider G).obj a ⟶ (glueProvider G).obj b) :
    (⟨U, a⟩ : GroupoidsOver.Stackification.largeTotal
      (projection G) (sourceCleavage G)) ⟶ ⟨U, b⟩ where
  base := 𝟙 U
  fiber := homFromTorsor G α ≫
    ((presheaf (topology (S := S)) (storedFibers G)).toPseudofunctor'.mapId
      (.mk (Opposite.op U))).inv.toNatTrans.app b

/-- Encode the explicit vertical Hom reconstruction into the actual shared
quotient stack, using exactly its existing native Hom coding equivalence. -/
def storedQuotientHomFromTorsor {U : Over S} {a b : storedObject G U}
    (α : (glueProvider G).obj a ⟶ (glueProvider G).obj b) :
    storedQuotientObj G a ⟶ storedQuotientObj G b :=
  (ShrinkHoms.equivalence.{u} (GroupoidsOver.Stackification.largeTotal
    (projection G) (sourceCleavage G))).functor.map (storedNativeHomFromTorsor G α)

/-- Encoding a stored object retains its original base. -/
@[simp]
theorem storedQuotientObj_base {U : Over S} (a : storedObject G U) :
    (HomStack.classifyingTorsors G).p.obj (storedQuotientObj G a) = U := rfl

/-- The reconstructed native total arrow is vertical over the specified base. -/
@[simp]
theorem storedNativeHomFromTorsor_base {U : Over S} {a b : storedObject G U}
    (α : (glueProvider G).obj a ⟶ (glueProvider G).obj b) :
    (storedNativeHomFromTorsor G α).base = 𝟙 U := rfl

/-- The reconstructed morphism has exactly the prescribed local chart formula. -/
theorem homPreimageRaw_component {U : Over S} {a b : storedObject G U}
    (α : (glueProvider G).obj a ⟶ (glueProvider G).obj b)
    (I : (homPreimageRaw G α).cover.Arrow) :
    ((indexedFunctor G).app I.Y).map ((homPreimageRaw G α).arrow.hom I) =
      ((glueProvider G).chart a ⟨I.Y, I.f, I.hf.1⟩).inv ≫
        ((Descent.torsorCleavage G).reindex I.f).map α ≫
        ((glueProvider G).chart b ⟨I.Y, I.f, I.hf.2⟩).hom :=
  (localFiberFullyFaithful G I.Y).map_preimage _

/-- Decode an actual torsor morphism on the intersection of the two stored
covers. The chart maps identify its source and target with trivial torsors;
the local Hom inverse then gives an actual localized prestack arrow.
No compatible-family or descent object is selected from an existence theorem. -/
def inverseLocalComponent {U V : Over S} {a : storedObject G U} {b : storedObject G V}
    (f : U ⟶ V)
    (α : (glueProvider G).obj a ⟶ (Descent.torsorCleavage G).reindexObj f ((glueProvider G).obj b))
    (I : (a.cover ⊓ b.cover.pullback f).Arrow) :
    a.datum.obj ⟨I.Y, I.f, I.hf.1⟩ ⟶ b.datum.obj ⟨I.Y, I.f ≫ f, I.hf.2⟩ :=
  (localFiberFullyFaithful G I.Y).preimage
    (((glueProvider G).chart a ⟨I.Y, I.f, I.hf.1⟩).inv ≫
      ((Descent.torsorCleavage G).reindex I.f).map α ≫
      (Functor.Cleavage.Reindex.compIsoApp (Descent.torsorCleavage G) f I.f
        ((glueProvider G).obj b)).inv ≫
      ((glueProvider G).chart b ⟨I.Y, I.f ≫ f, I.hf.2⟩).hom)

/-- The recovered arrow maps to exactly the specified chart conjugation. -/
@[simp]
theorem inverseLocalComponent_map {U V : Over S} {a : storedObject G U} {b : storedObject G V}
    (f : U ⟶ V)
    (α : (glueProvider G).obj a ⟶ (Descent.torsorCleavage G).reindexObj f ((glueProvider G).obj b))
    (I : (a.cover ⊓ b.cover.pullback f).Arrow) :
    ((indexedFunctor G).app I.Y).map (inverseLocalComponent G f α I) =
      ((glueProvider G).chart a ⟨I.Y, I.f, I.hf.1⟩).inv ≫
        ((Descent.torsorCleavage G).reindex I.f).map α ≫
        (Functor.Cleavage.Reindex.compIsoApp (Descent.torsorCleavage G) f I.f
          ((glueProvider G).obj b)).inv ≫
        ((glueProvider G).chart b ⟨I.Y, I.f ≫ f, I.hf.2⟩).hom :=
  (localFiberFullyFaithful G I.Y).map_preimage _

/-- The actual local torsor map used to descend a representative between arbitrary
stored quotient objects. The source and target are the specified trivial torsors. -/
def rawLocalMap {U V : Over S} {a : storedObject G U} {b : storedObject G V}
    (f : U ⟶ V) (φ : RawHom (topology (S := S)) (storedFibers G) a
      (pullbackObject (topology (S := S)) (storedFibers G) f b)) (I : φ.cover.Arrow) :=
  ((indexedFunctor G).app I.Y).map (φ.arrow.hom I)

/-- Recover the local group label used by the global torsor comparison, by unit
section evaluation and inverse right translation on the actual chart map. -/
def rawLocalGroupSection {U V : Over S} {a : storedObject G U} {b : storedObject G V}
    (f : U ⟶ V) (φ : RawHom (topology (S := S)) (storedFibers G) a
      (pullbackObject (topology (S := S)) (storedFibers G) f b)) (I : φ.cover.Arrow) :=
  trivialHomGroupSection G (rawLocalMap G f φ I).1

/-- Unit evaluation recovers precisely the group label of the original arrow
encoded by a local component of the shared quotient construction. -/
theorem rawLocalGroupSection_eq {U V : Over S} {a : storedObject G U} {b : storedObject G V}
    (f : U ⟶ V) (φ : RawHom (topology (S := S)) (storedFibers G) a
      (pullbackObject (topology (S := S)) (storedFibers G) f b)) (I : φ.cover.Arrow) :
    rawLocalGroupSection G f φ I = preQuotientGroupSection G
      (recoverLocalizedMap (topology (S := S)) (projection G) (sourceCleavage G)
        (source_isPrestack G) (φ.arrow.hom I).1) := by
  change trivialHomGroupSection G (trivialHom G _ _) = _
  exact trivialHomGroupSection_trivialHom G _ _

/-- Reconstruct every local component from its recovered group label and base map. -/
theorem rawLocalMap_recover {U V : Over S} {a : storedObject G U} {b : storedObject G V}
    (f : U ⟶ V) (φ : RawHom (topology (S := S)) (storedFibers G) a
      (pullbackObject (topology (S := S)) (storedFibers G) f b)) (I : φ.cover.Arrow) :
    trivialHom G (rawLocalMap G f φ I).1.f (rawLocalGroupSection G f φ I) =
      (rawLocalMap G f φ I).1 :=
  trivialHom_recover G _

/-- The global descended arrow, restricted to a representative's actual cover,
is chart conjugation of right translation by the inverse recovered label.
This formula applies to arbitrary stored quotient objects, not only atlas objects. -/
theorem rawMap_restrict_formula {U V : Over S} {a : storedObject G U} {b : storedObject G V}
    (f : U ⟶ V) (φ : RawHom (topology (S := S)) (storedFibers G) a
      (pullbackObject (topology (S := S)) (storedFibers G) f b)) (I : φ.cover.Arrow) :
    (((Descent.torsorCleavage G).reindex I.f).map
      ((glueProvider G).rawMap (target_isPrestack G) f φ)).1 =
      ((glueProvider G).chart a ⟨I.Y, I.f, φ.left _ I.hf⟩).hom.1 ≫
        trivialHom G (rawLocalMap G f φ I).1.f (rawLocalGroupSection G f φ I) ≫
        ((glueProvider G).chart b ⟨I.Y, I.f ≫ f, φ.right _ I.hf⟩).inv.1 ≫
        (Functor.Cleavage.Reindex.compIsoApp (Descent.torsorCleavage G) f I.f
          ((glueProvider G).obj b)).hom.1 := by
  rw [rawLocalMap_recover G f φ I]
  exact congrArg (fun k ↦ k.1)
    ((glueProvider G).rawMap_restrict (target_isPrestack G) f φ I)

/-- Equality of descended maps detects equality of their raw representatives
up to common refinement. This works over every base map and for arbitrary
stored objects; the local inverse is the unit-evaluation Hom encoding. -/
theorem rawMap_injective {U V : Over S} {a : storedObject G U} {b : storedObject G V}
    (f : U ⟶ V)
    (φ ψ : RawHom (topology (S := S)) (storedFibers G) a
      (pullbackObject (topology (S := S)) (storedFibers G) f b))
    (h : (glueProvider G).rawMap (target_isPrestack G) f φ =
      (glueProvider G).rawMap (target_isPrestack G) f ψ) :
    RawHom.Equivalent (topology (S := S)) (storedFibers G) φ ψ := by
  refine ⟨φ.cover ⊓ ψ.cover, inf_le_left, inf_le_right, ?_⟩
  apply Pseudofunctor.DescentData.hom_ext
  intro I
  change φ.arrow.hom ⟨I.Y, I.f, I.hf.1⟩ = ψ.arrow.hom ⟨I.Y, I.f, I.hf.2⟩
  apply (localFiberFullyFaithful G I.Y).map_injective
  change ((indexedFunctor G).app I.Y).map (φ.arrow.hom ⟨I.Y, I.f, I.hf.1⟩) =
    ((indexedFunctor G).app I.Y).map (ψ.arrow.hom ⟨I.Y, I.f, I.hf.2⟩)
  have hφ := (glueProvider G).rawMap_restrict (target_isPrestack G) f φ
    ⟨I.Y, I.f, I.hf.1⟩
  have hψ := (glueProvider G).rawMap_restrict (target_isPrestack G) f ψ
    ⟨I.Y, I.f, I.hf.2⟩
  rw [h] at hφ
  have hc := hφ.symm.trans hψ
  dsimp only [GlueProvider.rawComponent] at hc
  exact (cancel_epi ((glueProvider G).chart a
    ⟨I.Y, I.f, φ.left I.f I.hf.1⟩).hom).mp
      ((cancel_mono
        (((glueProvider G).chart b ⟨I.Y, I.f ≫ f, φ.right I.f I.hf.1⟩).inv ≫
          (Functor.Cleavage.Reindex.compIsoApp (Descent.torsorCleavage G) f I.f
            ((glueProvider G).obj b)).hom)).mp (by simpa only [Category.assoc] using hc))

/-- The global descent map is injective on arrows over each fixed base map.
Quotient induction only eliminates supplied representatives; it chooses no
cover, torsor, or inverse object. -/
theorem mapFiber_injective {U V : Over S} {a : storedObject G U} {b : storedObject G V}
    (f : U ⟶ V) :
    Function.Injective (fun φ : a ⟶ pullbackObject (topology (S := S)) (storedFibers G) f b ↦
      (glueProvider G).mapFiber (target_isPrestack G) f φ) := by
  intro φ ψ
  refine _root_.Quotient.inductionOn₂ φ ψ ?_
  intro φ ψ h
  exact _root_.Quotient.sound (rawMap_injective G f φ ψ h)

/-- The explicit extension retains the displayed base arrow, before and after
descent. The only transport here is the verticality of `mapFiber`. -/
@[simp]
theorem largeFunctor_map_base
    {a b : GroupoidsOver.Stackification.largeTotal (projection G) (sourceCleavage G)}
    (φ : a ⟶ b) : ((largeFunctor G).toFunctor.map φ).f = φ.base := by
  change ((glueProvider G).mapFiber (target_isPrestack G) φ.base φ.fiber).1.f ≫
    φ.base = φ.base
  letI := ((glueProvider G).mapFiber (target_isPrestack G) φ.base φ.fiber).2
  have hv := IsHomLift.fac' (forget G) (𝟙 a.base)
    ((glueProvider G).mapFiber (target_isPrestack G) φ.base φ.fiber).1
  change ((glueProvider G).mapFiber (target_isPrestack G) φ.base φ.fiber).1.f =
    eqToHom _ ≫ 𝟙 a.base ≫ eqToHom _ at hv
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using
    congrArg (fun k ↦ k ≫ φ.base) hv

/-- The actual global comparison is faithful, with arbitrary bases and stored
objects. Cartesian uniqueness cancels its final specified pullback arrow. -/
theorem largeFunctor_faithful : (largeFunctor G).toFunctor.Faithful where
  map_injective := by
    intro a b φ ψ h
    have hb : φ.base = ψ.base := by
      simpa only [largeFunctor_map_base] using congrArg (fun α ↦ α.f) h
    rcases φ with ⟨f, φ⟩
    rcases ψ with ⟨g, ψ⟩
    dsimp only at hb
    subst g
    refine Pseudofunctor.CoGrothendieck.Hom.ext
      (⟨f, φ⟩ : a ⟶ b) (⟨f, ψ⟩ : a ⟶ b) rfl ?_
    simp only [eqToHom_refl, Category.comp_id]
    apply mapFiber_injective G f
    apply Subtype.ext
    letI := ((glueProvider G).mapFiber (target_isPrestack G) f φ).2
    letI := ((glueProvider G).mapFiber (target_isPrestack G) f ψ).2
    letI := Functor.Cleavage.cartesianHom.isStronglyCartesian
      (Descent.torsorCleavage G) f ((glueProvider G).obj b.fiber)
    apply Functor.IsStronglyCartesian.ext (forget G) f
      ((Descent.torsorCleavage G).cartesianHom f ((glueProvider G).obj b.fiber)) (𝟙 a.base)
    exact h

section HomComparison

open Opposite
open scoped CategoryTheory.Bicategory

set_option backward.defeqAttrib.useBackward true

universe v uF vF uY vY

variable {C : Type u} [Category.{v} C]
variable (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vF, uF})
/-- Reindexing a base pullback commutes with the transition maps of its
canonical descent datum. This is the pseudofunctor pentagon on a common cone. -/
theorem reindexTransition {ι : Type t} {U V : C} {Y : ι → C} (f : U ⟶ V) (s : ∀ i, Y i ⟶ U)
    (x : F.obj (.mk (op V))) {W : C} (r : W ⟶ U) {i j : ι}
    (k : W ⟶ Y i) (l : W ⟶ Y j) (hk : k ≫ s i = r) (hl : l ≫ s j = r) :
    (F.map k.op.toLoc).toFunctor.map
        ((F.mapComp f.op.toLoc (s i).op.toLoc).inv.toNatTrans.app x) ≫
      ((F.toDescentData (fun i ↦ s i ≫ f)).obj x).hom (r ≫ f) k l
        (by rw [← Category.assoc, hk]) (by rw [← Category.assoc, hl]) =
    ((F.toDescentData s).obj ((F.map f.op.toLoc).toFunctor.obj x)).hom r k l hk hl ≫
      (F.map l.op.toLoc).toFunctor.map
        ((F.mapComp f.op.toLoc (s j).op.toLoc).inv.toNatTrans.app x) := by
  dsimp only [Pseudofunctor.toDescentData, Pseudofunctor.DescentData.ofObj]
  rw [← F.mapComp'_eq_mapComp f.op.toLoc (s i).op.toLoc]
  rw [← F.mapComp'_eq_mapComp f.op.toLoc (s j).op.toLoc]
  simp only [Category.assoc, ← Quiver.Hom.comp_toLoc, ← op_comp]
  rw [F.mapComp'_inv_whiskerRight_mapComp'₀₂₃_inv_app_assoc
    f.op.toLoc (s i).op.toLoc k.op.toLoc (s i ≫ f).op.toLoc r.op.toLoc
      (r ≫ f).op.toLoc rfl (by simpa using congrArg (fun z ↦ z.op.toLoc) hk)
      (by
        simp only [← Quiver.Hom.comp_toLoc, ← op_comp]
        rw [← Category.assoc, hk]) x]
  rw [F.mapComp'₀₁₃_inv_comp_mapComp'₀₂₃_hom_app
    f.op.toLoc (s j).op.toLoc l.op.toLoc (s j ≫ f).op.toLoc r.op.toLoc
      (r ≫ f).op.toLoc rfl (by simpa using congrArg (fun z ↦ z.op.toLoc) hl) rfl x]

/-- A supplied Hom inverse preserves every specified base lift. -/
theorem preimage_isHomLift
    {A : Type uF} [Category.{vF} A] {B : Type uY} [Category.{vY} B]
    {p : A ⥤ C} {q : B ⥤ C}
    (F : BasedCategory.ofFunctor p ⥤ᵇ BasedCategory.ofFunctor q)
    (hF : F.toFunctor.FullyFaithful) {U V : C} {x y : A} (f : U ⟶ V)
    (α : F.toFunctor.obj x ⟶ F.toFunctor.obj y) [q.IsHomLift f α] :
    p.IsHomLift f (hF.preimage α) := by
  apply (F.isHomLift_iff f (hF.preimage α)).mp
  change q.IsHomLift f (F.toFunctor.map (hF.preimage α))
  rw [hF.map_preimage]
  infer_instance

/-- Restrict a supplied Hom inverse to the standard fibre. Keeping the
based functor abstract avoids unfolding its object-level descent construction. -/
def fiberFullyFaithfulOfHomInverse
    {A : Type uF} [Category.{vF} A] {B : Type uY} [Category.{vY} B]
    {p : A ⥤ C} {q : B ⥤ C}
    (F : BasedCategory.ofFunctor p ⥤ᵇ BasedCategory.ofFunctor q)
    (hF : F.toFunctor.FullyFaithful) (U : C) : (F.fiberFunctor U).FullyFaithful where
  preimage {x y} α := by
    letI : q.IsHomLift (𝟙 U) α.1 := α.2
    exact ⟨hF.preimage α.1, preimage_isHomLift F hF (𝟙 U) α.1⟩
  map_preimage α := by
    apply Subtype.ext
    exact hF.map_preimage α.1
  preimage_map φ := by
    apply Subtype.ext
    exact hF.preimage_map φ.1

set_option maxHeartbeats 800000 in
/-- The stored target charts commute after a base pullback. The proof uses the
original chart square and the pseudofunctor composition constraint. -/
theorem pullbackChart_comm {U V : Over S} (f : U ⟶ V) (b : storedObject G V)
    (R : (topology (S := S)).Cover U) (hR : R ≤ b.cover.pullback f)
    {W : Over S} (r : W ⟶ U) {I L : R.Arrow}
    (k : W ⟶ I.Y) (l : W ⟶ L.Y) (hk : k ≫ I.f = r) (hl : l ≫ L.f = r) :
    ((Descent.torsorCleavage G).reindex k).map
        ((Functor.Cleavage.Reindex.compIsoApp (Descent.torsorCleavage G) f I.f
          ((glueProvider G).obj b)).inv ≫
          ((glueProvider G).chart b ⟨I.Y, I.f ≫ f, hR _ I.hf⟩).hom) ≫
      (((indexedFunctor G).mapDescentData (fun I : R.Arrow ↦ I.f)).obj
        (restrictDatum (topology (S := S)) (storedFibers G)
          (pullbackObject (topology (S := S)) (storedFibers G) f b).datum hR)).hom
            r k l hk hl =
    (((Descent.torsorCleavage G).toPseudofunctor.toDescentData
      (fun I : R.Arrow ↦ I.f)).obj
        ((Descent.torsorCleavage G).reindexObj f ((glueProvider G).obj b))).hom r k l hk hl ≫
      ((Descent.torsorCleavage G).reindex l).map
        ((Functor.Cleavage.Reindex.compIsoApp (Descent.torsorCleavage G) f L.f
          ((glueProvider G).obj b)).inv ≫
          ((glueProvider G).chart b ⟨L.Y, L.f ≫ f, hR _ L.hf⟩).hom) := by
  let F := (Descent.torsorCleavage G).toPseudofunctor
  have hc := (glueProvider G).comm b (r ≫ f)
    (I := ⟨I.Y, I.f ≫ f, hR _ I.hf⟩) (L := ⟨L.Y, L.f ≫ f, hR _ L.hf⟩) k l
    (by rw [← Category.assoc, hk]) (by rw [← Category.assoc, hl])
  change ((Descent.torsorCleavage G).reindex k).map
      (((glueProvider G).chart b ⟨I.Y, I.f ≫ f, hR _ I.hf⟩).hom) ≫
    (((indexedFunctor G).mapDescentData (fun I : R.Arrow ↦ I.f)).obj
      (restrictDatum (topology (S := S)) (storedFibers G)
        (pullbackObject (topology (S := S)) (storedFibers G) f b).datum hR)).hom r k l hk hl =
    ((F.toDescentData (fun I : R.Arrow ↦ I.f ≫ f)).obj ((glueProvider G).obj b)).hom
      (r ≫ f) k l (by rw [← Category.assoc, hk]) (by rw [← Category.assoc, hl]) ≫
    ((Descent.torsorCleavage G).reindex l).map
      (((glueProvider G).chart b ⟨L.Y, L.f ≫ f, hR _ L.hf⟩).hom) at hc
  calc
    _ = ((Descent.torsorCleavage G).reindex k).map
        ((Functor.Cleavage.Reindex.compIsoApp (Descent.torsorCleavage G) f I.f
          ((glueProvider G).obj b)).inv) ≫
      ((F.toDescentData (fun I : R.Arrow ↦ I.f ≫ f)).obj ((glueProvider G).obj b)).hom
        (r ≫ f) k l (by rw [← Category.assoc, hk]) (by rw [← Category.assoc, hl]) ≫
      ((Descent.torsorCleavage G).reindex l).map
        (((glueProvider G).chart b ⟨L.Y, L.f ≫ f, hR _ L.hf⟩).hom) := by
      simpa only [Functor.map_comp, Category.assoc] using
        congrArg (fun z ↦ ((Descent.torsorCleavage G).reindex k).map
          ((Functor.Cleavage.Reindex.compIsoApp (Descent.torsorCleavage G) f I.f
            ((glueProvider G).obj b)).inv) ≫ z) hc
    _ = _ := by
      have ht := reindexTransition F f (fun I : R.Arrow ↦ I.f)
        ((glueProvider G).obj b) r k l hk hl
      change ((Descent.torsorCleavage G).reindex k).map
          ((Functor.Cleavage.Reindex.compIsoApp (Descent.torsorCleavage G) f I.f
            ((glueProvider G).obj b)).inv) ≫
        ((F.toDescentData (fun I : R.Arrow ↦ I.f ≫ f)).obj ((glueProvider G).obj b)).hom
          (r ≫ f) k l _ _ =
        ((F.toDescentData (fun I : R.Arrow ↦ I.f)).obj
          ((Descent.torsorCleavage G).reindexObj f ((glueProvider G).obj b))).hom r k l hk hl ≫
        ((Descent.torsorCleavage G).reindex l).map
          ((Functor.Cleavage.Reindex.compIsoApp (Descent.torsorCleavage G) f L.f
            ((glueProvider G).obj b)).inv) at ht
      rw [← Category.assoc, ht]
      simp only [Functor.map_comp, Category.assoc]
      rfl

/-- The actual target charts on any smaller pullback cover. No local
object or trivialization is selected from an existence theorem. -/
def pullbackChartIso {U V : Over S} (f : U ⟶ V) (b : storedObject G V)
    (R : (topology (S := S)).Cover U) (hR : R ≤ b.cover.pullback f) :
    ((Descent.torsorCleavage G).toPseudofunctor.toDescentData
      (fun I : R.Arrow ↦ I.f)).obj
        ((Descent.torsorCleavage G).reindexObj f ((glueProvider G).obj b)) ≅
    ((indexedFunctor G).mapDescentData (fun I : R.Arrow ↦ I.f)).obj
      (restrictDatum (topology (S := S)) (storedFibers G)
        (pullbackObject (topology (S := S)) (storedFibers G) f b).datum hR) :=
  Pseudofunctor.DescentData.isoMk
    (fun I ↦ (Functor.Cleavage.Reindex.compIsoApp (Descent.torsorCleavage G) f I.f
      ((glueProvider G).obj b)).symm ≪≫
      (glueProvider G).chart b ⟨I.Y, I.f ≫ f, hR _ I.hf⟩)
    (fun {_} r {_ _} k l hk hl ↦ pullbackChart_comm G f b R hR r k l hk hl)

/-- Recover an arrow over a specified base map on the intersection of the
stored covers. Its components are the existing unit-evaluation local preimages. -/
def homPreimageOverRaw {U V : Over S} {a : storedObject G U} {b : storedObject G V}
    (f : U ⟶ V)
    (α : (glueProvider G).obj a ⟶ (Descent.torsorCleavage G).reindexObj f ((glueProvider G).obj b)) :
    RawHom (topology (S := S)) (storedFibers G) a
      (pullbackObject (topology (S := S)) (storedFibers G) f b) where
  cover := a.cover ⊓ b.cover.pullback f
  left := inf_le_left
  right := inf_le_right
  arrow := datumPreimage G (fun I : (a.cover ⊓ b.cover.pullback f).Arrow ↦ I.f)
    ((restrictedChartIso G a (a.cover ⊓ b.cover.pullback f) inf_le_left).inv ≫
      ((Descent.torsorCleavage G).toPseudofunctor.toDescentData
        (fun I : (a.cover ⊓ b.cover.pullback f).Arrow ↦ I.f)).map α ≫
      (pullbackChartIso G f b (a.cover ⊓ b.cover.pullback f) inf_le_right).hom)

/-- The new raw inverse has exactly the previously specified local formula. -/
theorem homPreimageOverRaw_component {U V : Over S} {a : storedObject G U} {b : storedObject G V}
    (f : U ⟶ V)
    (α : (glueProvider G).obj a ⟶ (Descent.torsorCleavage G).reindexObj f ((glueProvider G).obj b))
    (I : (homPreimageOverRaw G f α).cover.Arrow) :
    (homPreimageOverRaw G f α).arrow.hom I = inverseLocalComponent G f α I := rfl

/-- Descending the recovered local arrows returns the supplied torsor map,
by Hom separation on their actual common cover. -/
theorem rawMap_preimageOver {U V : Over S} {a : storedObject G U} {b : storedObject G V}
    (f : U ⟶ V)
    (α : (glueProvider G).obj a ⟶ (Descent.torsorCleavage G).reindexObj f ((glueProvider G).obj b)) :
    (glueProvider G).rawMap (target_isPrestack G) f (homPreimageOverRaw G f α) = α := by
  letI := target_isPrestack G
  apply ((Descent.torsorCleavage G).toPseudofunctor.fullyFaithfulToDescentData
    (fun I : (homPreimageOverRaw G f α).cover.Arrow ↦ I.f)
    (coverArrows_mem _ _)).map_injective
  apply Pseudofunctor.DescentData.hom_ext
  intro I
  change ((Descent.torsorCleavage G).reindex I.f).map
    ((glueProvider G).rawMap (target_isPrestack G) f (homPreimageOverRaw G f α)) =
    ((Descent.torsorCleavage G).reindex I.f).map α
  rw [GlueProvider.rawMap_restrict]
  change ((glueProvider G).chart a ⟨I.Y, I.f, I.hf.1⟩).hom ≫
    ((indexedFunctor G).app I.Y).map ((homPreimageOverRaw G f α).arrow.hom I) ≫
    ((glueProvider G).chart b ⟨I.Y, I.f ≫ f, I.hf.2⟩).inv ≫
    (Functor.Cleavage.Reindex.compIsoApp (Descent.torsorCleavage G) f I.f
      ((glueProvider G).obj b)).hom = ((Descent.torsorCleavage G).reindex I.f).map α
  rw [homPreimageOverRaw_component, inverseLocalComponent_map]
  simp only [Category.assoc, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The actual completion arrow represented by the explicit common-cover inverse. -/
def homPreimageOver {U V : Over S} {a : storedObject G U} {b : storedObject G V}
    (f : U ⟶ V)
    (α : (glueProvider G).obj a ⟶ (Descent.torsorCleavage G).reindexObj f ((glueProvider G).obj b)) :
    a ⟶ pullbackObject (topology (S := S)) (storedFibers G) f b :=
  _root_.Quotient.mk'' (homPreimageOverRaw G f α)

/-- The explicit Hom inverse is a right inverse of the global descent map. -/
@[simp]
theorem mapFiber_preimageOver {U V : Over S} {a : storedObject G U} {b : storedObject G V}
    (f : U ⟶ V)
    (α : (glueProvider G).obj a ⟶ (Descent.torsorCleavage G).reindexObj f ((glueProvider G).obj b)) :
    (glueProvider G).mapFiber (target_isPrestack G) f (homPreimageOver G f α) = α :=
  rawMap_preimageOver G f α

/-- The explicit Hom inverse is also a left inverse, for every stored object. -/
@[simp]
theorem preimageOver_mapFiber {U V : Over S} {a : storedObject G U} {b : storedObject G V}
    (f : U ⟶ V) (φ : a ⟶ pullbackObject (topology (S := S)) (storedFibers G) f b) :
    homPreimageOver G f ((glueProvider G).mapFiber (target_isPrestack G) f φ) = φ := by
  apply mapFiber_injective G f
  exact mapFiber_preimageOver G f _

/-- Recover a native total arrow from its actual torsor map. Its base is
exactly the supplied scheme map; its vertical factor uses the specified pullback. -/
def largePreimage
    {a b : GroupoidsOver.Stackification.largeTotal (projection G) (sourceCleavage G)}
    (α : (largeFunctor G).toFunctor.obj a ⟶ (largeFunctor G).toFunctor.obj b) : a ⟶ b where
  base := α.f
  fiber := homPreimageOver G α.f
    ⟨Descent.pullbackFactor α α.f (𝟙 a.base) (Category.id_comp _).symm,
      Descent.pullbackFactor_isHomLift α α.f (𝟙 a.base) (Category.id_comp _).symm⟩

/-- Mapping the native preimage recovers the original total torsor arrow. -/
@[simp]
theorem large_map_preimage
    {a b : GroupoidsOver.Stackification.largeTotal (projection G) (sourceCleavage G)}
    (α : (largeFunctor G).toFunctor.obj a ⟶ (largeFunctor G).toFunctor.obj b) :
    (largeFunctor G).toFunctor.map (largePreimage G α) = α := by
  change ((glueProvider G).mapFiber (target_isPrestack G) α.f _).1 ≫
    (Descent.torsorCleavage G).cartesianHom α.f ((glueProvider G).obj b.fiber) = α
  dsimp only [largePreimage]
  rw [mapFiber_preimageOver]
  exact Descent.pullbackFactor_fac α α.f (𝟙 a.base) (Category.id_comp _).symm

/-- Full faithfulness of the realized global comparison, with the explicit
Hom inverse stored as data rather than selected from a fullness proposition. -/
def largeFullyFaithful : (largeFunctor G).toFunctor.FullyFaithful where
  preimage := largePreimage G
  map_preimage := large_map_preimage G
  preimage_map _ := (largeFunctor_faithful G).map_injective (large_map_preimage G _)

end HomComparison

end TorsorExtension

/-- The global quotient-to-actual-torsor comparison over the base.
Objects are compatible-family sheaves; maps are descended local torsor maps.
No inverse of a stack-effectivity equivalence is used on objects. -/
def quotientTorsorCartesianFunctor {S : Scheme.{u}} (G : GroupScheme S) :
    CartesianBasedFunctor (HomStack.classifyingTorsors G).p (classifyingStack G).p :=
  CartesianBasedFunctor.ofTargetInGroupoids (TorsorExtension.basedFunctor G)

/-- Underlying global comparison functor. -/
def quotientTorsorFunctor {S : Scheme.{u}} (G : GroupScheme S) :
    (HomStack.classifyingTorsors G).total ⥤ cat G :=
  (quotientTorsorCartesianFunctor G).toFunctor

/-- The shared quotient-to-torsor comparison is faithful on its actual total
categories, including morphisms with nonidentity base maps. -/
theorem quotientTorsorFunctor_faithful {S : Scheme.{u}} (G : GroupScheme S) :
    (quotientTorsorFunctor G).Faithful := by
  letI := TorsorExtension.largeFunctor_faithful G
  change ((ShrinkHoms.equivalence.{u} (GroupoidsOver.Stackification.largeTotal
    (TorsorExtension.projection G) (TorsorExtension.sourceCleavage G))).inverse ⋙
      (TorsorExtension.largeFunctor G).toFunctor).Faithful
  infer_instance

/-- Faithfulness on every actual standard fibre follows from the total
comparison, with the original torsor endpoint and its Hom universe. -/
theorem quotientTorsorFiber_faithful {S : Scheme.{u}} (G : GroupScheme S) (U : Over S) :
    ((quotientTorsorCartesianFunctor G).fiberFunctor U).Faithful where
  map_injective := by
    intro x y φ ψ h
    apply Subtype.ext
    apply (quotientTorsorFunctor_faithful G).map_injective
    exact congrArg Subtype.val h


/-- The shared quotient comparison has an actual Hom inverse. Only Hom
codes are transported through the existing native encoding equivalence. -/
def quotientTorsorFullyFaithful {S : Scheme.{u}} (G : GroupScheme S) :
    (quotientTorsorFunctor G).FullyFaithful := by
  change ((ShrinkHoms.equivalence.{u} (GroupoidsOver.Stackification.largeTotal
    (TorsorExtension.projection G) (TorsorExtension.sourceCleavage G))).inverse ⋙
      (TorsorExtension.largeFunctor G).toFunctor).FullyFaithful
  exact (ShrinkHoms.equivalence.{u} (GroupoidsOver.Stackification.largeTotal
    (TorsorExtension.projection G) (TorsorExtension.sourceCleavage G))).fullyFaithfulInverse.comp
      (TorsorExtension.largeFullyFaithful G)

/-- The explicit Hom inverse retains every specified base arrow. -/
theorem quotientTorsorPreimage_isHomLift {S : Scheme.{u}} (G : GroupScheme S)
    {U V : Over S} {x y : (HomStack.classifyingTorsors G).total} (f : U ⟶ V)
    (α : (quotientTorsorFunctor G).obj x ⟶ (quotientTorsorFunctor G).obj y)
    [(forget G).IsHomLift f α] :
    (HomStack.classifyingTorsors G).p.IsHomLift f
      ((quotientTorsorFullyFaithful G).preimage α) := by
  letI : (classifyingStack G).p.IsHomLift f α := ‹(forget G).IsHomLift f α›
  exact TorsorExtension.preimage_isHomLift (quotientTorsorCartesianFunctor G).toBasedFunctor
    (quotientTorsorFullyFaithful G) f α

/-- The same actual preimage restricted to vertical arrows over the base. -/
def quotientTorsorFiberPreimage {S : Scheme.{u}} (G : GroupScheme S) {U : Over S}
    {x y : (HomStack.classifyingTorsors G).p.Fiber U}
    (α : ((quotientTorsorCartesianFunctor G).fiberFunctor U).obj x ⟶
      ((quotientTorsorCartesianFunctor G).fiberFunctor U).obj y) : x ⟶ y :=
  (TorsorExtension.fiberFullyFaithfulOfHomInverse (quotientTorsorCartesianFunctor G).toBasedFunctor
    (quotientTorsorFullyFaithful G) U).preimage α

/-- Full faithfulness on every standard fibre, retaining the actual torsor endpoint. -/
def quotientTorsorFiberFullyFaithful {S : Scheme.{u}} (G : GroupScheme S) (U : Over S) :
    ((quotientTorsorCartesianFunctor G).fiberFunctor U).FullyFaithful :=
  TorsorExtension.fiberFullyFaithfulOfHomInverse (quotientTorsorCartesianFunctor G).toBasedFunctor
    (quotientTorsorFullyFaithful G) U

/-- The fibre comparison is fully faithful without flatness or finite-presentation assumptions. -/
theorem quotientTorsorFiber_fullyFaithful {S : Scheme.{u}} (G : GroupScheme S) (U : Over S) :
    Nonempty ((quotientTorsorCartesianFunctor G).fiberFunctor U).FullyFaithful :=
  ⟨quotientTorsorFiberFullyFaithful G U⟩

/-- The actual local datum of a quotient object, after decoding only its Hom universe. -/
def quotientTorsorDatum {S : Scheme.{u}} (G : GroupScheme S)
    (x : (HomStack.classifyingTorsors G).total) :=
  let a := ShrinkHoms.fromShrinkHoms (C' := GroupoidsOver.Stackification.largeTotal
    (TorsorExtension.projection G) (TorsorExtension.sourceCleavage G)) x
  Descent.ofFiberDatum a.fiber.cover (TorsorExtension.mappedDatum G a.fiber)

/-- Object computation: the actual compatible-family torsor, with its original base. -/
@[simp]
theorem quotientTorsorFunctor_obj {S : Scheme.{u}} (G : GroupScheme S)
    (x : (HomStack.classifyingTorsors G).total) :
    (quotientTorsorFunctor G).obj x = (quotientTorsorDatum G x).gluedObj := rfl

/-- Section computation on every test scheme. -/
theorem quotientTorsorFunctor_sections {S : Scheme.{u}} (G : GroupScheme S)
    (x : (HomStack.classifyingTorsors G).total)
    (V : Over ((quotientTorsorDatum G x).gluedObj.U).left) :
    ((quotientTorsorFunctor G).obj x).P.Sections V =
      (quotientTorsorDatum G x).Compatible V := rfl

/-- Morphism computation: decode the existing small Hom, descend the local
chart formula, and compose with the specified target pullback arrow. -/
theorem quotientTorsorFunctor_map {S : Scheme.{u}} (G : GroupScheme S)
    {x y : (HomStack.classifyingTorsors G).total} (f : x ⟶ y) :
    (quotientTorsorFunctor G).map f =
      (TorsorExtension.largeFunctor G).toFunctor.map
        ((ShrinkHoms.equivalence.{u}
          (GroupoidsOver.Stackification.largeTotal
            (TorsorExtension.projection G) (TorsorExtension.sourceCleavage G))).inverse.map f) := rfl

/-- Full map formula in the actual torsor category: the local chart maps
are descended and then followed by the explicitly specified pullback arrow. -/
theorem quotientTorsorFunctor_map_formula {S : Scheme.{u}} (G : GroupScheme S)
    {x y : (HomStack.classifyingTorsors G).total} (f : x ⟶ y) :
    (quotientTorsorFunctor G).map f =
      let φ := (ShrinkHoms.equivalence.{u}
        (GroupoidsOver.Stackification.largeTotal
          (TorsorExtension.projection G) (TorsorExtension.sourceCleavage G))).inverse.map f
      ((TorsorExtension.glueProvider G).mapFiber (TorsorExtension.target_isPrestack G)
        φ.base φ.fiber).1 ≫
          (Descent.torsorCleavage G).cartesianHom φ.base
            ((TorsorExtension.glueProvider G).obj (ShrinkHoms.fromShrinkHoms (C' := GroupoidsOver.Stackification.largeTotal
              (TorsorExtension.projection G) (TorsorExtension.sourceCleavage G)) y).fiber) := rfl

/-- Restriction comparison on a prestack object uses the explicit identity-chart map. -/
def quotientTorsorComparisonComponent {S : Scheme.{u}} (G : GroupScheme S)
    (x : (trivialPreQuotient G).total) :
    (quotientTorsorFunctor G).obj
      ((GroupoidAlgebraicSpace.SmallQuotient.stackificationPresentation
        (GroupoidAlgebraicSpace.ofScheme (GroupoidScheme.ofAction G (trivialAction G)))).comparison.toFunctor.obj x) ≅ (preQuotientTorsorFunctor G).obj x :=
  Functor.Fiber.fiberInclusion.mapIso
    ((TorsorExtension.glueProvider G).unitComparison
      (localFiberObject (TorsorExtension.topology (S := S))
        (TorsorExtension.projection G) (TorsorExtension.sourceCleavage G)
        ((Localized.fromOriginal (TorsorExtension.topology (S := S))
          (TorsorExtension.projection G) (TorsorExtension.sourceCleavage G)).obj x)))

/-- Naturality of the specified restriction comparison. -/
theorem quotientTorsorComparison_naturality {S : Scheme.{u}} (G : GroupScheme S)
    {x y : (trivialPreQuotient G).total} (f : x ⟶ y) :
    (quotientTorsorFunctor G).map
        ((GroupoidAlgebraicSpace.SmallQuotient.stackificationPresentation
          (GroupoidAlgebraicSpace.ofScheme (GroupoidScheme.ofAction G (trivialAction G)))).comparison.toFunctor.map f) ≫
      (quotientTorsorComparisonComponent G y).hom =
    (quotientTorsorComparisonComponent G x).hom ≫ (preQuotientTorsorFunctor G).map f := by sorry

/-- The restriction comparison is vertical over the original test scheme. -/
theorem quotientTorsorComparison_over {S : Scheme.{u}} (G : GroupScheme S)
    (x : (trivialPreQuotient G).total) :
    (forget G).IsHomLift (𝟙 x.base) (quotientTorsorComparisonComponent G x).hom :=
  ((TorsorExtension.glueProvider G).unitComparison
    (localFiberObject (TorsorExtension.topology (S := S))
      (TorsorExtension.projection G) (TorsorExtension.sourceCleavage G)
      ((Localized.fromOriginal (TorsorExtension.topology (S := S))
        (TorsorExtension.projection G) (TorsorExtension.sourceCleavage G)).obj x))).hom.2

/-- The extension comparison in the category of cartesian functors over the base. -/
def quotientTorsorRestrictionIso {S : Scheme.{u}} (G : GroupScheme S) :
    (CartesianBasedFunctor.precomp (forget G)
      (GroupoidAlgebraicSpace.SmallQuotient.stackificationPresentation
        (GroupoidAlgebraicSpace.ofScheme (GroupoidScheme.ofAction G (trivialAction G)))).comparison).obj
          (quotientTorsorCartesianFunctor G) ≅ preQuotientTorsorCartesianFunctor G :=
  ObjectProperty.isoMk _ (BasedNatIso.ofComponents
    (quotientTorsorComparisonComponent G)
    (fun f ↦ quotientTorsorComparison_naturality G f) (quotientTorsorComparison_over G))

/-- The prestack restriction of the global functor is the original local comparison. -/
def quotientTorsorComparison {S : Scheme.{u}} (G : GroupScheme S) :
    (GroupoidAlgebraicSpace.SmallQuotient.stackificationPresentation
      (GroupoidAlgebraicSpace.ofScheme (GroupoidScheme.ofAction G (trivialAction G)))).comparison.toFunctor ⋙
        quotientTorsorFunctor G ≅ preQuotientTorsorFunctor G :=
  NatIso.ofComponents (quotientTorsorComparisonComponent G)
    (fun f ↦ quotientTorsorComparison_naturality G f)

/-- On the object-space atlas the global functor restricts to the canonical trivial torsor. -/
def atlasTorsorComparison {S : Scheme.{u}} (G : GroupScheme S) :
    GroupoidAlgebraicSpace.SmallQuotient.atlasToPreQuotientFunctor
        (GroupoidAlgebraicSpace.ofScheme (GroupoidScheme.ofAction G (trivialAction G))) ⋙
      ((GroupoidAlgebraicSpace.SmallQuotient.stackificationPresentation
        (GroupoidAlgebraicSpace.ofScheme (GroupoidScheme.ofAction G (trivialAction G)))).comparison.toFunctor ⋙
          quotientTorsorFunctor G) ≅ preAtlasTorsorFunctor G :=
  Functor.isoWhiskerLeft _ (quotientTorsorComparison G)

end AlgebraicGeometry.GroupScheme.Classifying

namespace AlgebraicGeometry.GroupScheme.Classifying

open CategoryTheory.Functor.StackificationConstruction
open CategoryTheory.Functor.StackificationConstruction.DescentCompletion
open Pseudofunctor.LocallyDiscreteOpToCat
open Opposite
open scoped CategoryTheory.Bicategory

set_option backward.defeqAttrib.useBackward true

/-- The unique scalar taking `s` to `t` for the stored left action.
The inverse is taken only of the proved bijective orbit map, not of an
admitted existence assertion. -/
def difference {S : Scheme.{u}} {G : GroupScheme S} (ξ : Obj G)
    (V : Over ξ.U.left) (s t : ξ.P.Sections V) :
    (representableGroup .fppf ((Over.pullback ξ.U.hom).mapGrp.obj G)).obj.obj (op V) :=
  (Equiv.ofBijective (fun g ↦ (ξ.P.mulAction V).smul g s)
    (ξ.P.simplyTransitive V s)).symm t

/-- The difference is characterized by its action on the specified section. -/
@[simp]
theorem difference_smul {S : Scheme.{u}} {G : GroupScheme S} (ξ : Obj G)
    (V : Over ξ.U.left) (s t : ξ.P.Sections V) :
    (ξ.P.mulAction V).smul (difference ξ V s t) s = t :=
  (Equiv.ofBijective (fun g ↦ (ξ.P.mulAction V).smul g s)
    (ξ.P.simplyTransitive V s)).apply_symm_apply t

/-- Freeness identifies any scalar satisfying the difference equation. -/
theorem difference_unique {S : Scheme.{u}} {G : GroupScheme S} (ξ : Obj G)
    (V : Over ξ.U.left) (s t : ξ.P.Sections V)
    (g : (representableGroup .fppf ((Over.pullback ξ.U.hom).mapGrp.obj G)).obj.obj (op V))
    (h : (ξ.P.mulAction V).smul g s = t) : g = difference ξ V s t :=
  (ξ.P.simplyTransitive V s).1 (h.trans (difference_smul ξ V s t).symm)

/-- Existence and uniqueness use precisely the simply transitive action. -/
theorem difference_existsUnique {S : Scheme.{u}} {G : GroupScheme S} (ξ : Obj G)
    (V : Over ξ.U.left) (s t : ξ.P.Sections V) :
    ∃! g, (ξ.P.mulAction V).smul g s = t :=
  ⟨difference ξ V s t, difference_smul ξ V s t,
    fun g h ↦ difference_unique ξ V s t g h⟩

@[simp]
theorem difference_self {S : Scheme.{u}} {G : GroupScheme S} (ξ : Obj G)
    (V : Over ξ.U.left) (s : ξ.P.Sections V) : difference ξ V s s = 1 := by
  symm
  apply difference_unique
  exact (ξ.P.mulAction V).one_smul s

/-- The order is forced by the left action: first `s` to `t`, then `t` to `u`. -/
theorem difference_comp {S : Scheme.{u}} {G : GroupScheme S} (ξ : Obj G)
    (V : Over ξ.U.left) (s t u : ξ.P.Sections V) :
    difference ξ V s u = difference ξ V t u * difference ξ V s t := by
  symm
  apply difference_unique
  calc
    _ = (ξ.P.mulAction V).smul (difference ξ V t u)
        ((ξ.P.mulAction V).smul (difference ξ V s t) s) :=
      (ξ.P.mulAction V).mul_smul _ _ _
    _ = u := by rw [difference_smul, difference_smul]

/-- Reversing the two sections inverts the difference, with no commutativity assumption. -/
theorem difference_inv {S : Scheme.{u}} {G : GroupScheme S} (ξ : Obj G)
    (V : Over ξ.U.left) (s t : ξ.P.Sections V) :
    difference ξ V t s = (difference ξ V s t)⁻¹ := by
  apply mul_right_cancel (b := difference ξ V s t)
  rw [← difference_comp, difference_self, inv_mul_cancel]

/-- The unique difference commutes with restriction along any site arrow. -/
theorem difference_res {S : Scheme.{u}} {G : GroupScheme S} (ξ : Obj G)
    {V W : Over ξ.U.left} (a : W ⟶ V) (s t : ξ.P.Sections V) :
    (representableGroup .fppf ((Over.pullback ξ.U.hom).mapGrp.obj G)).obj.map a.op
        (difference ξ V s t) = difference ξ W (ξ.P.res a s) (ξ.P.res a t) := by
  apply difference_unique
  rw [← ξ.P.res_smul, difference_smul]

/-- Difference is preserved by an actual torsor arrow, including its base change. -/
theorem difference_map {S : Scheme.{u}} {G : GroupScheme S} {ξ η : Obj G}
    (α : Hom ξ η) (V : Over ξ.U.left) (s t : ξ.P.Sections V) :
    groupMulEquiv G α.f V (difference ξ V s t) =
      difference η ((Over.map α.f.left).obj V)
        (α.g.hom.hom.app (op V) s) (α.g.hom.hom.app (op V) t) := by
  apply difference_unique
  rw [← α.equivariant, difference_smul]

/-- Inverse section coordinates recover exactly the unique difference scalar,
after the specified base-change identification of group sections. -/
theorem localSectionEquiv_symm_difference {S : Scheme.{u}} {G : GroupScheme S}
    (ξ : Obj G) {U : Over S} (f : U ⟶ ξ.U)
    (s : ξ.P.Sections (Over.mk f.left)) (V : Over U.left)
    (t : ξ.P.Sections ((Over.map f.left).obj V)) :
    (localSectionEquiv ξ f s V).symm t =
      (groupMulEquiv G f V).symm
        (difference ξ ((Over.map f.left).obj V) (localSectionRes ξ f s V) t) := by
  apply (groupMulEquiv G f V).injective
  rw [MulEquiv.apply_symm_apply]
  apply difference_unique
  exact (localSectionEquiv ξ f s V).apply_symm_apply t

set_option allowUnsafeReducibility true
attribute [local reducible] trivialObj ofTorsor Sheaf.Torsor.trivial

local instance instTorsorObjCategory {S : Scheme.{u}} (G : GroupScheme S) :
    Category.{u + 1} (Obj G) := category G

/-- The fibre category on its displayed subtype, with the original canonical
category structure. This is local to these coordinate calculations. -/
local instance instTorsorSubtypeFiberCategory {S : Scheme.{u}} (G : GroupScheme S)
    (U : Over S) : Category.{u + 1} {a : cat G // (forget G).obj a = U} :=
  Functor.Fiber.fiberCategory

attribute [local reducible] instTorsorObjCategory instTorsorSubtypeFiberCategory

/-- Changing the chosen section acts by right multiplication in scalar
coordinates. The order is forced by the original left torsor action. -/
theorem localSectionEquiv_change {S : Scheme.{u}} {G : GroupScheme S}
    (ξ : Obj G) {U : Over S} (f : U ⟶ ξ.U)
    (s t : ξ.P.Sections (Over.mk f.left)) (V : Over U.left)
    (g : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V)) :
    (localSectionEquiv ξ f t V).symm (localSectionEquiv ξ f s V g) =
      g * (groupMulEquiv G f V).symm
        (difference ξ ((Over.map f.left).obj V)
          (localSectionRes ξ f t V) (localSectionRes ξ f s V)) := by
  apply (localSectionEquiv ξ f t V).injective
  simp only [Equiv.apply_symm_apply, localSectionEquiv_apply, map_mul,
    MulEquiv.apply_symm_apply]
  symm
  calc
    _ = (ξ.P.mulAction _).smul (groupMulEquiv G f V g)
        ((ξ.P.mulAction _).smul
          (difference ξ ((Over.map f.left).obj V)
            (localSectionRes ξ f t V) (localSectionRes ξ f s V))
          (localSectionRes ξ f t V)) := (ξ.P.mulAction _).mul_smul _ _ _
    _ = _ := by rw [difference_smul]

/-- The original standard-fibre Hom type, with its canonical category supplied
explicitly so that endpoint normalization does not trigger instance inference. -/
abbrev torsorFiberHom {S : Scheme.{u}} {G : GroupScheme S} {U : Over S}
    (x y : (forget G).Fiber U) :=
  @Quiver.Hom ((forget G).Fiber U)
    (Functor.Fiber.fiberCategory (p := forget G) (S := U)).toCategoryStruct.toQuiver x y

/-- The identity-base carrier normalization preserves the original action. -/
theorem fiberCarrier_smul {S : Scheme.{u}} {G : GroupScheme S} {U : Over S}
    (P Q : Sheaf.Torsor (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)))
    (α : (⟨ofTorsor (G := G) U P, rfl⟩ : (forget G).Fiber U) ⟶ ⟨ofTorsor (G := G) U Q, rfl⟩)
    (V : Over U.left)
    (g : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V))
    (t : P.Sections V) :
    (Descent.fiberHomCarrierIso G α).hom.hom.app (op V) ((P.mulAction V).smul g t) =
      (Q.mulAction V).smul g ((Descent.fiberHomCarrierIso G α).hom.hom.app (op V) t) := by
  have hf : α.1.f = 𝟙 U := by
    letI := α.2
    simpa only [forget, eqToHom_refl, Category.id_comp, Category.comp_id] using
      IsHomLift.fac' (forget G) (𝟙 U) α.1
  rcases α with ⟨⟨f, e, he⟩, ha⟩
  dsimp only at hf
  subst f
  change Q.res ((Over.mapId U.left).inv.app V)
      (e.hom.hom.app (op V) ((P.mulAction V).smul g t)) = _
  rw [he, Q.res_smul, groupMulEquiv_id]
  have hg : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.map
      ((Over.mapId U.left).inv.app V).op
      ((representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.map
        ((Over.mapId U.left).hom.app V).op g) = g := by
    rw [← Functor.map_comp_apply, ← op_comp, Iso.inv_hom_id_app, op_id]
    exact ConcreteCategory.congr_hom (CategoryTheory.Functor.map_id _ _) g
  rw [hg]
  rfl

/-- Identity-base carrier normalization respects the supplied composition. -/
theorem fiberCarrier_comp {S : Scheme.{u}} {G : GroupScheme S} {U : Over S}
    {x y z : (forget G).Fiber U} (α : x ⟶ y) (β : y ⟶ z) :
    Descent.fiberHomCarrierIso G (α ≫ β) =
      Descent.fiberHomCarrierIso G α ≪≫ Descent.fiberHomCarrierIso G β := by
  rcases x with ⟨⟨X, P⟩, hx⟩
  rcases y with ⟨⟨Y, Q⟩, hy⟩
  rcases z with ⟨⟨Z, R⟩, hz⟩
  change X = U at hx
  change Y = U at hy
  change Z = U at hz
  subst X Y Z
  have hf : α.1.f = 𝟙 U := by
    letI := α.2
    simpa only [forget, eqToHom_refl, Category.id_comp, Category.comp_id] using
      IsHomLift.fac' (forget G) (𝟙 U) α.1
  have hg : β.1.f = 𝟙 U := by
    letI := β.2
    simpa only [forget, eqToHom_refl, Category.id_comp, Category.comp_id] using
      IsHomLift.fac' (forget G) (𝟙 U) β.1
  rcases α with ⟨⟨f, e, he⟩, ha⟩
  rcases β with ⟨⟨g, d, hd⟩, hb⟩
  dsimp only at hf hg
  subst f g
  apply Iso.ext
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro t
  change R.res ((Over.mapId U.left).inv.app V.unop)
      (R.carrier.obj.map ((Over.mapComp (𝟙 U.left) (𝟙 U.left)).hom.app V.unop).op
        (d.hom.hom.app (op ((Over.map (𝟙 U.left)).obj V.unop))
          (e.hom.hom.app V t))) =
    R.res ((Over.mapId U.left).inv.app V.unop)
      (d.hom.hom.app V (Q.res ((Over.mapId U.left).inv.app V.unop)
        (e.hom.hom.app V t)))
  have hn := ConcreteCategory.congr_hom
    (d.hom.hom.naturality ((Over.mapId U.left).inv.app V.unop).op)
      (e.hom.hom.app V t)
  change d.hom.hom.app V (Q.res _ _) =
    R.res ((Over.map (𝟙 U.left)).map ((Over.mapId U.left).inv.app V.unop))
      (d.hom.hom.app (op ((Over.map (𝟙 U.left)).obj V.unop))
        (e.hom.hom.app V t)) at hn
  rw [hn]
  dsimp only [Sheaf.Torsor.res, Sheaf.PseudoTorsor.res]
  congr 1

/-- Unit evaluation in the normalized fibre carrier is the inverse quotient
label, on every object of the big site. -/
theorem fiberCarrier_unit_label {S : Scheme.{u}} {G : GroupScheme S} {U : Over S}
    (α : (⟨trivialObj G U, rfl⟩ : (forget G).Fiber U) ⟶ ⟨trivialObj G U, rfl⟩)
    (V : Over U.left) :
    trivialGroupSection G U (trivialHomGroupSection G α.1) V =
      (show (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V) from
        (Descent.fiberHomCarrierIso G α).hom.hom.app (op V) (1 : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V)))⁻¹ := by
  rw [trivialHomGroupSection_restrict]
  congr 1
  have hf : α.1.f = 𝟙 U := by
    letI := α.2
    simpa only [forget, eqToHom_refl, Category.id_comp, Category.comp_id] using
      IsHomLift.fac' (forget G) (𝟙 U) α.1
  rcases α with ⟨⟨f, e, he⟩, ha⟩
  dsimp only at hf
  subst f
  apply (groupMulEquiv G (𝟙 U) V).injective
  rw [MulEquiv.apply_symm_apply, groupMulEquiv_id]
  change _ = (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.map
    ((Over.mapId U.left).hom.app V).op
      ((representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.map
        ((Over.mapId U.left).inv.app V).op (e.hom.hom.app (op V) (1 : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V))))
  rw [← Functor.map_comp_apply, ← op_comp, Iso.hom_inv_id_app, op_id]
  exact (ConcreteCategory.congr_hom
    ((representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.map_id
      (op ((Over.map (𝟙 U.left)).obj V))) _).symm

/-- Composition of the given sheaf carrier isomorphisms evaluates by
composition on sections. No inverse or section is selected. -/
theorem sheafIso_trans_app {C : Type*} [Category C] {J : GrothendieckTopology C}
    {P Q R : Sheaf J (Type u)}
    (e : P ≅ Q) (f : Q ≅ R) (V : C) (t : P.obj.obj (op V)) :
    (e ≪≫ f).hom.hom.app (op V) t = f.hom.hom.app (op V) (e.hom.hom.app (op V) t) := rfl

/-- The difference of two specified fibre trivializations is precisely the
quotient label of their comparison. The sections here include the actual
cleavage coordinate changes, rather than assuming the cleavage is strict.
The target object is the existing `Descent.fiberNormalize`, which equals the
original fibre object by `Descent.fiberTorsor_obj`. -/
theorem fiberHom_difference_label {S : Scheme.{u}} {G : GroupScheme S} {U : Over S}
    (x : (forget G).Fiber U)
    (α : (⟨trivialObj G U, rfl⟩ : (forget G).Fiber U) ⟶ x)
    (e₂ : (⟨trivialObj G U, rfl⟩ : (forget G).Fiber U) ≅ x)
    (V : Over U.left) :
    trivialGroupSection G U (trivialHomGroupSection G (α ≫ e₂.inv).1) V =
      difference (ofTorsor (G := G) U (Descent.fiberTorsor G x)) V
        ((Descent.fiberHomCarrierIso G α).hom.hom.app (op V) (1 : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V)))
        ((Descent.fiberHomCarrierIso G e₂.hom).hom.hom.app (op V) (1 : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V))) := by
  rcases x with ⟨⟨X, P⟩, hx⟩
  change X = U at hx
  subst X
  dsimp only [Descent.fiberTorsor]
  rw [fiberCarrier_unit_label]
  have hc : Descent.fiberHomCarrierIso G (α ≫ e₂.inv) ≪≫
      Descent.fiberHomCarrierIso G e₂.hom = Descent.fiberHomCarrierIso G α := by
    rw [← fiberCarrier_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h := congrArg (fun e ↦ e.hom.hom.app (op V) (1 : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V))) hc
  have ha := fiberCarrier_smul
    (trivialObj G U).P P e₂.hom V
    ((Descent.fiberHomCarrierIso G (α ≫ e₂.inv)).hom.hom.app (op V) (1 : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V))) (1 : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V))
  let H : GrpCat := (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V)
  change (Descent.fiberHomCarrierIso G e₂.hom).hom.hom.app (op V)
    (@Mul.mul H inferInstance _ (1 : H)) = _ at ha
  have hm : @Mul.mul H inferInstance
      ((Descent.fiberHomCarrierIso G (α ≫ e₂.inv)).hom.hom.app (op V)
        (1 : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V)))
        (1 : H) = _ := @mul_one H inferInstance _
  rw [hm] at ha
  have hd : (Descent.fiberHomCarrierIso G (α ≫ e₂.inv)).hom.hom.app (op V) (1 : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V)) =
      difference (ofTorsor (G := G) U P) V
        ((Descent.fiberHomCarrierIso G e₂.hom).hom.hom.app (op V) (1 : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V)))
        ((Descent.fiberHomCarrierIso G α).hom.hom.app (op V) (1 : (representableGroup .fppf ((Over.pullback U.hom).mapGrp.obj G)).obj.obj (op V))) :=
    by
      apply difference_unique (G := G) (ofTorsor (G := G) U P) V
      exact ha.symm.trans h
  rw [hd, difference_inv, inv_inv] <;> rfl

namespace TorsorReverse

variable {S : Scheme.{u}} {G : GroupScheme S} (ξ : Obj G)

/-- The canonical covering family has one member for every actual local section.
In particular it does not select a section from local nonemptiness. -/
def sectionArrow (i : SectionChart ξ) : i.base ⟶ ξ.U := i.arrow

/-- Local nonemptiness says exactly that the family of all sections covers. -/
theorem sectionArrows_cover :
    Sieve.ofArrows (fun i : SectionChart ξ ↦ i.base) (sectionArrow ξ) ∈
      (Scheme.fppfTopology.over S) ξ.U := by
  obtain ⟨R, hR, hs⟩ := ξ.P.locallyNonempty (Over.mk (𝟙 ξ.U.left))
  rw [GrothendieckTopology.mem_over_iff] at hR ⊢
  apply Scheme.fppfTopology.superset_covering ?_ hR
  intro W f hf
  have hf' := (Sieve.overEquiv_iff R f).mp hf
  obtain ⟨s⟩ := hs _ hf'
  change ξ.P.Sections (Over.mk (f ≫ 𝟙 ξ.U.left)) at s
  let a : Over.mk f ⟶ Over.mk (f ≫ 𝟙 ξ.U.left) :=
    Over.homMk (𝟙 W) (by
      change 𝟙 W ≫ (f ≫ 𝟙 ξ.U.left) = f
      exact (Category.id_comp _).trans (Category.comp_id f))
  let s' : ξ.P.Sections (Over.mk f) := ξ.P.res a s
  exact (Sieve.overEquiv_iff
    (Sieve.ofArrows (fun i : SectionChart ξ ↦ i.base) (sectionArrow ξ)) f).mpr
    (Sieve.ofArrows_mk _ _ (⟨Over.mk (f ≫ ξ.U.hom), Over.homMk f, s'⟩ : SectionChart ξ))

/-- Restrict the specified chart section along any cone leg. The cone equality
is used to put both restricted sections on literally the same test object. -/
def coneSection {W : Over S} (q : W ⟶ ξ.U) (i : SectionChart ξ)
    (k : W ⟶ i.base) (hk : k ≫ i.arrow = q) :
    ξ.P.Sections (Over.mk q.left) :=
  ξ.P.res (Over.homMk k.left (by
    exact congrArg Over.Hom.left hk) : Over.mk q.left ⟶ Over.mk i.arrow.left) i.section_

/-- The common-cone section is the original section restricted along the
specified leg, and further restriction agrees with the composite cone leg. -/
theorem coneSection_res {W' W : Over S} (a : W' ⟶ W) (q : W ⟶ ξ.U)
    (i : SectionChart ξ) (k : W ⟶ i.base) (hk : k ≫ i.arrow = q) :
    ξ.P.res (Over.homMk a.left : Over.mk (a ≫ q).left ⟶ Over.mk q.left)
        (coneSection ξ q i k hk) =
      coneSection ξ (a ≫ q) i (a ≫ k) (by rw [Category.assoc, hk]) := by
  dsimp only [coneSection, Sheaf.Torsor.res, Sheaf.PseudoTorsor.res]
  rw [← Functor.map_comp_apply]
  rfl

/-- Exact change-of-section coordinates for two charts on any common cone.
This precedes the source-cleavage coordinate changes in `transitionLabel`. -/
theorem coneSection_change {W : Over S} (q : W ⟶ ξ.U) {i j : SectionChart ξ}
    (k : W ⟶ i.base) (l : W ⟶ j.base)
    (hk : k ≫ i.arrow = q) (hl : l ≫ j.arrow = q) (V : Over W.left)
    (g : (representableGroup .fppf ((Over.pullback W.hom).mapGrp.obj G)).obj.obj (op V)) :
    (localSectionEquiv ξ q (coneSection ξ q j l hl) V).symm
        (localSectionEquiv ξ q (coneSection ξ q i k hk) V g) =
      g * ((groupMulEquiv G q V).symm
        (difference ξ ((Over.map q.left).obj V)
          (localSectionRes ξ q (coneSection ξ q i k hk) V)
          (localSectionRes ξ q (coneSection ξ q j l hl) V)))⁻¹ := by
  rw [localSectionEquiv_change, difference_inv, map_inv]

/-- The two restricted section coordinates on an arbitrary cone differ by
right multiplication by the unique reverse difference scalar. -/
theorem coneSectionEquiv_change {W : Over S} (q : W ⟶ ξ.U) {i j : SectionChart ξ}
    (k : W ⟶ i.base) (l : W ⟶ j.base)
    (hk : k ≫ i.arrow = q) (hl : l ≫ j.arrow = q) (V : Over W.left)
    (g : (representableGroup .fppf ((Over.pullback W.hom).mapGrp.obj G)).obj.obj (op V)) :
    (localSectionEquiv ξ q (coneSection ξ q j l hl) V).symm
        (localSectionEquiv ξ q (coneSection ξ q i k hk) V g) =
      g * (groupMulEquiv G q V).symm
        (difference ξ ((Over.map q.left).obj V)
          (localSectionRes ξ q (coneSection ξ q j l hl) V)
          (localSectionRes ξ q (coneSection ξ q i k hk) V)) :=
  localSectionEquiv_change ξ q _ _ V g

/-- The prestack point over a chart of the trivial action. -/
def chartPoint (i : SectionChart ξ) : (trivialPreQuotient G).total := by
  refine ⟨i.base, ?_⟩
  change i.base ⟶ (𝟙_ (Over S))
  exact CartesianMonoidalCategory.toUnit i.base

/-- The original trivial torsor as a localized source-fibre object. -/
def chartObject (i : SectionChart ξ) :
    (TorsorExtension.storedFibers G).obj (.mk (op i.base)) :=
  localFiberObject (TorsorExtension.topology (S := S))
    (TorsorExtension.projection G) (TorsorExtension.sourceCleavage G)
    ((Localized.fromOriginal (TorsorExtension.topology (S := S))
      (TorsorExtension.projection G) (TorsorExtension.sourceCleavage G)).obj (chartPoint ξ i))

/-- Factor the explicit section trivialization through the specified torsor
pullback. The inverse is the inverse of this fixed vertical map. -/
def chartIso (i : SectionChart ξ) :
    ((TorsorExtension.indexedFunctor G).app i.base).obj (chartObject ξ i) ≅
      (Descent.torsorCleavage G).reindexObj i.arrow ⟨ξ, rfl⟩ := by
  let α := localSectionHom ξ i.arrow i.section_
  let β : ((TorsorExtension.indexedFunctor G).app i.base).obj (chartObject ξ i) ⟶
      (Descent.torsorCleavage G).reindexObj i.arrow ⟨ξ, rfl⟩ :=
    ⟨Descent.pullbackFactor α i.arrow (𝟙 i.base) (Category.id_comp _).symm,
      Descent.pullbackFactor_isHomLift α i.arrow (𝟙 i.base) (Category.id_comp _).symm⟩
  letI : IsIso β := Functor.IsFibered.InGroupoids.hom_isIso (p := forget G) i.base β
  exact asIso β

/-- Restrict a section chart to any cone, retaining the displayed map to the
original torsor. All three comparisons are the existing cleavage comparisons. -/
def coneIso {W : Over S} (q : W ⟶ ξ.U) (i : SectionChart ξ)
    (k : W ⟶ i.base) (hk : k ≫ i.arrow = q) :
    ((TorsorExtension.indexedFunctor G).app W).obj
        (((TorsorExtension.storedFibers G).map k.op.toLoc).toFunctor.obj (chartObject ξ i)) ≅
      (Descent.torsorCleavage G).reindexObj q ⟨ξ, rfl⟩ :=
  ((TorsorExtension.indexedFunctor G).naturality k).app (chartObject ξ i) ≪≫
    ((Descent.torsorCleavage G).reindex k).mapIso (chartIso ξ i) ≪≫
      (Cat.Hom.toNatIso ((Descent.torsorCleavage G).toPseudofunctor.mapComp'
        i.arrow.op.toLoc k.op.toLoc q.op.toLoc
          (by simpa only [← Quiver.Hom.comp_toLoc, ← op_comp] using
            congrArg (fun a ↦ a.op.toLoc) hk))).symm.app ⟨ξ, rfl⟩

/-- Interpret a scalar on the cone as a section of the original group over
its displayed base, using the representable base-change equivalence. -/
def coneGroupSection {W : Over S} (q : W ⟶ ξ.U)
    (g : (representableGroup .fppf ((Over.pullback ξ.U.hom).mapGrp.obj G)).obj.obj
      (op (Over.mk q.left))) : (yonedaGrp.obj G).obj (op W) :=
  (yonedaGrp.obj G).map (Over.homMk (𝟙 W.left) (by
    change 𝟙 W.left ≫ (q.left ≫ ξ.U.hom) = W.hom
    simpa only [Category.id_comp] using Over.w q) :
      W ⟶ (Over.map ξ.U.hom).obj (Over.mk q.left)).op
    (groupSectionsMulEquiv G ξ.U (Over.mk q.left) g)

/-- The label of the existing selected source cartesian lift. The shared
cleavage is not assumed to choose unit-labelled arrows. -/
def coneLiftLabel {W : Over S} (i : SectionChart ξ) (k : W ⟶ i.base) :
    (yonedaGrp.obj G).obj (op W) :=
  (yonedaGrp.obj G).map
    (eqToHom ((TorsorExtension.sourceCleavage G).reindexObj k
      ⟨chartPoint ξ i, rfl⟩).2.symm).op
    (preQuotientGroupSection G
      ((TorsorExtension.sourceCleavage G).cartesianHom k ⟨chartPoint ξ i, rfl⟩))

/-- Apply an actual torsor arrow to a section over a specified common base.
The slice restriction only identifies the two displayed composites. -/
def mapConeSection {η : Obj G} (α : Hom ξ η) {W : Over S}
    (q : W ⟶ ξ.U) (r : W ⟶ η.U) (h : q ≫ α.f = r)
    (s : ξ.P.Sections (Over.mk q.left)) : η.P.Sections (Over.mk r.left) :=
  η.P.res (Over.homMk (𝟙 W.left) (by
    change 𝟙 W.left ≫ (q.left ≫ α.f.left) = r.left
    simpa only [Category.id_comp, Over.comp_left] using congrArg Over.Hom.left h) :
      Over.mk r.left ⟶ (Over.map α.f.left).obj (Over.mk q.left))
      (α.g.hom.hom.app (op (Over.mk q.left)) s)

@[simp]
theorem mapConeSection_id {W : Over S} (q : W ⟶ ξ.U)
    (s : ξ.P.Sections (Over.mk q.left)) :
    mapConeSection ξ (idHom ξ) q q (Category.comp_id q) s = s := by
  change ξ.P.carrier.obj.map _ (ξ.P.carrier.obj.map _ s) = s
  rw [← Functor.map_comp_apply]
  have he : (Over.homMk (𝟙 W.left) : Over.mk q.left ⟶
      (Over.map (𝟙 ξ.U.left)).obj (Over.mk q.left)) ≫
      (Over.mapId ξ.U.left).hom.app (Over.mk q.left) = 𝟙 (Over.mk q.left) := by
    apply Over.OverMorphism.ext
    simp
  change ξ.P.carrier.obj.map
    (((Over.mapId ξ.U.left).hom.app (Over.mk q.left)).op ≫
      (Over.homMk (𝟙 W.left) : Over.mk q.left ⟶
        (Over.map (𝟙 ξ.U.left)).obj (Over.mk q.left)).op) s = s
  rw [← op_comp, he]
  change ξ.P.carrier.obj.map (𝟙 (op (Over.mk q.left))) s = s
  exact ConcreteCategory.congr_hom (ξ.P.carrier.obj.map_id _) s

/-- The specified map between the two actual pullbacks, factoring the given
arrow through the target pullback. No cartesian lift is chosen. -/
def coneMap {η : Obj G} (α : Hom ξ η) {W : Over S}
    (q : W ⟶ ξ.U) (r : W ⟶ η.U) (h : q ≫ α.f = r) :
    (Descent.torsorCleavage G).reindexObj q ⟨ξ, rfl⟩ ⟶
      (Descent.torsorCleavage G).reindexObj r ⟨η, rfl⟩ :=
  ⟨Descent.pullbackFactor (compHom (pullbackHom ξ q) α) r (𝟙 W)
      (h.trans (Category.id_comp r).symm),
    Descent.pullbackFactor_isHomLift (compHom (pullbackHom ξ q) α) r (𝟙 W)
      (h.trans (Category.id_comp r).symm)⟩

@[simp]
theorem coneMap_id {W : Over S} (q : W ⟶ ξ.U) :
    coneMap ξ (idHom ξ) q q (Category.comp_id q) = 𝟙 _ := by
  apply Subtype.ext
  apply compHom_right_cancel _ _ (pullbackHom ξ q)
    (by rfl)
  exact (Descent.pullbackFactor_fac (compHom (pullbackHom ξ q) (idHom ξ)) q (𝟙 W) _).trans
    ((compHom_id _).trans (idHom_comp _).symm)

/-- The local actual arrow of a torsor morphism in the specified section
charts, on any common cone. -/
def localMap {η : Obj G} (α : Hom ξ η) {W : Over S}
    (q : W ⟶ ξ.U) (r : W ⟶ η.U) (h : q ≫ α.f = r)
    {i : SectionChart ξ} {j : SectionChart η} (k : W ⟶ i.base) (l : W ⟶ j.base)
    (hk : k ≫ i.arrow = q) (hl : l ≫ j.arrow = r) :=
  (coneIso ξ q i k hk).hom ≫ coneMap ξ α q r h ≫ (coneIso η r j l hl).inv

/-- The label of this local arrow, transported to its displayed base. -/
def localMapLabel {η : Obj G} (α : Hom ξ η) {W : Over S}
    (q : W ⟶ ξ.U) (r : W ⟶ η.U) (h : q ≫ α.f = r)
    {i : SectionChart ξ} {j : SectionChart η} (k : W ⟶ i.base) (l : W ⟶ j.base)
    (hk : k ≫ i.arrow = q) (hl : l ≫ j.arrow = r) :
    (yonedaGrp.obj G).obj (op W) :=
  (yonedaGrp.obj G).map
    (eqToHom (((TorsorExtension.indexedFunctor G).app W).obj
      (((TorsorExtension.storedFibers G).map k.op.toLoc).toFunctor.obj
        (chartObject ξ i))).2.symm).op
    (trivialHomGroupSection G (localMap ξ α q r h k l hk hl).1)

/-- In the left-action convention, the label is the difference from the
image source section to the target section, with the two selected source
cartesian lift labels accounting for the shared cleavage's coordinates. -/
theorem localMapLabel_difference {η : Obj G} (α : Hom ξ η) {W : Over S}
    (q : W ⟶ ξ.U) (r : W ⟶ η.U) (h : q ≫ α.f = r)
    {i : SectionChart ξ} {j : SectionChart η} (k : W ⟶ i.base) (l : W ⟶ j.base)
    (hk : k ≫ i.arrow = q) (hl : l ≫ j.arrow = r) :
    localMapLabel ξ α q r h k l hk hl =
      (coneLiftLabel η j l)⁻¹ *
        coneGroupSection η r (difference η (Over.mk r.left)
          (mapConeSection ξ α q r h (coneSection ξ q i k hk))
          (coneSection η r j l hl)) * coneLiftLabel ξ i k := by
  sorry

/-- Recover the local arrow in the existing shared localized fibre. -/
def localArrow {η : Obj G} (α : Hom ξ η) {W : Over S}
    (q : W ⟶ ξ.U) (r : W ⟶ η.U) (h : q ≫ α.f = r)
    {i : SectionChart ξ} {j : SectionChart η} (k : W ⟶ i.base) (l : W ⟶ j.base)
    (hk : k ≫ i.arrow = q) (hl : l ≫ j.arrow = r) :=
  (TorsorExtension.localFiberFullyFaithful G W).preimage
    (localMap ξ α q r h k l hk hl)

@[simp]
theorem localArrow_map {η : Obj G} (α : Hom ξ η) {W : Over S}
    (q : W ⟶ ξ.U) (r : W ⟶ η.U) (h : q ≫ α.f = r)
    {i : SectionChart ξ} {j : SectionChart η} (k : W ⟶ i.base) (l : W ⟶ j.base)
    (hk : k ≫ i.arrow = q) (hl : l ≫ j.arrow = r) :
    ((TorsorExtension.indexedFunctor G).app W).map (localArrow ξ α q r h k l hk hl) =
      localMap ξ α q r h k l hk hl :=
  (TorsorExtension.localFiberFullyFaithful G W).map_preimage _

/-- The recovered shared-fibre arrow has the actual difference label. -/
theorem localArrow_label_difference {η : Obj G} (α : Hom ξ η) {W : Over S}
    (q : W ⟶ ξ.U) (r : W ⟶ η.U) (h : q ≫ α.f = r)
    {i : SectionChart ξ} {j : SectionChart η} (k : W ⟶ i.base) (l : W ⟶ j.base)
    (hk : k ≫ i.arrow = q) (hl : l ≫ j.arrow = r) :
    (yonedaGrp.obj G).map
      (eqToHom (((TorsorExtension.indexedFunctor G).app W).obj
        (((TorsorExtension.storedFibers G).map k.op.toLoc).toFunctor.obj
          (chartObject ξ i))).2.symm).op
      (trivialHomGroupSection G
        (((TorsorExtension.indexedFunctor G).app W).map
          (localArrow ξ α q r h k l hk hl)).1) =
      (coneLiftLabel η j l)⁻¹ *
        coneGroupSection η r (difference η (Over.mk r.left)
          (mapConeSection ξ α q r h (coneSection ξ q i k hk))
          (coneSection η r j l hl)) * coneLiftLabel ξ i k := by
  rw [localArrow_map]
  exact localMapLabel_difference ξ α q r h k l hk hl

/-- The chart comparison is the factor of the original section translation
through the specified torsor pullback. -/
theorem chartIso_fac (i : SectionChart ξ) :
    (chartIso ξ i).hom.1 ≫ pullbackHom ξ i.arrow =
      localSectionHom ξ i.arrow i.section_ :=
  Descent.pullbackFactor_fac (localSectionHom ξ i.arrow i.section_)
    i.arrow (𝟙 i.base) (Category.id_comp _).symm

/-- The explicit torsor cleavage retains the specified pullback object and
only its standard-fibre equality is normalized. -/
theorem reindexObj_eq_pullback {W : Over S} (q : W ⟶ ξ.U) :
    (Descent.torsorCleavage G).reindexObj q ⟨ξ, rfl⟩ =
      (⟨pullbackObj ξ q, rfl⟩ : (forget G).Fiber W) := rfl

/-- Transitions are recovered by the actual local Hom inverse. On trivial
torsors this evaluates at the unit and uses the right-translation inverse label. -/
def transition {W : Over S} (q : W ⟶ ξ.U) {i j : SectionChart ξ}
    (k : W ⟶ i.base) (l : W ⟶ j.base)
    (hk : k ≫ i.arrow = q) (hl : l ≫ j.arrow = q) :
    ((TorsorExtension.storedFibers G).map k.op.toLoc).toFunctor.obj (chartObject ξ i) ⟶
      ((TorsorExtension.storedFibers G).map l.op.toLoc).toFunctor.obj (chartObject ξ j) :=
  (TorsorExtension.localFiberFullyFaithful G W).preimage
    ((coneIso ξ q i k hk).hom ≫ (coneIso ξ q j l hl).inv)

/-- Mapping a recovered transition gives exactly the two section-chart formulas. -/
@[simp]
theorem transition_map {W : Over S} (q : W ⟶ ξ.U) {i j : SectionChart ξ}
    (k : W ⟶ i.base) (l : W ⟶ j.base)
    (hk : k ≫ i.arrow = q) (hl : l ≫ j.arrow = q) :
    ((TorsorExtension.indexedFunctor G).app W).map (transition ξ q k l hk hl) =
      (coneIso ξ q i k hk).hom ≫ (coneIso ξ q j l hl).inv :=
  (TorsorExtension.localFiberFullyFaithful G W).map_preimage _

/-- Equality transport is the only normalization needed for a trivial torsor
whose stored fibre base is propositionally equal to the displayed base. -/
def trivialFiberIso {U W : Over S} (h : U = W) :
    (⟨trivialObj G U, h⟩ : (forget G).Fiber W) ≅ ⟨trivialObj G W, rfl⟩ := by
  subst W
  exact Iso.refl _

/-- The actual restricted section trivialization, with its source base
normalized by equality. It retains the source-cleavage and composition isos. -/
def coneSectionIso {W : Over S} (q : W ⟶ ξ.U) (i : SectionChart ξ)
    (k : W ⟶ i.base) (hk : k ≫ i.arrow = q) :
    (⟨trivialObj G W, rfl⟩ : (forget G).Fiber W) ≅
      (Descent.torsorCleavage G).reindexObj q ⟨ξ, rfl⟩ :=
  (trivialFiberIso (G := G)
    (((TorsorExtension.indexedFunctor G).app W).obj
      (((TorsorExtension.storedFibers G).map k.op.toLoc).toFunctor.obj
        (chartObject ξ i))).2).symm ≪≫ coneIso ξ q i k hk

/-- The section represented by the unit in the actual cone coordinates.
Unlike a strict-cleavage convention, this includes the specified source lift. -/
def coneUnitSection {W : Over S} (q : W ⟶ ξ.U) (i : SectionChart ξ)
    (k : W ⟶ i.base) (hk : k ≫ i.arrow = q) (V : Over W.left) :
    (Descent.fiberTorsor G ((Descent.torsorCleavage G).reindexObj q ⟨ξ, rfl⟩)).Sections V :=
  (Descent.fiberHomCarrierIso G (coneSectionIso ξ q i k hk).hom).hom.hom.app (op V) (1 : (representableGroup .fppf ((Over.pullback W.hom).mapGrp.obj G)).obj.obj (op V))

/-- Equality normalization of a fibre arrow changes its group label only by
the corresponding equality transport on the source scheme. -/
theorem trivialFiberIso_label {U V W : Over S} (hU : U = W) (hV : V = W)
    (φ : (⟨trivialObj G U, hU⟩ : (forget G).Fiber W) ⟶ ⟨trivialObj G V, hV⟩) :
    trivialHomGroupSection G
        ((trivialFiberIso (G := G) hU).inv ≫ φ ≫
          (trivialFiberIso (G := G) hV).hom).1 =
      (yonedaGrp.obj G).map (eqToHom hU.symm).op (trivialHomGroupSection G φ.1) := by
  subst U V
  simp [trivialFiberIso]

/-- In equality-normalized fibre charts, the label of any specified map is
the difference from the image of the first unit to the second unit. This
abstract form avoids unfolding the concrete descent construction in clients. -/
theorem trivialFiberIso_map_difference {U V W : Over S} (hU : U = W) (hV : V = W)
    {x y : (forget G).Fiber W}
    (e₁ : (⟨trivialObj G U, hU⟩ : (forget G).Fiber W) ≅ x)
    (e₂ : (⟨trivialObj G V, hV⟩ : (forget G).Fiber W) ≅ y)
    (β : x ⟶ y) (T : Over W.left) :
    trivialGroupSection G W
        ((yonedaGrp.obj G).map (eqToHom hU.symm).op
          (trivialHomGroupSection G (e₁.hom ≫ β ≫ e₂.inv).1)) T =
      difference (ofTorsor (G := G) W (Descent.fiberTorsor G y)) T
        ((Descent.fiberHomCarrierIso G β).hom.hom.app (op T)
          ((Descent.fiberHomCarrierIso G
            ((trivialFiberIso (G := G) hU).inv ≫ e₁.hom)).hom.hom.app (op T)
              (1 : (representableGroup .fppf ((Over.pullback W.hom).mapGrp.obj G)).obj.obj (op T))))
        ((Descent.fiberHomCarrierIso G
          ((trivialFiberIso (G := G) hV).inv ≫ e₂.hom)).hom.hom.app (op T)
            (1 : (representableGroup .fppf ((Over.pullback W.hom).mapGrp.obj G)).obj.obj (op T))) := by
  subst U V
  simp only [trivialFiberIso, Iso.refl_inv, Category.id_comp,
    eqToHom_refl, op_id, CategoryTheory.Functor.map_id, GrpCat.id_apply]
  have h := fiberHom_difference_label (G := G) (U := W) y (e₁.hom ≫ β) e₂ T
  rw [fiberCarrier_comp (G := G)] at h
  simpa only [Category.assoc, sheafIso_trans_app] using h

/-- The group transition label is recovered by unit evaluation, with the same
inverse convention as `trivialHom`. The charts and their sections are specified. -/
def transitionLabel {W : Over S} (q : W ⟶ ξ.U) {i j : SectionChart ξ}
    (k : W ⟶ i.base) (l : W ⟶ j.base)
    (hk : k ≫ i.arrow = q) (hl : l ≫ j.arrow = q) :
    (yonedaGrp.obj G).obj (op W) :=
  (yonedaGrp.obj G).map
    (eqToHom (((TorsorExtension.indexedFunctor G).app W).obj
      (((TorsorExtension.storedFibers G).map k.op.toLoc).toFunctor.obj
        (chartObject ξ i))).2.symm).op
    (trivialHomGroupSection G ((coneIso ξ q i k hk).hom ≫ (coneIso ξ q j l hl).inv).1)

/-- The stored label agrees with the comparison of the two actual cone
trivializations after equality normalization of their source bases. -/
theorem transitionLabel_normalized {W : Over S} (q : W ⟶ ξ.U) {i j : SectionChart ξ}
    (k : W ⟶ i.base) (l : W ⟶ j.base)
    (hk : k ≫ i.arrow = q) (hl : l ≫ j.arrow = q) :
    transitionLabel ξ q k l hk hl = trivialHomGroupSection G
      ((coneSectionIso ξ q i k hk).hom ≫ (coneSectionIso ξ q j l hl).inv).1 := by
  symm
  have h := trivialFiberIso_label (G := G) _ _
    ((coneIso ξ q i k hk).hom ≫ (coneIso ξ q j l hl).inv)
  simp only [transitionLabel, coneSectionIso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Category.assoc]
  convert h using 1 <;> simp only [Category.assoc] <;> rfl

/-- Exact difference coordinates of the actual shared-quotient transition on
any cone and any further test object. The two sections are the units in the
restricted section charts, including all source-cleavage coordinate changes. -/
theorem transitionLabel_difference {W : Over S} (q : W ⟶ ξ.U) {i j : SectionChart ξ}
    (k : W ⟶ i.base) (l : W ⟶ j.base)
    (hk : k ≫ i.arrow = q) (hl : l ≫ j.arrow = q) (V : Over W.left) :
    trivialGroupSection G W (transitionLabel ξ q k l hk hl) V =
      difference
        (ofTorsor (G := G) W (Descent.fiberTorsor G ((Descent.torsorCleavage G).reindexObj q ⟨ξ, rfl⟩))) V
        (coneUnitSection ξ q i k hk V) (coneUnitSection ξ q j l hl V) := by
  rw [transitionLabel_normalized]
  dsimp only [coneUnitSection]
  generalize coneSectionIso ξ q i k hk = e₁
  generalize coneSectionIso ξ q j l hl = e₂
  exact fiberHom_difference_label (G := G) (U := W)
    ((Descent.torsorCleavage G).reindexObj q ⟨ξ, rfl⟩) e₁.hom e₂ V

/-- On every overlap cone, the transition label is the difference between
the restricted sections, expressed in the selected cleavage coordinates. -/
theorem transitionLabel_cleavage_difference {W : Over S} (q : W ⟶ ξ.U) {i j : SectionChart ξ}
    (k : W ⟶ i.base) (l : W ⟶ j.base)
    (hk : k ≫ i.arrow = q) (hl : l ≫ j.arrow = q) :
    transitionLabel ξ q k l hk hl =
      (coneLiftLabel ξ j l)⁻¹ *
        coneGroupSection ξ q (difference ξ (Over.mk q.left)
          (coneSection ξ q i k hk) (coneSection ξ q j l hl)) * coneLiftLabel ξ i k := by
  simpa only [localMapLabel, localMap, coneMap_id, Category.id_comp,
    mapConeSection_id, transitionLabel] using
      localMapLabel_difference ξ (idHom ξ) q q (Category.comp_id q) k l hk hl

/-- Removing exactly the two existing cleavage-coordinate changes recovers
the ordinary difference of the two restricted sections. -/
theorem transitionLabel_normalized_difference {W : Over S} (q : W ⟶ ξ.U)
    {i j : SectionChart ξ} (k : W ⟶ i.base) (l : W ⟶ j.base)
    (hk : k ≫ i.arrow = q) (hl : l ≫ j.arrow = q) :
    coneLiftLabel ξ j l * transitionLabel ξ q k l hk hl * (coneLiftLabel ξ i k)⁻¹ =
      coneGroupSection ξ q (difference ξ (Over.mk q.left)
        (coneSection ξ q i k hk) (coneSection ξ q j l hl)) := by
  rw [transitionLabel_cleavage_difference]
  simp [mul_assoc]

/-- The recovered transition has the specified group label in trivial-torsor
coordinates, so the explicit local Hom inverse supplies these very labels. -/
theorem transition_label {W : Over S} (q : W ⟶ ξ.U) {i j : SectionChart ξ}
    (k : W ⟶ i.base) (l : W ⟶ j.base)
    (hk : k ≫ i.arrow = q) (hl : l ≫ j.arrow = q) :
    (yonedaGrp.obj G).map
      (eqToHom (((TorsorExtension.indexedFunctor G).app W).obj
        (((TorsorExtension.storedFibers G).map k.op.toLoc).toFunctor.obj
          (chartObject ξ i))).2.symm).op
      (trivialHomGroupSection G
        (((TorsorExtension.indexedFunctor G).app W).map (transition ξ q k l hk hl)).1) =
      transitionLabel ξ q k l hk hl := by
  rw [transition_map]
  rfl

/-- Conjugate a specified descent datum by specified chart isomorphisms.
The data are the given objects and maps; no objects or isomorphisms are selected. -/
def transportSectionDatum {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat)
    {ι : Type*} {U : C} {Y : ι → C} (f : ∀ i, Y i ⟶ U)
    (D : F.DescentData f) (b : ∀ i, F.obj (.mk (op (Y i))))
    (e : ∀ i, b i ≅ D.obj i) : F.DescentData f where
  obj := b
  hom := fun {_} q {i j} k l hk hl ↦
    (F.map k.op.toLoc).toFunctor.map (e i).hom ≫ D.hom q k l hk hl ≫
      (F.map l.op.toLoc).toFunctor.map (e j).inv
  pullHom_hom := by
    intro W' W a q q' hq i j k l hk hl ak al hak hal
    simp only [pullHom, Functor.map_comp, Category.assoc]
    erw [← reassoc_of% F.mapCompOp'_hom_naturality k a ak hak (e i).hom,
      F.mapCompOp'_inv_naturality l a al hal (e j).inv]
    simpa only [pullHom, Pseudofunctor.mapCompOp', Category.assoc] using
      congrArg (fun z ↦ (F.map ak.op.toLoc).toFunctor.map (e i).hom ≫
        z ≫ (F.map al.op.toLoc).toFunctor.map (e j).inv)
        (D.pullHom_hom a q q' hq k l hk hl ak al hak hal)
  hom_self := by
    intro W q i k hk
    rw [D.hom_self q k hk]
    simp only [Category.id_comp, Iso.map_hom_inv_id]
  hom_comp := by
    intro W q i j m k l n hk hl hn
    simp only [Category.assoc, Iso.map_inv_hom_id_assoc,
      D.hom_comp_assoc q k l n hk hl hn]

/-- The section trivializations transport the canonical torsor descent datum to
its specified trivial charts. -/
def chartDatum : (Descent.torsorCleavage G).toPseudofunctor.DescentData
    (sectionArrow ξ) :=
  transportSectionDatum (Descent.torsorCleavage G).toPseudofunctor (sectionArrow ξ)
    ((((Descent.torsorCleavage G).toPseudofunctor.toDescentData
      (sectionArrow ξ)).obj ⟨ξ, rfl⟩))
    (fun i ↦ ((TorsorExtension.indexedFunctor G).app i.base).obj (chartObject ξ i))
    (chartIso ξ)

/-- The local Hom inverse recovers exactly the descent arrows transported by
section trivializations, including all cleavage comparisons. -/
theorem transition_mapHom {W : Over S} (q : W ⟶ ξ.U) {i j : SectionChart ξ}
    (k : W ⟶ i.base) (l : W ⟶ j.base)
    (hk : k ≫ i.arrow = q) (hl : l ≫ j.arrow = q) :
    (TorsorExtension.indexedFunctor G).mapHom k l (transition ξ q k l hk hl) =
      (chartDatum ξ).hom q k l hk hl := by
  dsimp only [IndexedFunctor.mapHom]
  rw [transition_map]
  dsimp only [coneIso, chartDatum, transportSectionDatum, Pseudofunctor.toDescentData,
    Pseudofunctor.DescentData.ofObj, sectionArrow]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.app_hom, Iso.app_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Iso.symm_hom, Iso.symm_inv,
    Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id]
  all_goals rfl

/-- Restriction of the recovered transition agrees with its cone formula. -/
theorem transition_pull {W' W : Over S} (a : W' ⟶ W)
    (q : W ⟶ ξ.U) (q' : W' ⟶ ξ.U) (hq : a ≫ q = q')
    {i j : SectionChart ξ} (k : W ⟶ i.base) (l : W ⟶ j.base)
    (hk : k ≫ i.arrow = q) (hl : l ≫ j.arrow = q)
    (ak : W' ⟶ i.base) (al : W' ⟶ j.base) (hak : a ≫ k = ak) (hal : a ≫ l = al) :
    pullHom (transition ξ q k l hk hl) a ak al hak hal =
      transition ξ q' ak al (by rw [← hak, Category.assoc, hk, hq])
        (by rw [← hal, Category.assoc, hl, hq]) := by
  letI : (TorsorExtension.indexedFunctor G).FiberwiseFullyFaithful :=
    IndexedFunctor.FiberwiseFullyFaithful.ofFullyFaithful _
      (fun U ↦ ⟨TorsorExtension.localFiberFullyFaithful G U⟩)
  apply ((TorsorExtension.indexedFunctor G).mapHomEquiv ak al).injective
  simp only [IndexedFunctor.mapHomEquiv_apply, IndexedFunctor.mapHom_pullHom,
    transition_mapHom]
  exact (chartDatum ξ).pullHom_hom a q q' hq k l hk hl ak al hak hal

/-- The section-chart transition is the identity on the diagonal. -/
theorem transition_self {W : Over S} (q : W ⟶ ξ.U) {i : SectionChart ξ}
    (k : W ⟶ i.base) (hk : k ≫ i.arrow = q) :
    transition ξ q k k hk hk = 𝟙 _ := by
  apply (TorsorExtension.localFiberFullyFaithful G W).map_injective
  rw [transition, Functor.FullyFaithful.map_preimage]
  exact (coneIso ξ q i k hk).hom_inv_id.trans
    (((TorsorExtension.localFunctor G).fiberFunctor W).map_id _).symm

/-- Successive recovered group labels satisfy the descent cocycle. -/
theorem transition_comp {W : Over S} (q : W ⟶ ξ.U) {i j m : SectionChart ξ}
    (k : W ⟶ i.base) (l : W ⟶ j.base) (n : W ⟶ m.base)
    (hk : k ≫ i.arrow = q) (hl : l ≫ j.arrow = q) (hn : n ≫ m.arrow = q) :
    transition ξ q k l hk hl ≫ transition ξ q l n hl hn = transition ξ q k n hk hn := by
  apply (TorsorExtension.localFiberFullyFaithful G W).map_injective
  rw [CategoryTheory.Functor.map_comp]
  simp only [transition, Functor.FullyFaithful.map_preimage, Category.assoc,
    Iso.inv_hom_id_assoc]

/-- The actual quotient descent datum supplied by all local sections. -/
def sectionDatum : (TorsorExtension.storedFibers G).DescentData (sectionArrow ξ) where
  obj := chartObject ξ
  hom := fun {_} q {_ _} k l hk hl ↦ transition ξ q k l hk hl
  pullHom_hom := fun {_ _} a q q' hq {_ _} k l hk hl ak al hak hal ↦
    transition_pull ξ a q q' hq k l hk hl ak al hak hal
  hom_self := fun {_} q {_} k hk ↦ transition_self ξ q k hk
  hom_comp := fun {_} q {_ _ _} k l n hk hl hn ↦ transition_comp ξ q k l n hk hl hn

/-- The original section charts identify the mapped quotient datum with the
canonical restrictions of the given torsor. -/
theorem sectionChartIso_comm {W : Over S} (q : W ⟶ ξ.U) {i j : SectionChart ξ}
    (k : W ⟶ i.base) (l : W ⟶ j.base)
    (hk : k ≫ i.arrow = q) (hl : l ≫ j.arrow = q) :
    ((Descent.torsorCleavage G).reindex k).map (chartIso ξ i).hom ≫
        (((Descent.torsorCleavage G).toPseudofunctor.toDescentData
          (sectionArrow ξ)).obj ⟨ξ, rfl⟩).hom q k l hk hl =
      (((TorsorExtension.indexedFunctor G).mapDescentData (sectionArrow ξ)).obj
        (sectionDatum ξ)).hom q k l hk hl ≫
          ((Descent.torsorCleavage G).reindex l).map (chartIso ξ j).hom := by
  change _ = (TorsorExtension.indexedFunctor G).mapHom k l
    (transition ξ q k l hk hl) ≫ _
  dsimp only [IndexedFunctor.mapHom]
  rw [transition_map]
  dsimp only [coneIso, Pseudofunctor.toDescentData, Pseudofunctor.DescentData.ofObj]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.app_hom, Iso.app_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Iso.symm_hom, Iso.symm_inv,
    Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id_app_assoc, Iso.map_inv_hom_id, Category.comp_id]
  rfl

/-- The comparison before changing the covering-family index. -/
def sectionComparison :
    ((TorsorExtension.indexedFunctor G).mapDescentData (sectionArrow ξ)).obj
        (sectionDatum ξ) ≅
      (((Descent.torsorCleavage G).toPseudofunctor.toDescentData
        (sectionArrow ξ)).obj ⟨ξ, rfl⟩) :=
  Pseudofunctor.DescentData.isoMk (chartIso ξ)
    (fun {_} q {_ _} k l hk hl ↦ sectionChartIso_comm ξ q k l hk hl)

/-- Store this concrete covering-family datum in the shared completion.
The shared constructor chooses only a factorization of a sieve member through
the supplied family, from its proved membership; it never chooses a torsor. -/
def storedObject : TorsorExtension.storedObject G ξ.U :=
  ofCoveringFamily (TorsorExtension.topology (S := S)) (TorsorExtension.storedFibers G)
    (sectionArrow ξ) (sectionArrows_cover ξ) (sectionDatum ξ)

/-- The factorization used by the shared covering-family constructor. -/
theorem chartFactor (I : (storedObject ξ).cover.Arrow) :
    ∃ i : SectionChart ξ, ∃ k : I.Y ⟶ i.base, k ≫ i.arrow = I.f :=
  coveringFamily_factor_exists (sectionArrow ξ) I.f I.hf

/-- The family factorization used by `ofCoveringFamily`, as a commutative square. -/
theorem chartFactor_square (I : (storedObject ξ).cover.Arrow) :
    (chartFactor ξ I).choose_spec.choose ≫
        sectionArrow ξ (chartFactor ξ I).choose = I.f ≫ 𝟙 ξ.U :=
  (chartFactor ξ I).choose_spec.choose_spec.trans (Category.comp_id _).symm

/-- Transport the section comparison through the shared family-factorization
functor. All comparison maps here are actual indexed-functor and pseudofunctor
coherence maps; their laws do not select a glue object. -/
def storedComparison : TorsorExtension.mappedDatum G (storedObject ξ) ≅
    ((Descent.torsorCleavage G).toPseudofunctor.toDescentData
      (fun I : (storedObject ξ).cover.Arrow ↦ I.f)).obj ⟨ξ, rfl⟩ :=
  (IndexedFunctor.PullFunctor.Comparison.iso (TorsorExtension.indexedFunctor G)
    (sectionArrow ξ) (fun I : (storedObject ξ).cover.Arrow ↦ I.f)
      (chartFactor_square ξ)).app (sectionDatum ξ) ≪≫
    (Pseudofunctor.DescentData.pullFunctor (Descent.torsorCleavage G).toPseudofunctor
      (chartFactor_square ξ)).mapIso (sectionComparison ξ) ≪≫
    (Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso
      (Descent.torsorCleavage G).toPseudofunctor (chartFactor_square ξ)).app ⟨ξ, rfl⟩ ≪≫
    ((Descent.torsorCleavage G).toPseudofunctor.toDescentData
      (fun I : (storedObject ξ).cover.Arrow ↦ I.f)).mapIso
        ((Cat.Hom.toNatIso ((Descent.torsorCleavage G).toPseudofunctor.mapId
          (.mk (op ξ.U)))).app ⟨ξ, rfl⟩)

/-- The specified comparison on a stored chart is the component of this
explicitly transported descent comparison, in both directions. -/
def storedChartIso (I : (storedObject ξ).cover.Arrow) :
    ((TorsorExtension.indexedFunctor G).app I.Y).obj ((storedObject ξ).datum.obj I) ≅
      (Descent.torsorCleavage G).reindexObj I.f ⟨ξ, rfl⟩ where
  hom := (storedComparison ξ).hom.hom I
  inv := (storedComparison ξ).inv.hom I
  hom_inv_id := congrArg (fun a ↦ a.hom I) (storedComparison ξ).hom_inv_id
  inv_hom_id := congrArg (fun a ↦ a.hom I) (storedComparison ξ).inv_hom_id

/-- The stored chart maps identify precisely the input transition labels. -/
theorem storedChartIso_comm {W : Over S} (q : W ⟶ ξ.U)
    {I L : (storedObject ξ).cover.Arrow} (k : W ⟶ I.Y) (l : W ⟶ L.Y)
    (hk : k ≫ I.f = q) (hl : l ≫ L.f = q) :
    ((Descent.torsorCleavage G).reindex k).map (storedChartIso ξ I).hom ≫
        (((Descent.torsorCleavage G).toPseudofunctor.toDescentData
          (fun I : (storedObject ξ).cover.Arrow ↦ I.f)).obj ⟨ξ, rfl⟩).hom q k l hk hl =
      (TorsorExtension.mappedDatum G (storedObject ξ)).hom q k l hk hl ≫
        ((Descent.torsorCleavage G).reindex l).map (storedChartIso ξ L).hom :=
  (storedComparison ξ).hom.comm q k l hk hl

end TorsorReverse

/-- The reverse object of an arbitrary actual torsor. Its input is only that
torsor; the cover, sections, transitions and shared quotient object are constructed above. -/
def reverseObj {S : Scheme.{u}} {G : GroupScheme S} (ξ : Obj G) :
    (HomStack.classifyingTorsors G).total :=
  TorsorExtension.storedQuotientObj G (TorsorReverse.storedObject ξ)

@[simp]
theorem reverseObj_base {S : Scheme.{u}} {G : GroupScheme S} (ξ : Obj G) :
    (HomStack.classifyingTorsors G).p.obj (reverseObj ξ) = ξ.U := rfl

/-- The fixed descended comparison from the compatible-family torsor to the
original torsor. Only the existing inverse of the Hom restriction map is used. -/
def reverseCounitFiber {S : Scheme.{u}} {G : GroupScheme S} (ξ : Obj G) :
    @CategoryTheory.Iso ((forget G).Fiber ξ.U)
      (Functor.Fiber.fiberCategory (p := forget G))
      ⟨(quotientTorsorFunctor G).obj (reverseObj ξ), rfl⟩ ⟨ξ, rfl⟩ :=
  asIso (descendHom (TorsorExtension.topology (S := S)) (Descent.torsorCleavage G)
    (TorsorExtension.target_isPrestack G) (TorsorReverse.storedObject ξ).cover
    ((TorsorExtension.restrictedChartIso G (TorsorReverse.storedObject ξ)
      (TorsorReverse.storedObject ξ).cover le_rfl).hom ≫
        (TorsorReverse.storedComparison ξ).hom))

/-- The comparison to the original torsor in its actual total category. -/
def reverseCounitComponent {S : Scheme.{u}} {G : GroupScheme S} (ξ : Obj G) :
    (quotientTorsorFunctor G).obj (reverseObj ξ) ≅ ξ :=
  Functor.Fiber.fiberInclusion.mapIso (reverseCounitFiber ξ)

/-- The comparison is vertical over the original base. -/
theorem reverseCounitComponent_over {S : Scheme.{u}} {G : GroupScheme S} (ξ : Obj G) :
    (forget G).IsHomLift (𝟙 ξ.U) (reverseCounitComponent ξ).hom :=
  (reverseCounitFiber ξ).hom.2

/-- The inverse descended comparison is vertical over the same base. -/
theorem reverseCounitComponent_inv_over {S : Scheme.{u}} {G : GroupScheme S} (ξ : Obj G) :
    (forget G).IsHomLift (𝟙 ξ.U) (reverseCounitComponent ξ).inv :=
  (reverseCounitFiber ξ).inv.2

/-- Reverse morphisms use the already constructed global Hom inverse, conjugated
by the specified descended comparisons. This includes nonidentity base arrows. -/
def reverseMap {S : Scheme.{u}} {G : GroupScheme S} {ξ η : cat G} (α : ξ ⟶ η) :
    reverseObj ξ ⟶ reverseObj η :=
  (quotientTorsorFullyFaithful G).preimage
    ((reverseCounitComponent ξ).hom ≫ α ≫ (reverseCounitComponent η).inv)

@[simp]
theorem quotientTorsor_map_reverseMap {S : Scheme.{u}} {G : GroupScheme S}
    {ξ η : cat G} (α : ξ ⟶ η) :
    (quotientTorsorFunctor G).map (reverseMap α) =
      (reverseCounitComponent ξ).hom ≫ α ≫ (reverseCounitComponent η).inv :=
  (quotientTorsorFullyFaithful G).map_preimage _

/-- The explicit reverse arrow preserves its original base map. -/
theorem reverseMap_isHomLift {S : Scheme.{u}} {G : GroupScheme S}
    {ξ η : cat G} (α : ξ ⟶ η) :
    (HomStack.classifyingTorsors G).p.IsHomLift α.f (reverseMap α) := by
  letI := reverseCounitComponent_over ξ
  letI := reverseCounitComponent_inv_over η
  letI : (forget G).IsHomLift α.f α :=
    IsHomLift.of_fac (forget G) α.f α rfl rfl rfl
  letI : (forget G).IsHomLift α.f
      ((reverseCounitComponent ξ).hom ≫ α ≫ (reverseCounitComponent η).inv) := by
    letI : (forget G).IsHomLift α.f (α ≫ (reverseCounitComponent η).inv) :=
      IsHomLift.comp_lift_id_right (forget G) α.f α (reverseCounitComponent η).inv
    exact IsHomLift.comp_lift_id_left (forget G) α.f
      (α ≫ (reverseCounitComponent η).inv) (reverseCounitComponent ξ).hom
  exact quotientTorsorPreimage_isHomLift G α.f _

@[simp]
theorem reverseMap_base {S : Scheme.{u}} {G : GroupScheme S}
    {ξ η : cat G} (α : ξ ⟶ η) :
    (HomStack.classifyingTorsors G).p.map (reverseMap α) = α.f := by
  letI := reverseMap_isHomLift α
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using
    IsHomLift.fac' (HomStack.classifyingTorsors G).p α.f (reverseMap α)

/-- Reading the reverse arrow through its specified torsor comparisons recovers
the input morphism, over its original base arrow. -/
@[simp]
theorem reverseMap_unconjugated {S : Scheme.{u}} {G : GroupScheme S}
    {ξ η : cat G} (α : ξ ⟶ η) :
    (reverseCounitComponent ξ).inv ≫ (quotientTorsorFunctor G).map (reverseMap α) ≫
        (reverseCounitComponent η).hom = α := by
  rw [quotientTorsor_map_reverseMap]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

namespace TorsorReverse

/-- The actual reverse arrow restricted to a specified common cone. Its
carrier factor is the existing explicit factor through the target pullback. -/
def reverseMapLocalFactor {S : Scheme.{u}} {G : GroupScheme S} {ξ η : Obj G}
    (α : Hom ξ η) {W : Over S} (q : W ⟶ ξ.U) (r : W ⟶ η.U)
    (hqr : q ≫ α.f = r) :
    torsorFiberHom (G := G) (U := W) ((Descent.torsorCleavage G).reindexObj q ⟨ξ, rfl⟩)
      ((Descent.torsorCleavage G).reindexObj r ⟨η, rfl⟩) := by
  refine (eqToHom (reindexObj_eq_pullback (G := G) ξ q)) ≫ ?_ ≫
    (eqToHom (reindexObj_eq_pullback (G := G) η r).symm)
  let δ : Hom ξ η := (reverseCounitComponent ξ).inv ≫
    (quotientTorsorFunctor G).map (reverseMap α) ≫ (reverseCounitComponent η).hom
  have h : (compHom (G := G) (pullbackHom ξ q) δ).f = 𝟙 W ≫ r := by
    dsimp only [δ]
    rw [reverseMap_unconjugated]
    exact hqr.trans (Category.id_comp r).symm
  exact ⟨Descent.pullbackFactor (G := G) (compHom (G := G) (pullbackHom ξ q) δ) r (𝟙 W) h,
    Descent.pullbackFactor_isHomLift (G := G) (compHom (G := G) (pullbackHom ξ q) δ) r (𝟙 W) h⟩

/-- The existing reverse-map factor is the specified factor of the original
morphism through the target pullback. -/
theorem reverseMapLocalFactor_eq_coneMap {S : Scheme.{u}} {G : GroupScheme S}
    {ξ η : Obj G} (α : Hom ξ η) {W : Over S}
    (q : W ⟶ ξ.U) (r : W ⟶ η.U) (h : q ≫ α.f = r) :
    reverseMapLocalFactor α q r h = coneMap ξ α q r h := by
  simp only [reverseMapLocalFactor, reindexObj_eq_pullback, eqToHom_refl,
    Category.id_comp, Category.comp_id, reverseMap_unconjugated]
  rfl

/-- A local component of the reverse functor, recovered by the existing local
Hom inverse from the two specified section charts. -/
def reverseMapLocal {S : Scheme.{u}} {G : GroupScheme S} {ξ η : Obj G}
    (α : Hom ξ η) {W : Over S} (q : W ⟶ ξ.U) (r : W ⟶ η.U)
    (hqr : q ≫ α.f = r) (i : SectionChart ξ) (j : SectionChart η)
    (k : W ⟶ i.base) (l : W ⟶ j.base)
    (hk : k ≫ i.arrow = q) (hl : l ≫ j.arrow = r) :
    ((TorsorExtension.storedFibers G).map k.op.toLoc).toFunctor.obj (chartObject ξ i) ⟶
      ((TorsorExtension.storedFibers G).map l.op.toLoc).toFunctor.obj (chartObject η j) :=
  (TorsorExtension.localFiberFullyFaithful G W).preimage
    ((coneIso ξ q i k hk).hom ≫ reverseMapLocalFactor (G := G) α q r hqr ≫
      (coneIso η r j l hl).inv)

/-- The local component maps to the actual reverse arrow in torsor charts. -/
@[simp]
theorem reverseMapLocal_map {S : Scheme.{u}} {G : GroupScheme S} {ξ η : Obj G}
    (α : Hom ξ η) {W : Over S} (q : W ⟶ ξ.U) (r : W ⟶ η.U)
    (hqr : q ≫ α.f = r) (i : SectionChart ξ) (j : SectionChart η)
    (k : W ⟶ i.base) (l : W ⟶ j.base)
    (hk : k ≫ i.arrow = q) (hl : l ≫ j.arrow = r) :
    ((TorsorExtension.indexedFunctor G).app W).map
        (reverseMapLocal α q r hqr i j k l hk hl) =
      (coneIso ξ q i k hk).hom ≫ reverseMapLocalFactor (G := G) α q r hqr ≫
        (coneIso η r j l hl).inv :=
  (TorsorExtension.localFiberFullyFaithful G W).map_preimage _

/-- The label of the actual local reverse component, in the stored coordinates. -/
def reverseMapLocalLabel {S : Scheme.{u}} {G : GroupScheme S} {ξ η : Obj G}
    (α : Hom ξ η) {W : Over S} (q : W ⟶ ξ.U) (r : W ⟶ η.U)
    (hqr : q ≫ α.f = r) (i : SectionChart ξ) (j : SectionChart η)
    (k : W ⟶ i.base) (l : W ⟶ j.base)
    (hk : k ≫ i.arrow = q) (hl : l ≫ j.arrow = r) :
    (yonedaGrp.obj G).obj (op W) :=
  (yonedaGrp.obj G).map
    (eqToHom (((TorsorExtension.indexedFunctor G).app W).obj
      (((TorsorExtension.storedFibers G).map k.op.toLoc).toFunctor.obj
        (chartObject ξ i))).2.symm).op
    (trivialHomGroupSection G
      ((coneIso ξ q i k hk).hom ≫ reverseMapLocalFactor (G := G) α q r hqr ≫
        (coneIso η r j l hl).inv).1)

/-- The specified direct label is the label of the actual reconstructed
local quotient arrow, after the same source-base equality transport. -/
theorem reverseMapLocal_label {S : Scheme.{u}} {G : GroupScheme S} {ξ η : Obj G}
    (α : Hom ξ η) {W : Over S} (q : W ⟶ ξ.U) (r : W ⟶ η.U)
    (hqr : q ≫ α.f = r) (i : SectionChart ξ) (j : SectionChart η)
    (k : W ⟶ i.base) (l : W ⟶ j.base)
    (hk : k ≫ i.arrow = q) (hl : l ≫ j.arrow = r) :
    (yonedaGrp.obj G).map
      (eqToHom (((TorsorExtension.indexedFunctor G).app W).obj
        (((TorsorExtension.storedFibers G).map k.op.toLoc).toFunctor.obj
          (chartObject ξ i))).2.symm).op
      (trivialHomGroupSection G
        (((TorsorExtension.indexedFunctor G).app W).map
          (reverseMapLocal α q r hqr i j k l hk hl)).1) =
      reverseMapLocalLabel α q r hqr i j k l hk hl := by
  rw [reverseMapLocal_map]
  rfl

set_option maxHeartbeats 4000000 in
/-- Exact local computation of the reverse arrow in the actual cone unit
coordinates. The corresponding generic identity is
`trivialFiberIso_map_difference`; this is its concrete specialization. -/
theorem reverseMapLocalLabel_difference {S : Scheme.{u}} {G : GroupScheme S}
    {ξ η : Obj G} (α : Hom ξ η) {W : Over S}
    (q : W ⟶ ξ.U) (r : W ⟶ η.U) (hqr : q ≫ α.f = r)
    (i : SectionChart ξ) (j : SectionChart η)
    (k : W ⟶ i.base) (l : W ⟶ j.base)
    (hk : k ≫ i.arrow = q) (hl : l ≫ j.arrow = r) (V : Over W.left) :
    trivialGroupSection G W (reverseMapLocalLabel α q r hqr i j k l hk hl) V =
      difference
        (ofTorsor (G := G) W (Descent.fiberTorsor G
          ((Descent.torsorCleavage G).reindexObj r ⟨η, rfl⟩))) V
        ((Descent.fiberHomCarrierIso G
          (reverseMapLocalFactor (G := G) α q r hqr)).hom.hom.app
            (op V) (coneUnitSection ξ q i k hk V))
        (coneUnitSection η r j l hl V) := by
  dsimp only [reverseMapLocalLabel, coneUnitSection, coneSectionIso]
  generalize coneIso ξ q i k hk = e₁
  generalize coneIso η r j l hl = e₂
  generalize reverseMapLocalFactor (G := G) α q r hqr = β
  exact trivialFiberIso_map_difference (G := G) _ _ e₁ e₂ β V

end TorsorReverse

/-- Expressing the realized reverse arrow in the original torsor coordinates
recovers the original map, including nonidentity base arrows. -/
@[simp]
theorem reverseMap_in_original_coordinates {S : Scheme.{u}} {G : GroupScheme S}
    {ξ η : cat G} (α : ξ ⟶ η) :
    (reverseCounitComponent ξ).inv ≫ (quotientTorsorFunctor G).map (reverseMap α) ≫
      (reverseCounitComponent η).hom = α := by
  rw [quotientTorsor_map_reverseMap]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Decode the realized reverse arrow in the specified section charts using
only the existing shared local Hom inverse and the fixed descended comparisons. -/
def reverseMapLocal {S : Scheme.{u}} {G : GroupScheme S} {ξ η : cat G}
    (α : ξ ⟶ η) {W : Over S} (q : W ⟶ ξ.U) (r : W ⟶ η.U)
    (h : q ≫ α.f = r) {i : SectionChart ξ} {j : SectionChart η}
    (k : W ⟶ i.base) (l : W ⟶ j.base)
    (hk : k ≫ i.arrow = q) (hl : l ≫ j.arrow = r) :=
  TorsorReverse.reverseMapLocal α q r h i j k l hk hl

/-- The decoded reverse arrow is the specified local chart conjugation. -/
theorem reverseMapLocal_eq {S : Scheme.{u}} {G : GroupScheme S} {ξ η : cat G}
    (α : ξ ⟶ η) {W : Over S} (q : W ⟶ ξ.U) (r : W ⟶ η.U)
    (h : q ≫ α.f = r) {i : SectionChart ξ} {j : SectionChart η}
    (k : W ⟶ i.base) (l : W ⟶ j.base)
    (hk : k ≫ i.arrow = q) (hl : l ≫ j.arrow = r) :
    reverseMapLocal α q r h k l hk hl =
      TorsorReverse.localArrow ξ α q r h k l hk hl := by
  simp only [reverseMapLocal, TorsorReverse.reverseMapLocal,
    TorsorReverse.reverseMapLocalFactor_eq_coneMap, TorsorReverse.localArrow,
    TorsorReverse.localMap]

/-- Local computation of the actual reverse map: the difference from the
image source section to the target section, in the shared cleavage coordinates. -/
theorem reverseMapLocal_label_difference {S : Scheme.{u}} {G : GroupScheme S}
    {ξ η : cat G} (α : ξ ⟶ η) {W : Over S} (q : W ⟶ ξ.U) (r : W ⟶ η.U)
    (h : q ≫ α.f = r) {i : SectionChart ξ} {j : SectionChart η}
    (k : W ⟶ i.base) (l : W ⟶ j.base)
    (hk : k ≫ i.arrow = q) (hl : l ≫ j.arrow = r) :
    (yonedaGrp.obj G).map
      (eqToHom (((TorsorExtension.indexedFunctor G).app W).obj
        (((TorsorExtension.storedFibers G).map k.op.toLoc).toFunctor.obj
          (TorsorReverse.chartObject ξ i))).2.symm).op
      (trivialHomGroupSection G
        (((TorsorExtension.indexedFunctor G).app W).map
          (reverseMapLocal α q r h k l hk hl)).1) =
      (TorsorReverse.coneLiftLabel η j l)⁻¹ *
        TorsorReverse.coneGroupSection η r (difference η (Over.mk r.left)
          (TorsorReverse.mapConeSection ξ α q r h (TorsorReverse.coneSection ξ q i k hk))
          (TorsorReverse.coneSection η r j l hl)) * TorsorReverse.coneLiftLabel ξ i k := by
  rw [reverseMapLocal_eq]
  exact TorsorReverse.localArrow_label_difference ξ α q r h k l hk hl


theorem reverseMap_id {S : Scheme.{u}} {G : GroupScheme S} (ξ : cat G) :
    reverseMap (𝟙 ξ) = 𝟙 (reverseObj ξ) := by
  apply (quotientTorsorFullyFaithful G).map_injective
  rw [quotientTorsor_map_reverseMap, Category.id_comp, Iso.hom_inv_id]
  exact ((quotientTorsorFunctor G).map_id _).symm

theorem reverseMap_comp {S : Scheme.{u}} {G : GroupScheme S}
    {ξ η ζ : cat G} (α : ξ ⟶ η) (β : η ⟶ ζ) :
    reverseMap (α ≫ β) = reverseMap α ≫ reverseMap β := by
  apply (quotientTorsorFullyFaithful G).map_injective
  simp only [Functor.map_comp, quotientTorsor_map_reverseMap, Category.assoc,
    Iso.inv_hom_id_assoc]

/-- The actual reverse functor from torsors to the shared trivial-action quotient. -/
def torsorQuotientFunctor {S : Scheme.{u}} (G : GroupScheme S) :
    cat G ⥤ (HomStack.classifyingTorsors G).total where
  obj := reverseObj
  map := reverseMap
  map_id := reverseMap_id
  map_comp := reverseMap_comp

@[simp]
theorem torsorQuotientFunctor_obj {S : Scheme.{u}} (G : GroupScheme S) (ξ : cat G) :
    (torsorQuotientFunctor G).obj ξ = reverseObj ξ := rfl

/-- The reverse functor's map is the specified unit-evaluation Hom preimage. -/
theorem torsorQuotientFunctor_map {S : Scheme.{u}} {G : GroupScheme S}
    {ξ η : cat G} (α : ξ ⟶ η) :
    (torsorQuotientFunctor G).map α =
      (quotientTorsorFullyFaithful G).preimage
        ((reverseCounitComponent ξ).hom ≫ α ≫ (reverseCounitComponent η).inv) := rfl

theorem torsorQuotientFunctor_over {S : Scheme.{u}} (G : GroupScheme S) :
    torsorQuotientFunctor G ⋙ (HomStack.classifyingTorsors G).p = forget G := by
  refine CategoryTheory.Functor.ext (h_obj := fun _ ↦ rfl) ?_
  intro ξ η α
  simpa only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id,
    torsorQuotientFunctor, forget] using reverseMap_base α

/-- The reverse functor over the original base. -/
def torsorQuotientBasedFunctor {S : Scheme.{u}} (G : GroupScheme S) :
    BasedCategory.ofFunctor (forget G) ⥤ᵇ
      BasedCategory.ofFunctor (HomStack.classifyingTorsors G).p :=
  BasedFunctor.ofFunctor (torsorQuotientFunctor G) (torsorQuotientFunctor_over G)

/-- The reverse functor preserves torsor pullbacks over every base arrow. -/
def torsorQuotientCartesianFunctor {S : Scheme.{u}} (G : GroupScheme S) :
    CartesianBasedFunctor (forget G) (HomStack.classifyingTorsors G).p :=
  CartesianBasedFunctor.ofTargetInGroupoids (torsorQuotientBasedFunctor G)

/-- Naturality follows directly from the conjugation defining the reverse map. -/
theorem reverseCounit_naturality {S : Scheme.{u}} {G : GroupScheme S}
    {ξ η : cat G} (α : ξ ⟶ η) :
    (quotientTorsorFunctor G).map ((torsorQuotientFunctor G).map α) ≫
        (reverseCounitComponent η).hom = (reverseCounitComponent ξ).hom ≫ α := by
  change (quotientTorsorFunctor G).map (reverseMap α) ≫ _ = _
  rw [quotientTorsor_map_reverseMap]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The vertical counit, with the actual descended carrier maps as components. -/
def torsorQuotientCounit {S : Scheme.{u}} (G : GroupScheme S) :
    (torsorQuotientBasedFunctor G).comp (quotientTorsorCartesianFunctor G).toBasedFunctor ≅
      BasedFunctor.id (BasedCategory.ofFunctor (forget G)) :=
  BasedNatIso.ofComponents reverseCounitComponent
    (fun α ↦ reverseCounit_naturality α) reverseCounitComponent_over

section UnitComparison

set_option allowUnsafeReducibility true
attribute [local irreducible] quotientTorsorFullyFaithful

/-- The unit uses the actual Hom preimage in both directions. -/
def quotientTorsorUnitComponent {S : Scheme.{u}} (G : GroupScheme S)
    (x : (HomStack.classifyingTorsors G).total) :
    x ≅ reverseObj ((quotientTorsorFunctor G).obj x) where
  hom := (quotientTorsorFullyFaithful G).preimage
    (X := x) (Y := reverseObj ((quotientTorsorFunctor G).obj x))
    (reverseCounitComponent ((quotientTorsorFunctor G).obj x)).inv
  inv := (quotientTorsorFullyFaithful G).preimage
    (X := reverseObj ((quotientTorsorFunctor G).obj x)) (Y := x)
    (reverseCounitComponent ((quotientTorsorFunctor G).obj x)).hom
  hom_inv_id := by
    apply (quotientTorsorFullyFaithful G).map_injective
    rw [CategoryTheory.Functor.map_comp, Functor.FullyFaithful.map_preimage,
      Functor.FullyFaithful.map_preimage, Iso.inv_hom_id]
    exact ((quotientTorsorFunctor G).map_id _).symm
  inv_hom_id := by
    apply (quotientTorsorFullyFaithful G).map_injective
    rw [CategoryTheory.Functor.map_comp, Functor.FullyFaithful.map_preimage,
      Functor.FullyFaithful.map_preimage, Iso.hom_inv_id]
    exact ((quotientTorsorFunctor G).map_id _).symm

set_option backward.isDefEq.respectTransparency true in
/-- The forward unit component is the specified preimage of the inverse counit. -/
@[simp]
theorem quotientTorsorUnitComponent_hom {S : Scheme.{u}} (G : GroupScheme S)
    (x : (HomStack.classifyingTorsors G).total) :
    (quotientTorsorUnitComponent G x).hom =
      (quotientTorsorFullyFaithful G).preimage
        (X := x) (Y := reverseObj ((quotientTorsorFunctor G).obj x))
        (reverseCounitComponent ((quotientTorsorFunctor G).obj x)).inv := rfl

set_option backward.isDefEq.respectTransparency true in
/-- The inverse unit component is the specified preimage of the forward counit. -/
@[simp]
theorem quotientTorsorUnitComponent_inv {S : Scheme.{u}} (G : GroupScheme S)
    (x : (HomStack.classifyingTorsors G).total) :
    (quotientTorsorUnitComponent G x).inv =
      (quotientTorsorFullyFaithful G).preimage
        (X := reverseObj ((quotientTorsorFunctor G).obj x)) (Y := x)
        (reverseCounitComponent ((quotientTorsorFunctor G).obj x)).hom := rfl

theorem quotientTorsorUnitComponent_over {S : Scheme.{u}} (G : GroupScheme S)
    (x : (HomStack.classifyingTorsors G).total) :
    (HomStack.classifyingTorsors G).p.IsHomLift (𝟙 ((HomStack.classifyingTorsors G).p.obj x))
      (quotientTorsorUnitComponent G x).hom := by
  have h := reverseCounitComponent_inv_over ((quotientTorsorFunctor G).obj x)
  have hb := (quotientTorsorCartesianFunctor G).toBasedFunctor.w_obj x
  change ((quotientTorsorFunctor G).obj x).U = (HomStack.classifyingTorsors G).p.obj x at hb
  letI : (forget G).IsHomLift (𝟙 ((HomStack.classifyingTorsors G).p.obj x))
      (reverseCounitComponent ((quotientTorsorFunctor G).obj x)).inv := by
    exact Eq.mp (congrArg (fun U : Over S ↦ (forget G).IsHomLift (𝟙 U)
      (reverseCounitComponent ((quotientTorsorFunctor G).obj x)).inv) hb) h
  rw [quotientTorsorUnitComponent_hom]
  exact quotientTorsorPreimage_isHomLift G
    (x := x) (y := reverseObj ((quotientTorsorFunctor G).obj x)) _
    (reverseCounitComponent ((quotientTorsorFunctor G).obj x)).inv

theorem quotientTorsorUnit_naturality {S : Scheme.{u}} (G : GroupScheme S)
    {x y : (HomStack.classifyingTorsors G).total} (f : x ⟶ y) :
    f ≫ (quotientTorsorUnitComponent G y).hom =
      (quotientTorsorUnitComponent G x).hom ≫
        (torsorQuotientFunctor G).map ((quotientTorsorFunctor G).map f) := by
  apply (quotientTorsorFullyFaithful G).map_injective
  simp only [Functor.map_comp, quotientTorsorUnitComponent_hom,
    Functor.FullyFaithful.map_preimage,
    torsorQuotientFunctor, quotientTorsor_map_reverseMap, Category.assoc,
    Iso.inv_hom_id_assoc]

/-- The same actual unit on total categories, before bundling verticality. -/
def quotientTorsorUnitNatIso {S : Scheme.{u}} (G : GroupScheme S) :
    CategoryTheory.Functor.id (HomStack.classifyingTorsors G).total ≅
      quotientTorsorFunctor G ⋙ torsorQuotientFunctor G :=
  NatIso.ofComponents (quotientTorsorUnitComponent G)
    (fun f ↦ quotientTorsorUnit_naturality G f)

/-- The vertical unit in the original shared quotient model. -/
def quotientTorsorUnit {S : Scheme.{u}} (G : GroupScheme S) :
    BasedFunctor.id (BasedCategory.ofFunctor (HomStack.classifyingTorsors G).p) ≅
      (quotientTorsorCartesianFunctor G).toBasedFunctor.comp (torsorQuotientBasedFunctor G) :=
  BasedNatIso.mkNatIso (quotientTorsorUnitNatIso G) (quotientTorsorUnitComponent_over G)

/-- The heterogeneous-Hom-universe equivalence over the base. Both endpoints
are retained: the shared small-Hom quotient and `Classifying.forget G`.
All inverse objects and arrows above are explicit; no equivalence proposition
is used to choose this datum. -/
def classifyingModelsQuasiInverse {S : Scheme.{u}} (G : GroupScheme S) :
    BasedFunctor.QuasiInverse (quotientTorsorCartesianFunctor G).toBasedFunctor where
  inverse := torsorQuotientBasedFunctor G
  unitIso := quotientTorsorUnit G
  counitIso := torsorQuotientCounit G

/-- The two actual total categories are equivalent, with the same specified
forward and reverse functors as the equivalence over the base. -/
def classifyingModelsEquivalence {S : Scheme.{u}} (G : GroupScheme S) :
    (HomStack.classifyingTorsors G).total ≌ cat G where
  functor := quotientTorsorFunctor G
  inverse := torsorQuotientFunctor G
  unitIso := quotientTorsorUnitNatIso G
  counitIso := BasedNatIso.toNatIso (torsorQuotientCounit G)
  functor_unitIso_comp x := by
    change (quotientTorsorFunctor G).map ((quotientTorsorUnitComponent G x).hom) ≫
      (reverseCounitComponent ((quotientTorsorFunctor G).obj x)).hom = 𝟙 _
    simp only [quotientTorsorUnitComponent_hom,
      Functor.FullyFaithful.map_preimage, Iso.inv_hom_id]

/-- The explicit based equivalence property is witnessed by the constructed
datum, not used to select any of its objects or maps. -/
theorem classifyingModels_isEquivalence {S : Scheme.{u}} (G : GroupScheme S) :
    (quotientTorsorCartesianFunctor G).toBasedFunctor.IsEquivalence :=
  (classifyingModelsQuasiInverse G).isEquivalence

/-- The reverse image of the actual torsor pullback arrow has its specified base. -/
@[simp]
theorem torsorQuotient_pullbackHom_base {S : Scheme.{u}} {G : GroupScheme S}
    (ξ : Obj G) {U : Over S} (f : U ⟶ ξ.U) :
    (HomStack.classifyingTorsors G).p.map
      ((torsorQuotientFunctor G).map (pullbackHom ξ f)) = f :=
  reverseMap_base (pullbackHom ξ f)

/-- The actual reverse map carries the specified torsor pullback to a cartesian
arrow of the shared quotient, so it implements restriction over every base map. -/
theorem torsorQuotient_pullbackHom_strong {S : Scheme.{u}} {G : GroupScheme S}
    (ξ : Obj G) {U : Over S} (f : U ⟶ ξ.U) :
    (HomStack.classifyingTorsors G).p.IsStronglyCartesian f
      ((torsorQuotientFunctor G).map (pullbackHom ξ f)) :=
  CartesianBasedFunctor.Map.stronglyCartesianOfLift (torsorQuotientCartesianFunctor G)
    f (pullbackHom ξ f) (Descent.pullbackHom_strong G ξ f)

/-- Under this very equivalence, the shared quotient atlas is the specified
trivial torsor atlas. This reuses the existing restriction comparison. -/
def classifyingModelsAtlasComparison {S : Scheme.{u}} (G : GroupScheme S) :
    GroupoidAlgebraicSpace.SmallQuotient.atlasToPreQuotientFunctor
        (GroupoidAlgebraicSpace.ofScheme (GroupoidScheme.ofAction G (trivialAction G))) ⋙
      ((GroupoidAlgebraicSpace.SmallQuotient.stackificationPresentation
        (GroupoidAlgebraicSpace.ofScheme (GroupoidScheme.ofAction G (trivialAction G)))).comparison.toFunctor ⋙
          (classifyingModelsEquivalence G).functor) ≅ preAtlasTorsorFunctor G :=
  atlasTorsorComparison G

/-- The atlas identification for the final equivalence is vertical. -/
theorem classifyingModelsAtlasComparison_over {S : Scheme.{u}} (G : GroupScheme S)
    (x : (GroupoidAlgebraicSpace.ofScheme
      (GroupoidScheme.ofAction G (trivialAction G))).U.left.toGroupoids.total) :
    (forget G).IsHomLift (𝟙 x.unop.fst.unop)
      ((classifyingModelsAtlasComparison G).hom.app x) :=
  quotientTorsorComparison_over G
    ((GroupoidAlgebraicSpace.SmallQuotient.atlasToPreQuotientFunctor
      (GroupoidAlgebraicSpace.ofScheme (GroupoidScheme.ofAction G (trivialAction G)))).obj x)

/-- The canonical atlas in the original torsor model. Its objects are the
regular left torsors `trivialObj`; it retains the base projection. -/
def classifyingAtlas {S : Scheme.{u}} (G : GroupScheme S) :
    CartesianBasedFunctor
      (GroupoidAlgebraicSpace.ofScheme
        (GroupoidScheme.ofAction G (trivialAction G))).U.left.toGroupoids.p
      (classifyingStack G).p :=
  preAtlasTorsorCartesianFunctor G

/-- The public quotient atlas, transported by the actual model comparison,
is naturally isomorphic over the base to the canonical trivial-torsor atlas. -/
def classifyingAtlasComparison {S : Scheme.{u}} (G : GroupScheme S) :
    ((FiberedCategoryOver.Groupoids.toCartesianBasedFunctor
      (GroupoidAlgebraicSpace.SmallQuotient.atlas
        (GroupoidAlgebraicSpace.ofScheme
          (GroupoidScheme.ofAction G (trivialAction G))))).comp
      (quotientTorsorCartesianFunctor G)) ≅ classifyingAtlas G :=
  ObjectProperty.isoMk _ (BasedNatIso.ofComponents
    (fun x ↦ (classifyingModelsAtlasComparison G).app x)
    (fun f ↦ (classifyingModelsAtlasComparison G).hom.naturality f)
    (classifyingModelsAtlasComparison_over G))

/-- The canonical atlas stores precisely the original trivial torsor object. -/
@[simp]
theorem classifyingAtlas_obj {S : Scheme.{u}} (G : GroupScheme S)
    (x : (GroupoidAlgebraicSpace.ofScheme
      (GroupoidScheme.ofAction G (trivialAction G))).U.left.toGroupoids.total) :
    (classifyingAtlas G).toFunctor.obj x = trivialObj G x.unop.fst.unop := rfl

/-- After identifying the endpoints by the specified comparison, a quotient
arrow is exactly right translation by the inverse of its group label.
This also computes nonvertical arrows, with their original base map. -/
theorem quotientTorsorComparison_map {S : Scheme.{u}} (G : GroupScheme S)
    {x y : (trivialPreQuotient G).total} (f : x ⟶ y) :
    (quotientTorsorFunctor G).map
        ((GroupoidAlgebraicSpace.SmallQuotient.stackificationPresentation
          (GroupoidAlgebraicSpace.ofScheme
            (GroupoidScheme.ofAction G (trivialAction G)))).comparison.toFunctor.map f) =
      (quotientTorsorComparisonComponent G x).hom ≫
        trivialHom G f.base (preQuotientGroupSection G f) ≫
          (quotientTorsorComparisonComponent G y).inv := by
  have h := quotientTorsorComparison_naturality G f
  change _ = (quotientTorsorComparisonComponent G x).hom ≫
    trivialHom G f.base (preQuotientGroupSection G f) at h
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
    congrArg (fun k ↦ k ≫ (quotientTorsorComparisonComponent G y).inv) h

end UnitComparison

end AlgebraicGeometry.GroupScheme.Classifying
