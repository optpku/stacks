module

public import ReasLib.AlgebraicGeometry.Scheme.Size
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Limits.Comma
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Small-to-big étale presheaf pullback

A map from a fixed scheme to an étale scheme factors through an open
subscheme of bounded size. The bound depends on the source and the base,
not on the étale target. This retains arbitrary étale objects, including
infinite disjoint unions; it does not replace presheaves by their restriction
to the affine basis.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Cardinal

universe u v w

set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme.Etale.PresheafPullback

variable {S : Scheme.{u}}

/-- A bound for the étale neighbourhoods needed by a fixed big-site object. -/
def bound (X : Over S) : Cardinal.{u} := max S.size (#X.left)

/-- The chosen affine neighbourhood of the image of a source point. -/
abbrev neighbourhoodChart {X : Over S} {U : S.Etale}
    (a : X ⟶ (Scheme.Etale.forget S).obj U) (x : X.left) :=
  U.left.affineCover.f (U.left.affineCover.idx (a.left x))

/-- The union of these neighbourhoods, as an actual open of the given target. -/
def neighbourhood {X : Over S} {U : S.Etale}
    (a : X ⟶ (Scheme.Etale.forget S).obj U) : U.left.Opens :=
  ⨆ x : X.left, (neighbourhoodChart a x).opensRange

/-- The source image lies in the specified open neighbourhood. -/
theorem range_subset_neighbourhood {X : Over S} {U : S.Etale}
    (a : X ⟶ (Scheme.Etale.forget S).obj U) :
    Set.range a.left ⊆ (neighbourhood a : Set U.left) := by
  rintro _ ⟨x, rfl⟩
  exact Opens.mem_iSup.mpr ⟨x, U.left.affineCover.covers (a.left x)⟩

/-- Factorisation through the specified open; the map is the open-immersion lift. -/
def factor {X : Over S} {U : S.Etale}
    (a : X ⟶ (Scheme.Etale.forget S).obj U) :
    X.left ⟶ (neighbourhood a).toScheme :=
  IsOpenImmersion.lift (neighbourhood a).ι a.left (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact Opens.mem_iSup.mpr ⟨x, U.left.affineCover.covers (a.left x)⟩)

@[reassoc (attr := simp)]
theorem factor_comp {X : Over S} {U : S.Etale}
    (a : X ⟶ (Scheme.Etale.forget S).obj U) :
    factor a ≫ (neighbourhood a).ι = a.left :=
  IsOpenImmersion.lift_fac _ _ _

/-- Each original affine chart maps to the specified open. -/
def chartLift {X : Over S} {U : S.Etale}
    (a : X ⟶ (Scheme.Etale.forget S).obj U) (x : X.left) :
    U.left.affineCover.X (U.left.affineCover.idx (a.left x)) ⟶
      (neighbourhood a).toScheme :=
  IsOpenImmersion.lift (neighbourhood a).ι (neighbourhoodChart a x) (by
    rw [Scheme.Opens.range_ι]
    exact le_iSup (fun x : X.left ↦ (neighbourhoodChart a x).opensRange) x)

@[reassoc (attr := simp)]
theorem chartLift_comp {X : Over S} {U : S.Etale}
    (a : X ⟶ (Scheme.Etale.forget S).obj U) (x : X.left) :
    chartLift a x ≫ (neighbourhood a).ι = neighbourhoodChart a x :=
  IsOpenImmersion.lift_fac _ _ _

instance chartLift_isOpenImmersion {X : Over S} {U : S.Etale}
    (a : X ⟶ (Scheme.Etale.forget S).obj U) (x : X.left) :
    IsOpenImmersion (chartLift a x) := by
  haveI : IsOpenImmersion (chartLift a x ≫ (neighbourhood a).ι) := by
    rw [chartLift_comp]
    infer_instance
  exact IsOpenImmersion.of_comp _ (neighbourhood a).ι

/-- The selected charts cover the specified open, including for empty source. -/
theorem chartLift_isOpenCover {X : Over S} {U : S.Etale}
    (a : X ⟶ (Scheme.Etale.forget S).obj U) :
    IsOpenCover (fun x : X.left ↦ (chartLift a x).opensRange) := by
  apply IsOpenCover.mk
  apply top_le_iff.mp
  intro y _
  obtain ⟨x, hx⟩ := Opens.mem_iSup.mp y.2
  obtain ⟨z, hz⟩ := hx
  apply Opens.mem_iSup.mpr
  refine ⟨x, z, ?_⟩
  apply Subtype.ext
  have h := congrArg (fun f ↦ f z) (chartLift_comp a x)
  exact h.trans hz

/-- The neighbourhood has size bounded in the original universe. -/
theorem neighbourhood_size_le {X : Over S} {U : S.Etale}
    (a : X ⟶ (Scheme.Etale.forget S).obj U) :
    (neighbourhood a).toScheme.size ≤ bound X := by
  letI : AlgebraicGeometry.Etale U.hom := U.prop
  have hsize (x : X.left) : (chartLift a x).opensRange.toScheme.size ≤ S.size := by
    rw [← Scheme.size_eq_of_iso (chartLift a x).isoOpensRange]
    exact Scheme.size_le_of_locallyOfFiniteType (neighbourhoodChart a x ≫ U.hom)
  apply (Scheme.size_le_isOpenCover _ (chartLift_isOpenCover a)).trans
  exact max_le (S.aleph0_le_size.trans (le_max_left _ _))
    (max_le (le_max_right _ _) (ciSup_le' fun x ↦ (hsize x).trans (le_max_left _ _)))

/-- The bounded target is still étale over the same base. -/
def neighbourhoodEtale {X : Over S} {U : S.Etale}
    (a : X ⟶ (Scheme.Etale.forget S).obj U) : S.Etale :=
  letI : AlgebraicGeometry.Etale U.hom := U.prop
  Scheme.Etale.mk ((neighbourhood a).ι ≫ U.hom)

/-- The factorisation as a structured arrow over the fixed base. -/
def factorOver {X : Over S} {U : S.Etale}
    (a : X ⟶ (Scheme.Etale.forget S).obj U) :
    X ⟶ (Scheme.Etale.forget S).obj (neighbourhoodEtale a) :=
  Over.homMk (factor a) (by
    change factor a ≫ ((neighbourhood a).ι ≫ U.hom) = X.hom
    rw [← Category.assoc, factor_comp]
    exact Over.w a)

/-- The open immersion back to the original étale target. -/
def neighbourhoodInclusion {X : Over S} {U : S.Etale}
    (a : X ⟶ (Scheme.Etale.forget S).obj U) : neighbourhoodEtale a ⟶ U :=
  MorphismProperty.Over.homMk (neighbourhood a).ι rfl

@[reassoc (attr := simp)]
theorem factorOver_comp {X : Over S} {U : S.Etale}
    (a : X ⟶ (Scheme.Etale.forget S).obj U) :
    factorOver a ≫ (Scheme.Etale.forget S).map (neighbourhoodInclusion a) = a := by
  ext : 1
  exact factor_comp a

/-- Bounded schemes with a specified structure morphism to the base. -/
abbrev BoundedOver (S : Scheme.{u}) (κ : Cardinal.{u}) :=
  CostructuredArrow (Scheme.sizeLE κ).ι S

/-- Keep the étale structure as a property, without choosing objects. -/
abbrev boundedEtaleProperty (S : Scheme.{u}) (κ : Cardinal.{u}) :
    ObjectProperty (BoundedOver S κ) :=
  fun U ↦ AlgebraicGeometry.Etale U.hom

/-- All étale schemes of bounded size, including nonaffine objects. -/
abbrev BoundedEtale (S : Scheme.{u}) (κ : Cardinal.{u}) :=
  (boundedEtaleProperty S κ).FullSubcategory

instance boundedOver_essentiallySmall (S : Scheme.{u}) (κ : Cardinal.{u}) :
    EssentiallySmall.{u} (BoundedOver S κ) := by
  dsimp only [BoundedOver]
  infer_instance

instance boundedEtale_essentiallySmall (S : Scheme.{u}) (κ : Cardinal.{u}) :
    EssentiallySmall.{u} (BoundedEtale S κ) := by
  letI : ObjectProperty.EssentiallySmall.{u} (boundedEtaleProperty S κ) :=
    ObjectProperty.EssentiallySmall.of_le.{u} (Q := ⊤) le_top
  infer_instance

/-- Forget only the size bound, retaining the actual structure arrow. -/
def boundedInclusion (S : Scheme.{u}) (κ : Cardinal.{u}) :
    BoundedEtale S κ ⥤ S.Etale where
  obj U := MorphismProperty.Over.mk ⊤ U.obj.hom U.property
  map f := MorphismProperty.Over.homMk f.hom.left.hom (CostructuredArrow.w f.hom)
  map_id U := rfl
  map_comp f g := rfl

instance boundedInclusion_faithful (S : Scheme.{u}) (κ : Cardinal.{u}) :
    (boundedInclusion S κ).Faithful where
  map_injective h := by
    apply ObjectProperty.hom_ext
    apply CostructuredArrow.hom_ext
    apply ObjectProperty.hom_ext
    exact congrArg (fun f ↦ f.left) h

instance boundedInclusion_full (S : Scheme.{u}) (κ : Cardinal.{u}) :
    (boundedInclusion S κ).Full where
  map_surjective f :=
    ⟨ObjectProperty.homMk (CostructuredArrow.homMk
      (ObjectProperty.homMk f.left) (MorphismProperty.Over.w f)), rfl⟩

/-- Regard a specified bounded étale object as an object of `BoundedEtale`. -/
def boundedObject (U : S.Etale) {κ : Cardinal.{u}} (h : U.left.size ≤ κ) :
    BoundedEtale S κ :=
  ⟨CostructuredArrow.mk (S := (Scheme.sizeLE κ).ι)
    (Y := (⟨U.left, h⟩ : (Scheme.sizeLE κ).FullSubcategory)) U.hom, U.prop⟩

/-- The chosen small model is justified by the proved bounded-size theorem. -/
abbrev Model (X : Over S) := SmallModel.{u} (BoundedEtale S (bound X))

/-- The small model maps to the whole étale category, not just to its affine basis. -/
def modelInclusion (X : Over S) : Model X ⥤ S.Etale :=
  (equivSmallModel.{u} (BoundedEtale S (bound X))).inverse ⋙ boundedInclusion S (bound X)

instance modelInclusion_faithful (X : Over S) : (modelInclusion X).Faithful :=
  inferInstanceAs (Functor.Faithful (_ ⋙ _))

instance modelInclusion_full (X : Over S) : (modelInclusion X).Full :=
  inferInstanceAs (Functor.Full (_ ⋙ _))

/-- The bounded model is initial in the structure-arrow category. Every
structure arrow admits the specified open-neighbourhood factorisation;
finite limits give common refinements and equality refinements. -/
instance modelArrow_initial (X : Over S) :
    (StructuredArrow.pre X (modelInclusion X) (Scheme.Etale.forget S)).Initial := by
  letI : IsCofiltered (StructuredArrow X (Scheme.Etale.forget S)) :=
    IsCofiltered.of_hasFiniteLimits _
  apply Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful
  intro a
  let B := boundedObject (neighbourhoodEtale a.hom) (neighbourhood_size_le a.hom)
  let e : (modelInclusion X).obj
      ((equivSmallModel.{u} (BoundedEtale S (bound X))).functor.obj B) ≅
        neighbourhoodEtale a.hom :=
    (boundedInclusion S (bound X)).mapIso
      ((equivSmallModel.{u} (BoundedEtale S (bound X))).unitIso.app B).symm
  refine ⟨StructuredArrow.mk (Y := (equivSmallModel.{u} _).functor.obj B)
    (factorOver a.hom ≫ (Scheme.Etale.forget S).map e.inv),
    ⟨StructuredArrow.homMk (e.hom ≫ neighbourhoodInclusion a.hom) ?_⟩⟩
  change (factorOver a.hom ≫ (Scheme.Etale.forget S).map e.inv) ≫
    (Scheme.Etale.forget S).map (e.hom ≫ neighbourhoodInclusion a.hom) = a.hom
  simp only [Functor.map_comp, Category.assoc, Iso.map_inv_hom_id_assoc]
  exact factorOver_comp a.hom

/-- A small category of actual structure arrows for the given big-site object. -/
abbrev Index (X : Over S) :=
  SmallModel.{u} (StructuredArrow X (modelInclusion X ⋙ Scheme.Etale.forget S))

/-- The structure arrows in the small representation. -/
def indexInclusion (X : Over S) :
    Index X ⥤ StructuredArrow X (Scheme.Etale.forget S) :=
  (equivSmallModel.{u} _).inverse ⋙
    StructuredArrow.pre X (modelInclusion X) (Scheme.Etale.forget S)

instance indexInclusion_initial (X : Over S) : (indexInclusion X).Initial :=
  inferInstanceAs (Functor.Initial (_ ⋙ _))

/-- The complete structure-arrow category is cofiltered. -/
instance arrow_isCofiltered (X : Over S) :
    IsCofiltered (StructuredArrow X (Scheme.Etale.forget S)) :=
  IsCofiltered.of_hasFiniteLimits _

/-- The small representation is witnessed by the specified initial functor. -/
instance arrow_initiallySmall (X : Over S) :
    InitiallySmall.{u} (StructuredArrow X (Scheme.Etale.forget S)) :=
  InitiallySmall.mk' (indexInclusion X)

/-- The same small representation in the orientation used for presheaf Lan. -/
def colimitIndex (X : Over S) :
    (Index X)ᵒᵖ ⥤ CostructuredArrow (Scheme.Etale.forget S).op (op X) :=
  (indexInclusion X).op ⋙ (structuredArrowOpEquivalence (Scheme.Etale.forget S) X).functor

instance colimitIndex_final (X : Over S) : (colimitIndex X).Final :=
  inferInstanceAs (Functor.Final (_ ⋙ _))

/-- Universal property of the small representation, for any coefficient
category with colimits in universe `u`. -/
def indexColimitCocone {A : Type v} [Category.{w} A] [HasColimitsOfSize.{u, u} A]
    (X : Over S)
    (D : CostructuredArrow (Scheme.Etale.forget S).op (op X) ⥤ A) :
    ColimitCocone D := by
  letI : HasColimitsOfShape (Index X)ᵒᵖ A :=
    HasColimitsOfSize.has_colimits_of_shape _
  letI : HasColimit (colimitIndex X ⋙ D) :=
    HasColimitsOfShape.has_colimit _
  exact Functor.Final.colimitCoconeOfComp (colimitIndex X)
    (getColimitCocone (colimitIndex X ⋙ D))

/-- Pointwise Kan colimits exist in the original coefficient universe, without
asserting that the whole small étale category is essentially small. -/
instance hasPointwiseLeftKanExtension {A : Type v} [Category.{w} A]
    [HasColimitsOfSize.{u, u} A] (P : S.Etaleᵒᵖ ⥤ A) :
    (Scheme.Etale.forget S).op.HasPointwiseLeftKanExtension P :=
  fun X ↦ HasColimit.mk (indexColimitCocone X.unop _)

instance hasLeftKanExtension {A : Type v} [Category.{w} A]
    [HasColimitsOfSize.{u, u} A] (P : S.Etaleᵒᵖ ⥤ A) :
    (Scheme.Etale.forget S).op.HasLeftKanExtension P :=
  Functor.HasLeftKanExtension.mk
    ((Scheme.Etale.forget S).op.pointwiseLeftKanExtension P)
    ((Scheme.Etale.forget S).op.pointwiseLeftKanExtensionUnit P)

/-- The actual coefficient-valued presheaf left Kan extension. -/
def functor (S : Scheme.{u}) (A : Type v) [Category.{w} A]
    [HasColimitsOfSize.{u, u} A] :
    (S.Etaleᵒᵖ ⥤ A) ⥤ (Over S)ᵒᵖ ⥤ A :=
  (Scheme.Etale.forget S).op.lan

/-- Unit and counit, with all naturality and triangle identities. -/
def adjunction (S : Scheme.{u}) (A : Type v) [Category.{w} A]
    [HasColimitsOfSize.{u, u} A] :
    functor S A ⊣ (Functor.whiskeringLeft _ _ A).obj (Scheme.Etale.forget S).op :=
  (Scheme.Etale.forget S).op.lanAdjunction A

/-! ## Arbitrary presheaves of modules

The source objects need not form a small category. Instead of a coproduct
of representables indexed by all source objects, use the objectwise free
module on a small-valued presheaf. Every module presheaf has a presentation
by two such free objects. Their inverse images are the free target modules
on the actual set-valued Kan extensions; one finite coequalizer constructs
the inverse image of an arbitrary module presheaf.
-/

section FreePresentation

variable {C : Type v} [Category.{w} C] (A : Cᵒᵖ ⥤ RingCat.{u})

/-- The presheaf of all sections of a module presheaf. -/
abbrev sections (M : PresheafOfModules.{u} A) : Cᵒᵖ ⥤ Type u :=
  M.presheaf ⋙ CategoryTheory.forget AddCommGrpCat

/-- The canonical free module on all sections, formed objectwise. -/
abbrev freeSections (M : PresheafOfModules.{u} A) :=
  (PresheafOfModules.free A).obj (sections A M)

/-- The free/forget counit evaluates each generator at its section. -/
def freeProjection (M : PresheafOfModules.{u} A) : freeSections A M ⟶ M :=
  (PresheafOfModules.freeAdjunction A).counit.app M

instance freeProjection_epi (M : PresheafOfModules.{u} A) : Epi (freeProjection A M) :=
  inferInstanceAs (Epi ((PresheafOfModules.freeAdjunction A).counit.app M))

/-- All linear relations among the section generators, again presented freely. -/
def relations (M : PresheafOfModules.{u} A) :
    freeSections A (kernel (freeProjection A M)) ⟶ freeSections A M :=
  freeProjection A (kernel (freeProjection A M)) ≫ kernel.ι (freeProjection A M)

@[reassoc (attr := simp)]
theorem relations_projection (M : PresheafOfModules.{u} A) :
    relations A M ≫ freeProjection A M = 0 := by
  simp [relations]

/-- The presentation uses only a finite cokernel, in the original module universe. -/
abbrev presentationCofork (M : PresheafOfModules.{u} A) : CokernelCofork (relations A M) :=
  CokernelCofork.ofπ _ (relations_projection A M)

/-- The canonical free presentation really presents the original module presheaf. -/
def presentationIsColimit (M : PresheafOfModules.{u} A) :
    IsColimit (presentationCofork A M) := by
  let T := ShortComplex.mk _ _ (kernel.condition (freeProjection A M))
  let Q := ShortComplex.mk _ _ (relations_projection A M)
  let f : Q ⟶ T :=
    { τ₁ := freeProjection A (kernel (freeProjection A M))
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _ }
  exact ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono f).2
    (T.exact_of_f_is_kernel (kernelIsKernel _))).gIsCokernel

end FreePresentation

section ModulePullback

variable {A : S.Etaleᵒᵖ ⥤ RingCat.{u}} {R : (Over S)ᵒᵖ ⥤ RingCat.{u}}
  (φ : A ⟶ (Scheme.Etale.forget S).op ⋙ R)

/-- The actual inverse image of a free module presheaf is the free module on
its set-valued Kan extension. The bijection also records the given coefficient map. -/
def freeCorepresentable (P : S.Etaleᵒᵖ ⥤ Type u) :
    (PresheafOfModules.pushforward φ ⋙
      coyoneda.obj (op ((PresheafOfModules.free A).obj P))).CorepresentableBy
        ((PresheafOfModules.free R).obj ((functor S (Type u)).obj P)) where
  homEquiv {N} :=
    (((adjunction S (Type u)).comp (PresheafOfModules.freeAdjunction R)).homEquiv P N).trans
      ((PresheafOfModules.freeAdjunction A).homEquiv P
        ((PresheafOfModules.pushforward φ).obj N)).symm
  homEquiv_comp {N N'} g f := by
    change
      ((PresheafOfModules.freeAdjunction A).homEquiv P
        ((PresheafOfModules.pushforward φ).obj N')).symm
          ((((adjunction S (Type u)).comp (PresheafOfModules.freeAdjunction R)).homEquiv P N')
            (f ≫ g)) =
        ((PresheafOfModules.freeAdjunction A).homEquiv P
          ((PresheafOfModules.pushforward φ).obj N)).symm
            ((((adjunction S (Type u)).comp (PresheafOfModules.freeAdjunction R)).homEquiv P N) f) ≫
          (PresheafOfModules.pushforward φ).map g
    apply ((PresheafOfModules.freeAdjunction A).homEquiv P
      ((PresheafOfModules.pushforward φ).obj N')).injective
    rw [Equiv.apply_symm_apply,
      (PresheafOfModules.freeAdjunction A).homEquiv_naturality_right,
      Equiv.apply_symm_apply]
    exact (((adjunction S (Type u)).comp
      (PresheafOfModules.freeAdjunction R)).homEquiv_naturality_right f g)

/-- The finite free presentation lifted to the partial adjoint source.
Each object has the fully proved, specified free-Kan corepresentation above. -/
def presentationLift (M : PresheafOfModules.{u} A) :
    WalkingParallelPair ⥤ (PresheafOfModules.pushforward.{u} φ).PartialLeftAdjointSource :=
  ObjectProperty.lift _ (parallelPair (relations A M) 0) (fun j ↦ by
    cases j <;> exact (freeCorepresentable φ _).isCorepresentable)

/-- The actual target presentation diagram, including the linear relation map.
The partial-adjoint owner uses only the proved free-Kan corepresentations. -/
def moduleDiagram (M : PresheafOfModules.{u} A) :=
  presentationLift φ M ⋙ (PresheafOfModules.pushforward.{u} φ).partialLeftAdjoint

/-- The inverse-image object is the finite colimit of its actual presentation. -/
def moduleObject (M : PresheafOfModules.{u} A) : PresheafOfModules.{u} R :=
  colimit (moduleDiagram φ M)

/-- The finite presentation's universal property gives a corepresentation of
the actual module pushforward on every source module presheaf. -/
def moduleCorepresentable (M : PresheafOfModules.{u} A) :
    (PresheafOfModules.pushforward φ ⋙ coyoneda.obj (op M)).CorepresentableBy
      (moduleObject φ M) :=
  Functor.corepresentableByCompCoyonedaObjOfIsColimit
    (R := presentationLift φ M) (presentationIsColimit A M) (colimit.isColimit _)

/-- The actual module inverse-image functor, with maps induced by the proved
presentation universal property. -/
def moduleFunctor : PresheafOfModules.{u} A ⥤ PresheafOfModules.{u} R :=
  Adjunction.leftAdjointOfEquiv
    (fun M N ↦ (moduleCorepresentable φ M).homEquiv (Y := N))
    (fun M _ _ g f ↦ (moduleCorepresentable φ M).homEquiv_comp g f)

/-- Unit, counit, naturality, and triangle identities of the specified module
inverse image. No right-adjoint existence assertion is an input. -/
def moduleAdjunction : moduleFunctor φ ⊣ PresheafOfModules.pushforward.{u} φ :=
  Adjunction.adjunctionOfEquivLeft
    (fun M N ↦ (moduleCorepresentable φ M).homEquiv (Y := N))
    (fun M _ _ g f ↦ (moduleCorepresentable φ M).homEquiv_comp g f)

/-- The existence instance retains the proved arbitrary-coefficient construction.
It also lets legacy pullbacks infer the witness directly from their coefficient map. -/
instance modulePushforward_isRightAdjoint :
    (PresheafOfModules.pushforward.{u} φ).IsRightAdjoint :=
  (moduleAdjunction φ).isRightAdjoint

/-- Object computation: the specified inverse image is the finite presentation colimit. -/
@[simp] theorem moduleFunctor_obj (M : PresheafOfModules.{u} A) :
    (moduleFunctor φ).obj M = moduleObject φ M := rfl

/-- Restriction maps commute with each actual colimit generator. Together
with the colimit universal property this determines the restriction maps. -/
theorem moduleObject_restriction_ι (M : PresheafOfModules.{u} A)
    (j : WalkingParallelPair) {X Y : (Over S)ᵒᵖ} (f : X ⟶ Y) :
    ((moduleDiagram φ M).obj j).map f ≫
        (ModuleCat.restrictScalars (R.map f).hom).map
          ((colimit.ι (moduleDiagram φ M) j).app Y) =
      (colimit.ι (moduleDiagram φ M) j).app X ≫ (moduleObject φ M).map f :=
  (colimit.ι (moduleDiagram φ M) j).naturality f

/-- The specified module adjunction unit. -/
abbrev moduleUnit := (moduleAdjunction φ).unit

/-- The specified module adjunction counit. -/
abbrev moduleCounit := (moduleAdjunction φ).counit

end ModulePullback

end AlgebraicGeometry.Scheme.Etale.PresheafPullback
