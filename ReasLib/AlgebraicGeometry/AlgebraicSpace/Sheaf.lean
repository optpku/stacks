module

public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Ulift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeFunctor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SmallSheaf
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf

/-!
# Sheaves associated to algebraic spaces

This module records the presheaf and sheaf valued functors of points of an algebraic space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u v w

namespace AlgebraicGeometry.AlgebraicSpace

/-- The small sheaf of points, functorially in the algebraic space. -/
def smallSheafFunctor {S : Scheme.{u}} :
    AlgebraicSpace S ⥤ Sheaf (Scheme.fppfTopology.over S) (Type u) where
  obj := toSmallSheaf
  map := toSmallSheafMap

set_option backward.isDefEq.respectTransparency false in
/-- The small-sheaf functor preserves the explicitly constructed fibre products.
The proof uses their presheaf universal property, so no inverse is selected from
an unproved preservation claim. -/
instance smallSheafFunctor_preservesPullback {S : Scheme.{u}}
    {X Y Z : AlgebraicSpace S} (f : X ⟶ Z) (g : Y ⟶ Z) :
    CategoryTheory.Limits.PreservesLimit (CategoryTheory.Limits.cospan f g)
      (smallSheafFunctor (S := S)) := by
  let h := AlgebraicGeometry.AlgebraicSpace.isPullback f g
  apply CategoryTheory.Limits.preservesLimit_of_preserves_limit_cone h.isLimit
  refine (CategoryTheory.Limits.PullbackCone.isLimitMapConeEquiv h.cone
    smallSheafFunctor).symm ?_
  apply CategoryTheory.Limits.isLimitOfIsLimitPullbackConeMap
    (sheafToPresheaf (Scheme.fppfTopology.over S) (Type u))
  exact (AlgebraicGeometry.AlgebraicSpace.pullbackOver_isPullback_presheaf f g).isLimit

/-- Preservation of all pullback diagrams by the small-sheaf functor. -/
instance smallSheafFunctor_preservesPullbacks {S : Scheme.{u}} :
    CategoryTheory.Limits.PreservesLimitsOfShape CategoryTheory.Limits.WalkingCospan
      (smallSheafFunctor (S := S)) where
  preservesLimit {K} := CategoryTheory.Limits.preservesLimit_of_iso_diagram _
    (CategoryTheory.Limits.diagramIsoCospan K).symm

set_option backward.isDefEq.respectTransparency false in
/-- The same pullback preservation in a slice over an algebraic space. -/
instance smallSheafFunctor_over_preservesPullbacks {S : Scheme.{u}}
    (B : AlgebraicSpace S) :
    CategoryTheory.Limits.PreservesLimitsOfShape CategoryTheory.Limits.WalkingCospan
      (Over.post smallSheafFunctor : Over B ⥤ Over (toSmallSheaf B)) where
  preservesLimit {K} := by
    let hreflect : CategoryTheory.Limits.ReflectsLimitsOfShape
        CategoryTheory.Limits.WalkingCospan (Over.forget (toSmallSheaf B)) :=
      CategoryTheory.reflectsLimitsOfShapeOfCreatesLimitsOfShape _
    letI : CategoryTheory.Limits.ReflectsLimit
        (K ⋙ (Over.post smallSheafFunctor : Over B ⥤ Over (toSmallSheaf B)))
        (Over.forget (toSmallSheaf B)) :=
      hreflect.reflectsLimit
    have : CategoryTheory.Limits.PreservesLimit K
        ((Over.post smallSheafFunctor : Over B ⥤ Over (toSmallSheaf B)) ⋙
          Over.forget (toSmallSheaf B)) :=
      inferInstanceAs (CategoryTheory.Limits.PreservesLimit K
        (Over.forget B ⋙ smallSheafFunctor))
    exact CategoryTheory.Limits.preservesLimit_of_reflects_of_preserves _
      (Over.forget (toSmallSheaf B))

/-- The forgetful functor sending an algebraic space to its functor of points. -/
def forgetToPresheaf {S : Scheme.{u}} :
    AlgebraicSpace S ⥤ ((Over S)ᵒᵖ ⥤ Type u) where
  obj X := X.functorOfPoints
  map f := f

/-- Morphisms of spaces are exactly transformations of their functors of points. -/
instance forgetToPresheaf_full {S : Scheme.{u}} :
    (forgetToPresheaf (S := S)).Full where
  map_surjective f := ⟨f, rfl⟩

/-- The functor of points is faithful by the definition of a space morphism. -/
instance forgetToPresheaf_faithful {S : Scheme.{u}} :
    (forgetToPresheaf (S := S)).Faithful where
  map_injective h := h

/-- The underlying presheaf of `forgetToPresheaf.obj X` is the functor of points. -/
theorem forgetToPresheaf_obj {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (forgetToPresheaf.obj X) = X.functorOfPoints :=
  rfl

/-- The action of `forgetToPresheaf` on morphisms is the identity on transformations. -/
theorem forgetToPresheaf_map {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    forgetToPresheaf.map f = f :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A limit of algebraic spaces remains a limit on functors of points.
Evaluation at a test scheme is represented by its associated algebraic space,
so its limiting element is the Yoneda element of the universal cone map. -/
instance forgetToPresheaf_preservesLimit {S : Scheme.{u}}
    {J : Type v} [Category.{w} J] (D : J ⥤ AlgebraicSpace S) :
    CategoryTheory.Limits.PreservesLimit D (forgetToPresheaf (S := S)) := by
  apply CategoryTheory.Limits.preservesLimit_of_evaluation
  intro T
  constructor
  intro c hc
  rw [CategoryTheory.Limits.Types.isLimit_iff]
  intro xs hxs
  let t : CategoryTheory.Limits.Cone D :=
    { pt := ofOver T.unop
      π :=
        { app i := yonedaEquiv.symm (xs i)
          naturality := by
            intro i j f
            change yonedaEquiv.symm (xs j) = yonedaEquiv.symm (xs i) ≫ D.map f
            apply yonedaEquiv.injective
            change yonedaEquiv (yonedaEquiv.symm (xs j)) =
              yonedaEquiv ((yonedaEquiv.symm (xs i) : yoneda.obj T.unop ⟶
                (D.obj i).functorOfPoints) ≫ (D.map f :
                  (D.obj i).functorOfPoints ⟶ (D.obj j).functorOfPoints))
            rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact (hxs f).symm } }
  refine ⟨yonedaEquiv (hc.lift t), ?_, ?_⟩
  · intro i
    have h : (hc.lift t : yoneda.obj T.unop ⟶ c.pt.functorOfPoints) ≫
        (c.π.app i : c.pt.functorOfPoints ⟶ (D.obj i).functorOfPoints) =
        yonedaEquiv.symm (xs i) := hc.fac t i
    have h' := congrArg yonedaEquiv h
    exact (yonedaEquiv_comp (X := T.unop)
      (hc.lift t : yoneda.obj T.unop ⟶ c.pt.functorOfPoints)
      (c.π.app i : c.pt.functorOfPoints ⟶ (D.obj i).functorOfPoints)).symm.trans
        (h'.trans (yonedaEquiv.apply_symm_apply (xs i)))
  · intro y hy
    apply yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    apply hc.hom_ext (W := ofOver T.unop)
    intro i
    rw [hc.fac]
    apply yonedaEquiv.injective
    change yonedaEquiv ((yonedaEquiv.symm y : yoneda.obj T.unop ⟶
      c.pt.functorOfPoints) ≫ (c.π.app i : c.pt.functorOfPoints ⟶
        (D.obj i).functorOfPoints)) = yonedaEquiv (yonedaEquiv.symm (xs i))
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hy i

/-- The actual preserved limit certificate for an arbitrary given cone. -/
def isLimit_forgetToPresheaf_mapCone {S : Scheme.{u}}
    {J : Type v} [Category.{w} J] {D : J ⥤ AlgebraicSpace S}
    {c : CategoryTheory.Limits.Cone D} (hc : CategoryTheory.Limits.IsLimit c) :
    CategoryTheory.Limits.IsLimit (forgetToPresheaf.mapCone c) :=
  CategoryTheory.Limits.isLimitOfPreserves forgetToPresheaf hc

/-- A scheme limit, viewed as a cone of represented algebraic spaces, is still
limiting: forgetting it to presheaves gives the Yoneda limit cone. -/
instance ofOverFunctor_preservesLimit {S : Scheme.{u}}
    {J : Type v} [Category.{w} J] (U : J ⥤ Over S) :
    CategoryTheory.Limits.PreservesLimit U (ofOverFunctor S) := by
  letI : CategoryTheory.Limits.PreservesLimit U (ofOverFunctor S ⋙ forgetToPresheaf) :=
    inferInstanceAs (CategoryTheory.Limits.PreservesLimit U yoneda)
  exact CategoryTheory.Limits.preservesLimit_of_reflects_of_preserves (ofOverFunctor S)
    forgetToPresheaf

/-- The functor of points of an algebraic space is a sheaf for the fppf topology. -/
theorem toSheaf_isSheaf {S : Scheme.{u}} (X : AlgebraicSpace S) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over S)
      (X.functorOfPoints ⋙ uliftFunctor.{u + 1, u}) :=
  (isSheaf_iff_isSheaf_of_type _ _).mpr
    ((Presieve.isSheaf_comp_uliftFunctor_iff _).mpr
      ((isSheaf_iff_isSheaf_of_type _ _).mp X.isSheaf))

/-- The functor sending an algebraic space to its universe-raised sheaf of points. -/
def toSheaf {S : Scheme.{u}} :
    AlgebraicSpace S ⥤ Sheaf (Scheme.fppfTopology.over S) (Type (u + 1)) where
  obj X := ⟨X.functorOfPoints ⋙ uliftFunctor.{u + 1, u}, toSheaf_isSheaf X⟩
  map f := ObjectProperty.homMk (Functor.whiskerRight f uliftFunctor.{u + 1, u})

set_option backward.isDefEq.respectTransparency false in
/-- Universe raising and passage to sheaves preserve every existing space limit. -/
instance toSheaf_preservesLimit {S : Scheme.{u}}
    {J : Type v} [Category.{w} J] (D : J ⥤ AlgebraicSpace S) :
    CategoryTheory.Limits.PreservesLimit D (toSheaf (S := S)) := by
  letI : CategoryTheory.Limits.PreservesLimit D
      (toSheaf ⋙ sheafToPresheaf (Scheme.fppfTopology.over S) (Type (u + 1))) := by
    apply CategoryTheory.Limits.preservesLimit_of_evaluation
    intro T
    let e : coyoneda.obj (Opposite.op (ofOver T.unop)) ≅
        (toSheaf ⋙ sheafToPresheaf (Scheme.fppfTopology.over S) (Type (u + 1))) ⋙
          (evaluation (Over S)ᵒᵖ (Type (u + 1))).obj T :=
      NatIso.ofComponents (fun X =>
        ((yonedaEquiv : (ofOver T.unop ⟶ X) ≃ X.functorOfPoints.obj T).trans Equiv.ulift.symm).toIso)
        (by intro X Y f; ext h; rfl)
    exact CategoryTheory.Limits.preservesLimit_of_natIso D e
  exact CategoryTheory.Limits.preservesLimit_of_reflects_of_preserves toSheaf
    (sheafToPresheaf (Scheme.fppfTopology.over S) (Type (u + 1)))

/-- The sheaf of a represented space is the represented fppf sheaf, with both
maps given by the identity on universe-raised scheme morphisms. -/
def ofOverSheafIso {S : Scheme.{u}} (T : Over S) :
    toSheaf.obj (ofOver T) ≅ (Scheme.fppfTopology.over S).uliftYoneda.{u + 1}.obj T :=
  Iso.refl _

/-- The underlying presheaf of `toSheaf.obj X` is the universe-raised functor of points. -/
theorem toSheaf_obj {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (toSheaf.obj X).obj = X.functorOfPoints ⋙ uliftFunctor.{u + 1, u} :=
  rfl

/-- The action of `toSheaf` on morphisms is universe-raising of the transformation. -/
theorem toSheaf_map {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    (toSheaf.map f).hom = Functor.whiskerRight f uliftFunctor.{u + 1, u} :=
  rfl

/-- The atlas of a presentation, viewed as a morphism of fppf sheaves. -/
def atlasToSheaf {S : Scheme.{u}} {F : AlgebraicSpace S} (P : Presentation F) :
    (Scheme.fppfTopology.over S).uliftYoneda.{u + 1}.obj P.U ⟶ toSheaf.obj F :=
  ObjectProperty.homMk (Functor.whiskerRight P.atlas uliftFunctor.{u + 1, u})

/-- The represented-sheaf identification preserves a specified atlas map. -/
@[reassoc (attr := simp)] theorem ofOverSheafIso_atlas {S : Scheme.{u}}
    {X : AlgebraicSpace S} (P : Presentation X) :
    (ofOverSheafIso P.U).hom ≫ atlasToSheaf P =
      toSheaf.map (P.atlas : ofOver P.U ⟶ X) := by
  rfl

/-- The represented-sheaf identification is natural in scheme morphisms. -/
@[reassoc (attr := simp)] theorem ofOverSheafIso_naturality {S : Scheme.{u}}
    {T U : Over S} (f : T ⟶ U) :
    toSheaf.map (yoneda.map f : ofOver T ⟶ ofOver U) ≫ (ofOverSheafIso U).hom =
      (ofOverSheafIso T).hom ≫ (Scheme.fppfTopology.over S).uliftYoneda.{u + 1}.map f := by
  rfl

/-- Every presentation identifies the sheaf of points with the fppf quotient by its relation,
compatibly with the given atlas and the quotient projection. This is the identification
`F ≅ U/R` in the remark following Stacks, Tag 0263. -/
theorem Presentation.exists_toSheaf_iso_quotientSheaf {S : Scheme.{u}}
    {F : AlgebraicSpace S} (P : Presentation F) :
    ∃ e : toSheaf.obj F ≅ P.R.quotientSheaf (Scheme.fppfTopology.over S),
      atlasToSheaf P ≫ e.hom = P.R.quotientMap (Scheme.fppfTopology.over S) :=
  sorry

/-- Universe-raised functor of points of an algebraic space is an fppf sheaf. -/
theorem uliftSheaf_isSheaf {S : Scheme.{u}} (X : AlgebraicSpace S) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over S)
      (X.functorOfPoints ⋙ uliftFunctor.{u + 1, u}) :=
  toSheaf_isSheaf X

/-- The universe-raised fppf sheaf of points of an algebraic space. -/
abbrev uliftSheaf {S : Scheme.{u}} (X : AlgebraicSpace S) :
    Sheaf (Scheme.fppfTopology.over S) (Type (u + 1)) :=
  toSheaf.obj X

/-- The underlying presheaf of `uliftSheaf X` is the universe-raised functor of points. -/
theorem uliftSheaf_obj {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (uliftSheaf X).obj = X.functorOfPoints ⋙ uliftFunctor.{u + 1, u} :=
  toSheaf_obj X

/-- The sheaf morphism induced by a morphism of algebraic spaces. -/
abbrev uliftSheafMap {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    uliftSheaf X ⟶ uliftSheaf Y :=
  toSheaf.map f

/-- The underlying presheaf morphism of `uliftSheafMap f` is universe-raising of `f`. -/
theorem uliftSheafMap_hom {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    (uliftSheafMap f).hom = Functor.whiskerRight f uliftFunctor.{u + 1, u} :=
  toSheaf_map f

end AlgebraicGeometry.AlgebraicSpace
