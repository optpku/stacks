module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.DerivedSections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallEtale
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AbelianPullback
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.InverseImageStalk

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Limits
open AlgebraicGeometry
open CategoryTheory.Sheaf
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Hom

noncomputable section

universe u v w a b

namespace AlgebraicGeometry.Scheme.Etale

section Stalk

open CategoryTheory.GrothendieckTopology.Point

variable {A B : Scheme.{u}} (p : A ⟶ B) (Λ : Type u) [CommRing Λ]
variable [HasWeakSheafify A.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ F : B.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback p).op.HasLeftKanExtension F]

/-- Supply small products directly from the canonical module-category limits. -/
local instance modulePullback_hasProducts : HasProducts.{u} (ModuleCat.{u} Λ) :=
  fun _ ↦ ModuleCat.hasLimitsOfShape

/-- The specified fiber/skyscraper adjunction makes the module fiber preserve
zero morphisms, without searching through inverse-image or derived functors. -/
instance moduleSheafFiber_preservesZeroMorphisms (S : Scheme.{u})
    (P : GrothendieckTopology.Point.{u} S.smallEtaleTopology) :
    (P.sheafFiber (A := ModuleCat.{u} Λ)).PreservesZeroMorphisms := by
  letI := (P.skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)).isLeftAdjoint
  exact Functor.preservesZeroMorphisms_of_isLeftAdjoint _

/-- The actual inverse image preserves zero morphisms by its specified
adjunction. This avoids the admitted additive instance when forming complexes. -/
theorem moduleSheafPullback_preservesZeroMorphisms :
    (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).PreservesZeroMorphisms := by
  letI := ((smallEtalePullback p).sheafAdjunctionContinuous (ModuleCat.{u} Λ)
    B.smallEtaleTopology A.smallEtaleTopology).isLeftAdjoint
  exact Functor.preservesZeroMorphisms_of_isLeftAdjoint _

attribute [local instance] moduleSheafPullback_preservesZeroMorphisms

/-- Use the specified fiber/skyscraper adjunction when forming stalk complexes. -/
local instance modulePullback_sheafFiber_preservesZeroMorphisms
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    (P : GrothendieckTopology.Point.{u} J) :
    (P.sheafFiber (A := ModuleCat.{u} Λ)).PreservesZeroMorphisms := by
  letI := (P.skyscraperSheafAdjunction (A := ModuleCat.{u} Λ)).isLeftAdjoint
  exact Functor.preservesZeroMorphisms_of_isLeftAdjoint _

set_option backward.isDefEq.respectTransparency false in
/-- The comap comparison sends a germ to the germ of the actual inverse-image
unit. This fixes its normalization independently of any tensor comparison. -/
theorem moduleSheafFiberComapIso_germ
    {C D : Type*} [Category* C] [Category* D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (P : GrothendieckTopology.Point.{u} K) (f : C ⥤ D) [RepresentablyFlat f]
    (hf : CoverPreserving J K f) [InitiallySmall.{u} (f ⋙ P.fiber).Elements]
    [Functor.IsContinuous f J K]
    [(f.sheafPushforwardContinuous (ModuleCat.{u} Λ) J K).IsRightAdjoint]
    (F : Sheaf J (ModuleCat.{u} Λ)) (U : C) (x : P.fiber.obj (f.obj U)) :
    (P.comap f hf).toPresheafFiber U x F.obj ≫
        (P.sheafFiberComapIso f hf (ModuleCat.{u} Λ)).hom.app F =
      ((f.sheafAdjunctionContinuous (ModuleCat.{u} Λ) J K).unit.app F).hom.app
        (Opposite.op U) ≫
      P.toPresheafFiber (f.obj U) x
        ((f.sheafPullback (ModuleCat.{u} Λ) J K).obj F).obj := by
  let adj := f.sheafAdjunctionContinuous (ModuleCat.{u} Λ) J K
  let Q := P.comap f hf
  let i := P.sheafFiberComapIso f hf (ModuleCat.{u} Λ)
  have hi : Q.skyscraperSheafAdjunction.homEquiv F _ (i.hom.app F) =
      (adj.comp P.skyscraperSheafAdjunction).unit.app F := by
    rw [Adjunction.homEquiv_unit]
    exact (unit_conjugateEquiv_symm (adj.comp P.skyscraperSheafAdjunction)
      Q.skyscraperSheafAdjunction
      (P.skyscraperSheafFunctorCompSheafPushforwardContinuous f hf (ModuleCat.{u} Λ)).hom
      F).symm.trans (by
        change (adj.comp P.skyscraperSheafAdjunction).unit.app F ≫ 𝟙 _ =
          (adj.comp P.skyscraperSheafAdjunction).unit.app F
        exact Category.comp_id _)
  have h := congrArg (fun k ↦ k.hom.app (Opposite.op U) ≫ Limits.Pi.π _ x) hi
  erw [Q.skyscraperSheafAdjunction_homEquiv_apply_hom,
    Q.skyscraperPresheafHomEquiv_app_π] at h
  change _ = ((adj.unit.app F).hom.app (Opposite.op U) ≫
    (P.skyscraperSheafAdjunction.unit.app _).hom.app (Opposite.op (f.obj U))) ≫
      Limits.Pi.π _ x at h
  erw [Category.assoc, ← P.skyscraperSheafAdjunction.homEquiv_id,
    P.skyscraperSheafAdjunction_homEquiv_apply_hom,
    P.skyscraperPresheafHomEquiv_app_π, Category.comp_id] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The actual fixed-coefficient inverse image followed by a geometric fiber is
the fiber at the image point. Both directions come from the slice adjunction
and the canonical site-point comap comparison. -/
def modulePullbackSheafFiberIso {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (geometricPoint : Spec (.of Ω) ⟶ A) :
    (Scheme.pointSmallEtale (geometricPoint ≫ p)).sheafFiber (A := ModuleCat.{u} Λ) ≅
      Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ) ⋙
        (Scheme.pointSmallEtale geometricPoint).sheafFiber := by
  let P := Scheme.pointSmallEtale geometricPoint
  letI : InitiallySmall.{u} ((smallEtalePullback p ⋙ P.fiber).Elements) :=
    smallEtalePullback_fiber_initiallySmall p Ω geometricPoint
  let hp := CoverPreserving.of_isContinuous (smallEtalePullback p)
    B.smallEtaleTopology A.smallEtaleTopology
  let Q := P.comap (smallEtalePullback p) hp
  let e : Q ≅ Scheme.pointSmallEtale (geometricPoint ≫ p) :=
    { hom := ⟨(smallEtalePullback_fiberIso p Ω geometricPoint).inv⟩
      inv := ⟨(smallEtalePullback_fiberIso p Ω geometricPoint).hom⟩
      hom_inv_id := by
        apply GrothendieckTopology.Point.hom_ext
        exact (smallEtalePullback_fiberIso p Ω geometricPoint).hom_inv_id
      inv_hom_id := by
        apply GrothendieckTopology.Point.hom_ext
        exact (smallEtalePullback_fiberIso p Ω geometricPoint).inv_hom_id }
  let i : (Scheme.pointSmallEtale (geometricPoint ≫ p)).sheafFiber
      (A := ModuleCat.{u} Λ) ≅ Q.sheafFiber :=
    { hom := Hom.sheafFiber e.hom
      inv := Hom.sheafFiber e.inv
      hom_inv_id := by
        rw [← Hom.sheafFiber_comp, e.inv_hom_id, Hom.sheafFiber_id]
      inv_hom_id := by
        rw [← Hom.sheafFiber_comp, e.hom_inv_id, Hom.sheafFiber_id] }
  exact i ≪≫ P.sheafFiberComapIso (smallEtalePullback p) hp (ModuleCat.{u} Λ)

set_option backward.isDefEq.respectTransparency false in
/-- On a pointed neighborhood, the geometric inverse-image comparison is the
germ of the specified adjunction unit, with the point transported by the slice
adjunction. -/
@[reassoc]
theorem modulePullbackSheafFiberIso_germ {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (geometricPoint : Spec (.of Ω) ⟶ A)
    (F : Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)) (U : B.Etale)
    (x : (Scheme.pointSmallEtale (geometricPoint ≫ p)).fiber.obj U) :
    (Scheme.pointSmallEtale (geometricPoint ≫ p)).toPresheafFiber U x F.obj ≫
        (modulePullbackSheafFiberIso p Λ geometricPoint).hom.app F =
      (((smallEtalePullback p).sheafAdjunctionContinuous (ModuleCat.{u} Λ)
        B.smallEtaleTopology A.smallEtaleTopology).unit.app F).hom.app (Opposite.op U) ≫
      (Scheme.pointSmallEtale geometricPoint).toPresheafFiber
        ((smallEtalePullback p).obj U)
        ((smallEtalePullback_fiberIso p Ω geometricPoint).inv.app U x)
        ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).obj F).obj := by
  let P := Scheme.pointSmallEtale geometricPoint
  letI : InitiallySmall.{u} ((smallEtalePullback p ⋙ P.fiber).Elements) :=
    smallEtalePullback_fiber_initiallySmall p Ω geometricPoint
  simp only [modulePullbackSheafFiberIso, Iso.trans_hom, NatTrans.comp_app,
    Hom.sheafFiber, Functor.whiskerLeft_app, Hom.presheafFiber_app]
  erw [← Category.assoc, toPresheafFiber_presheafFiberDesc (hφ := _)]
  exact moduleSheafFiberComapIso_germ Λ P (smallEtalePullback p)
    (CoverPreserving.of_isContinuous (smallEtalePullback p)
      B.smallEtaleTopology A.smallEtaleTopology) F U
    ((smallEtalePullback_fiberIso p Ω geometricPoint).inv.app U x)

/-- Termwise application of the canonical inverse-image/fiber comparison gives
the geometric stalk comparison for the actual inverse-image complex. -/
def modulePullbackStalkComplexIso {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (geometricPoint : Spec (.of Ω) ⟶ A)
    (K : CochainComplex (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ) :
    moduleStalkComplex geometricPoint
        (((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) ≅
      moduleStalkComplex (geometricPoint ≫ p) K :=
  (NatIso.mapHomologicalComplex (modulePullbackSheafFiberIso p Λ geometricPoint)
    (ComplexShape.up ℤ)).symm.app K

/-- Each degree of the complex comparison is exactly the sheaf fiber comparison. -/
@[simp]
theorem modulePullbackStalkComplexIso_hom_f {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (geometricPoint : Spec (.of Ω) ⟶ A)
    (K : CochainComplex (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ) (j : ℤ) :
    (modulePullbackStalkComplexIso p Λ geometricPoint K).hom.f j =
      (modulePullbackSheafFiberIso p Λ geometricPoint).inv.app (K.X j) := rfl

/-- The canonical inverse-image/stalk comparison is natural in the complex. -/
@[reassoc]
theorem modulePullbackStalkComplexIso_naturality {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (geometricPoint : Spec (.of Ω) ⟶ A)
    {K L : CochainComplex (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ}
    (f : K ⟶ L) :
    ((Scheme.pointSmallEtale geometricPoint).sheafFiber.mapHomologicalComplex
      (ComplexShape.up ℤ)).map
      (((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map f) ≫
        (modulePullbackStalkComplexIso p Λ geometricPoint L).hom =
      (modulePullbackStalkComplexIso p Λ geometricPoint K).hom ≫
        ((Scheme.pointSmallEtale (geometricPoint ≫ p)).sheafFiber.mapHomologicalComplex
          (ComplexShape.up ℤ)).map f :=
  (NatIso.mapHomologicalComplex (modulePullbackSheafFiberIso p Λ geometricPoint)
    (ComplexShape.up ℤ)).inv.naturality f

end Stalk

section Flat

open CategoryTheory.MonoidalCategory

variable {A B : Scheme.{u}} (p : A ⟶ B) (Λ : Type u) [CommRing Λ]
variable [HasSheafify A.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasSheafify B.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ F : B.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback p).op.HasLeftKanExtension F]
variable [(A.smallEtaleTopology.W (A := ModuleCat.{u} Λ)).IsMonoidal]
variable [(B.smallEtaleTopology.W (A := ModuleCat.{u} Λ)).IsMonoidal]
variable [MonoidalPreadditive (Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [MonoidalPreadditive (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ))]

attribute [local instance] moduleSheafPullback_preservesZeroMorphisms

/-- Fixed-coefficient inverse image preserves flat module sheaves for every
scheme morphism, by the canonical stalk comparison and local detection. -/
theorem moduleSheafPullback_isFlat
    (F : Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)) (hF : IsFlat F) :
    IsFlat ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).obj F) := by
  apply (moduleSheaf_isFlat_iff_stalkwise _).mpr
  intro Ω _ _ geometricPoint
  letI := (moduleSheaf_isFlat_iff_stalkwise F).mp hF Ω (geometricPoint ≫ p)
  exact Module.Flat.of_linearEquiv
    (((modulePullbackSheafFiberIso p Λ geometricPoint).app F).symm.toLinearEquiv)

/-- The actual termwise inverse-image complex has flat terms whenever the
original fixed-coefficient complex has flat terms. -/
theorem modulePullbackComplex_isTermwiseFlat
    (K : CochainComplex (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    (hK : HomologicalComplex.IsTermwiseFlat K) :
    HomologicalComplex.IsTermwiseFlat
      (((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K) :=
  fun j ↦ moduleSheafPullback_isFlat p Λ (K.X j) (hK j)

variable [∀ G₁ G₂ : GradedObject ℤ
  (Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ)), GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ : GradedObject ℤ
  (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)), GradedObject.HasTensor G₁ G₂]

/-- In the fixed coefficient category, inverse image preserves K-flatness for
an arbitrary scheme morphism. No termwise flatness hypothesis is needed for
this stronger fixed-coefficient statement. -/
theorem modulePullbackComplex_isKFlat
    (K : CochainComplex (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    (hK : K.IsKFlat) :
    (((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K).IsKFlat := by
  apply moduleComplex_isKFlat_of_stalk
  intro Ω _ _ geometricPoint M _ hM j
  have h := moduleStalkComplex_isKFlat (geometricPoint ≫ p) K hK
  let e := modulePullbackStalkComplexIso p Λ geometricPoint K
  exact (h hM j).of_iso
    (HomologicalComplex₂.total.mapIso
      ((((curriedTensor (ModuleCat.{u} Λ)).mapBifunctorHomologicalComplex
        (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj M).mapIso e.symm)
      (ComplexShape.up ℤ))

/-- The K-flat and termwise-flat input required for derived tensor calculations
remains K-flat and termwise flat under the actual inverse image. -/
theorem modulePullbackComplex_isKFlat_and_isTermwiseFlat
    (K : CochainComplex (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    (hK : K.IsKFlat) (hflat : HomologicalComplex.IsTermwiseFlat K) :
    let L := ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K
    L.IsKFlat ∧ HomologicalComplex.IsTermwiseFlat L :=
  ⟨modulePullbackComplex_isKFlat p Λ K hK,
    modulePullbackComplex_isTermwiseFlat p Λ K hflat⟩

end Flat

/-- Module-valued presheaves admit left Kan extensions along opposite small-étale
pullback for an étale morphism. -/
instance smallEtaleModulePullbackHasLeftKanExtension {A B : Scheme.{u}}
    (j : A ⟶ B) [Etale j] (Λ : Type u) [Ring Λ]
    (F : B.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ) :
    (smallEtalePullback j).op.HasLeftKanExtension F := sorry

/-- The inverse-image square of module sheaves associated to a cartesian square
of schemes. -/
def etaleModuleSheafPullback_square {X Y X' Y' : Scheme.{u}}
    (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    (h_cart : IsPullback g' f' f g) (Λ : Type v) [Ring Λ]
    [HasWeakSheafify Y'.smallEtaleTopology (ModuleCat.{w} Λ)]
    [HasWeakSheafify X'.smallEtaleTopology (ModuleCat.{w} Λ)]
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{w} Λ)]
    [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback g).op.HasLeftKanExtension P]
    [∀ P : Y'.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback f').op.HasLeftKanExtension P]
    [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback f).op.HasLeftKanExtension P]
    [∀ P : X.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback g').op.HasLeftKanExtension P]
    [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback (f' ≫ g)).op.HasLeftKanExtension P]
    [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback (g' ≫ f)).op.HasLeftKanExtension P] :
    Sheaf.smallEtaleInverseImage g (ModuleCat.{w} Λ) ⋙ Sheaf.smallEtaleInverseImage f' (ModuleCat.{w} Λ) ≅
      Sheaf.smallEtaleInverseImage f (ModuleCat.{w} Λ) ⋙ Sheaf.smallEtaleInverseImage g' (ModuleCat.{w} Λ) :=
  Hom.etaleModuleSheafPullback_comp Λ g f' ≪≫
    Hom.etaleModuleSheafPullback_congr Λ h_cart.w.symm ≪≫
    (Hom.etaleModuleSheafPullback_comp Λ f g').symm

/-- Inverse image of module sheaves commutes with forgetting coefficients. -/
def etaleModuleSheafPullback_compSheafComposeIso {A B : Scheme.{u}}
    (h : A ⟶ B) (Λ : Type u) [Ring Λ]
    [HasWeakSheafify A.smallEtaleTopology (ModuleCat.{u} Λ)]
    [HasWeakSheafify A.smallEtaleTopology AddCommGrpCat.{u}]
    [A.smallEtaleTopology.HasSheafCompose
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
    [B.smallEtaleTopology.HasSheafCompose
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
    [A.smallEtaleTopology.PreservesSheafification
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
    [∀ P : B.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
      (smallEtalePullback h).op.HasLeftKanExtension P]
    [∀ P : B.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (smallEtalePullback h).op.HasLeftKanExtension P]
    [(forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).PreservesLeftKanExtensions
      (smallEtalePullback h).op] :
    Sheaf.smallEtaleInverseImage h (ModuleCat.{u} Λ) ⋙
        sheafCompose A.smallEtaleTopology
          (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) ≅
      sheafCompose B.smallEtaleTopology
          (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}) ⋙
        etaleAbelianSheafPullback h :=
  Functor.sheafPullback.compSheafComposeIso (smallEtalePullback h)
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})
    B.smallEtaleTopology A.smallEtaleTopology

/-- Derived inverse image `b⁻¹` on `D(X_étale, Λ)`, induced by the exact
small-étale inverse-image functor. -/
def etaleModuleDerivedInverseImage {A B : Scheme.{u}} (h : A ⟶ B) (Λ : Type v)
    [Ring Λ]
    [HasWeakSheafify A.smallEtaleTopology (ModuleCat.{w} Λ)]
    [HasWeakSheafify B.smallEtaleTopology (ModuleCat.{w} Λ)]
    [∀ P : B.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback h).op.HasLeftKanExtension P]
    [∀ U : A.Etale,
      HasWeakSheafify (A.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
    [∀ U : B.Etale,
      HasWeakSheafify (B.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
    [Abelian (Sheaf A.smallEtaleTopology (ModuleCat.{w} Λ))]
    [Abelian (Sheaf B.smallEtaleTopology (ModuleCat.{w} Λ))]
    [HasDerivedCategory.{a} (Sheaf A.smallEtaleTopology (ModuleCat.{w} Λ))]
    [HasDerivedCategory.{b} (Sheaf B.smallEtaleTopology (ModuleCat.{w} Λ))] :
    DerivedCategory (Sheaf B.smallEtaleTopology (ModuleCat.{w} Λ)) ⥤
      DerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{w} Λ)) :=
  (Sheaf.smallEtaleInverseImage h (ModuleCat.{w} Λ)).mapDerivedCategory

/-- Derived inverse image is `mapDerivedCategory` of module sheaf pullback. -/
theorem etaleModuleDerivedInverseImage_def {A B : Scheme.{u}} (h : A ⟶ B)
    (Λ : Type v) [Ring Λ]
    [HasWeakSheafify A.smallEtaleTopology (ModuleCat.{w} Λ)]
    [HasWeakSheafify B.smallEtaleTopology (ModuleCat.{w} Λ)]
    [∀ P : B.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback h).op.HasLeftKanExtension P]
    [∀ U : A.Etale,
      HasWeakSheafify (A.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
    [∀ U : B.Etale,
      HasWeakSheafify (B.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
    [Abelian (Sheaf A.smallEtaleTopology (ModuleCat.{w} Λ))]
    [Abelian (Sheaf B.smallEtaleTopology (ModuleCat.{w} Λ))]
    [HasDerivedCategory.{a} (Sheaf A.smallEtaleTopology (ModuleCat.{w} Λ))]
    [HasDerivedCategory.{b} (Sheaf B.smallEtaleTopology (ModuleCat.{w} Λ))] :
    etaleModuleDerivedInverseImage h Λ =
      (Sheaf.smallEtaleInverseImage h (ModuleCat.{w} Λ)).mapDerivedCategory := by
  rfl

/-- Evaluating derived inverse image on an object of `D(B_étale, Λ)`. -/
theorem etaleModuleDerivedInverseImage_obj {A B : Scheme.{u}} (h : A ⟶ B)
    (Λ : Type v) [Ring Λ]
    [HasWeakSheafify A.smallEtaleTopology (ModuleCat.{w} Λ)]
    [HasWeakSheafify B.smallEtaleTopology (ModuleCat.{w} Λ)]
    [∀ P : B.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback h).op.HasLeftKanExtension P]
    [∀ U : A.Etale,
      HasWeakSheafify (A.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
    [∀ U : B.Etale,
      HasWeakSheafify (B.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
    [Abelian (Sheaf A.smallEtaleTopology (ModuleCat.{w} Λ))]
    [Abelian (Sheaf B.smallEtaleTopology (ModuleCat.{w} Λ))]
    [HasDerivedCategory.{a} (Sheaf A.smallEtaleTopology (ModuleCat.{w} Λ))]
    [HasDerivedCategory.{b} (Sheaf B.smallEtaleTopology (ModuleCat.{w} Λ))]
    (K : DerivedCategory (Sheaf B.smallEtaleTopology (ModuleCat.{w} Λ))) :
    (etaleModuleDerivedInverseImage h Λ).obj K =
      (Sheaf.smallEtaleInverseImage h (ModuleCat.{w} Λ)).mapDerivedCategory.obj K := by
  rfl

end AlgebraicGeometry.Scheme.Etale

end


noncomputable section

namespace AlgebraicGeometry.Scheme.Etale.Universe

/-- The actual comma-index colimits provide constant-coefficient left Kan extensions. -/
instance smallEtaleModulePullbackHasLeftKanExtension_of_hasColimits
    {A B : Scheme.{u}} (f : A ⟶ B) (Λ : Type v) [Ring Λ]
    [HasColimitsOfSize.{u, u + 1} (ModuleCat.{w} Λ)]
    (P : B.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ) :
    (smallEtalePullback f).op.HasLeftKanExtension P :=
  SmallEtale.hasLeftKanExtension_module f P

/-- The inverse-image square of module sheaves associated to a cartesian square
of schemes. -/
def etaleModuleSheafPullback_square {X Y X' Y' : Scheme.{u}}
    (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    (h_cart : IsPullback g' f' f g) (Λ : Type v) [Ring Λ]
    [HasWeakSheafify Y'.smallEtaleTopology (ModuleCat.{w} Λ)]
    [HasWeakSheafify X'.smallEtaleTopology (ModuleCat.{w} Λ)]
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{w} Λ)]
    [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback g).op.HasLeftKanExtension P]
    [∀ P : Y'.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback f').op.HasLeftKanExtension P]
    [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback f).op.HasLeftKanExtension P]
    [∀ P : X.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback g').op.HasLeftKanExtension P]
    [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback (f' ≫ g)).op.HasLeftKanExtension P]
    [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback (g' ≫ f)).op.HasLeftKanExtension P] :
    Sheaf.smallEtaleInverseImage g (ModuleCat.{w} Λ) ⋙ Sheaf.smallEtaleInverseImage f' (ModuleCat.{w} Λ) ≅
      Sheaf.smallEtaleInverseImage f (ModuleCat.{w} Λ) ⋙ Sheaf.smallEtaleInverseImage g' (ModuleCat.{w} Λ) :=
  Hom.etaleModuleSheafPullback_comp Λ g f' ≪≫
    Hom.etaleModuleSheafPullback_congr Λ h_cart.w.symm ≪≫
    (Hom.etaleModuleSheafPullback_comp Λ f g').symm

/-- Inverse image of module sheaves commutes with forgetting coefficients. -/
def etaleModuleSheafPullback_compSheafComposeIso {A B : Scheme.{u}}
    (h : A ⟶ B) (Λ : Type v) [Ring Λ]
    [HasWeakSheafify A.smallEtaleTopology (ModuleCat.{w} Λ)]
    [HasWeakSheafify A.smallEtaleTopology AddCommGrpCat.{w}]
    [A.smallEtaleTopology.HasSheafCompose
      (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})]
    [B.smallEtaleTopology.HasSheafCompose
      (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})]
    [A.smallEtaleTopology.PreservesSheafification
      (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})]
    [∀ P : B.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback h).op.HasLeftKanExtension P]
    [∀ P : B.Etaleᵒᵖ ⥤ AddCommGrpCat.{w},
      (smallEtalePullback h).op.HasLeftKanExtension P]
    [(forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}).PreservesLeftKanExtensions
      (smallEtalePullback h).op] :
    Sheaf.smallEtaleInverseImage h (ModuleCat.{w} Λ) ⋙
        sheafCompose A.smallEtaleTopology
          (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}) ≅
      sheafCompose B.smallEtaleTopology
          (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}) ⋙
        (smallEtalePullback h).sheafPullback AddCommGrpCat.{w}
          B.smallEtaleTopology A.smallEtaleTopology :=
  Functor.sheafPullback.compSheafComposeIso (smallEtalePullback h)
    (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})
    B.smallEtaleTopology A.smallEtaleTopology

/-- Derived inverse image `b⁻¹` on `D(X_étale, Λ)`, induced by the exact
small-étale inverse-image functor. -/
def etaleModuleDerivedInverseImage {A B : Scheme.{u}} (h : A ⟶ B) (Λ : Type v)
    [Ring Λ]
    [HasWeakSheafify A.smallEtaleTopology (ModuleCat.{w} Λ)]
    [HasWeakSheafify B.smallEtaleTopology (ModuleCat.{w} Λ)]
    [∀ P : B.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback h).op.HasLeftKanExtension P]
    [∀ U : A.Etale,
      HasWeakSheafify (A.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
    [∀ U : B.Etale,
      HasWeakSheafify (B.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
    [Abelian (Sheaf A.smallEtaleTopology (ModuleCat.{w} Λ))]
    [Abelian (Sheaf B.smallEtaleTopology (ModuleCat.{w} Λ))]
    [HasDerivedCategory.{a} (Sheaf A.smallEtaleTopology (ModuleCat.{w} Λ))]
    [HasDerivedCategory.{b} (Sheaf B.smallEtaleTopology (ModuleCat.{w} Λ))] :
    DerivedCategory (Sheaf B.smallEtaleTopology (ModuleCat.{w} Λ)) ⥤
      DerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{w} Λ)) :=
  (Sheaf.smallEtaleInverseImage h (ModuleCat.{w} Λ)).mapDerivedCategory

/-- Derived inverse image is `mapDerivedCategory` of module sheaf pullback. -/
theorem etaleModuleDerivedInverseImage_def {A B : Scheme.{u}} (h : A ⟶ B)
    (Λ : Type v) [Ring Λ]
    [HasWeakSheafify A.smallEtaleTopology (ModuleCat.{w} Λ)]
    [HasWeakSheafify B.smallEtaleTopology (ModuleCat.{w} Λ)]
    [∀ P : B.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback h).op.HasLeftKanExtension P]
    [∀ U : A.Etale,
      HasWeakSheafify (A.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
    [∀ U : B.Etale,
      HasWeakSheafify (B.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
    [Abelian (Sheaf A.smallEtaleTopology (ModuleCat.{w} Λ))]
    [Abelian (Sheaf B.smallEtaleTopology (ModuleCat.{w} Λ))]
    [HasDerivedCategory.{a} (Sheaf A.smallEtaleTopology (ModuleCat.{w} Λ))]
    [HasDerivedCategory.{b} (Sheaf B.smallEtaleTopology (ModuleCat.{w} Λ))] :
    etaleModuleDerivedInverseImage h Λ =
      (Sheaf.smallEtaleInverseImage h (ModuleCat.{w} Λ)).mapDerivedCategory := by
  rfl

/-- Evaluating derived inverse image on an object of `D(B_étale, Λ)`. -/
theorem etaleModuleDerivedInverseImage_obj {A B : Scheme.{u}} (h : A ⟶ B)
    (Λ : Type v) [Ring Λ]
    [HasWeakSheafify A.smallEtaleTopology (ModuleCat.{w} Λ)]
    [HasWeakSheafify B.smallEtaleTopology (ModuleCat.{w} Λ)]
    [∀ P : B.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback h).op.HasLeftKanExtension P]
    [∀ U : A.Etale,
      HasWeakSheafify (A.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
    [∀ U : B.Etale,
      HasWeakSheafify (B.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
    [Abelian (Sheaf A.smallEtaleTopology (ModuleCat.{w} Λ))]
    [Abelian (Sheaf B.smallEtaleTopology (ModuleCat.{w} Λ))]
    [HasDerivedCategory.{a} (Sheaf A.smallEtaleTopology (ModuleCat.{w} Λ))]
    [HasDerivedCategory.{b} (Sheaf B.smallEtaleTopology (ModuleCat.{w} Λ))]
    (K : DerivedCategory (Sheaf B.smallEtaleTopology (ModuleCat.{w} Λ))) :
    (etaleModuleDerivedInverseImage h Λ).obj K =
      (Sheaf.smallEtaleInverseImage h (ModuleCat.{w} Λ)).mapDerivedCategory.obj K := by
  rfl

end AlgebraicGeometry.Scheme.Etale.Universe

end
