module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AdditiveAdjunction

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain.ExactFirst
public import ReasLib.CategoryTheory.Functor.Derived.Composition.Right
public import ReasLib.CategoryTheory.Functor.Derived.Naturality.Right
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous.SheafCompose
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Equivalence
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.MorphismComparison
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.AbelianRestriction

/-!
# Derived comparison of big versus small étale pushforward

A morphism of algebraic stacks represented by algebraic spaces induces a
canonical identification of unbounded derived pushforwards after restriction
to the small étale sites, for abelian sheaves and for étale modules.
-/

@[expose] public section

-- Public constructions retain private implementation terms in their definitions.
set_option backward.privateInPublic true

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ComplexShape
open AlgebraicGeometry.GroupoidsOver
open CategoryTheory.Functor
open CategoryTheory.Sheaf.InternalModule
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

/-- The two universal comparison maps between right-derived models are inverse. -/
@[reassoc]
private theorem derivedComparison_rightDerivedDesc_comp
    {C D E : Type*} [Category C] [Category D] [Category E]
    {L : C ⥤ D} {F : C ⥤ E} (RF RF' : D ⥤ E)
    (α : F ⟶ L ⋙ RF) (β : F ⟶ L ⋙ RF') (W : MorphismProperty C)
    [L.IsLocalization W] [RF.IsRightDerivedFunctor α W]
    [RF'.IsRightDerivedFunctor β W] :
    RF.rightDerivedDesc α W RF' β ≫ RF'.rightDerivedDesc β W RF α = 𝟙 RF := by
  apply Functor.rightDerived_ext RF α W
  simp only [whiskerLeft_comp, ← Category.assoc, Functor.rightDerived_fac,
    whiskerLeft_id', Category.comp_id]


/-- Binary products of abelian sheaves do not require any sheafification hypothesis. -/
private theorem derivedComparison_sheaf_hasBinaryProducts
    {C : Type*} [Category C] (J : GrothendieckTopology C) :
    HasBinaryProducts (Sheaf J AddCommGrpCat.{u}) := inferInstance

/-- Binary products of module sheaves do not require any sheafification hypothesis. -/
private theorem derivedComparison_module_hasBinaryProducts
    {C : Type*} [Category C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u}) :
    HasBinaryProducts (SheafOfModules.{u} R) := inferInstance

set_option backward.isDefEq.respectTransparency false in
/-- Naturality between the underlying functors of additive functors forces each
component to preserve addition. -/
private theorem derivedComparison_naturality_map_add
    {A : Type*} [Category A] [Preadditive A] [HasBinaryProducts A]
    (F G : A ⥤ AddCommGrpCat.{u}) [F.Additive] [G.Additive]
    (t : F ⋙ forget AddCommGrpCat ⟶ G ⋙ forget AddCommGrpCat)
    (M : A) (x y : F.obj M) : t.app M (x + y) = t.app M x + t.app M y := by
  letI := HasBinaryBiproducts.of_hasBinaryProducts (C := A)
  let z : F.obj (M ⊞ M) := F.map biprod.inl x + F.map biprod.inr y
  have hf : F.map (biprod.fst : M ⊞ M ⟶ M) z = x := by
    simp [z, ← ConcreteCategory.comp_apply, ← F.map_comp]
  have hs : F.map (biprod.snd : M ⊞ M ⟶ M) z = y := by
    simp [z, ← ConcreteCategory.comp_apply, ← F.map_comp]
  have hn (g : M ⊞ M ⟶ M) :
      t.app M (F.map g z) = G.map g (t.app (M ⊞ M) z) :=
    ConcreteCategory.congr_hom (t.naturality g) z
  have h := hn ((biprod.fst : M ⊞ M ⟶ M) + biprod.snd)
  simp only [F.map_add, G.map_add, AddCommGrpCat.hom_add_apply] at h
  rw [hf, hs, ← hn (biprod.fst : M ⊞ M ⟶ M),
    ← hn (biprod.snd : M ⊞ M ⟶ M), hf, hs] at h
  exact h

/-- Forgetting module structure preserves finite limits, as can be checked on presheaves. -/
private theorem derivedComparison_underlying_preservesFiniteLimits
    {C : Type*} [Category C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget RingCat.{u})] (R : Sheaf J RingCat.{u}) :
    PreservesFiniteLimits (ToInternal.underlying R) := by
  letI : PreservesFiniteLimits (ToInternal.underlying R ⋙ sheafToPresheaf J (Type u)) := by
    change PreservesFiniteLimits (SheafOfModules.toSheaf R ⋙
      sheafToPresheaf J AddCommGrpCat.{u} ⋙
        (Functor.whiskeringRight _ _ _).obj (forget AddCommGrpCat.{u}))
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf J (Type u))
/-- An underlying isomorphism is sectionwise bijective and hence a module isomorphism. -/
private theorem derivedComparison_underlying_reflectsIsomorphisms
    {C : Type*} [Category C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget RingCat.{u})] (R : Sheaf J RingCat.{u}) :
    (ToInternal.underlying R).ReflectsIsomorphisms where
  reflects {M N} f _ := by
    haveI (U : Cᵒᵖ) : IsIso (f.val.app U) := by
      haveI : IsIso ((forget (ModuleCat (R.obj.obj U))).map (f.val.app U)) :=
        inferInstanceAs (IsIso (((sheafToPresheaf J (Type u)).map
          ((ToInternal.underlying R).map f)).app U))
      exact isIso_of_reflects_iso (f.val.app U) (forget _)
    let e : M.val ≅ N.val := PresheafOfModules.isoMk
      (fun U ↦ asIso (f.val.app U)) (by intro U V g; exact f.val.naturality g)
    haveI : IsIso ((SheafOfModules.forget R).map f) := inferInstanceAs (IsIso e.hom)
    exact isIso_of_reflects_iso f (SheafOfModules.forget R)

/-- The inverse of a scalar-compatible underlying isomorphism is scalar-compatible. -/
private theorem derivedComparison_underlying_iso_inv_map_smul
    {C : Type*} [Category C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget RingCat.{u})] (R : Sheaf J RingCat.{u})
    {M N : SheafOfModules.{u} R}
    (e : (ToInternal.underlying R).obj M ≅ (ToInternal.underlying R).obj N)
    (h : ∀ U (r : R.obj.obj U) (x : M.val.obj U),
      underlyingApp R e.hom U (r • x) = r • underlyingApp R e.hom U x) :
    ∀ U (r : R.obj.obj U) (x : N.val.obj U),
      underlyingApp R e.inv U (r • x) = r • underlyingApp R e.inv U x := by
  intro U r x
  have hr (y : N.val.obj U) :
      underlyingApp R e.hom U (underlyingApp R e.inv U y) = y :=
    ConcreteCategory.congr_hom (C := Type u)
      (congrArg (fun k ↦ k.hom.app U) e.inv_hom_id) y
  let eU := ((sheafToPresheaf J (Type u)).mapIso e).app U
  apply eU.toEquiv.injective
  change underlyingApp R e.hom U (underlyingApp R e.inv U (r • x)) =
    underlyingApp R e.hom U (r • underlyingApp R e.inv U x)
  rw [h, hr, hr]

/-- Associated étale topologies admit abelian-group-valued sheaf composition with the
forgetful functor. -/
instance etaleTopology_hasSheafCompose_forget_addCommGrpCat (Z : GroupoidsOver S) :
    Z.etaleTopology.HasSheafCompose (forget AddCommGrpCat.{u}) :=
  inferInstance

/-- Small étale topologies of algebraic spaces admit abelian-group-valued sheaf composition
with the forgetful functor. -/
instance smallEtaleTopology_hasSheafCompose_forget_addCommGrpCat (A : AlgebraicSpace S) :
    (AlgebraicSpace.smallEtaleTopology A).HasSheafCompose (forget AddCommGrpCat.{u}) :=
  inferInstance

/-- Spaces étale topologies of algebraic spaces admit abelian-group-valued sheaf composition
with the forgetful functor. -/
instance spacesEtaleTopology_hasSheafCompose_forget_addCommGrpCat (A : AlgebraicSpace S) :
    (AlgebraicSpace.spacesEtaleTopology A).HasSheafCompose (forget AddCommGrpCat.{u}) :=
  inferInstance

/-- Direct image of abelian sheaves along a morphism of algebraic spaces is additive. -/
instance smallAbelianPushforward_additive {A B : AlgebraicSpace S} (h : A ⟶ B) :
    (AlgebraicSpace.EtaleAdditive.directImage h).Additive := by
  letI := (AlgebraicSpace.EtaleAdditive.adjunction h).isRightAdjoint
  exact Functor.additive_of_preserves_binary_products _

/-- Restriction of abelian étale sheaves along a representing algebraic space preserves
finite limits. -/
instance restrictAbelian.instPreservesFiniteLimits
    {A : AlgebraicSpace S} {Z : GroupoidsOver S} (e : A.toGroupoids ≌ Z) :
    PreservesFiniteLimits (restrictAbelian e) := by
  letI : PreservesFiniteLimits (restrictAbelian e ⋙
      sheafToPresheaf (AlgebraicSpace.smallEtaleTopology A) AddCommGrpCat.{u}) := by
    change PreservesFiniteLimits (sheafToPresheaf Z.etaleTopology AddCommGrpCat.{u} ⋙
      (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (smallEtaleFunctor A Z e).op)
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves _
    (sheafToPresheaf (AlgebraicSpace.smallEtaleTopology A) AddCommGrpCat.{u})

/-- Restriction of abelian étale sheaves along a representing algebraic space preserves
finite colimits. -/
instance restrictAbelian.instPreservesFiniteColimits
    {A : AlgebraicSpace S} {Z : GroupoidsOver S} (e : A.toGroupoids ≌ Z) :
    PreservesFiniteColimits (restrictAbelian e) :=
  sorry

/-- Direct image of abelian étale sheaves along a 1-morphism of categories fibred in
groupoids. -/
abbrev etaleAbelianPushforward {X' Y' : GroupoidsOver S} (h : X' ⟶ Y')
    [∀ P : X'.totalᵒᵖ ⥤ AddCommGrpCat.{u},
      (toCartesianBasedFunctor h).toFunctor.op.HasPointwiseRightKanExtension P] :
    Sheaf X'.etaleTopology AddCommGrpCat.{u} ⥤
      Sheaf Y'.etaleTopology AddCommGrpCat.{u} :=
  (toCartesianBasedFunctor h).toFunctor.sheafPushforwardCocontinuous AddCommGrpCat.{u}
    X'.etaleTopology Y'.etaleTopology


/-- Direct image of abelian étale sheaves along a 1-morphism is additive. -/
instance etaleAbelianPushforward.instAdditive {X' Y' : GroupoidsOver S} (h : X' ⟶ Y')
    [∀ P : X'.totalᵒᵖ ⥤ AddCommGrpCat.{u},
      (toCartesianBasedFunctor h).toFunctor.op.HasPointwiseRightKanExtension P] :
    (etaleAbelianPushforward h).Additive :=
  ((toCartesianBasedFunctor h).toFunctor.sheafAdjunctionCocontinuous
    AddCommGrpCat.{u} X'.etaleTopology Y'.etaleTopology).right_adjoint_additive

variable {X Y : GroupoidsOver S} {F G : AlgebraicSpace S}
variable (eX : F.toGroupoids ≌ X) (eY : G.toGroupoids ≌ Y) (f : X ⟶ Y)
variable (α : (f ≫ eY.symm.hom) ≅
    (eX.symm.hom ≫ AlgebraicSpace.toGroupoids.map (moduleComparisonSpaceMorphism f eX eY)))
variable [HasSmallCFGTypeSections (S := S) f]

variable [HasSheafify X.etaleTopology AddCommGrpCat.{u}]
variable [HasSheafify Y.etaleTopology AddCommGrpCat.{u}]
variable [HasSheafify (AlgebraicSpace.smallEtaleTopology F) AddCommGrpCat.{u}]
variable [HasSheafify (AlgebraicSpace.smallEtaleTopology G) AddCommGrpCat.{u}]
variable [HasSheafify (AlgebraicSpace.spacesEtaleTopology F) AddCommGrpCat.{u}]
variable [HasSheafify (AlgebraicSpace.smallEtaleTopology F) (Type u)]
variable [HasSheafify (AlgebraicSpace.smallEtaleTopology G) (Type u)]
variable [∀ P : (AlgebraicSpace.smallEtaleSite F)ᵒᵖ ⥤ Type u,
    (smallEtaleFunctor F X eX).op.HasPointwiseRightKanExtension P]
variable [∀ P : (AlgebraicSpace.smallEtaleSite G)ᵒᵖ ⥤ Type u,
    (smallEtaleFunctor G Y eY).op.HasPointwiseRightKanExtension P]
variable [∀ P : (AlgebraicSpace.smallEtaleSite F)ᵒᵖ ⥤ RingCat.{u},
    (smallEtaleFunctor F X eX).op.HasPointwiseRightKanExtension P]
variable [∀ P : (AlgebraicSpace.smallEtaleSite G)ᵒᵖ ⥤ RingCat.{u},
    (smallEtaleFunctor G Y eY).op.HasPointwiseRightKanExtension P]
variable [(forget RingCat.{u}).PreservesRightKanExtensions (smallEtaleFunctor F X eX).op]
variable [(forget RingCat.{u}).PreservesRightKanExtensions (smallEtaleFunctor G Y eY).op]
variable [∀ P : (AlgebraicSpace.smallEtaleSite F)ᵒᵖ ⥤ Type u,
    (smallEtaleFunctor F X eX).op.HasLeftKanExtension P]
variable [∀ P : (AlgebraicSpace.smallEtaleSite G)ᵒᵖ ⥤ Type u,
    (smallEtaleFunctor G Y eY).op.HasLeftKanExtension P]
variable [∀ P : X.totalᵒᵖ ⥤ Type u,
    (toCartesianBasedFunctor f).toFunctor.op.HasPointwiseRightKanExtension P]
variable [∀ P : F.toGroupoids.totalᵒᵖ ⥤ Type u,
    (toCartesianBasedFunctor
        (AlgebraicSpace.toGroupoids.map (moduleComparisonSpaceMorphism f eX eY))).toFunctor.op.HasPointwiseRightKanExtension P]
variable [∀ P : X.totalᵒᵖ ⥤ AddCommGrpCat.{u},
    (toCartesianBasedFunctor f).toFunctor.op.HasPointwiseRightKanExtension P]
variable [∀ P : F.toGroupoids.totalᵒᵖ ⥤ AddCommGrpCat.{u},
    (toCartesianBasedFunctor
        (AlgebraicSpace.toGroupoids.map (moduleComparisonSpaceMorphism f eX eY))).toFunctor.op.HasPointwiseRightKanExtension P]
variable [(forget AddCommGrpCat.{u}).PreservesRightKanExtensions
    (toCartesianBasedFunctor f).toFunctor.op]
variable [(forget AddCommGrpCat.{u}).PreservesRightKanExtensions
    (toCartesianBasedFunctor
        (AlgebraicSpace.toGroupoids.map (moduleComparisonSpaceMorphism f eX eY))).toFunctor.op]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (Sheaf X.etaleTopology AddCommGrpCat.{u})]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (Sheaf Y.etaleTopology AddCommGrpCat.{u})]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (Sheaf (AlgebraicSpace.smallEtaleTopology F) AddCommGrpCat.{u})]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (Sheaf (AlgebraicSpace.smallEtaleTopology G) AddCommGrpCat.{u})]
variable [HasDerivedCategory (Sheaf X.etaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory (Sheaf Y.etaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory (Sheaf (AlgebraicSpace.smallEtaleTopology F) AddCommGrpCat.{u})]
variable [HasDerivedCategory (Sheaf (AlgebraicSpace.smallEtaleTopology G) AddCommGrpCat.{u})]

/-- Continuous sheaf pushforward of abelian groups forgets to continuous sheaf pushforward
of types. -/
private def restrictAbelianForgetIso :
    restrictAbelian eY ⋙
        sheafCompose (AlgebraicSpace.smallEtaleTopology G) (forget AddCommGrpCat.{u}) ≅
      sheafCompose Y.etaleTopology (forget AddCommGrpCat.{u}) ⋙
        (smallEtaleFunctor G Y eY).sheafPushforwardContinuous (Type u)
          (AlgebraicSpace.smallEtaleTopology G) Y.etaleTopology :=
  Functor.fullyFaithfulCancelRight
    (sheafToPresheaf (AlgebraicSpace.smallEtaleTopology G) (Type u))
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl))

/-- Cocontinuous sheaf pushforward of abelian groups forgets to cocontinuous sheaf
pushforward of types. -/
private def etaleAbelianPushforwardForgetIso :
    etaleAbelianPushforward f ⋙ sheafCompose Y.etaleTopology (forget AddCommGrpCat.{u}) ≅
      sheafCompose X.etaleTopology (forget AddCommGrpCat.{u}) ⋙
        (toCartesianBasedFunctor f).toFunctor.sheafPushforwardCocontinuous (Type u)
          X.etaleTopology Y.etaleTopology :=
  Functor.sheafPushforwardCocontinuous.compSheafComposeIso
    (toCartesianBasedFunctor f).toFunctor (forget AddCommGrpCat.{u})
    X.etaleTopology Y.etaleTopology

/-- The two constructed type-valued direct images are right adjoints of the same
continuous restriction; their comparison uses both actual adjunctions. -/
def etaleTypePushforwardSmallSectionsIso :
    (toCartesianBasedFunctor f).toFunctor.sheafPushforwardCocontinuous (Type u)
        X.etaleTopology Y.etaleTopology ≅
      (etaleRingedToposHom f).toTopos.pushforward :=
  ((toCartesianBasedFunctor f).toFunctor.sheafAdjunctionCocontinuous (Type u)
    X.etaleTopology Y.etaleTopology).rightAdjointUniq
      ((toFunctor f).sheafPushforwardOfSmallSectionsAdjunction
        X.etaleTopology Y.etaleTopology)

/-- Forgetting abelian groups after the left-hand composite recovers type-valued
`π_{G,*} f_*`. -/
private def compareAbelian_leftForgetIso :
    etaleAbelianPushforward f ⋙ restrictAbelian eY ⋙
        sheafCompose (AlgebraicSpace.smallEtaleTopology G) (forget AddCommGrpCat.{u}) ≅
      sheafCompose X.etaleTopology (forget AddCommGrpCat.{u}) ⋙
        (RingedSite.ToposHom.comp (etaleRingedToposHom f)
            (piToposHom G Y eY)).toTopos.pushforward :=
  (Functor.associator (etaleAbelianPushforward f) (restrictAbelian eY)
      (sheafCompose (AlgebraicSpace.smallEtaleTopology G) (forget AddCommGrpCat.{u}))) ≪≫
    Functor.isoWhiskerLeft (etaleAbelianPushforward f) (restrictAbelianForgetIso eY) ≪≫
    (Functor.associator (etaleAbelianPushforward f)
        (sheafCompose Y.etaleTopology (forget AddCommGrpCat.{u}))
        ((smallEtaleFunctor G Y eY).sheafPushforwardContinuous (Type u)
          (AlgebraicSpace.smallEtaleTopology G) Y.etaleTopology)).symm ≪≫
    Functor.isoWhiskerRight (etaleAbelianPushforwardForgetIso f)
      ((smallEtaleFunctor G Y eY).sheafPushforwardContinuous (Type u)
        (AlgebraicSpace.smallEtaleTopology G) Y.etaleTopology) ≪≫
    Functor.associator
      (sheafCompose X.etaleTopology (forget AddCommGrpCat.{u}))
      ((toCartesianBasedFunctor f).toFunctor.sheafPushforwardCocontinuous (Type u)
        X.etaleTopology Y.etaleTopology)
      ((smallEtaleFunctor G Y eY).sheafPushforwardContinuous (Type u)
        (AlgebraicSpace.smallEtaleTopology G) Y.etaleTopology) ≪≫
    Functor.isoWhiskerLeft (sheafCompose X.etaleTopology (forget AddCommGrpCat.{u}))
      (Functor.isoWhiskerRight (etaleTypePushforwardSmallSectionsIso f)
        ((smallEtaleFunctor G Y eY).sheafPushforwardContinuous (Type u)
          (AlgebraicSpace.smallEtaleTopology G) Y.etaleTopology))

/-- Forgetting abelian groups after the right-hand composite recovers type-valued
`f_small,* π_{F,*}`. -/
private def compareAbelian_rightForgetIso :
    restrictAbelian eX ⋙ AlgebraicSpace.EtaleAdditive.directImage (moduleComparisonSpaceMorphism f eX eY) ⋙
        sheafCompose (AlgebraicSpace.smallEtaleTopology G) (forget AddCommGrpCat.{u}) ≅
      sheafCompose X.etaleTopology (forget AddCommGrpCat.{u}) ⋙
        (RingedSite.ToposHom.comp (piToposHom F X eX)
            (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY))).toTopos.pushforward :=
  (Functor.associator (restrictAbelian eX) (AlgebraicSpace.EtaleAdditive.directImage (moduleComparisonSpaceMorphism f eX eY))
      (sheafCompose (AlgebraicSpace.smallEtaleTopology G) (forget AddCommGrpCat.{u}))) ≪≫
    Functor.isoWhiskerLeft (restrictAbelian eX)
      (AlgebraicSpace.EtaleAdditive.directImageForgetIso (moduleComparisonSpaceMorphism f eX eY)) ≪≫
    (Functor.associator (restrictAbelian eX)
        (sheafCompose (AlgebraicSpace.smallEtaleTopology F) (forget AddCommGrpCat.{u}))
        (AlgebraicSpace.typePushforward (moduleComparisonSpaceMorphism f eX eY))).symm ≪≫
    Functor.isoWhiskerRight (restrictAbelianForgetIso eX)
      (AlgebraicSpace.typePushforward (moduleComparisonSpaceMorphism f eX eY)) ≪≫
    Functor.associator
      (sheafCompose X.etaleTopology (forget AddCommGrpCat.{u}))
      ((smallEtaleFunctor F X eX).sheafPushforwardContinuous (Type u)
        (AlgebraicSpace.smallEtaleTopology F) X.etaleTopology)
      (AlgebraicSpace.typePushforward (moduleComparisonSpaceMorphism f eX eY))

/-- Underlying type-valued identification of the two abelian composites. -/
private def compareAbelian_forget (ℱ : Sheaf X.etaleTopology AddCommGrpCat.{u}) :
    (sheafCompose (AlgebraicSpace.smallEtaleTopology G) (forget AddCommGrpCat.{u})).obj
        ((etaleAbelianPushforward f ⋙ restrictAbelian eY).obj ℱ) ≅
      (sheafCompose (AlgebraicSpace.smallEtaleTopology G) (forget AddCommGrpCat.{u})).obj
        ((restrictAbelian eX ⋙ AlgebraicSpace.EtaleAdditive.directImage (moduleComparisonSpaceMorphism f eX eY)).obj ℱ) :=
  (compareAbelian_leftForgetIso eY f).app ℱ ≪≫
    (compareMorphismIso eX eY f α).app
      ((sheafCompose X.etaleTopology (forget AddCommGrpCat.{u})).obj ℱ) ≪≫
    (compareAbelian_rightForgetIso eX eY f).symm.app ℱ

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Presheaf-level lift of `compareAbelian_forget` through forgetting abelian groups. -/
private def compareAbelian_objPresheaf (ℱ : Sheaf X.etaleTopology AddCommGrpCat.{u}) :
    ((etaleAbelianPushforward f ⋙ restrictAbelian eY).obj ℱ).obj ≅
      ((restrictAbelian eX ⋙ AlgebraicSpace.EtaleAdditive.directImage (moduleComparisonSpaceMorphism f eX eY)).obj ℱ).obj :=
  NatIso.ofComponents
    (fun V ↦
      let e := (((sheafToPresheaf (AlgebraicSpace.smallEtaleTopology G) (Type u)).mapIso
        (compareAbelian_forget eX eY f α ℱ)).app V)
      AddEquiv.toAddCommGrpIso
        { toFun := e.hom
          invFun := e.inv
          left_inv := e.hom_inv_id_apply
          right_inv := e.inv_hom_id_apply
          map_add' := by
            letI := derivedComparison_sheaf_hasBinaryProducts X.etaleTopology
            intro x y
            let E := compareAbelian_leftForgetIso eY f ≪≫
              Functor.isoWhiskerLeft (sheafCompose X.etaleTopology (forget AddCommGrpCat.{u}))
                (compareMorphismIso eX eY f α) ≪≫
              (compareAbelian_rightForgetIso eX eY f).symm
            exact derivedComparison_naturality_map_add
              ((etaleAbelianPushforward f ⋙ restrictAbelian eY) ⋙
                sheafToPresheaf (AlgebraicSpace.smallEtaleTopology G) AddCommGrpCat.{u} ⋙
                  (evaluation _ AddCommGrpCat.{u}).obj V)
              ((restrictAbelian eX ⋙ AlgebraicSpace.EtaleAdditive.directImage
                (moduleComparisonSpaceMorphism f eX eY)) ⋙
                sheafToPresheaf (AlgebraicSpace.smallEtaleTopology G) AddCommGrpCat.{u} ⋙
                  (evaluation _ AddCommGrpCat.{u}).obj V)
              { app := fun ℱ ↦ (compareAbelian_forget eX eY f α ℱ).hom.hom.app V
                naturality := by
                  intro ℱ ℱ' g
                  exact congrArg (fun k ↦ k.hom.app V) (E.hom.naturality g) } ℱ x y })
    (by
      intro U V g
      apply (forget AddCommGrpCat.{u}).map_injective
      exact (compareAbelian_forget eX eY f α ℱ).hom.hom.naturality g)

/-- The sheaf identification obtained by lifting `compareAbelian_forget` through the
forgetful functor on coefficients. -/
private def compareAbelian_obj (ℱ : Sheaf X.etaleTopology AddCommGrpCat.{u}) :
    (etaleAbelianPushforward f ⋙ restrictAbelian eY).obj ℱ ≅
      (restrictAbelian eX ⋙ AlgebraicSpace.EtaleAdditive.directImage (moduleComparisonSpaceMorphism f eX eY)).obj ℱ where
  hom := CategoryTheory.ObjectProperty.homMk (compareAbelian_objPresheaf eX eY f α ℱ).hom
  inv := CategoryTheory.ObjectProperty.homMk (compareAbelian_objPresheaf eX eY f α ℱ).inv
  hom_inv_id := by
    apply (sheafToPresheaf (AlgebraicSpace.smallEtaleTopology G) AddCommGrpCat.{u}).map_injective
    exact (compareAbelian_objPresheaf eX eY f α ℱ).hom_inv_id
  inv_hom_id := by
    apply (sheafToPresheaf (AlgebraicSpace.smallEtaleTopology G) AddCommGrpCat.{u}).map_injective
    exact (compareAbelian_objPresheaf eX eY f α ℱ).inv_hom_id

/-- The underived identification `(f_* ℱ)|_{G_étale} ≅ f_small,* (ℱ|_{F_étale})` of abelian
étale sheaves. -/
def compareAbelian :
    etaleAbelianPushforward f ⋙ restrictAbelian eY ≅
      restrictAbelian eX ⋙ AlgebraicSpace.EtaleAdditive.directImage (moduleComparisonSpaceMorphism f eX eY) :=
  NatIso.ofComponents (fun ℱ ↦ compareAbelian_obj eX eY f α ℱ) (by
    intro ℱ ℱ' g
    ext U x
    exact ConcreteCategory.congr_hom (C := Type u)
      (congrArg (fun k ↦ k.hom.app U)
        (((compareAbelian_leftForgetIso eY f) ≪≫
          Functor.isoWhiskerLeft (sheafCompose X.etaleTopology (forget AddCommGrpCat.{u}))
            (compareMorphismIso eX eY f α) ≪≫
          (compareAbelian_rightForgetIso eX eY f).symm).hom.naturality g)) x)

/-- After forgetting abelian-group structure, `compareAbelian` recovers the type-valued
cell of `compareMorphism`. -/
theorem compareAbelian_eq (ℱ : Sheaf X.etaleTopology AddCommGrpCat.{u}) :
    (sheafCompose (AlgebraicSpace.smallEtaleTopology G) (forget AddCommGrpCat.{u})).map
        ((compareAbelian eX eY f α).hom.app ℱ) =
      (compareAbelian_leftForgetIso eY f).hom.app ℱ ≫
        (compareMorphismIso eX eY f α).hom.app
          ((sheafCompose X.etaleTopology (forget AddCommGrpCat.{u})).obj ℱ) ≫
        (compareAbelian_rightForgetIso eX eY f).inv.app ℱ := by
  ext U x
  rfl

variable [Functor.HasRightDerivedFunctor
    (RightDerived.Cochain.toDerived (etaleAbelianPushforward f))
    (HomologicalComplex.quasiIso (Sheaf X.etaleTopology AddCommGrpCat.{u}) (up ℤ))]
variable [Functor.HasRightDerivedFunctor
    (RightDerived.Cochain.toDerived (AlgebraicSpace.EtaleAdditive.directImage (moduleComparisonSpaceMorphism f eX eY)))
    (HomologicalComplex.quasiIso
      (Sheaf (AlgebraicSpace.smallEtaleTopology F) AddCommGrpCat.{u}) (up ℤ))]
variable [Functor.HasRightDerivedFunctor
    (RightDerived.Cochain.toDerived
      (etaleAbelianPushforward f ⋙ restrictAbelian eY))
    (HomologicalComplex.quasiIso (Sheaf X.etaleTopology AddCommGrpCat.{u}) (up ℤ))]
variable [Functor.HasRightDerivedFunctor
    (RightDerived.Cochain.toDerived
      (restrictAbelian eX ⋙ AlgebraicSpace.EtaleAdditive.directImage (moduleComparisonSpaceMorphism f eX eY)))
    (HomologicalComplex.quasiIso (Sheaf X.etaleTopology AddCommGrpCat.{u}) (up ℤ))]

/-- Derived functorial form of the underived abelian identification `compareAbelian`. -/
private def compareMorphismCohomology_mapNatIso :
    RightDerived.Cochain.functor (etaleAbelianPushforward f ⋙ restrictAbelian eY) ≅
      RightDerived.Cochain.functor
        (restrictAbelian eX ⋙ AlgebraicSpace.EtaleAdditive.directImage (moduleComparisonSpaceMorphism f eX eY)) :=
  Functor.RightDerived.mapNatIso
    (DerivedCategory.Q : CochainComplex (Sheaf X.etaleTopology AddCommGrpCat.{u}) ℤ ⥤
      DerivedCategory (Sheaf X.etaleTopology AddCommGrpCat.{u}))
    (HomologicalComplex.quasiIso (Sheaf X.etaleTopology AddCommGrpCat.{u}) (up ℤ))
    (isoWhiskerRight (NatIso.mapHomologicalComplex (compareAbelian eX eY f α) (up ℤ))
      (DerivedCategory.Q : CochainComplex
        (Sheaf (AlgebraicSpace.smallEtaleTopology G) AddCommGrpCat.{u}) ℤ ⥤
        DerivedCategory (Sheaf (AlgebraicSpace.smallEtaleTopology G) AddCommGrpCat.{u})))

/-- The functorial derived identification
`(Rf_* -)|_{G_étale} ≅ Rf_small,* ((-)|_{F_étale})` on abelian étale sheaves. -/
def compareMorphismCohomologyIso :
    RightDerived.Cochain.functor (etaleAbelianPushforward f) ⋙
        (restrictAbelian eY).mapDerivedCategory ≅
      (restrictAbelian eX).mapDerivedCategory ⋙
        RightDerived.Cochain.functor (AlgebraicSpace.EtaleAdditive.directImage (moduleComparisonSpaceMorphism f eX eY)) := by
  letI : AlgebraicStack X := AlgebraicStack.of_equivalence eX
  exact KInjectiveModel.postcomposeTotalRightDerivedIso (etaleAbelianPushforward f)
      (restrictAbelian eY) ≪≫
    compareMorphismCohomology_mapNatIso eX eY f α ≪≫
    (RightDerived.Cochain.ExactFirst.isoOfPreservesKInjectives
      (ExactFunctor.of (restrictAbelian eX))
      (AlgebraicSpace.EtaleAdditive.directImage (moduleComparisonSpaceMorphism f eX eY))
      (fun I hI => by
        letI := hI
        exact isKInjective_restrictAbelian eX I)).symm


/-- Forgetting module structure after `π_{G,*} f_*` recovers type-valued `π_{G,*} f_*`. -/
private def compareModules_leftForgetIso :
    etaleModuleDirectImage f ⋙ (piToposHom G Y eY).modulePushforward ⋙
        ToInternal.underlying (AlgebraicSpace.ringedSite G).structureSheaf ≅
      ToInternal.underlying (etaleRingedSite X).structureSheaf ⋙
        (RingedSite.ToposHom.comp (etaleRingedToposHom f)
            (piToposHom G Y eY)).toTopos.pushforward :=
  RingedSite.ToposHom.ModulePushforward.compForgetIso
    (etaleRingedToposHom f) (piToposHom G Y eY)

/-- Forgetting module structure after `f_small,* π_{F,*}` recovers type-valued
`f_small,* π_{F,*}`. -/
private def compareModules_rightForgetIso :
    (piToposHom F X eX).modulePushforward ⋙
        (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward ⋙
        ToInternal.underlying (AlgebraicSpace.ringedSite G).structureSheaf ≅
      ToInternal.underlying (etaleRingedSite X).structureSheaf ⋙
        (RingedSite.ToposHom.comp (piToposHom F X eX)
            (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY))).toTopos.pushforward :=
  RingedSite.ToposHom.ModulePushforward.compForgetIso
    (piToposHom F X eX) (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY))

/-- Underlying type-valued identification of the two module composites. -/
private def compareModules_forget
    (ℳ : SheafOfModules.{u} (etaleRingedSite X).structureSheaf) :
    (ToInternal.underlying (AlgebraicSpace.ringedSite G).structureSheaf).obj
        ((etaleModuleDirectImage f ⋙ (piToposHom G Y eY).modulePushforward).obj ℳ) ≅
      (ToInternal.underlying (AlgebraicSpace.ringedSite G).structureSheaf).obj
        (((piToposHom F X eX).modulePushforward ⋙
          (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward).obj ℳ) :=
  (compareModules_leftForgetIso eY f).app ℳ ≪≫
    (compareMorphismIso eX eY f α).app
      ((ToInternal.underlying (etaleRingedSite X).structureSheaf).obj ℳ) ≪≫
    (compareModules_rightForgetIso eX eY f).symm.app ℳ

/-- Naturality of underlying module-sheaf maps implies additivity on every section. -/
private theorem derivedComparison_module_naturality_map_add
    {A C : Type*} [Category A] [Preadditive A] [HasBinaryProducts A] [Category C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget RingCat.{u})]
    (R : Sheaf J RingCat.{u}) (L M : A ⥤ SheafOfModules.{u} R)
    [L.Additive] [M.Additive]
    (t : L ⋙ ToInternal.underlying R ⟶ M ⋙ ToInternal.underlying R)
    (N : A) (U : Cᵒᵖ) (x y : (L.obj N).val.obj U) :
    underlyingApp R (t.app N) U (x + y) =
      underlyingApp R (t.app N) U x + underlyingApp R (t.app N) U y := by
  exact derivedComparison_naturality_map_add
    (L ⋙ SheafOfModules.toSheaf R ⋙ sheafToPresheaf J AddCommGrpCat.{u} ⋙
      (evaluation _ AddCommGrpCat.{u}).obj U)
    (M ⋙ SheafOfModules.toSheaf R ⋙ sheafToPresheaf J AddCommGrpCat.{u} ⋙
      (evaluation _ AddCommGrpCat.{u}).obj U)
    { app := fun N ↦ (t.app N).hom.app U
      naturality := by
        intro N N' g
        exact congrArg (fun k ↦ k.hom.app U) (t.naturality g) } N x y

/-- Scalar compatibility of the forward comparison. This is the original forward
scalar obligation of `compareModules_obj`, isolated so that inverse compatibility follows
from it rather than remaining a separate obligation. -/
private theorem compareModules_hom_map_smul
    {S : Scheme.{u}} {X Y : GroupoidsOver S} {F G : AlgebraicSpace S}
    (eX : F.toGroupoids ≌ X) (eY : G.toGroupoids ≌ Y) (f : X ⟶ Y)
    (α : (f ≫ eY.symm.hom) ≅
      (eX.symm.hom ≫ AlgebraicSpace.toGroupoids.map (moduleComparisonSpaceMorphism f eX eY)))
    [HasSmallCFGTypeSections (S := S) f]
    [HasSheafify (AlgebraicSpace.smallEtaleTopology F) (Type u)]
    [HasSheafify (AlgebraicSpace.smallEtaleTopology G) (Type u)]
    [∀ P : (AlgebraicSpace.smallEtaleSite F)ᵒᵖ ⥤ Type u,
      (smallEtaleFunctor F X eX).op.HasLeftKanExtension P]
    [∀ P : (AlgebraicSpace.smallEtaleSite G)ᵒᵖ ⥤ Type u,
      (smallEtaleFunctor G Y eY).op.HasLeftKanExtension P]
    (ℳ : SheafOfModules.{u} (etaleRingedSite X).structureSheaf) :
    ∀ U (r : (AlgebraicSpace.ringedSite G).structureSheaf.obj.obj U)
      (x : ((etaleModuleDirectImage f ⋙ (piToposHom G Y eY).modulePushforward).obj ℳ).val.obj U),
    underlyingApp (AlgebraicSpace.ringedSite G).structureSheaf
        (compareModules_forget eX eY f α ℳ).hom U (r • x) =
      r • underlyingApp (AlgebraicSpace.ringedSite G).structureSheaf
        (compareModules_forget eX eY f α ℳ).hom U x :=
  sorry

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The sheaf-of-modules identification obtained by lifting `compareModules_forget`. -/
private def compareModules_obj
    (ℳ : SheafOfModules.{u} (etaleRingedSite X).structureSheaf) :
    (etaleModuleDirectImage f ⋙ (piToposHom G Y eY).modulePushforward).obj ℳ ≅
      ((piToposHom F X eX).modulePushforward ⋙
        (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward).obj ℳ where
  hom :=
    homOfUnderlying (AlgebraicSpace.ringedSite G).structureSheaf
      (compareModules_forget eX eY f α ℳ).hom (by
        letI := derivedComparison_module_hasBinaryProducts (etaleRingedSite X).structureSheaf
        letI : (etaleModuleDirectImage f).Additive :=
          (etaleRingedToposHom f).modulePushforward_additive
        letI := (piToposHom G Y eY).modulePushforward_additive
        letI := (piToposHom F X eX).modulePushforward_additive
        letI := (AlgebraicSpace.ringedToposHom
          (moduleComparisonSpaceMorphism f eX eY)).modulePushforward_additive
        let E := compareModules_leftForgetIso eY f ≪≫
            Functor.isoWhiskerLeft (ToInternal.underlying (etaleRingedSite X).structureSheaf)
              (compareMorphismIso eX eY f α) ≪≫
            (compareModules_rightForgetIso eX eY f).symm
        exact derivedComparison_module_naturality_map_add
          (AlgebraicSpace.ringedSite G).structureSheaf
          (etaleModuleDirectImage f ⋙ (piToposHom G Y eY).modulePushforward)
          ((piToposHom F X eX).modulePushforward ⋙
            (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward) E.hom ℳ)
      (compareModules_hom_map_smul eX eY f α ℳ)
  inv :=
    homOfUnderlying (AlgebraicSpace.ringedSite G).structureSheaf
      (compareModules_forget eX eY f α ℳ).inv (by
        letI := derivedComparison_module_hasBinaryProducts (etaleRingedSite X).structureSheaf
        letI : (etaleModuleDirectImage f).Additive :=
          (etaleRingedToposHom f).modulePushforward_additive
        letI := (piToposHom G Y eY).modulePushforward_additive
        letI := (piToposHom F X eX).modulePushforward_additive
        letI := (AlgebraicSpace.ringedToposHom
          (moduleComparisonSpaceMorphism f eX eY)).modulePushforward_additive
        let E := compareModules_leftForgetIso eY f ≪≫
            Functor.isoWhiskerLeft (ToInternal.underlying (etaleRingedSite X).structureSheaf)
              (compareMorphismIso eX eY f α) ≪≫
            (compareModules_rightForgetIso eX eY f).symm
        exact derivedComparison_module_naturality_map_add
          (AlgebraicSpace.ringedSite G).structureSheaf
          ((piToposHom F X eX).modulePushforward ⋙
            (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward)
          (etaleModuleDirectImage f ⋙ (piToposHom G Y eY).modulePushforward) E.inv ℳ)
      (derivedComparison_underlying_iso_inv_map_smul
        (AlgebraicSpace.ringedSite G).structureSheaf (compareModules_forget eX eY f α ℳ)
        (compareModules_hom_map_smul eX eY f α ℳ))
  hom_inv_id := by
    ext U x
    exact ConcreteCategory.congr_hom (C := Type u)
      (congrArg (fun k ↦ k.hom.app U)
        (compareModules_forget eX eY f α ℳ).hom_inv_id) x
  inv_hom_id := by
    ext U x
    exact ConcreteCategory.congr_hom (C := Type u)
      (congrArg (fun k ↦ k.hom.app U)
        (compareModules_forget eX eY f α ℳ).inv_hom_id) x

/-- The underived identification `(f_* ℳ)|_{G_étale} ≅ f_small,* (ℳ|_{F_étale})` of étale
modules. -/
def compareModules :
    etaleModuleDirectImage f ⋙ (piToposHom G Y eY).modulePushforward ≅
      (piToposHom F X eX).modulePushforward ⋙
        (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward :=
  NatIso.ofComponents (fun ℳ ↦ compareModules_obj eX eY f α ℳ) (by
    intro ℳ ℳ' g
    ext U x
    exact ConcreteCategory.congr_hom (C := Type u)
      (congrArg (fun k ↦ k.hom.app U)
        (((compareModules_leftForgetIso eY f) ≪≫
          Functor.isoWhiskerLeft (ToInternal.underlying (etaleRingedSite X).structureSheaf)
            (compareMorphismIso eX eY f α) ≪≫
          (compareModules_rightForgetIso eX eY f).symm).hom.naturality g)) x)

/-- After forgetting module structure, `compareModules` recovers the type-valued cell of
`compareMorphism`. -/
theorem compareModules_eq
    (ℳ : SheafOfModules.{u} (etaleRingedSite X).structureSheaf) :
    (ToInternal.underlying (AlgebraicSpace.ringedSite G).structureSheaf).map
        ((compareModules eX eY f α).hom.app ℳ) =
      (compareModules_leftForgetIso eY f).hom.app ℳ ≫
        (compareMorphismIso eX eY f α).hom.app
          ((ToInternal.underlying (etaleRingedSite X).structureSheaf).obj ℳ) ≫
        (compareModules_rightForgetIso eX eY f).inv.app ℳ := by
  ext U x
  rfl

variable [X.etaleTopology.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [Y.etaleTopology.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [(AlgebraicSpace.smallEtaleTopology F).WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [(AlgebraicSpace.smallEtaleTopology G).WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (SheafOfModules.{u} (etaleRingedSite X).structureSheaf)]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (SheafOfModules.{u} (etaleRingedSite Y).structureSheaf)]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (SheafOfModules.{u} (AlgebraicSpace.ringedSite F).structureSheaf)]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (SheafOfModules.{u} (AlgebraicSpace.ringedSite G).structureSheaf)]
variable [HasDerivedCategory (SheafOfModules.{u} (etaleRingedSite X).structureSheaf)]
variable [HasDerivedCategory (SheafOfModules.{u} (etaleRingedSite Y).structureSheaf)]
variable [HasDerivedCategory (SheafOfModules.{u} (AlgebraicSpace.ringedSite F).structureSheaf)]
variable [HasDerivedCategory (SheafOfModules.{u} (AlgebraicSpace.ringedSite G).structureSheaf)]

/-- Direct image of étale modules along `f` is additive. -/
instance etaleModuleDirectImage.instAdditive :
    (etaleModuleDirectImage f).Additive :=
  (etaleRingedToposHom f).modulePushforward_additive

/-- Restriction of étale modules along a representing equivalence is additive. -/
instance piToposHom.modulePushforward.instAdditive :
    ((piToposHom F X eX).modulePushforward).Additive :=
  (piToposHom F X eX).modulePushforward_additive


/-- Direct image of étale modules along a morphism of algebraic spaces is additive. -/
instance ringedToposHom.modulePushforward.instAdditive {A B : AlgebraicSpace S} (h : A ⟶ B) :
    (AlgebraicSpace.ringedToposHom h).modulePushforward.Additive :=
  (AlgebraicSpace.ringedToposHom h).modulePushforward_additive

/-- Restriction of étale modules along a representing equivalence preserves finite limits. -/
instance piToposHom.modulePushforward.instPreservesFiniteLimits :
    PreservesFiniteLimits (piToposHom F X eX).modulePushforward := by
  letI := (piToposHom F X eX).toTopos.adjunction.isRightAdjoint
  letI := derivedComparison_underlying_preservesFiniteLimits (etaleRingedSite X).structureSheaf
  letI := derivedComparison_underlying_preservesFiniteLimits (AlgebraicSpace.ringedSite F).structureSheaf
  letI := derivedComparison_underlying_reflectsIsomorphisms (AlgebraicSpace.ringedSite F).structureSheaf
  letI : PreservesFiniteLimits ((piToposHom F X eX).modulePushforward ⋙
      ToInternal.underlying (AlgebraicSpace.ringedSite F).structureSheaf) :=
    preservesFiniteLimits_of_natIso
      (RingedSite.ToposHom.ModulePushforward.forgetIso (piToposHom F X eX)).symm
  exact preservesFiniteLimits_of_reflects_of_preserves _
    (ToInternal.underlying (AlgebraicSpace.ringedSite F).structureSheaf)


/-- Restriction of étale modules along a representing equivalence preserves finite colimits. -/
instance piToposHom.modulePushforward.instPreservesFiniteColimits :
    PreservesFiniteColimits (piToposHom F X eX).modulePushforward :=
  sorry


variable [Functor.HasRightDerivedFunctor
    (RightDerived.Cochain.toDerived (etaleModuleDirectImage f))
    (HomologicalComplex.quasiIso
      (SheafOfModules.{u} (etaleRingedSite X).structureSheaf) (up ℤ))]
variable [Functor.HasRightDerivedFunctor
    (RightDerived.Cochain.toDerived
      (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward)
    (HomologicalComplex.quasiIso
      (SheafOfModules.{u} (AlgebraicSpace.ringedSite F).structureSheaf) (up ℤ))]
variable [Functor.HasRightDerivedFunctor
    (RightDerived.Cochain.toDerived
      (etaleModuleDirectImage f ⋙ (piToposHom G Y eY).modulePushforward))
    (HomologicalComplex.quasiIso
      (SheafOfModules.{u} (etaleRingedSite X).structureSheaf) (up ℤ))]
variable [Functor.HasRightDerivedFunctor
    (RightDerived.Cochain.toDerived
      ((piToposHom F X eX).modulePushforward ⋙
        (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward))
    (HomologicalComplex.quasiIso
      (SheafOfModules.{u} (etaleRingedSite X).structureSheaf) (up ℤ))]

/-- The cochain-level unit for exact precomposition of derived small module pushforward by
`π_{F,*}`. -/
private def compareMorphismCohomology_modules_precompUnit :
    RightDerived.Cochain.toDerived
        ((piToposHom F X eX).modulePushforward ⋙
          (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward) ⟶
      (DerivedCategory.Q :
          CochainComplex (SheafOfModules.{u} (etaleRingedSite X).structureSheaf) ℤ ⥤
            DerivedCategory (SheafOfModules.{u} (etaleRingedSite X).structureSheaf)) ⋙
        (((piToposHom F X eX).modulePushforward).mapDerivedCategory ⋙
          RightDerived.Cochain.functor
            (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward) :=
  (RightDerived.Cochain.ExactFirst.toIteratedIso
      (ExactFunctor.of (piToposHom F X eX).modulePushforward)
      (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward).hom ≫
    RightDerived.Composition.iteratedUnit
      ((piToposHom F X eX).modulePushforward).mapDerivedCategoryFactors.inv
      (RightDerived.Cochain.unit
        (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward)

/-- The comparison from `R(π_{F,*} ⋙ f_small,*)` to exact restriction followed by
`Rf_small,*`. -/
private def compareMorphismCohomology_modules_precomp :
    RightDerived.Cochain.functor
        ((piToposHom F X eX).modulePushforward ⋙
          (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward) ⟶
      ((piToposHom F X eX).modulePushforward).mapDerivedCategory ⋙
        RightDerived.Cochain.functor
          (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward :=
  (RightDerived.Cochain.functor
      ((piToposHom F X eX).modulePushforward ⋙
        (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward)).rightDerivedDesc
    (RightDerived.Cochain.unit
      ((piToposHom F X eX).modulePushforward ⋙
        (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward))
    (HomologicalComplex.quasiIso
      (SheafOfModules.{u} (etaleRingedSite X).structureSheaf) (up ℤ))
    (((piToposHom F X eX).modulePushforward).mapDerivedCategory ⋙
      RightDerived.Cochain.functor
        (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward)
    (compareMorphismCohomology_modules_precompUnit eX eY f)

/-- Exact precomposition of derived small module pushforward by `π_{F,*}` is an isomorphism. -/
private instance compareMorphismCohomology_modules_precomp_isIso :
    IsIso (compareMorphismCohomology_modules_precomp eX eY f) :=
  sorry

/-- Exact precomposition of `Rf_small,*` by `π_{F,*}` is a right-derived model of the
underived module composite, by the geometric composition law and exactness of restriction. -/
private instance compareMorphismCohomology_modules_precomp_isRightDerived :
    (((piToposHom F X eX).modulePushforward).mapDerivedCategory ⋙
      RightDerived.Cochain.functor
        (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward).IsRightDerivedFunctor
      (compareMorphismCohomology_modules_precompUnit eX eY f)
      (HomologicalComplex.quasiIso
        (SheafOfModules.{u} (etaleRingedSite X).structureSheaf) (up ℤ)) := by
  apply (Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc
    (RightDerived.Cochain.functor ((piToposHom F X eX).modulePushforward ⋙
        (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward))
    (RightDerived.Cochain.unit ((piToposHom F X eX).modulePushforward ⋙
        (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward)) _ _ _).2
  change IsIso (compareMorphismCohomology_modules_precomp eX eY f)
  infer_instance

/-- The reverse comparison from exact restriction followed by `Rf_small,*` to
`R(π_{F,*} ⋙ f_small,*)`. -/
private def compareMorphismCohomology_modules_precompInv :
    ((piToposHom F X eX).modulePushforward).mapDerivedCategory ⋙
        RightDerived.Cochain.functor
          (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward ⟶
      RightDerived.Cochain.functor
        ((piToposHom F X eX).modulePushforward ⋙
          (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward) :=
  (((piToposHom F X eX).modulePushforward).mapDerivedCategory ⋙
      RightDerived.Cochain.functor
        (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward).rightDerivedDesc
    (compareMorphismCohomology_modules_precompUnit eX eY f)
    (HomologicalComplex.quasiIso
      (SheafOfModules.{u} (etaleRingedSite X).structureSheaf) (up ℤ))
    (RightDerived.Cochain.functor
      ((piToposHom F X eX).modulePushforward ⋙
        (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward))
    (RightDerived.Cochain.unit
      ((piToposHom F X eX).modulePushforward ⋙
        (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward))

/-- Derived functorial form of the underived module identification `compareModules`. -/
private def compareMorphismCohomology_modules_mapNatIso :
    RightDerived.Cochain.functor
        (etaleModuleDirectImage f ⋙ (piToposHom G Y eY).modulePushforward) ≅
      RightDerived.Cochain.functor
        ((piToposHom F X eX).modulePushforward ⋙
          (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward) :=
  Functor.RightDerived.mapNatIso
    (DerivedCategory.Q :
      CochainComplex (SheafOfModules.{u} (etaleRingedSite X).structureSheaf) ℤ ⥤
        DerivedCategory (SheafOfModules.{u} (etaleRingedSite X).structureSheaf))
    (HomologicalComplex.quasiIso
      (SheafOfModules.{u} (etaleRingedSite X).structureSheaf) (up ℤ))
    (isoWhiskerRight (NatIso.mapHomologicalComplex (compareModules eX eY f α) (up ℤ))
      (DerivedCategory.Q :
        CochainComplex (SheafOfModules.{u} (AlgebraicSpace.ringedSite G).structureSheaf) ℤ ⥤
          DerivedCategory
            (SheafOfModules.{u} (AlgebraicSpace.ringedSite G).structureSheaf)))

/-- The functorial derived identification
`(Rf_* -)|_{G_étale} ≅ Rf_small,* ((-)|_{F_étale})` on étale modules. -/
def compareMorphismCohomology_modulesIso :
    RightDerived.Cochain.functor (etaleModuleDirectImage f) ⋙
        ((piToposHom G Y eY).modulePushforward).mapDerivedCategory ≅
      ((piToposHom F X eX).modulePushforward).mapDerivedCategory ⋙
        RightDerived.Cochain.functor
          (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward :=
  KInjectiveModel.postcomposeTotalRightDerivedIso (etaleModuleDirectImage f)
      (piToposHom G Y eY).modulePushforward ≪≫
    compareMorphismCohomology_modules_mapNatIso eX eY f α ≪≫
    asIso (compareMorphismCohomology_modules_precomp eX eY f)


end AlgebraicGeometry.GroupoidsOver

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

/-- The presentation equivalences identify a morphism with the map of groupoid fibrations
induced by its fiberwise evaluated morphism of algebraic spaces. -/
private def canonicalInducedTwoIso {X Y : GroupoidsOver S} {F G : AlgebraicSpace S}
    (eX : F.toGroupoids ≌ X) (eY : G.toGroupoids ≌ Y) (f : X ⟶ Y) :
    (f ≫ eY.symm.hom) ≅
      (eX.symm.hom ≫ AlgebraicSpace.toGroupoids.map (moduleComparisonSpaceMorphism f eX eY)) := by
  let P := (eX.hom ≫ f) ≫ eY.inv
  let h := AlgebraicSpace.toGroupoids.eval P
  have hobj (a : F.toGroupoids.total) :
      (toFunctor P).obj a = (toFunctor (AlgebraicSpace.toGroupoids.map h)).obj a := by
    exact (congrArg Subtype.val
      (FiberedCategoryOver.Sets.ofPresheaf.valueToFiber.leftInverse G.functorOfPoints
        (F.toGroupoids.p.obj a)
        ((fiberFunctor P (F.toGroupoids.p.obj a)).obj
          (FiberedCategoryOver.Sets.ofPresheaf.valueToFiber F.functorOfPoints
            (F.toGroupoids.p.obj a) a.unop.2)))).symm
  have helem {x y : G.functorOfPoints.Elements} (e : x = y) :
      G.functorOfPoints.map (eqToHom (congrArg (fun z : G.functorOfPoints.Elements ↦ z.fst) e))
        x.snd = y.snd := by
    cases e
    simp
  letI : G.toGroupoids.p.Faithful := by
    change ((CategoryOfElements.π G.functorOfPoints).leftOp).Faithful
    infer_instance
  let b : toBasedFunctor P ≅ toBasedFunctor (AlgebraicSpace.toGroupoids.map h) :=
    BasedNatIso.ofComponents
      (fun a ↦
        { hom := (CategoryOfElements.homMk
            (Opposite.unop ((toFunctor (AlgebraicSpace.toGroupoids.map h)).obj a))
            (Opposite.unop ((toFunctor P).obj a))
            (((eqToIso (comm P)).hom.app a).op) (by
              change G.functorOfPoints.map ((eqToHom (comm P)).app a).op _ = _
              rw [eqToHom_app, eqToHom_op]
              exact helem (congrArg Opposite.unop (hobj a).symm))).op
          inv := (CategoryOfElements.homMk
            (Opposite.unop ((toFunctor P).obj a))
            (Opposite.unop ((toFunctor (AlgebraicSpace.toGroupoids.map h)).obj a))
            (((eqToIso (comm P)).inv.app a).op) (by
              change G.functorOfPoints.map ((eqToHom (comm P).symm).app a).op _ = _
              rw [eqToHom_app, eqToHom_op]
              exact helem (congrArg Opposite.unop (hobj a)))).op
          hom_inv_id := by
            apply G.toGroupoids.p.map_injective
            change (eqToIso (comm P)).hom.app a ≫ (eqToIso (comm P)).inv.app a = 𝟙 _
            exact (eqToIso (comm P)).hom_inv_id_app a
          inv_hom_id := by
            apply G.toGroupoids.p.map_injective
            change (eqToIso (comm P)).inv.app a ≫ (eqToIso (comm P)).hom.app a = 𝟙 _
            exact (eqToIso (comm P)).inv_hom_id_app a })
      (by
        intro a b k
        apply G.toGroupoids.p.map_injective
        simp only [Functor.map_comp]
        exact (eqToIso (comm P)).hom.naturality k)
      (by
        intro a
        apply IsHomLift.of_fac' G.toGroupoids.p _ _ ((toBasedFunctor P).w_obj a) rfl
        change (eqToIso (comm P)).hom.app a = _
        simp
        exact (Category.comp_id _).symm)
  let β : P ≅ AlgebraicSpace.toGroupoids.map h := BasedFunctorIso.lift b
  exact (Bicategory.leftUnitor (f ≫ eY.inv)).symm ≪≫
    Bicategory.whiskerRightIso eX.counit.symm (f ≫ eY.inv) ≪≫
    Bicategory.associator eX.inv eX.hom (f ≫ eY.inv) ≪≫
    Bicategory.whiskerLeftIso eX.inv (Bicategory.associator eX.hom f eY.inv).symm ≪≫
    Bicategory.whiskerLeftIso eX.inv β

variable {X Y : GroupoidsOver S} {F G : AlgebraicSpace S}
variable (eX : F.toGroupoids ≌ X) (eY : G.toGroupoids ≌ Y) (f : X ⟶ Y)
variable [AlgebraicStack X] [AlgebraicStack Y]
variable [HasSheafify X.etaleTopology AddCommGrpCat.{u}]
variable [HasSheafify Y.etaleTopology AddCommGrpCat.{u}]
variable [HasSheafify (AlgebraicSpace.smallEtaleTopology F) AddCommGrpCat.{u}]
variable [HasSheafify (AlgebraicSpace.smallEtaleTopology G) AddCommGrpCat.{u}]
variable [HasSheafify (AlgebraicSpace.spacesEtaleTopology F) AddCommGrpCat.{u}]
variable [HasSheafify (AlgebraicSpace.smallEtaleTopology F) (Type u)]
variable [HasSheafify (AlgebraicSpace.smallEtaleTopology G) (Type u)]
variable [∀ P : (AlgebraicSpace.smallEtaleSite F)ᵒᵖ ⥤ Type u,
    (smallEtaleFunctor F X eX).op.HasPointwiseRightKanExtension P]
variable [∀ P : (AlgebraicSpace.smallEtaleSite G)ᵒᵖ ⥤ Type u,
    (smallEtaleFunctor G Y eY).op.HasPointwiseRightKanExtension P]
variable [∀ P : (AlgebraicSpace.smallEtaleSite F)ᵒᵖ ⥤ RingCat.{u},
    (smallEtaleFunctor F X eX).op.HasPointwiseRightKanExtension P]
variable [∀ P : (AlgebraicSpace.smallEtaleSite G)ᵒᵖ ⥤ RingCat.{u},
    (smallEtaleFunctor G Y eY).op.HasPointwiseRightKanExtension P]
variable [(forget RingCat.{u}).PreservesRightKanExtensions (smallEtaleFunctor F X eX).op]
variable [(forget RingCat.{u}).PreservesRightKanExtensions (smallEtaleFunctor G Y eY).op]
variable [∀ P : (AlgebraicSpace.smallEtaleSite F)ᵒᵖ ⥤ Type u,
    (smallEtaleFunctor F X eX).op.HasLeftKanExtension P]
variable [∀ P : (AlgebraicSpace.smallEtaleSite G)ᵒᵖ ⥤ Type u,
    (smallEtaleFunctor G Y eY).op.HasLeftKanExtension P]
variable [∀ P : X.totalᵒᵖ ⥤ Type u,
    (toCartesianBasedFunctor f).toFunctor.op.HasPointwiseRightKanExtension P]
variable [∀ P : F.toGroupoids.totalᵒᵖ ⥤ Type u,
    (toCartesianBasedFunctor
        (AlgebraicSpace.toGroupoids.map (moduleComparisonSpaceMorphism f eX eY))).toFunctor.op.HasPointwiseRightKanExtension P]
variable [∀ P : X.totalᵒᵖ ⥤ AddCommGrpCat.{u},
    (toCartesianBasedFunctor f).toFunctor.op.HasPointwiseRightKanExtension P]
variable [∀ P : F.toGroupoids.totalᵒᵖ ⥤ AddCommGrpCat.{u},
    (toCartesianBasedFunctor
        (AlgebraicSpace.toGroupoids.map (moduleComparisonSpaceMorphism f eX eY))).toFunctor.op.HasPointwiseRightKanExtension P]
variable [(forget AddCommGrpCat.{u}).PreservesRightKanExtensions
    (toCartesianBasedFunctor f).toFunctor.op]
variable [(forget AddCommGrpCat.{u}).PreservesRightKanExtensions
    (toCartesianBasedFunctor
        (AlgebraicSpace.toGroupoids.map (moduleComparisonSpaceMorphism f eX eY))).toFunctor.op]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (Sheaf X.etaleTopology AddCommGrpCat.{u})]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (Sheaf Y.etaleTopology AddCommGrpCat.{u})]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (Sheaf (AlgebraicSpace.smallEtaleTopology F) AddCommGrpCat.{u})]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (Sheaf (AlgebraicSpace.smallEtaleTopology G) AddCommGrpCat.{u})]
variable [HasDerivedCategory (Sheaf X.etaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory (Sheaf Y.etaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory (Sheaf (AlgebraicSpace.smallEtaleTopology F) AddCommGrpCat.{u})]
variable [HasDerivedCategory (Sheaf (AlgebraicSpace.smallEtaleTopology G) AddCommGrpCat.{u})]
variable [HasRightDerivedFunctor
    (RightDerived.Cochain.toDerived (etaleAbelianPushforward f))
    (HomologicalComplex.quasiIso (Sheaf X.etaleTopology AddCommGrpCat.{u}) (up ℤ))]
variable [HasRightDerivedFunctor
    (RightDerived.Cochain.toDerived (AlgebraicSpace.EtaleAdditive.directImage (moduleComparisonSpaceMorphism f eX eY)))
    (HomologicalComplex.quasiIso
      (Sheaf (AlgebraicSpace.smallEtaleTopology F) AddCommGrpCat.{u}) (up ℤ))]
variable [HasRightDerivedFunctor
    (RightDerived.Cochain.toDerived
      (etaleAbelianPushforward f ⋙ restrictAbelian eY))
    (HomologicalComplex.quasiIso (Sheaf X.etaleTopology AddCommGrpCat.{u}) (up ℤ))]
variable [HasRightDerivedFunctor
    (RightDerived.Cochain.toDerived
      (restrictAbelian eX ⋙ AlgebraicSpace.EtaleAdditive.directImage (moduleComparisonSpaceMorphism f eX eY)))
    (HomologicalComplex.quasiIso (Sheaf X.etaleTopology AddCommGrpCat.{u}) (up ℤ))]
variable [X.etaleTopology.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [Y.etaleTopology.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [(AlgebraicSpace.smallEtaleTopology F).WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [(AlgebraicSpace.smallEtaleTopology G).WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (SheafOfModules.{u} (etaleRingedSite X).structureSheaf)]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (SheafOfModules.{u} (etaleRingedSite Y).structureSheaf)]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (SheafOfModules.{u} (AlgebraicSpace.ringedSite F).structureSheaf)]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (SheafOfModules.{u} (AlgebraicSpace.ringedSite G).structureSheaf)]
variable [HasDerivedCategory (SheafOfModules.{u} (etaleRingedSite X).structureSheaf)]
variable [HasDerivedCategory (SheafOfModules.{u} (etaleRingedSite Y).structureSheaf)]
variable [HasDerivedCategory (SheafOfModules.{u} (AlgebraicSpace.ringedSite F).structureSheaf)]
variable [HasDerivedCategory (SheafOfModules.{u} (AlgebraicSpace.ringedSite G).structureSheaf)]
-- Local instance justification (defeq pin): the explicit representing equivalences eX and eY select the small-section certificate used by etaleModuleDirectImage f and this derived-existence assumption; f alone cannot infer it.
variable [letI := hasSmallCFGTypeSections_ofRepresented f eX eY
    HasRightDerivedFunctor
    (RightDerived.Cochain.toDerived (etaleModuleDirectImage f))
    (HomologicalComplex.quasiIso
      (SheafOfModules.{u} (etaleRingedSite X).structureSheaf) (up ℤ))]
variable [HasRightDerivedFunctor
    (RightDerived.Cochain.toDerived
      (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward)
    (HomologicalComplex.quasiIso
      (SheafOfModules.{u} (AlgebraicSpace.ringedSite F).structureSheaf) (up ℤ))]
-- Local instance justification (defeq pin): the explicit representing equivalences eX and eY select the small-section certificate used by the composite module direct image and this derived-existence assumption; f alone cannot infer it.
variable [letI := hasSmallCFGTypeSections_ofRepresented f eX eY
    HasRightDerivedFunctor
    (RightDerived.Cochain.toDerived
      (etaleModuleDirectImage f ⋙ (piToposHom G Y eY).modulePushforward))
    (HomologicalComplex.quasiIso
      (SheafOfModules.{u} (etaleRingedSite X).structureSheaf) (up ℤ))]
variable [HasRightDerivedFunctor
    (RightDerived.Cochain.toDerived
      ((piToposHom F X eX).modulePushforward ⋙
        (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward))
    (HomologicalComplex.quasiIso
      (SheafOfModules.{u} (etaleRingedSite X).structureSheaf) (up ℤ))]

/-- Derived direct image of an abelian étale sheaf commutes with restriction to the
small étale sites of representing algebraic spaces. -/
def compareMorphismCohomology (ℱ : Sheaf X.etaleTopology AddCommGrpCat.{u}) :
    -- Local instance justification (defeq pin): the explicit representing equivalences eX and eY select the small-section certificate needed to instantiate the abelian comparison; f alone cannot infer it.
    letI := hasSmallCFGTypeSections_ofRepresented f eX eY
    ((restrictAbelian eY).mapDerivedCategory).obj
        ((RightDerived.Cochain.functor (etaleAbelianPushforward f)).obj
          ((DerivedCategory.singleFunctor
              (Sheaf X.etaleTopology AddCommGrpCat.{u}) 0).obj ℱ)) ≅
      (RightDerived.Cochain.functor
          (AlgebraicSpace.EtaleAdditive.directImage (moduleComparisonSpaceMorphism f eX eY))).obj
        ((restrictAbelian eX).mapDerivedCategory.obj
          ((DerivedCategory.singleFunctor
              (Sheaf X.etaleTopology AddCommGrpCat.{u}) 0).obj ℱ)) :=
  -- Local instance justification (defeq pin): the abelian comparison body must use the same presentation-selected small-section certificate as its conclusion; f alone cannot infer that certificate.
  letI := hasSmallCFGTypeSections_ofRepresented f eX eY
  (compareMorphismCohomologyIso eX eY f (canonicalInducedTwoIso eX eY f)).app
    ((DerivedCategory.singleFunctor (Sheaf X.etaleTopology AddCommGrpCat.{u}) 0).obj ℱ)

/-- Derived direct image of an étale structure-sheaf module commutes with restriction
to the small étale sites of representing algebraic spaces. -/
def compareMorphismCohomology_modules
    (ℳ : SheafOfModules.{u} (etaleRingedSite X).structureSheaf) :
    -- Local instance justification (defeq pin): the explicit representing equivalences eX and eY select the small-section certificate fixing etaleModuleDirectImage f in this conclusion and its derived-existence assumptions; f alone cannot infer it.
    letI := hasSmallCFGTypeSections_ofRepresented f eX eY
    (((piToposHom G Y eY).modulePushforward).mapDerivedCategory).obj
        ((RightDerived.Cochain.functor (etaleModuleDirectImage f)).obj
          ((DerivedCategory.singleFunctor
              (SheafOfModules.{u} (etaleRingedSite X).structureSheaf) 0).obj ℳ)) ≅
      (RightDerived.Cochain.functor
          (AlgebraicSpace.ringedToposHom (moduleComparisonSpaceMorphism f eX eY)).modulePushforward).obj
        ((((piToposHom F X eX).modulePushforward).mapDerivedCategory).obj
          ((DerivedCategory.singleFunctor
              (SheafOfModules.{u} (etaleRingedSite X).structureSheaf) 0).obj ℳ)) :=
  -- Local instance justification (defeq pin): the module comparison body must use the same presentation-selected small-section certificate as its conclusion and derived-existence assumptions; f alone cannot infer that certificate.
  letI := hasSmallCFGTypeSections_ofRepresented f eX eY
  (compareMorphismCohomology_modulesIso eX eY f (canonicalInducedTwoIso eX eY f)).app
    ((DerivedCategory.singleFunctor
        (SheafOfModules.{u} (etaleRingedSite X).structureSheaf) 0).obj ℳ)

end AlgebraicGeometry.GroupoidsOver

