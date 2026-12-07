module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.PresentationRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Abelian

/-!
# Lower shriek of modules along étale morphisms of algebraic spaces

For an étale morphism `j : U ⟶ X`, the functor `j_!` is extension by zero of `𝒪`-modules:
sheafification of the coproduct-indexed presheaf left adjoint of étale restriction.
Its adjunction and exactness describe étale extension by zero.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules CategoryTheory.Limits Opposite
open SheafOfModules

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {U X : AlgebraicSpace S}

/-- Factorizations of a scheme étale over `X` through an étale morphism `U ⟶ X`, as `S`-points
of `U` lying over the structure morphism. The index type is small, so the coproduct formula
for extension by zero is a coproduct in `ModuleCat.{u}`. -/
def lowerShriekIndex (f : U ⟶ X) [Etale f] (V : smallEtaleSite X) : Type u :=
  { p : U.functorOfPoints.obj (op V.left) // yonedaEquiv.symm p ≫ f = V.hom }

/-- A factorization through `U ⟶ X` is étale by cancellation of étale morphisms. -/
instance etale_homOfSchemePoint_lowerShriekIndex (f : U ⟶ X) [Etale f] (V : smallEtaleSite X)
    (φ : lowerShriekIndex f V) : Etale (X := ofOver V.left) (Y := U) (yonedaEquiv.symm φ.val) :=
  sorry

/-- The object of `U_étale` associated to a factorization of `V` through `U ⟶ X`. -/
def lowerShriekIndexSite (f : U ⟶ X) [Etale f] (V : smallEtaleSite X)
    (φ : lowerShriekIndex f V) : smallEtaleSite U :=
  smallEtaleSite.mk (U := V.left) (yonedaEquiv.symm φ.val)

set_option backward.isDefEq.respectTransparency false in
/-- Pull a factorization of `W` through `U ⟶ X` back along a morphism `V ⟶ W` in `X_étale`. -/
def lowerShriekIndex.pull (f : U ⟶ X) [Etale f] {V W : smallEtaleSite X} (g : V ⟶ W)
    (φ : lowerShriekIndex f W) : lowerShriekIndex f V where
  val := U.functorOfPoints.map (op g.left) φ.val
  property := by
    exact (congrArg (fun a : yoneda.obj V.left ⟶ U.functorOfPoints ↦
      a ≫ (f : U.functorOfPoints ⟶ X.functorOfPoints))
      (yonedaEquiv_symm_naturality_left g.left U.functorOfPoints φ.val).symm).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (fun a : yoneda.obj W.left ⟶ X.functorOfPoints ↦
            yoneda.map g.left ≫ a) φ.property).trans (smallEtaleSite.w g)))

set_option backward.isDefEq.respectTransparency false in
/-- The morphism in `U_étale` covering a morphism of `X_étale` on associated factorizations. -/
def lowerShriekIndexSite.map (f : U ⟶ X) [Etale f] {V W : smallEtaleSite X} (g : V ⟶ W)
    (φ : lowerShriekIndex f W) :
    lowerShriekIndexSite f V (lowerShriekIndex.pull f g φ) ⟶
      lowerShriekIndexSite f W φ :=
  MorphismProperty.CostructuredArrow.homMk g.left trivial (by
    change yoneda.map g.left ≫ yonedaEquiv.symm φ.val =
      yonedaEquiv.symm (U.functorOfPoints.map (op g.left) φ.val)
    exact yonedaEquiv_symm_naturality_left g.left U.functorOfPoints φ.val)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison `j(V_φ) ⟶ V` in `X_étale` given by the identity on the underlying scheme. -/
private def lowerShriekIndexToTarget (f : U ⟶ X) [Etale f] (V : smallEtaleSite X)
    (φ : lowerShriekIndex f V) :
    (restrictPostcompose f).obj (lowerShriekIndexSite f V φ) ⟶ V :=
  MorphismProperty.CostructuredArrow.homMk (𝟙 V.left) trivial (by
    change yoneda.map (𝟙 V.left) ≫ V.hom = yonedaEquiv.symm φ.val ≫ f
    exact (congrArg (fun k : yoneda.obj V.left ⟶ yoneda.obj V.left ↦ k ≫ V.hom)
      (yoneda.map_id V.left)).trans ((Category.id_comp _).trans φ.property.symm))

set_option backward.isDefEq.respectTransparency false in
/-- The comparison `V ⟶ j(V_φ)` in `X_étale` given by the identity on the underlying scheme. -/
private def lowerShriekIndexToTargetInv (f : U ⟶ X) [Etale f] (V : smallEtaleSite X)
    (φ : lowerShriekIndex f V) :
    V ⟶ (restrictPostcompose f).obj (lowerShriekIndexSite f V φ) :=
  MorphismProperty.CostructuredArrow.homMk (𝟙 V.left) trivial (by
    change yoneda.map (𝟙 V.left) ≫ (yonedaEquiv.symm φ.val ≫ f) = V.hom
    exact (congrArg (fun k : yoneda.obj V.left ⟶ yoneda.obj V.left ↦
      k ≫ (yonedaEquiv.symm φ.val ≫ f)) (yoneda.map_id V.left)).trans
        ((Category.id_comp _).trans φ.property))

/-- The factorization of `j(T)` through `U ⟶ X` associated to an object `T` of `U_étale`. -/
private def indexOfSite (f : U ⟶ X) [Etale f] (T : smallEtaleSite U) :
    lowerShriekIndex f ((restrictPostcompose f).obj T) where
  val := yonedaEquiv (T.hom : ofOver T.left ⟶ U)
  property := by
    change yonedaEquiv.symm (yonedaEquiv T.hom) ≫ f = T.hom ≫ f
    rw [Equiv.symm_apply_apply]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The identity-on-left comparison from the factorization associated to `T` back to `T`. -/
private def indexOfSiteIsoHom (f : U ⟶ X) [Etale f] (T : smallEtaleSite U) :
    lowerShriekIndexSite f ((restrictPostcompose f).obj T) (indexOfSite f T) ⟶ T :=
  MorphismProperty.CostructuredArrow.homMk (𝟙 T.left) trivial (by
    change yoneda.map (𝟙 T.left) ≫ T.hom = yonedaEquiv.symm (yonedaEquiv T.hom)
    exact (congrArg (fun k : yoneda.obj T.left ⟶ yoneda.obj T.left ↦ k ≫ T.hom)
      (yoneda.map_id T.left)).trans
        ((Category.id_comp _).trans (Equiv.symm_apply_apply _ _).symm))

/-- The identity-on-left comparison `indexOfSiteIsoHom` induces the identity ring map. -/
private theorem structureSheaf_map_indexOfSiteIsoHom (f : U ⟶ X) [Etale f] (T : smallEtaleSite U) :
    (structureSheaf U).obj.map (op (indexOfSiteIsoHom f T)) = 𝟙 _ := by
  have hscheme : (indexOfSiteIsoHom f T).left.left = 𝟙 T.left.left := rfl
  change (forget₂ CommRingCat RingCat).map
      (Scheme.Γ.map (indexOfSiteIsoHom f T).left.left.op) = 𝟙 _
  rw [hscheme]
  change (forget₂ CommRingCat RingCat).map (Scheme.Γ.map (𝟙 (op T.left.left))) = 𝟙 _
  simp

/-- The identity-on-left comparison `lowerShriekIndexToTargetInv` induces the identity ring map. -/
private theorem structureSheaf_map_lowerShriekIndexToTargetInv (f : U ⟶ X) [Etale f]
    (V : smallEtaleSite X) (φ : lowerShriekIndex f V) :
    (structureSheaf X).obj.map (op (lowerShriekIndexToTargetInv f V φ)) = 𝟙 _ := by
  have hscheme : (lowerShriekIndexToTargetInv f V φ).left.left = 𝟙 V.left.left := rfl
  change (forget₂ CommRingCat RingCat).map
      (Scheme.Γ.map (lowerShriekIndexToTargetInv f V φ).left.left.op) = 𝟙 _
  rw [hscheme]
  change (forget₂ CommRingCat RingCat).map (Scheme.Γ.map (𝟙 (op V.left.left))) = 𝟙 _
  simp

/-- Restriction of functions along a morphism of `X_étale` agrees with restriction along the
associated morphism of `U_étale`. -/
private theorem lowerShriekPresheaf_ringHom_eq (f : U ⟶ X) [Etale f]
    {V W : (smallEtaleSite X)ᵒᵖ} (α : V ⟶ W) (φ : lowerShriekIndex f V.unop) :
    ((structureSheaf U).obj.map (op (lowerShriekIndexSite.map f α.unop φ))).hom =
      ((structureSheaf X).obj.map α).hom := by
  have hleft :
      (lowerShriekIndexSite.map f α.unop φ).left.left = α.unop.left.left := rfl
  change RingCat.Hom.hom
      ((forget₂ CommRingCat RingCat).map
        (Scheme.Γ.map (lowerShriekIndexSite.map f α.unop φ).left.left.op)) =
    RingCat.Hom.hom
      ((forget₂ CommRingCat RingCat).map (Scheme.Γ.map α.unop.left.left.op))
  rw [hleft]
  rfl

/-- The coproduct summand of presheaf-level extension by zero indexed by a factorization
through `U ⟶ X`. -/
abbrev lowerShriekPresheafSummand (f : U ⟶ X) [Etale f]
    (M : PresheafOfModules.{u} (structureSheaf U).obj) (V : smallEtaleSite X)
    (φ : lowerShriekIndex f V) : ModuleCat.{u} ((structureSheaf X).obj.obj (op V)) :=
  M.obj (op (lowerShriekIndexSite f V φ))

/-- Objectwise extension by zero of a presheaf of modules, as the coproduct over factorizations
through `U ⟶ X`. -/
def lowerShriekPresheafObj (f : U ⟶ X) [Etale f]
    (M : PresheafOfModules.{u} (structureSheaf U).obj) (V : (smallEtaleSite X)ᵒᵖ) :
    ModuleCat.{u} ((structureSheaf X).obj.obj V) :=
  ∐ (lowerShriekPresheafSummand f M V.unop)

/-- Restriction maps of presheaf-level extension by zero. -/
def lowerShriekPresheafObjMap (f : U ⟶ X) [Etale f]
    (M : PresheafOfModules.{u} (structureSheaf U).obj) {V W : (smallEtaleSite X)ᵒᵖ}
    (α : V ⟶ W) :
    lowerShriekPresheafObj f M V ⟶
      (ModuleCat.restrictScalars ((structureSheaf X).obj.map α).hom).obj
        (lowerShriekPresheafObj f M W) :=
  Sigma.desc fun φ ↦
    M.map (op (lowerShriekIndexSite.map f α.unop φ)) ≫
      (ModuleCat.restrictScalarsCongr (by exact lowerShriekPresheaf_ringHom_eq f α φ)).hom.app _ ≫
      (ModuleCat.restrictScalars ((structureSheaf X).obj.map α).hom).map
        (Sigma.ι (lowerShriekPresheafSummand f M W.unop)
          (lowerShriekIndex.pull f α.unop φ))

/-- The coproduct restriction map of an identity is the scalar identity. -/
private theorem lowerShriekPresheafObject_map_id (f : U ⟶ X) [Etale f]
    (M : PresheafOfModules.{u} (structureSheaf U).obj) (V : (smallEtaleSite X)ᵒᵖ) :
    lowerShriekPresheafObjMap f M (𝟙 V) =
      (ModuleCat.restrictScalarsId' ((structureSheaf X).obj.map (𝟙 V)).hom
        (congrArg RingCat.Hom.hom ((structureSheaf X).obj.map_id V))).inv.app _ :=
  sorry

/-- The coproduct restriction maps respect composition with the scalar comparison. -/
private theorem lowerShriekPresheafObject_map_comp (f : U ⟶ X) [Etale f]
    (M : PresheafOfModules.{u} (structureSheaf U).obj)
    {V W Z : (smallEtaleSite X)ᵒᵖ} (α : V ⟶ W) (β : W ⟶ Z) :
    lowerShriekPresheafObjMap f M (α ≫ β) =
      lowerShriekPresheafObjMap f M α ≫
        (ModuleCat.restrictScalars _).map (lowerShriekPresheafObjMap f M β) ≫
        (ModuleCat.restrictScalarsComp' ((structureSheaf X).obj.map α).hom
          ((structureSheaf X).obj.map β).hom ((structureSheaf X).obj.map (α ≫ β)).hom
          (congrArg RingCat.Hom.hom ((structureSheaf X).obj.map_comp α β))).inv.app _ :=
  sorry

/-- The presheaf whose sections are coproducts over factorizations through an étale morphism. -/
def lowerShriekPresheafObject (f : U ⟶ X) [Etale f]
    (M : PresheafOfModules.{u} (structureSheaf U).obj) :
    PresheafOfModules.{u} (structureSheaf X).obj where
  obj := lowerShriekPresheafObj f M
  map := fun α ↦ lowerShriekPresheafObjMap f M α
  map_id := by exact lowerShriekPresheafObject_map_id f M
  map_comp := by exact lowerShriekPresheafObject_map_comp f M

/-- Summandwise maps on factorization coproducts commute with restriction. -/
private theorem lowerShriekPresheafMap_naturality (f : U ⟶ X) [Etale f]
    {M N : PresheafOfModules.{u} (structureSheaf U).obj} (α : M ⟶ N)
    {V W : (smallEtaleSite X)ᵒᵖ} (β : V ⟶ W) :
    (lowerShriekPresheafObject f M).map β ≫
        (ModuleCat.restrictScalars ((structureSheaf X).obj.map β).hom).map
          (Sigma.desc fun φ : lowerShriekIndex f W.unop ↦
            α.app (op (lowerShriekIndexSite f W.unop φ)) ≫
              Sigma.ι (lowerShriekPresheafSummand f N W.unop) φ) =
      (Sigma.desc fun φ : lowerShriekIndex f V.unop ↦
        α.app (op (lowerShriekIndexSite f V.unop φ)) ≫
          Sigma.ι (lowerShriekPresheafSummand f N V.unop) φ) ≫
        (lowerShriekPresheafObject f N).map β :=
  sorry

/-- The morphism of extension presheaves induced by a morphism on each factorization summand. -/
def lowerShriekPresheafMap (f : U ⟶ X) [Etale f]
    {M N : PresheafOfModules.{u} (structureSheaf U).obj} (α : M ⟶ N) :
    lowerShriekPresheafObject f M ⟶ lowerShriekPresheafObject f N where
  app V := Sigma.desc fun φ : lowerShriekIndex f V.unop ↦
    α.app (op (lowerShriekIndexSite f V.unop φ)) ≫
      Sigma.ι (lowerShriekPresheafSummand f N V.unop) φ
  naturality := by exact lowerShriekPresheafMap_naturality f α

set_option backward.isDefEq.respectTransparency false in
/-- Summandwise extension sends an identity to the identity. -/
private theorem lowerShriekPresheaf_map_id (f : U ⟶ X) [Etale f]
    (M : PresheafOfModules.{u} (structureSheaf U).obj) :
    lowerShriekPresheafMap f (𝟙 M) = 𝟙 (lowerShriekPresheafObject f M) :=
  by
    ext1 V
    simp only [PresheafOfModules.id_app, PresheafOfModules.comp_app]
    apply Sigma.hom_ext
    intro φ
    dsimp [lowerShriekPresheafMap]
    simp only [PresheafOfModules.id_app, Limits.Sigma.ι_desc,
      Category.id_comp, Category.comp_id]
    exact (Category.comp_id _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Summandwise extension respects composition. -/
private theorem lowerShriekPresheaf_map_comp (f : U ⟶ X) [Etale f]
    {M N P : PresheafOfModules.{u} (structureSheaf U).obj} (α : M ⟶ N) (β : N ⟶ P) :
    lowerShriekPresheafMap f (α ≫ β) = lowerShriekPresheafMap f α ≫ lowerShriekPresheafMap f β :=
  by
    ext1 V
    simp only [PresheafOfModules.id_app, PresheafOfModules.comp_app]
    apply Sigma.hom_ext
    intro φ
    dsimp [lowerShriekPresheafMap]
    simp only [PresheafOfModules.comp_app, Limits.Sigma.ι_desc,
      Limits.Sigma.ι_desc_assoc, Category.assoc]

/-- Presheaf-level extension by zero along an étale morphism of algebraic spaces. -/
def lowerShriekPresheaf (f : U ⟶ X) [Etale f] :
    PresheafOfModules.{u} (structureSheaf U).obj ⥤
      PresheafOfModules.{u} (structureSheaf X).obj where
  obj := lowerShriekPresheafObject f
  map := lowerShriekPresheafMap f
  map_id := by exact lowerShriekPresheaf_map_id f
  map_comp := by exact lowerShriekPresheaf_map_comp f

/-- Extension of module presheaves preserves monomorphisms: each component is the
coproduct of the original component monomorphisms in a module category. -/
instance lowerShriekPresheaf_preservesMonomorphisms (f : U ⟶ X) [Etale f] :
    (lowerShriekPresheaf f).PreservesMonomorphisms where
  preserves {M N} α hα := by
    letI := hα
    apply PresheafOfModules.mono_of_injective
    intro V
    apply (ModuleCat.mono_iff_injective _).1
    let p : ∀ φ : lowerShriekIndex f V.unop,
        lowerShriekPresheafSummand f M V.unop φ ⟶
          lowerShriekPresheafSummand f N V.unop φ :=
      fun φ ↦ α.app (op (lowerShriekIndexSite f V.unop φ))
    letI hp : ∀ φ, Mono (p φ) := fun φ ↦ by
      dsimp only [p, lowerShriekPresheafSummand]
      exact inferInstanceAs (Mono (α.app (op (lowerShriekIndexSite f V.unop φ))))
    let t : Discrete.functor (lowerShriekPresheafSummand f M V.unop) ⟶
        Discrete.functor (lowerShriekPresheafSummand f N V.unop) :=
      Discrete.natTrans fun φ ↦ p φ.as
    have ht : Mono t := by
      haveI : ∀ φ, Mono (t.app φ) := fun φ ↦ hp φ.as
      exact NatTrans.mono_of_mono_app t
    have hm : Mono (Limits.Sigma.map p) := by
      change Mono ((colim : (Discrete (lowerShriekIndex f V.unop) ⥤
        ModuleCat.{u} ((structureSheaf X).obj.obj V)) ⥤ _).map t)
      letI := ht
      infer_instance
    have he : ((lowerShriekPresheaf f).map α).app V = Limits.Sigma.map p := by
      apply Sigma.hom_ext
      intro φ
      dsimp only [lowerShriekPresheaf, lowerShriekPresheafMap]
      rw [Limits.Sigma.ι_desc]
      exact (Limits.Sigma.ι_map p φ).symm
    rw [he]
    exact hm

section HomEquivalence

-- Local declaration justification (metaprogramming implementation): The exposed Hom
-- equivalence uses concrete private maps while keeping their names out of the public API.
set_option backward.privateInPublic true

/-- The forward map of the presheaf-level lower-shriek Hom equivalence, sending a morphism
out of extension by zero to a morphism into restriction. -/
private def lowerShriekPresheafHomEquivToFun (f : U ⟶ X) [Etale f]
    {M : PresheafOfModules.{u} (structureSheaf U).obj}
    {N : PresheafOfModules.{u} (structureSheaf X).obj}
    (β : (lowerShriekPresheaf f).obj M ⟶ N) :
    M ⟶ (PresheafOfModules.pushforward.{u} (restrictStructureMap f).hom).obj N where
  app T :=
    M.map (op (indexOfSiteIsoHom f T.unop)) ≫
      (ModuleCat.restrictScalarsId'
          ((structureSheaf U).obj.map (op (indexOfSiteIsoHom f T.unop))).hom
          (congrArg RingCat.Hom.hom (structureSheaf_map_indexOfSiteIsoHom f T.unop))).hom.app _ ≫
      Sigma.ι (lowerShriekPresheafSummand f M ((restrictPostcompose f).obj T.unop))
        (indexOfSite f T.unop) ≫
      β.app (op ((restrictPostcompose f).obj T.unop))
  naturality := sorry

/-- The inverse map of the presheaf-level lower-shriek Hom equivalence, sending a morphism
into restriction to a morphism out of extension by zero. -/
private def lowerShriekPresheafHomEquivInvFun (f : U ⟶ X) [Etale f]
    {M : PresheafOfModules.{u} (structureSheaf U).obj}
    {N : PresheafOfModules.{u} (structureSheaf X).obj}
    (α : M ⟶ (PresheafOfModules.pushforward.{u} (restrictStructureMap f).hom).obj N) :
    (lowerShriekPresheaf f).obj M ⟶ N where
  app V :=
    Sigma.desc fun φ : lowerShriekIndex f V.unop ↦
      α.app (op (lowerShriekIndexSite f V.unop φ)) ≫
        N.map (op (lowerShriekIndexToTargetInv f V.unop φ)) ≫
          (ModuleCat.restrictScalarsId'
              ((structureSheaf X).obj.map (op (lowerShriekIndexToTargetInv f V.unop φ))).hom
              (congrArg RingCat.Hom.hom
                (structureSheaf_map_lowerShriekIndexToTargetInv f V.unop φ))).hom.app _
  naturality := sorry

/-- The presheaf adjunction maps recover a morphism out of extension by zero. -/
private theorem lowerShriekPresheafHomEquiv_left_inv (f : U ⟶ X) [Etale f]
    (M : PresheafOfModules.{u} (structureSheaf U).obj)
    (N : PresheafOfModules.{u} (structureSheaf X).obj)
    (β : (lowerShriekPresheaf f).obj M ⟶ N) :
    lowerShriekPresheafHomEquivInvFun f (lowerShriekPresheafHomEquivToFun f β) = β :=
  sorry

/-- The presheaf adjunction maps recover a morphism into restriction. -/
private theorem lowerShriekPresheafHomEquiv_right_inv (f : U ⟶ X) [Etale f]
    (M : PresheafOfModules.{u} (structureSheaf U).obj)
    (N : PresheafOfModules.{u} (structureSheaf X).obj)
    (α : M ⟶ (PresheafOfModules.pushforward.{u} (restrictStructureMap f).hom).obj N) :
    lowerShriekPresheafHomEquivToFun f (lowerShriekPresheafHomEquivInvFun f α) = α :=
  sorry

/-- The Hom equivalence exhibiting presheaf-level extension by zero as left adjoint to
presheaf-level pushforward along the identity-on-sections comparison. -/
def lowerShriekPresheafHomEquiv (f : U ⟶ X) [Etale f]
    (M : PresheafOfModules.{u} (structureSheaf U).obj)
    (N : PresheafOfModules.{u} (structureSheaf X).obj) :
    ((lowerShriekPresheaf f).obj M ⟶ N) ≃
      (M ⟶ (PresheafOfModules.pushforward.{u} (restrictStructureMap f).hom).obj N) where
  toFun := lowerShriekPresheafHomEquivToFun f
  invFun := lowerShriekPresheafHomEquivInvFun f
  left_inv := by exact lowerShriekPresheafHomEquiv_left_inv f M N
  right_inv := by exact lowerShriekPresheafHomEquiv_right_inv f M N

end HomEquivalence

/-- Extension by zero `j_! : Mod(𝒪_U) ⥤ Mod(𝒪_X)` along an étale morphism of algebraic
spaces, obtained by sheafifying the coproduct formula for presheaf-level extension by zero. -/
def lowerShriek (f : U ⟶ X) [Etale f] : U.Modules ⥤ X.Modules :=
  forget (structureSheaf U) ⋙
    lowerShriekPresheaf f ⋙
      PresheafOfModules.sheafification.{u} (R₀ := (structureSheaf X).obj)
        (𝟙 (structureSheaf X).obj)

/-- The inverse sheaf adjunction equivalence commutes with precomposition. -/
private theorem lowerShriekAdjunction_homEquiv_naturality_left_symm
    (f : U ⟶ X) [Etale f] {M' M : U.Modules} {N : X.Modules}
    (α : M' ⟶ M) (β : M ⟶ (restrictFunctor f).obj N) :
    (((PresheafOfModules.sheafificationAdjunction.{u}
        (𝟙 (structureSheaf X).obj)).homEquiv _ _).trans
      ((lowerShriekPresheafHomEquiv f M'.val N.val).trans
        ((fullyFaithfulForget (structureSheaf U)).homEquiv
          (Y := (restrictFunctor f).obj N)).symm)).symm (α ≫ β) =
      (lowerShriek f).map α ≫ (((PresheafOfModules.sheafificationAdjunction.{u}
        (𝟙 (structureSheaf X).obj)).homEquiv _ _).trans
      ((lowerShriekPresheafHomEquiv f M.val N.val).trans
        ((fullyFaithfulForget (structureSheaf U)).homEquiv
          (Y := (restrictFunctor f).obj N)).symm)).symm β :=
  sorry

/-- The sheaf adjunction equivalence commutes with postcomposition. -/
private theorem lowerShriekAdjunction_homEquiv_naturality_right
    (f : U ⟶ X) [Etale f] {M : U.Modules} {N N' : X.Modules}
    (α : (lowerShriek f).obj M ⟶ N) (β : N ⟶ N') :
    (((PresheafOfModules.sheafificationAdjunction.{u}
        (𝟙 (structureSheaf X).obj)).homEquiv _ _).trans
      ((lowerShriekPresheafHomEquiv f M.val N'.val).trans
        ((fullyFaithfulForget (structureSheaf U)).homEquiv
          (Y := (restrictFunctor f).obj N')).symm)) (α ≫ β) =
      (((PresheafOfModules.sheafificationAdjunction.{u}
        (𝟙 (structureSheaf X).obj)).homEquiv _ _).trans
      ((lowerShriekPresheafHomEquiv f M.val N.val).trans
        ((fullyFaithfulForget (structureSheaf U)).homEquiv
          (Y := (restrictFunctor f).obj N)).symm)) α ≫ (restrictFunctor f).map β :=
  sorry

/-- The adjunction `j_! ⊣ j^*` for étale restriction of modules on algebraic spaces, assembled
from the coproduct Hom equivalence, sheafification, and fully faithful forgetful comparison. -/
def lowerShriekAdjunction (f : U ⟶ X) [Etale f] :
    lowerShriek f ⊣ restrictFunctor f :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M N ↦
        ((PresheafOfModules.sheafificationAdjunction.{u}
            (𝟙 (structureSheaf X).obj)).homEquiv _ _).trans
          ((lowerShriekPresheafHomEquiv f M.val N.val).trans
            ((fullyFaithfulForget (structureSheaf U)).homEquiv
              (Y := (restrictFunctor f).obj N)).symm)
      homEquiv_naturality_left_symm := by exact lowerShriekAdjunction_homEquiv_naturality_left_symm f
      homEquiv_naturality_right := by exact lowerShriekAdjunction_homEquiv_naturality_right f }

/-- Lower shriek of modules along an étale morphism is additive. -/
instance lowerShriek_additive (f : U ⟶ X) [Etale f]
    [Abelian U.Modules] [Abelian X.Modules] :
    (lowerShriek f).Additive := by
  letI : (restrictFunctor f).Additive :=
    { map_add := by
        intro M N α β
        ext T x
        rfl }
  exact (lowerShriekAdjunction f).left_adjoint_additive

set_option backward.isDefEq.respectTransparency false in
/-- Lower shriek of modules along an étale morphism preserves finite limits. -/
instance lowerShriek_preservesFiniteLimits (f : U ⟶ X) [Etale f]
    [Abelian U.Modules] [Abelian X.Modules] :
    PreservesFiniteLimits (lowerShriek f) := by
  letI : Abelian U.Modules := U.modulesAbelian
  letI : Abelian X.Modules := X.modulesAbelian
  letI : (lowerShriek f).IsLeftAdjoint := (lowerShriekAdjunction f).isLeftAdjoint
  letI : (lowerShriek f).PreservesMonomorphisms := by
    dsimp only [lowerShriek]
    infer_instance
  letI : (lowerShriek f).PreservesHomology :=
    Functor.preservesHomology_of_preservesMonos_and_cokernels (lowerShriek f)
  exact Functor.preservesFiniteLimits_of_preservesHomology (lowerShriek f)

/-- Lower shriek of modules along an étale morphism preserves finite colimits. -/
instance lowerShriek_preservesFiniteColimits (f : U ⟶ X) [Etale f]
    [Abelian U.Modules] [Abelian X.Modules] :
    PreservesFiniteColimits (lowerShriek f) := by
  letI := (lowerShriekAdjunction f).isLeftAdjoint
  infer_instance

end AlgebraicGeometry.AlgebraicSpace.Modules
