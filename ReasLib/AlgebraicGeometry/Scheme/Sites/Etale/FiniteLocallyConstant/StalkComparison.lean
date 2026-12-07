module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteLocallyConstant.FiniteCarrierInverse
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Ring.Shrink
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Finite.UnderlyingModule
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-!
# Specified stalk comparisons for the finite module-sheaf inverse

Representable germs are evaluated at their pointing. The inverse sends a point
to the identity germ. Sheafification and the set-level equivalence then supply
the concrete carrier maps for the module counit and sheaf unit.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.GeometricPoint
open CategoryTheory.Action.ModuleCat
open scoped FintypeCatDiscrete

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.ModuleSheafInverse

variable {X : Scheme.{u}} [ConnectedSpace X] (xbar : GeometricPoint X)

/-- Evaluate a representable germ at its geometric pointing. -/
def representableFiberToPoint (Y : X.Etale) :
    (GeometricPoint.toSmallEtalePoint xbar).presheafFiber.obj (uliftYoneda.{u + 1}.obj Y) ⟶
      ULift.{u + 1} ((GeometricPoint.toSmallEtalePoint xbar).fiber.obj Y) :=
  (GeometricPoint.toSmallEtalePoint xbar).presheafFiberDesc
    (fun U s ↦ TypeCat.ofHom fun f ↦
      ULift.up ((GeometricPoint.toSmallEtalePoint xbar).fiber.map f.down s))
    (by
      intro X Y f s
      exact ConcreteCategory.hom_ext _ _ (fun t ↦ rfl))

/-- The inverse representable-fiber map sends a point to the germ of the identity section. -/
def pointToRepresentableFiber (Y : X.Etale) :
    ULift.{u + 1} ((GeometricPoint.toSmallEtalePoint xbar).fiber.obj Y) ⟶
      (GeometricPoint.toSmallEtalePoint xbar).presheafFiber.obj (uliftYoneda.{u + 1}.obj Y) :=
  TypeCat.ofHom fun s ↦
    (GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber Y s.down
      (uliftYoneda.{u + 1}.obj Y) (ULift.up (𝟙 Y))

/-- Evaluation followed by the identity germ recovers each representable germ. -/
theorem representableFiber_left_inv (Y : X.Etale)
    (s : (GeometricPoint.toSmallEtalePoint xbar).presheafFiber.obj (uliftYoneda.{u + 1}.obj Y)) :
    pointToRepresentableFiber xbar Y (representableFiberToPoint xbar Y s) = s := by
  obtain ⟨U, u, t, rfl⟩ :=
    (GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber_jointly_surjective
      (P := uliftYoneda.{u + 1}.obj Y) s
  have h := (GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber_w
    (P := uliftYoneda.{u + 1}.obj Y) t.down u
  have h' := congrArg (fun q ↦ q (ULift.up (𝟙 Y : Y ⟶ Y))) h
  let φ : ∀ (A : X.Etale),
      (GeometricPoint.toSmallEtalePoint xbar).fiber.obj A →
        ((uliftYoneda.{u + 1}.obj Y).obj (op A) ⟶
          ULift.{u + 1} ((GeometricPoint.toSmallEtalePoint xbar).fiber.obj Y)) :=
    fun A s ↦ TypeCat.ofHom fun f ↦
      ULift.up ((GeometricPoint.toSmallEtalePoint xbar).fiber.map f.down s)
  have hφ : ∀ ⦃A B : X.Etale⦄ (f : A ⟶ B)
      (s : (GeometricPoint.toSmallEtalePoint xbar).fiber.obj A),
      (uliftYoneda.{u + 1}.obj Y).map f.op ≫ φ A s =
        φ B ((GeometricPoint.toSmallEtalePoint xbar).fiber.map f s) := by
    intro A B f s
    exact ConcreteCategory.hom_ext _ _ (fun z ↦ rfl)
  have hd := congrArg (fun q ↦ q t)
    ((GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber_presheafFiberDesc
      (φ := φ) (hφ := hφ) U u)
  have hd' : representableFiberToPoint xbar Y
      ((GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber U u
        (uliftYoneda.{u + 1}.obj Y) t) =
      (φ U u) t := by
    change (ConcreteCategory.hom
      ((GeometricPoint.toSmallEtalePoint xbar).presheafFiberDesc φ hφ))
      ((ConcreteCategory.hom
        ((GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber U u
          (uliftYoneda.{u + 1}.obj Y))) t) = _
    simpa only [CategoryTheory.comp_apply] using hd
  rw [pointToRepresentableFiber, hd']
  simpa [φ] using h'.symm

/-- The identity germ evaluates to its specified point. -/
theorem representableFiber_right_inv (Y : X.Etale)
    (s : ULift.{u + 1} ((GeometricPoint.toSmallEtalePoint xbar).fiber.obj Y)) :
    representableFiberToPoint xbar Y (pointToRepresentableFiber xbar Y s) = s := by
  let φ : ∀ (A : X.Etale),
      (GeometricPoint.toSmallEtalePoint xbar).fiber.obj A →
        ((uliftYoneda.{u + 1}.obj Y).obj (op A) ⟶
          ULift.{u + 1} ((GeometricPoint.toSmallEtalePoint xbar).fiber.obj Y)) :=
    fun A s ↦ TypeCat.ofHom fun f ↦
      ULift.up ((GeometricPoint.toSmallEtalePoint xbar).fiber.map f.down s)
  have hφ : ∀ ⦃A B : X.Etale⦄ (f : A ⟶ B)
      (s : (GeometricPoint.toSmallEtalePoint xbar).fiber.obj A),
      (uliftYoneda.{u + 1}.obj Y).map f.op ≫ φ A s =
        φ B ((GeometricPoint.toSmallEtalePoint xbar).fiber.map f s) := by
    intro A B f s
    exact ConcreteCategory.hom_ext _ _ (fun z ↦ rfl)
  have h := congrArg (fun q ↦ q (ULift.up (𝟙 Y : Y ⟶ Y)))
    ((GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber_presheafFiberDesc
      (φ := φ) (hφ := hφ) Y s.down)
  have h0 : (ConcreteCategory.hom
      ((GeometricPoint.toSmallEtalePoint xbar).presheafFiberDesc φ hφ))
      ((ConcreteCategory.hom
        ((GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber Y s.down
          (uliftYoneda.{u + 1}.obj Y))) (ULift.up (𝟙 Y : Y ⟶ Y))) =
    (φ Y s.down) (ULift.up (𝟙 Y : Y ⟶ Y)) := by
    simpa only [CategoryTheory.comp_apply] using h
  have hr : representableFiberToPoint xbar Y =
      (GeometricPoint.toSmallEtalePoint xbar).presheafFiberDesc φ hφ := by
    rfl
  rw [pointToRepresentableFiber, hr]
  simpa [φ] using h0

/-- The representable stalk comparison with both functions explicitly specified. -/
def representableFiberEquiv (Y : X.Etale) :
    (GeometricPoint.toSmallEtalePoint xbar).presheafFiber.obj (uliftYoneda.{u + 1}.obj Y) ≃
      ULift.{u + 1} ((GeometricPoint.toSmallEtalePoint xbar).fiber.obj Y) where
  toFun := representableFiberToPoint xbar Y
  invFun := pointToRepresentableFiber xbar Y
  left_inv := representableFiber_left_inv xbar Y
  right_inv := representableFiber_right_inv xbar Y

omit [ConnectedSpace X] in
/-- Identity germs are natural in the represented étale object. -/
theorem pointToRepresentableFiber_naturality {Y Z : X.Etale} (f : Y ⟶ Z)
    (s : ULift.{u + 1} ((GeometricPoint.toSmallEtalePoint xbar).fiber.obj Y)) :
    (GeometricPoint.toSmallEtalePoint xbar).presheafFiber.map (uliftYoneda.{u + 1}.map f)
        (pointToRepresentableFiber xbar Y s) =
      pointToRepresentableFiber xbar Z
        (ULift.up ((GeometricPoint.toSmallEtalePoint xbar).fiber.map f s.down)) := by
  change (GeometricPoint.toSmallEtalePoint xbar).presheafFiber.map (uliftYoneda.{u + 1}.map f)
    ((GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber Y s.down
      (uliftYoneda.{u + 1}.obj Y) (ULift.up (𝟙 Y))) = _
  rw [(GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber_naturality_apply]
  have h := (GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber_w
    (P := uliftYoneda.{u + 1}.obj Z) f s.down
  simpa [pointToRepresentableFiber] using
    congrArg (fun q ↦ q (ULift.up (𝟙 Z : Z ⟶ Z))) h

/-- Evaluation of representable germs commutes with postcomposition. -/
theorem representableFiberEquiv_naturality {Y Z : X.Etale} (f : Y ⟶ Z)
    (s : (GeometricPoint.toSmallEtalePoint xbar).presheafFiber.obj (uliftYoneda.{u + 1}.obj Y)) :
    representableFiberEquiv xbar Z
      ((GeometricPoint.toSmallEtalePoint xbar).presheafFiber.map (uliftYoneda.{u + 1}.map f) s) =
      ULift.up ((GeometricPoint.toSmallEtalePoint xbar).fiber.map f
        (representableFiberEquiv xbar Y s).down) := by
  apply (representableFiberEquiv xbar Z).symm.injective
  simp only [Equiv.symm_apply_apply]
  change (GeometricPoint.toSmallEtalePoint xbar).presheafFiber.map
    (uliftYoneda.{u + 1}.map f) s = pointToRepresentableFiber xbar Z _
  rw [← pointToRepresentableFiber_naturality]
  change _ = (GeometricPoint.toSmallEtalePoint xbar).presheafFiber.map
    (uliftYoneda.{u + 1}.map f)
    (pointToRepresentableFiber xbar Y (representableFiberToPoint xbar Y s))
  rw [representableFiber_left_inv]

variable [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (Type (u + 1))]

/-- Sheafification does not alter the representable fiber; the comparison uses its actual unit. -/
def representedSheafFiberEquiv (Y : X.Etale) :
    (GeometricPoint.toSmallEtalePoint xbar).sheafFiber.obj
        (X.smallEtaleTopology.sheafifiedRepresentable Y) ≃
      ULift.{u + 1} ((GeometricPoint.toSmallEtalePoint xbar).fiber.obj Y) :=
  (((GeometricPoint.toSmallEtalePoint xbar).presheafToSheafCompSheafFiberIso
      (Type (u + 1))).app (uliftYoneda.{u + 1}.obj Y)).toEquiv.trans
    (representableFiberEquiv xbar Y)

/-- The canonical actual-stalk/finite-action carrier comparison for a finite set sheaf. -/
def setStalkEquiv
    (F : (Sheaf.finiteLocallyConstant X.smallEtaleTopology).FullSubcategory) :
    (GeometricPoint.toSmallEtalePoint xbar).presheafFiber.obj F.obj.obj ≃
      ULift.{u + 1} (((finiteLocallyConstant_equivalence_finitePi1Sets xbar).functor.obj F).obj.V) :=
  (((GeometricPoint.toSmallEtalePoint xbar).sheafFiber.mapIso
      ((Sheaf.finiteLocallyConstant X.smallEtaleTopology).ι.mapIso
        ((finiteEtaleFiniteLocallyConstantEquivalence (X := X)).counitIso.app F)).symm).toEquiv).trans
    (representedSheafFiberEquiv xbar
      ((FiniteEtale.toEtale X).obj ((finiteEtaleFiniteLocallyConstantEquivalence (X := X)).inverse.obj F)))

/-- Forget a finite-action isomorphism to its actual equivalence of underlying finite sets. -/
def actionIsoEquiv
    {S T : ContAction FintypeCat.{u} (Aut (GeometricPoint.finiteFiber xbar))} (e : S ≅ T) :
    S.obj.V ≃ T.obj.V :=
  (((CategoryTheory.forget₂ (ContAction FintypeCat.{u} (Aut (GeometricPoint.finiteFiber xbar)))
      FintypeCat.{u}) ⋙ FintypeCat.incl).mapIso e).toEquiv

omit [ConnectedSpace X] [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
  [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (Type (u + 1))] in
/-- The action comparison uses the given isomorphism's underlying function. -/
theorem actionIsoEquiv_apply
    {S T : ContAction FintypeCat.{u} (Aut (GeometricPoint.finiteFiber xbar))}
    (e : S ≅ T) (s : S.obj.V) :
    actionIsoEquiv xbar e s = e.hom.hom.hom s := rfl

/-- The unit followed by an inverse image evaluates through the counit. -/
theorem equivalence_map_unit_comp_counit
    {C D : Type*} [Category C] [Category D] (E : C ≌ D)
    (A : C) (B : D) (f : E.functor.obj A ⟶ B) :
    E.functor.map ((E.unitIso.app A).hom ≫ E.inverse.map f) ≫ (E.counitIso.app B).hom = f := by
  exact (E.toAdjunction.eq_unit_comp_map_iff f _).mp rfl

omit [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (Type (u + 1))] in
/-- The sheafified representable fiber comparison is natural. -/
theorem representedSheafFiberEquiv_naturality {Y Z : X.Etale} (f : Y ⟶ Z)
    (s : (GeometricPoint.toSmallEtalePoint xbar).sheafFiber.obj
      (X.smallEtaleTopology.sheafifiedRepresentable Y)) :
    representedSheafFiberEquiv xbar Z
      ((GeometricPoint.toSmallEtalePoint xbar).sheafFiber.map
        (X.smallEtaleTopology.sheafifiedRepresentableFunctor.map f) s) =
      ULift.up ((GeometricPoint.toSmallEtalePoint xbar).fiber.map f
        (representedSheafFiberEquiv xbar Y s).down) := by
  have h := congrArg (fun q ↦ q s)
    (((GeometricPoint.toSmallEtalePoint xbar).presheafToSheafCompSheafFiberIso
      (Type (u + 1))).hom.naturality (uliftYoneda.{u + 1}.map f))
  exact (congrArg (representableFiberEquiv xbar Z) h).trans
    (representableFiberEquiv_naturality xbar f _)

/-- The actual set-stalk comparison is natural in finite locally constant sheaves. -/
theorem setStalkEquiv_naturality
    {F G : (Sheaf.finiteLocallyConstant X.smallEtaleTopology).FullSubcategory}
    (f : F ⟶ G)
    (s : (GeometricPoint.toSmallEtalePoint xbar).presheafFiber.obj F.obj.obj) :
    setStalkEquiv xbar G
      ((GeometricPoint.toSmallEtalePoint xbar).presheafFiber.map f.hom.hom s) =
      ULift.up (((finiteLocallyConstant_equivalence_finitePi1Sets xbar).functor.map f).hom.hom
        (setStalkEquiv xbar F s).down) := by
  let E := finiteEtaleFiniteLocallyConstantEquivalence (X := X)
  let P := (Sheaf.finiteLocallyConstant X.smallEtaleTopology).ι ⋙
    (GeometricPoint.toSmallEtalePoint xbar).sheafFiber
  have h := congrArg (fun q ↦ q s)
    ((Functor.whiskerRight E.counitIso.inv P).naturality f)
  exact (congrArg (representedSheafFiberEquiv xbar
    ((FiniteEtale.toEtale X).obj (E.inverse.obj G))) h).trans
    (representedSheafFiberEquiv_naturality xbar
      ((FiniteEtale.toEtale X).map (E.inverse.map f)) _)

omit [ConnectedSpace X] [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
  [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (Type (u + 1))] in
/-- Naturality of an equivalence counit on underlying finite-action elements. -/
theorem action_counit_apply_naturality
    {C : Type*} [Category C]
    (E : C ≌ ContAction FintypeCat.{u} (Aut (GeometricPoint.finiteFiber xbar)))
    {S T : ContAction FintypeCat.{u} (Aut (GeometricPoint.finiteFiber xbar))}
    (f : S ⟶ T) (a : (E.functor.obj (E.inverse.obj S)).obj.V) :
    (E.counitIso.app T).hom.hom.hom ((E.functor.map (E.inverse.map f)).hom.hom a) =
      f.hom.hom ((E.counitIso.app S).hom.hom.hom a) := by
  exact congrArg (fun q ↦ q.hom.hom a) (E.counit_naturality f)

/-- The actual set-stalk counit commutes with finite equivariant maps. -/
theorem setStalkCounit_naturality
    {S T : ContAction FintypeCat.{u} (Aut (GeometricPoint.finiteFiber xbar))} (f : S ⟶ T)
    (s : (GeometricPoint.toSmallEtalePoint xbar).presheafFiber.obj (setSheaf xbar S).obj) :
    ((finiteLocallyConstant_equivalence_finitePi1Sets xbar).counitIso.app T).hom.hom.hom
      (setStalkEquiv xbar _
        ((GeometricPoint.toSmallEtalePoint xbar).presheafFiber.map (setSheafMap xbar f).hom s)).down =
      f.hom.hom (((finiteLocallyConstant_equivalence_finitePi1Sets xbar).counitIso.app S).hom.hom.hom
        (setStalkEquiv xbar _ s).down) := by
  let E := finiteLocallyConstant_equivalence_finitePi1Sets xbar
  have hs := setStalkEquiv_naturality xbar (E.inverse.map f) s
  have h := congrArg
    (fun (z : ULift.{u + 1} ((E.functor.obj (E.inverse.obj T)).obj.V)) ↦
      (E.counitIso.app T).hom.hom.hom z.down) hs
  exact h.trans (action_counit_apply_naturality xbar E f
    (setStalkEquiv xbar (E.inverse.obj S) s).down)

variable (Λ : Type v) [Ring Λ] [Small.{u + 1} Λ]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]

/-- Forgetting modules preserves the smaller filtered colimits used by the site point. -/
instance forgetModule_preservesPointColimits :
    PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget (ModuleCat.{u + 1} Λ)) := by
  let T := Shrink.{u + 1} Λ
  let e : T ≃+* Λ := Shrink.ringEquiv Λ
  let F : ModuleCat.{u + 1} Λ ⥤ ModuleCat.{u + 1} T :=
    ModuleCat.restrictScalars e.toRingHom
  let E : ModuleCat.{u + 1} Λ ≌ ModuleCat.{u + 1} T :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv e
  letI : F.IsEquivalence := E.isEquivalence_functor
  letI : PreservesFilteredColimits (CategoryTheory.forget (ModuleCat.{u + 1} T)) :=
    ModuleCat.FilteredColimits.forget_preservesFilteredColimits
  letI : PreservesFilteredColimitsOfSize.{u, u}
      (CategoryTheory.forget (ModuleCat.{u + 1} T)) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
  letI : PreservesFilteredColimitsOfSize.{u, u} F :=
    { preserves_filtered_colimits := fun J _ _ ↦
        E.toAdjunction.leftAdjoint_preservesColimits.preservesColimitsOfShape }
  letI : PreservesFilteredColimitsOfSize.{u, u}
      (F ⋙ CategoryTheory.forget (ModuleCat.{u + 1} T)) :=
    Limits.comp_preservesFilteredColimits F (CategoryTheory.forget (ModuleCat.{u + 1} T))
  exact inferInstanceAs (PreservesFilteredColimitsOfSize.{u, u}
    (F ⋙ CategoryTheory.forget (ModuleCat.{u + 1} T)))

/-- The actual module fiber has the same carrier as the fiber of its underlying presheaf. -/
def moduleFiberForgetEquiv (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (StalkRepresentation.stalk Λ xbar).obj F ≃
      (GeometricPoint.toSmallEtalePoint xbar).presheafFiber.obj
        (F.obj ⋙ CategoryTheory.forget (ModuleCat.{u + 1} Λ)) :=
  (((GeometricPoint.toSmallEtalePoint xbar).presheafFiberCompIso
    (CategoryTheory.forget (ModuleCat.{u + 1} Λ))).app F.obj).symm.toEquiv

omit [ConnectedSpace X] [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
  [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (Type (u + 1))]
  [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
  [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)] in
/-- Forgetting the module fiber commutes with actual sheaf morphisms. -/
theorem moduleFiberForgetEquiv_naturality
    {F G : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)} (f : F ⟶ G)
    (s : (StalkRepresentation.stalk Λ xbar).obj F) :
    moduleFiberForgetEquiv xbar Λ G ((StalkRepresentation.stalk Λ xbar).map f s) =
      (GeometricPoint.toSmallEtalePoint xbar).presheafFiber.map
        (Functor.whiskerRight f.hom (CategoryTheory.forget (ModuleCat.{u + 1} Λ)))
        (moduleFiberForgetEquiv xbar Λ F s) := by
  exact congrArg (fun q ↦ q s)
    (((GeometricPoint.toSmallEtalePoint xbar).presheafFiberCompIso
      (CategoryTheory.forget (ModuleCat.{u + 1} Λ))).inv.naturality f.hom)

omit [ConnectedSpace X] [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
  [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (Type (u + 1))]
  [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
  [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)] in
/-- Forgetting a module germ gives its underlying set germ. -/
theorem moduleFiberForgetEquiv_toPresheafFiber
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))
    (U : X.Etale) (p : (GeometricPoint.toSmallEtalePoint xbar).fiber.obj U)
    (s : F.obj.obj (op U)) :
    moduleFiberForgetEquiv xbar Λ F
      ((GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber U p F.obj s) =
      (GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber U p
        (F.obj ⋙ CategoryTheory.forget (ModuleCat.{u + 1} Λ)) s := by
  let e := (GeometricPoint.toSmallEtalePoint xbar).presheafFiberCompIso
    (CategoryTheory.forget (ModuleCat.{u + 1} Λ))
  change ((e.app F.obj).toEquiv).symm _ = _
  apply (e.app F.obj).toEquiv.symm_apply_eq.mpr
  exact (congrArg (fun q ↦ q s)
    ((GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber_presheafFiberCompIso_hom_app
      (CategoryTheory.forget (ModuleCat.{u + 1} Λ)) U p F.obj)).symm

/-- The counit carrier map combines actual stalk comparison and the specified set counit. -/
def counitEquiv
    (M : (finiteTypeDiscreteModule Λ (Aut (GeometricPoint.finiteFiber xbar))).FullSubcategory) [Finite M.obj.obj.V] :
    (StalkRepresentation.stalk Λ xbar).obj (sheaf Λ xbar M) ≃ M.obj.obj.V :=
  (moduleFiberForgetEquiv xbar Λ (sheaf Λ xbar M)).trans
    ((setStalkEquiv xbar
      ((finiteLocallyConstant_equivalence_finitePi1Sets xbar).inverse.obj (moduleSet Λ xbar M))).trans
      (Equiv.ulift.trans ((actionIsoEquiv xbar (underlyingSetCounit Λ xbar M)).trans
        (carrierEquiv Λ xbar M).symm)))

omit [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
  [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)] in
/-- The counit acts by the specified set counit on the underlying germ. -/
theorem counitEquiv_apply
    (M : (finiteTypeDiscreteModule Λ (Aut (GeometricPoint.finiteFiber xbar))).FullSubcategory)
    [Finite M.obj.obj.V] (s : (StalkRepresentation.stalk Λ xbar).obj (sheaf Λ xbar M)) :
    counitEquiv xbar Λ M s = (carrierEquiv Λ xbar M).symm
      ((underlyingSetCounit Λ xbar M).hom.hom.hom
        (setStalkEquiv xbar _ (moduleFiberForgetEquiv xbar Λ (sheaf Λ xbar M) s)).down) := by
  change (carrierEquiv Λ xbar M).symm
    (actionIsoEquiv xbar (underlyingSetCounit Λ xbar M)
      (setStalkEquiv xbar _ (moduleFiberForgetEquiv xbar Λ (sheaf Λ xbar M) s)).down) = _
  rw [actionIsoEquiv_apply]

/-- The prescribed counit carrier function is natural in coefficient maps. -/
theorem counitEquiv_naturality
    {M N : (finiteTypeDiscreteModule Λ (Aut (GeometricPoint.finiteFiber xbar))).FullSubcategory}
    [Finite M.obj.obj.V] [Finite N.obj.obj.V] (f : M ⟶ N)
    (s : (StalkRepresentation.stalk Λ xbar).obj (sheaf Λ xbar M)) :
    counitEquiv xbar Λ N ((StalkRepresentation.stalk Λ xbar).map (sheafMap Λ xbar f) s) =
      f.hom.hom.hom (counitEquiv xbar Λ M s) := by
  have hm := moduleFiberForgetEquiv_naturality xbar Λ (sheafMap Λ xbar f) s
  change moduleFiberForgetEquiv xbar Λ (sheaf Λ xbar N)
    ((StalkRepresentation.stalk Λ xbar).map (sheafMap Λ xbar f) s) =
    (GeometricPoint.toSmallEtalePoint xbar).presheafFiber.map
      (setSheafMap xbar (moduleSetMap Λ xbar f)).hom
      (moduleFiberForgetEquiv xbar Λ (sheaf Λ xbar M) s) at hm
  have hc := setStalkCounit_naturality xbar (moduleSetMap Λ xbar f)
    (moduleFiberForgetEquiv xbar Λ (sheaf Λ xbar M) s)
  rw [counitEquiv_apply]
  rw [hm]
  exact (congrArg (carrierEquiv Λ xbar N).symm hc).trans
    ((carrierEquiv Λ xbar N).symm_apply_apply _)

/-- The specified stalk counit preserves the transported addition. -/
theorem counitEquiv_add
    (M : (finiteTypeDiscreteModule Λ (Aut (GeometricPoint.finiteFiber xbar))).FullSubcategory)
    [Finite M.obj.obj.V] (s t : (StalkRepresentation.stalk Λ xbar).obj (sheaf Λ xbar M)) :
    counitEquiv xbar Λ M (s + t) = counitEquiv xbar Λ M s + counitEquiv xbar Λ M t := by
  obtain ⟨U, p, s', t', hs, ht⟩ :=
    (GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber_jointly_surjective₂
      (P := (sheaf Λ xbar M).obj) s t
  rw [← hs, ← ht]
  erw [← map_add
    ((GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber U p (sheaf Λ xbar M).obj).hom s' t']
  let C (S : ContAction FintypeCat.{u} (Aut (GeometricPoint.finiteFiber xbar)))
      (z : (GeometricPoint.toSmallEtalePoint xbar).presheafFiber.obj (setSheaf xbar S).obj) :
      S.obj.V :=
    ((finiteLocallyConstant_equivalence_finitePi1Sets xbar).counitIso.app S).hom.hom.hom
      (setStalkEquiv xbar _ z).down
  let r := (pairSectionsEquiv Λ xbar M (op U)).symm (s', t')
  let z := C (pairSet Λ xbar M)
    ((GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber U p
      (setSheaf xbar (pairSet Λ xbar M)).obj r)
  have hr₁ : ((setSheafMap xbar (pairFst Λ xbar M)).hom.app (op U)) r = s' :=
    congrArg Prod.fst ((pairSectionsEquiv Λ xbar M (op U)).apply_symm_apply (s', t'))
  have hr₂ : ((setSheafMap xbar (pairSnd Λ xbar M)).hom.app (op U)) r = t' :=
    congrArg Prod.snd ((pairSectionsEquiv Λ xbar M (op U)).apply_symm_apply (s', t'))
  have h₁ := setStalkCounit_naturality xbar (pairFst Λ xbar M)
    ((GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber U p
      (setSheaf xbar (pairSet Λ xbar M)).obj r)
  have h₂ := setStalkCounit_naturality xbar (pairSnd Λ xbar M)
    ((GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber U p
      (setSheaf xbar (pairSet Λ xbar M)).obj r)
  rw [(GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber_naturality_apply, hr₁] at h₁
  rw [(GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber_naturality_apply, hr₂] at h₂
  change C (moduleSet Λ xbar M)
    ((GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber U p
      (setSheaf xbar (moduleSet Λ xbar M)).obj s') = z.1 at h₁
  change C (moduleSet Λ xbar M)
    ((GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber U p
      (setSheaf xbar (moduleSet Λ xbar M)).obj t') = z.2 at h₂
  have ha := setStalkCounit_naturality xbar (addMap Λ xbar M)
    ((GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber U p
      (setSheaf xbar (pairSet Λ xbar M)).obj r)
  rw [(GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber_naturality_apply] at ha
  change C (moduleSet Λ xbar M)
    ((GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber U p
      (setSheaf xbar (moduleSet Λ xbar M)).obj (s' + t')) =
    carrierEquiv Λ xbar M ((carrierEquiv Λ xbar M).symm z.1 +
      (carrierEquiv Λ xbar M).symm z.2) at ha
  rw [← h₁, ← h₂] at ha
  have h' := congrArg (carrierEquiv Λ xbar M).symm ha
  rw [counitEquiv_apply, counitEquiv_apply, counitEquiv_apply,
    moduleFiberForgetEquiv_toPresheafFiber, moduleFiberForgetEquiv_toPresheafFiber,
    moduleFiberForgetEquiv_toPresheafFiber]
  exact h'.trans ((carrierEquiv Λ xbar M).symm_apply_apply _)

/-- The specified stalk counit preserves the transported scalar action. -/
theorem counitEquiv_smul
    (M : (finiteTypeDiscreteModule Λ (Aut (GeometricPoint.finiteFiber xbar))).FullSubcategory)
    [Finite M.obj.obj.V] (a : Λ) (s : (StalkRepresentation.stalk Λ xbar).obj (sheaf Λ xbar M)) :
    counitEquiv xbar Λ M (a • s) = a • counitEquiv xbar Λ M s := by
  obtain ⟨U, p, t, rfl⟩ :=
    (GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber_jointly_surjective
      (P := (sheaf Λ xbar M).obj) s
  have hg : (GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber U p (sheaf Λ xbar M).obj
      (a • t) = a •
        (GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber U p (sheaf Λ xbar M).obj t :=
    map_smul ((GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber U p
      (sheaf Λ xbar M).obj).hom a t
  erw [← hg]
  rw [counitEquiv_apply, counitEquiv_apply,
    moduleFiberForgetEquiv_toPresheafFiber, moduleFiberForgetEquiv_toPresheafFiber]
  have h := setStalkCounit_naturality xbar (smulMap Λ xbar M a)
    ((GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber U p
      (setSheaf xbar (moduleSet Λ xbar M)).obj t)
  rw [(GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber_naturality_apply] at h
  exact (congrArg (carrierEquiv Λ xbar M).symm h).trans
    ((carrierEquiv Λ xbar M).symm_apply_apply _)

/-- The actual module-stalk counit, with inverse supplied by the explicit carrier equivalence. -/
def counitLinearEquiv
    (M : (finiteTypeDiscreteModule Λ (Aut (GeometricPoint.finiteFiber xbar))).FullSubcategory) [Finite M.obj.obj.V] :
    (StalkRepresentation.stalk Λ xbar).obj (sheaf Λ xbar M) ≃ₗ[Λ] M.obj.obj.V where
  __ := counitEquiv xbar Λ M
  map_add' := counitEquiv_add xbar Λ M
  map_smul' := counitEquiv_smul xbar Λ M

end AlgebraicGeometry.Scheme.ModuleSheafInverse
namespace AlgebraicGeometry.Scheme.ModuleSheafInverse
variable {X : Scheme.{u}} [ConnectedSpace X] (xbar : GeometricPoint X)
variable (Λ : Type (u + 1)) [Ring Λ] [Finite Λ]
variable [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (Type (u + 1))]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]
/-- The specified linear counit commutes with the published stalk-monodromy action. -/
theorem counit_equivariant
    (M : (finiteTypeDiscreteModule Λ (Aut (GeometricPoint.finiteFiber xbar))).FullSubcategory)
    (σ : Aut (GeometricPoint.finiteFiber xbar)) :
    ((finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar).obj
      ((finiteFunctor Λ xbar).obj M)).obj.obj.ρ σ ≫ (counitLinearEquiv xbar Λ M).toModuleIso.hom =
      (counitLinearEquiv xbar Λ M).toModuleIso.hom ≫ M.obj.obj.ρ σ := sorry

/-- The equivariant counit uses the actual linear stalk map and its specified inverse. -/
def counitApp
    (M : (finiteTypeDiscreteModule Λ (Aut (GeometricPoint.finiteFiber xbar))).FullSubcategory) :
    (finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar).obj
      ((finiteFunctor Λ xbar).obj M) ≅ M :=
  ObjectProperty.isoMk _ (ObjectProperty.isoMk _
    (Action.mkIso (counitLinearEquiv xbar Λ M).toModuleIso (counit_equivariant xbar Λ M)))

/-- Naturality of the prescribed equivariant stalk counit in coefficient morphisms. -/
theorem counitApp_naturality
    {M N : (finiteTypeDiscreteModule Λ (Aut (GeometricPoint.finiteFiber xbar))).FullSubcategory}
    (f : M ⟶ N) :
    (finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar).map
        ((finiteFunctor Λ xbar).map f) ≫ (counitApp xbar Λ N).hom =
      (counitApp xbar Λ M).hom ≫ f := by
  apply ObjectProperty.hom_ext
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact counitEquiv_naturality xbar Λ f s

/-- The module-representation counit as a natural isomorphism. -/
def counitIso :
    finiteFunctor Λ xbar ⋙ finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar ≅ 𝟭 _ :=
  NatIso.ofComponents (fun M ↦ counitApp xbar Λ M) (fun f ↦ counitApp_naturality xbar Λ f)

end AlgebraicGeometry.Scheme.ModuleSheafInverse
namespace AlgebraicGeometry.Scheme.ModuleSheafInverse
variable {X : Scheme.{u}} [ConnectedSpace X] (xbar : GeometricPoint X)
variable (Λ : Type (u + 1)) [Ring Λ] [Finite Λ]
variable [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (Type (u + 1))]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} Λ)]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u + 1} Λ)]
/-- The underlying set sheaf of a module sheaf, retaining the exact presheaf maps. -/
def underlyingSheaf (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    Sheaf X.smallEtaleTopology (Type (u + 1)) :=
  ⟨F.obj ⋙ CategoryTheory.forget (ModuleCat.{u + 1} Λ),
    (Presheaf.isSheaf_iff_isSheaf_forget X.smallEtaleTopology F.obj
      (CategoryTheory.forget (ModuleCat.{u + 1} Λ))).mp F.property⟩

/-- Finite coefficients make the underlying sheaf of a finite-type local system finite. -/
theorem underlyingSheaf_finite
    (F : (Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).FullSubcategory) :
    Sheaf.IsFiniteLocallyConstant (underlyingSheaf Λ F.obj) := by
  letI : Sheaf.IsFiniteTypeLocallyConstantModule F.obj := F.property
  exact Sheaf.IsFiniteTypeLocallyConstantModule.underlying_isFiniteLocallyConstant F.obj

/-- The actual finite underlying set sheaf used by the set-level unit. -/
def underlyingFiniteSheaf
    (F : (Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).FullSubcategory) :
    (Sheaf.finiteLocallyConstant X.smallEtaleTopology).FullSubcategory :=
  ⟨underlyingSheaf Λ F.obj, underlyingSheaf_finite Λ F⟩

/-- The set-level fiber and the small carrier of the published module stalk have a specified equivalence. -/
def forwardCarrierEquiv
    (F : (Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).FullSubcategory) :
    ((finiteLocallyConstant_equivalence_finitePi1Sets xbar).functor.obj
      (underlyingFiniteSheaf Λ F)).obj.V ≃
      Carrier Λ xbar ((finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar).obj F) :=
  (Equiv.ulift.symm.trans (setStalkEquiv xbar (underlyingFiniteSheaf Λ F)).symm).trans
    ((moduleFiberForgetEquiv xbar Λ F.obj).symm.trans
      (carrierEquiv Λ xbar ((finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar).obj F)))

/-- The forward carrier comparison reverses the two actual stalk comparisons. -/
theorem forwardCarrierEquiv_apply
    (F : (Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).FullSubcategory)
    (s : ((finiteLocallyConstant_equivalence_finitePi1Sets xbar).functor.obj
      (underlyingFiniteSheaf Λ F)).obj.V) :
    forwardCarrierEquiv xbar Λ F s =
      carrierEquiv Λ xbar ((finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar).obj F)
        ((moduleFiberForgetEquiv xbar Λ F.obj).symm
          ((setStalkEquiv xbar (underlyingFiniteSheaf Λ F)).symm (ULift.up s))) := rfl

/-- The forward carrier comparison commutes with coefficient sheaf maps. -/
theorem forwardCarrierEquiv_naturality
    {F G : (Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).FullSubcategory}
    (f : F ⟶ G)
    (s : ((finiteLocallyConstant_equivalence_finitePi1Sets xbar).functor.obj
      (underlyingFiniteSheaf Λ F)).obj.V) :
    forwardCarrierEquiv xbar Λ G
      (((finiteLocallyConstant_equivalence_finitePi1Sets xbar).functor.map
        ((forgetFiniteTypeLocallyConstantModule Λ).map f)).hom.hom s) =
      (moduleSetMap Λ xbar
        ((finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar).map f)).hom.hom
        (forwardCarrierEquiv xbar Λ F s) := by
  let t := (moduleFiberForgetEquiv xbar Λ F.obj).symm
    ((setStalkEquiv xbar (underlyingFiniteSheaf Λ F)).symm (ULift.up s))
  have ht : setStalkEquiv xbar (underlyingFiniteSheaf Λ F)
      (moduleFiberForgetEquiv xbar Λ F.obj t) = ULift.up s := by
    simp [t]
  have h := setStalkEquiv_naturality xbar
    ((forgetFiniteTypeLocallyConstantModule Λ).map f)
    (moduleFiberForgetEquiv xbar Λ F.obj t)
  erw [← moduleFiberForgetEquiv_naturality xbar Λ f.hom t, ht] at h
  let cF := carrierEquiv Λ xbar ((finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar).obj F)
  let cG := carrierEquiv Λ xbar ((finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar).obj G)
  have h' := congrArg
    (fun q ↦ cG ((moduleFiberForgetEquiv xbar Λ G.obj).symm
      ((setStalkEquiv xbar (underlyingFiniteSheaf Λ G)).symm q))) h
  have hh : cG ((StalkRepresentation.stalk Λ xbar).map f.hom t) =
      forwardCarrierEquiv xbar Λ G
        (((finiteLocallyConstant_equivalence_finitePi1Sets xbar).functor.map
          ((forgetFiniteTypeLocallyConstantModule Λ).map f)).hom.hom s) := by
    change cG ((moduleFiberForgetEquiv xbar Λ G.obj).symm
      ((setStalkEquiv xbar (underlyingFiniteSheaf Λ G)).symm
        (setStalkEquiv xbar (underlyingFiniteSheaf Λ G)
          (moduleFiberForgetEquiv xbar Λ G.obj
            ((StalkRepresentation.stalk Λ xbar).map f.hom t))))) = _ at h'
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h'
    exact h'
  change _ = cG ((StalkRepresentation.stalk Λ xbar).map f.hom (cF.symm (cF t)))
  rw [Equiv.symm_apply_apply]
  exact hh.symm

/-- A finite-set isomorphism with its forward and inverse functions explicitly supplied. -/
def finiteSetIso {A B : FintypeCat.{u}} (e : A ≃ B) : A ≅ B where
  hom := FintypeCat.homMk e
  inv := FintypeCat.homMk e.symm
  hom_inv_id := by
    apply FintypeCat.hom_ext
    intro a
    exact e.symm_apply_apply a
  inv_hom_id := by
    apply FintypeCat.hom_ext
    intro b
    exact e.apply_symm_apply b

/-- The finite-set/stalk comparison is equivariant for the natural fiber actions. -/
theorem forwardCarrierEquiv_equivariant
    (F : (Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).FullSubcategory)
    (σ : Aut (GeometricPoint.finiteFiber xbar)) :
    ((finiteLocallyConstant_equivalence_finitePi1Sets xbar).functor.obj
      (underlyingFiniteSheaf Λ F)).obj.ρ σ ≫
        (finiteSetIso (forwardCarrierEquiv xbar Λ F)).hom =
      (finiteSetIso (forwardCarrierEquiv xbar Λ F)).hom ≫
        (moduleSet Λ xbar
          ((finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar).obj F)).obj.ρ σ := sorry

/-- The specified equivariant comparison between the set forward functor and the published module forward functor. -/
def forwardSetIso
    (F : (Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).FullSubcategory) :
    (finiteLocallyConstant_equivalence_finitePi1Sets xbar).functor.obj
      (underlyingFiniteSheaf Λ F) ≅
        moduleSet Λ xbar ((finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar).obj F) :=
  ObjectProperty.isoMk _
    (Action.mkIso (finiteSetIso (forwardCarrierEquiv xbar Λ F))
      (forwardCarrierEquiv_equivariant xbar Λ F))

/-- The equivariant forward comparison is natural in module sheaf morphisms. -/
theorem forwardSetIso_naturality
    {F G : (Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).FullSubcategory}
    (f : F ⟶ G) :
    (finiteLocallyConstant_equivalence_finitePi1Sets xbar).functor.map
        ((forgetFiniteTypeLocallyConstantModule Λ).map f) ≫ (forwardSetIso xbar Λ G).hom =
      (forwardSetIso xbar Λ F).hom ≫ moduleSetMap Λ xbar
        ((finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar).map f) := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  apply FintypeCat.hom_ext
  intro s
  exact forwardCarrierEquiv_naturality xbar Λ f s

/-- The underlying sheaf unit is the set-level unit followed by the transported stalk comparison. -/
def unitSetIso
    (F : (Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).FullSubcategory) :
    underlyingSheaf Λ F.obj ≅
      setSheaf xbar (moduleSet Λ xbar
        ((finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar).obj F)) :=
  (Sheaf.finiteLocallyConstant X.smallEtaleTopology).ι.mapIso
    ((finiteLocallyConstant_equivalence_finitePi1Sets xbar).unitIso.app
        (underlyingFiniteSheaf Λ F) ≪≫
      (finiteLocallyConstant_equivalence_finitePi1Sets xbar).inverse.mapIso (forwardSetIso xbar Λ F))

/-- The prescribed underlying sheaf unit is natural in module sheaf morphisms. -/
theorem unitSetIso_naturality
    {F G : (Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).FullSubcategory}
    (f : F ⟶ G) :
    (sheafCompose X.smallEtaleTopology (CategoryTheory.forget (ModuleCat.{u + 1} Λ))).map f.hom ≫
        (unitSetIso xbar Λ G).hom =
      (unitSetIso xbar Λ F).hom ≫ setSheafMap xbar
        (moduleSetMap Λ xbar
          ((finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar).map f)) := by
  let E := finiteLocallyConstant_equivalence_finitePi1Sets xbar
  have hn := E.unitIso.hom.naturality ((forgetFiniteTypeLocallyConstantModule Λ).map f)
  have hf := congrArg E.inverse.map (forwardSetIso_naturality xbar Λ f)
  simp only [Functor.map_comp] at hf
  change E.inverse.map (E.functor.map ((forgetFiniteTypeLocallyConstantModule Λ).map f)) ≫
      E.inverse.map (forwardSetIso xbar Λ G).hom =
    E.inverse.map ((forwardSetIso xbar Λ F).hom ≫ moduleSetMap Λ xbar
      ((finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar).map f)) at hf
  erw [Functor.map_comp] at hf
  change (forgetFiniteTypeLocallyConstantModule Λ).map f ≫
      (E.unitIso.app (underlyingFiniteSheaf Λ G)).hom =
    (E.unitIso.app (underlyingFiniteSheaf Λ F)).hom ≫
      E.inverse.map (E.functor.map ((forgetFiniteTypeLocallyConstantModule Λ).map f)) at hn
  have h : (forgetFiniteTypeLocallyConstantModule Λ).map f ≫
      (E.unitIso.app (underlyingFiniteSheaf Λ G)).hom ≫
        E.inverse.map (forwardSetIso xbar Λ G).hom =
      (E.unitIso.app (underlyingFiniteSheaf Λ F)).hom ≫
        E.inverse.map (forwardSetIso xbar Λ F).hom ≫ E.inverse.map
          (moduleSetMap Λ xbar
            ((finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar).map f)) := by
    erw [← Category.assoc, hn, Category.assoc, hf]
    rfl
  exact congrArg (fun q ↦ q.hom) h

/-- The sectionwise carrier equivalence of the actual sheaf unit. -/
def unitSectionEquiv
    (F : (Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).FullSubcategory)
    (U : X.Etaleᵒᵖ) :
    F.obj.obj.obj U ≃
      Sections Λ xbar ((finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar).obj F) U :=
  (((sheafToPresheaf X.smallEtaleTopology (Type (u + 1))).mapIso (unitSetIso xbar Λ F)).app U).toEquiv

/-- The specified sectionwise sheaf unit preserves addition. -/
theorem unitSectionEquiv_add
    (F : (Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).FullSubcategory)
    (U : X.Etaleᵒᵖ) (s t : F.obj.obj.obj U) :
    unitSectionEquiv xbar Λ F U (s + t) =
      unitSectionEquiv xbar Λ F U s + unitSectionEquiv xbar Λ F U t := sorry

/-- The specified sectionwise sheaf unit preserves scalar multiplication. -/
theorem unitSectionEquiv_smul
    (F : (Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).FullSubcategory)
    (U : X.Etaleᵒᵖ) (a : Λ) (s : F.obj.obj.obj U) :
    unitSectionEquiv xbar Λ F U (a • s) = a • unitSectionEquiv xbar Λ F U s := sorry

/-- The actual linear equivalence on sections underlying the sheaf unit. -/
def unitSectionLinearEquiv
    (F : (Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).FullSubcategory)
    (U : X.Etaleᵒᵖ) :
    F.obj.obj.obj U ≃ₗ[Λ]
      Sections Λ xbar ((finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar).obj F) U where
  __ := unitSectionEquiv xbar Λ F U
  map_add' := unitSectionEquiv_add xbar Λ F U
  map_smul' := unitSectionEquiv_smul xbar Λ F U

/-- The prescribed sectionwise unit is natural in restriction maps. -/
theorem unitSection_naturality
    (F : (Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).FullSubcategory)
    {U V : X.Etaleᵒᵖ} (f : U ⟶ V) :
    F.obj.obj.map f ≫ (unitSectionLinearEquiv xbar Λ F V).toModuleIso.hom =
      (unitSectionLinearEquiv xbar Λ F U).toModuleIso.hom ≫
        (sheaf Λ xbar ((finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar).obj F)).obj.map f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact congrArg (fun h ↦ h s) ((unitSetIso xbar Λ F).hom.hom.naturality f)

/-- The actual module-sheaf unit, obtained from the specified linear section equivalences. -/
def unitSheafIso
    (F : (Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).FullSubcategory) :
    F.obj ≅ sheaf Λ xbar ((finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar).obj F) :=
  ObjectProperty.isoMk _
    (NatIso.ofComponents (fun U ↦ (unitSectionLinearEquiv xbar Λ F U).toModuleIso)
      (fun f ↦ unitSection_naturality xbar Λ F f))

/-- The sheaf unit in the finite locally constant module subcategory. -/
def unitApp
    (F : (Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).FullSubcategory) :
    F ≅ (finiteFunctor Λ xbar).obj
      ((finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar).obj F) :=
  ObjectProperty.isoMk _ (unitSheafIso xbar Λ F)

/-- Naturality of the prescribed sheaf unit in module-sheaf morphisms. -/
theorem unitApp_naturality
    {F G : (Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).FullSubcategory}
    (f : F ⟶ G) :
    f ≫ (unitApp xbar Λ G).hom = (unitApp xbar Λ F).hom ≫
      (finiteFunctor Λ xbar).map
        ((finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar).map f) := by
  apply ObjectProperty.hom_ext
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact congrArg (fun q ↦ q.hom.app U s) (unitSetIso_naturality xbar Λ f)

/-- The module-sheaf unit as a natural isomorphism, with the set-level unit as its origin. -/
def unitIso :
    𝟭 _ ≅ finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar ⋙ finiteFunctor Λ xbar :=
  NatIso.ofComponents (fun F ↦ unitApp xbar Λ F) (fun f ↦ unitApp_naturality xbar Λ f)

/-- The forward triangle law for the specified sheaf unit and stalk counit. -/
theorem forward_triangle
    (F : (Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).FullSubcategory) :
    (finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar).map ((unitIso xbar Λ).hom.app F) ≫
      (counitIso xbar Λ).hom.app
        ((finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar).obj F) = 𝟙 _ := by
  let E := finiteLocallyConstant_equivalence_finitePi1Sets xbar
  let M := (finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar).obj F
  let g : underlyingFiniteSheaf Λ F ⟶ E.inverse.obj (moduleSet Λ xbar M) :=
    (E.unitIso.app (underlyingFiniteSheaf Λ F)).hom ≫ E.inverse.map (forwardSetIso xbar Λ F).hom
  have hg : E.functor.map g ≫ (E.counitIso.app (moduleSet Λ xbar M)).hom =
      (forwardSetIso xbar Λ F).hom :=
    equivalence_map_unit_comp_counit E _ _ (forwardSetIso xbar Λ F).hom
  apply ObjectProperty.hom_ext
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  have hm := moduleFiberForgetEquiv_naturality xbar Λ (unitSheafIso xbar Λ F).hom s
  change moduleFiberForgetEquiv xbar Λ (sheaf Λ xbar M)
    ((StalkRepresentation.stalk Λ xbar).map (unitSheafIso xbar Λ F).hom s) =
    (GeometricPoint.toSmallEtalePoint xbar).presheafFiber.map g.hom.hom
      (moduleFiberForgetEquiv xbar Λ F.obj s) at hm
  have hs := setStalkEquiv_naturality xbar g (moduleFiberForgetEquiv xbar Λ F.obj s)
  change counitEquiv xbar Λ M
    ((StalkRepresentation.stalk Λ xbar).map (unitSheafIso xbar Λ F).hom s) = s
  rw [counitEquiv_apply]
  rw [hm, hs]
  change (carrierEquiv Λ xbar M).symm
    ((E.functor.map g ≫ (E.counitIso.app (moduleSet Λ xbar M)).hom).hom.hom
      (setStalkEquiv xbar (underlyingFiniteSheaf Λ F)
        (moduleFiberForgetEquiv xbar Λ F.obj s)).down) = s
  rw [hg]
  change (carrierEquiv Λ xbar M).symm
    (forwardCarrierEquiv xbar Λ F
      (setStalkEquiv xbar (underlyingFiniteSheaf Λ F)
        (moduleFiberForgetEquiv xbar Λ F.obj s)).down) = s
  rw [forwardCarrierEquiv_apply]
  change (carrierEquiv Λ xbar M).symm
    (carrierEquiv Λ xbar M ((moduleFiberForgetEquiv xbar Λ F.obj).symm
      ((setStalkEquiv xbar (underlyingFiniteSheaf Λ F)).symm
        (setStalkEquiv xbar (underlyingFiniteSheaf Λ F)
          (moduleFiberForgetEquiv xbar Λ F.obj s))))) = s
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The concrete finite-module equivalence with the published forward functor unchanged. -/
def equivalence :
    (Sheaf.finiteTypeLocallyConstantModule X.smallEtaleTopology Λ).FullSubcategory ≌
      (finiteTypeDiscreteModule Λ (Aut (GeometricPoint.finiteFiber xbar))).FullSubcategory where
  functor := finiteTypeLocallyConstantModuleToFinitePi1LambdaModules Λ xbar
  inverse := finiteFunctor Λ xbar
  unitIso := unitIso xbar Λ
  counitIso := counitIso xbar Λ
  functor_unitIso_comp := forward_triangle xbar Λ

/-- The second triangle follows from the first for the same prescribed unit and counit. -/
theorem inverse_triangle
    (M : (finiteTypeDiscreteModule Λ (Aut (GeometricPoint.finiteFiber xbar))).FullSubcategory) :
    (unitIso xbar Λ).hom.app ((finiteFunctor Λ xbar).obj M) ≫
      (finiteFunctor Λ xbar).map ((counitIso xbar Λ).hom.app M) = 𝟙 _ :=
  (equivalence xbar Λ).unit_inverse_comp M

end AlgebraicGeometry.Scheme.ModuleSheafInverse
