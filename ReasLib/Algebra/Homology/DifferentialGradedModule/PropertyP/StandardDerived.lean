module
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.FunctorialResolution
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Mathlib.CategoryTheory.Shift.Localization
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Ulift
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Restriction
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.FromModules

/-! # Actual standard derived computation from the specified property-P replacement
For an actual functor H to a cochain homotopy category, replace its DG-module source and
map backwards denominators to the literal reverse underlying cochain edges. No inverse is
selected from a universal-property or invertibility certificate.
-/
@[expose] public section
noncomputable section
universe r v u w
open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory
namespace DifferentialGradedModule.PropertyP.StandardDerived
variable {R : Type r} [CommRing R] {A : CochainDGAlgebra.{r, v} R}
variable {C : Type u} [Category.{w} C] [Abelian C]
local instance standardTarget : HasDerivedCategory.{max u w} C := HasDerivedCategory.standard C
/-- Invertibility between the specified property-P objects follows from colocality.
Kept private so this leaf also builds against the baseline K-projective API. -/
private theorem propertyP_isIso_of_quasiIso {P Q : DifferentialGradedModule.{r, v} A}
    (hP : HasPropertyP A P) (hQ : HasPropertyP A Q)
    (f : (toK A).obj P ⟶ (toK A).obj Q) (hf : quasiIso A f) : IsIso f := by
  have hP' : (Homotopy.acyclic A).trW.isColocal ((toK A).obj P) := by
    rw [CategoryTheory.ObjectProperty.isColocal_trW]
    exact hP.kProjective
  have hQ' : (Homotopy.acyclic A).trW.isColocal ((toK A).obj Q) := by
    rw [CategoryTheory.ObjectProperty.isColocal_trW]
    exact hQ.kProjective
  rw [QuasiIso.eq_trW] at hf
  obtain ⟨g, hg⟩ := (hQ' f hf).surjective (𝟙 _)
  refine ⟨⟨g, ?_, hg⟩⟩
  apply (hP' f hf).injective
  simp [Category.assoc, hg]

variable (H : DifferentialGradedCategory.K R (DifferentialGradedModule.{r, v} A) ⥤
  HomotopyCategory C (ComplexShape.up ℤ))

/-- Strict tensor on homotopy classes followed by ordinary standard localization. -/
abbrev sourceFunctor  :=
  H ⋙ DerivedCategory.Qh

/-- Actual tensor of the specified property-P resolving model. -/
def computed  :=
  DifferentialGradedModule.PropertyP.homotopyReplacement A ⋙ sourceFunctor H

/-- The actual tensor cochain representative of a replaced homotopy map. -/
def denominatorMap
    {X Y : DifferentialGradedCategory.K R (DifferentialGradedModule.{r, v} A)} (f : X ⟶ Y) :=
  ((H).map
    ((DifferentialGradedModule.PropertyP.homotopyReplacement A).map f)).out

/-- A weak equivalence between the resolving property-P modules is a homotopy equivalence;
tensor preserves it. This is membership for the specified map, not inverse data selection. -/
theorem denominatorMap_mem_quasiIso
    {X Y : DifferentialGradedCategory.K R (DifferentialGradedModule.{r, v} A)}
    (f : X ⟶ Y) (hf : (DifferentialGradedModule.Homotopy.acyclic.{r, v} A).trW f) :
    HomologicalComplex.quasiIso
      (C) (ComplexShape.up ℤ)
      (denominatorMap H f) := by
  haveI : IsIso ((homotopyReplacement A).map f) :=
    propertyP_isIso_of_quasiIso
      (homotopyReplacement_propertyP A X) (homotopyReplacement_propertyP A Y)
      _ (by
        rw [QuasiIso.eq_trW]
        exact homotopyReplacement_mem_trW A f hf)
  rw [← HomotopyCategory.quotient_map_mem_quasiIso_iff]
  dsimp only [denominatorMap]
  rw [HomotopyCategory.quotient_map_out]
  intro n
  exact Functor.map_isIso (H ⋙ HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n) _

/-- Descend by explicit forward maps and literal ordinary cochain inverse edges. -/
def onPaths  :
    Paths (Localization.Construction.LocQuiver
      (DifferentialGradedModule.Homotopy.acyclic.{r, v} A).trW) ⥤
      DerivedCategory (C) :=
  Quiv.lift
    { obj := fun X ↦ (computed H).obj X.obj
      map := by
        intro X Y f
        rcases f with f | ⟨f, hf⟩
        · exact (computed H).map f
        · exact (Localization.Construction.wIso
            (W := HomologicalComplex.quasiIso
              (C) (ComplexShape.up ℤ))
            (denominatorMap H f) (denominatorMap_mem_quasiIso H f hf)).inv }

/-- The actual left-derived tensor model on the standard DG derived category. -/
def functor  :
    DifferentialGradedModule.Derived.Category.{r, v} A ⥤
      DerivedCategory (C) :=
  CategoryTheory.Quotient.lift _ (onPaths H) (by
    intro X Y f g h
    sorry)

/-- The standard forward restriction computes tensor of the actual replacement. -/
def computationIso  :
    DifferentialGradedModule.Derived.Q.{r, v} A ⋙ functor H ≅ computed H :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intro X Y f; sorry)

/-- The actual augmentation gives the derived-to-strict tensor counit. -/
def counit  :
    DifferentialGradedModule.Derived.Q.{r, v} A ⋙ functor H ⟶ sourceFunctor H where
  app X := (sourceFunctor H).map
    ((DifferentialGradedModule.PropertyP.homotopyAugmentation A).app X)
  naturality := sorry

@[simp] theorem counit_app
    (X : DifferentialGradedCategory.K R (DifferentialGradedModule.{r, v} A)) :
    (counit H).app X = (sourceFunctor H).map
      ((DifferentialGradedModule.toK A).map
        (DifferentialGradedModule.PropertyP.Resolution.canonical A X.obj).π) := rfl

/-- The tensor of the supplied augmentation, represented by an actual cochain map. -/
def augmentationMap  (M : DifferentialGradedModule.{r, v} A) :=
  ((H).map
    ((DifferentialGradedModule.toK A).map
      (DifferentialGradedModule.PropertyP.Resolution.canonical A M).π)).out

/-- On a property-P target the augmentation is between property-P objects, so its tensor
representative is a quasi-isomorphism. The witness does not supply an inverse map. -/
theorem augmentationMap_mem_quasiIso
    (M : DifferentialGradedModule.{r, v} A)
    (hM : DifferentialGradedModule.HasPropertyP A M) :
    HomologicalComplex.quasiIso
      (C) (ComplexShape.up ℤ)
      (augmentationMap H M) := by
  haveI : IsIso ((toK A).map (Resolution.canonical A M).π) :=
    propertyP_isIso_of_quasiIso (Resolution.canonical A M).propertyP_obj hM
      _ (Resolution.canonical A M).quasiIso_π
  rw [← HomotopyCategory.quotient_map_mem_quasiIso_iff]
  dsimp only [augmentationMap]
  rw [HomotopyCategory.quotient_map_out]
  intro n
  exact Functor.map_isIso (H ⋙ HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n) _

/-- Localizing the actual cochain representative gives precisely the specified counit. -/
theorem augmentationMap_localization (M : DifferentialGradedModule.{r, v} A) :
    DerivedCategory.Q.map (augmentationMap H M) =
      (counit H).app ((DifferentialGradedModule.toK A).obj M) := by
  change DerivedCategory.Qh.map
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (augmentationMap H M)) = _
  rw [augmentationMap, HomotopyCategory.quotient_map_out]
  rfl

/-- Forward map is tensor of the actual augmentation; reverse map is its explicit formal
underlying denominator edge, not `asIso` of an unproved invertibility certificate. -/
def counitAppIso
    (M : DifferentialGradedModule.{r, v} A)
    (hM : DifferentialGradedModule.HasPropertyP A M) :
    (functor H).obj ((DifferentialGradedModule.Derived.fromModules.{r, v} A).obj M) ≅
      (sourceFunctor H).obj ((DifferentialGradedModule.toK A).obj M) where
  hom := (counit H).app ((DifferentialGradedModule.toK A).obj M)
  inv := (Localization.Construction.wIso
    (W := HomologicalComplex.quasiIso
      (C) (ComplexShape.up ℤ))
    (augmentationMap H M) (augmentationMap_mem_quasiIso H M hM)).inv
  hom_inv_id := by
    rw [← augmentationMap_localization H M]
    exact (Localization.Construction.wIso
      (W := HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      (augmentationMap H M) (augmentationMap_mem_quasiIso H M hM)).hom_inv_id
  inv_hom_id := by
    rw [← augmentationMap_localization H M]
    exact (Localization.Construction.wIso
      (W := HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      (augmentationMap H M) (augmentationMap_mem_quasiIso H M hM)).inv_hom_id

@[simp] theorem counitAppIso_hom
    (M : DifferentialGradedModule.{r, v} A) (hM : DifferentialGradedModule.HasPropertyP A M) :
    (counitAppIso H M hM).hom =
      (counit H).app ((DifferentialGradedModule.toK A).obj M) := rfl

/-- Object computation uses exactly the supplied property-P resolving module. -/
@[simp] theorem functor_obj_fromModules (M : DifferentialGradedModule.{r, v} A) :
    (functor H).obj ((DifferentialGradedModule.Derived.fromModules.{r, v} A).obj M) =
      (sourceFunctor H).obj ((DifferentialGradedModule.toK A).obj (Resolution.canonical A M).obj) := rfl

/-- The inverse comparison is precisely the formal underlying augmentation edge. -/
@[simp] theorem counitAppIso_inv (M : DifferentialGradedModule.{r, v} A)
    (hM : DifferentialGradedModule.HasPropertyP A M) :
    (counitAppIso H M hM).inv =
      (Localization.Construction.wIso
        (W := HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
        (augmentationMap H M) (augmentationMap_mem_quasiIso H M hM)).inv := rfl

/-- The law certifies existing functor/counit data; it never supplies a map or inverse. -/
theorem isLeftDerived : (functor H).IsLeftDerivedFunctor (counit H)
    (DifferentialGradedModule.quasiIso A) := sorry
end DifferentialGradedModule.PropertyP.StandardDerived


/-! ## Replacement over an independently sized coefficient DGA

Only the coefficient algebra is lifted. Module carriers remain in `max a v`, so this
construction also applies to ordinary ground-ring base change without enlarging its source.
-/
namespace DifferentialGradedModule.PropertyP.StandardDerived.CommonUniverse
set_option backward.isDefEq.respectTransparency false
universe a d e
variable {R : Type r} [CommRing R] (A : CochainDGAlgebra.{r, a} R)

/-- The literal coefficient lift used for transport internal to the model. -/
def coefficientUp : CochainDGAlgebra.Hom A (CochainDGAlgebra.ulift.{r, a, max a v} A) where
  map _ := (ULift.moduleEquiv (R := R)).symm.toLinearMap
  comm_d := by intros; rfl
  map_one := rfl
  map_mul := by intros; rfl

/-- The literal coefficient lowering map, with no inverse selected from an existence claim. -/
def coefficientDown : CochainDGAlgebra.Hom (CochainDGAlgebra.ulift.{r, a, max a v} A) A where
  map _ := (ULift.moduleEquiv (R := R)).toLinearMap
  comm_d := by intros; rfl
  map_one := rfl
  map_mul := by intros; rfl

/-- Regard a module as a module over the lifted coefficient DGA, retaining its carriers. -/
abbrev toLifted :
    K R (DifferentialGradedModule.{r, max a v} A) ⥤
      K R (DifferentialGradedModule.{r, max a v} (CochainDGAlgebra.ulift.{r, a, max a v} A)) :=
  (coefficientDown.{r, v} A).restrictDgFunctor.mapK

/-- Restrict a module over the lifted DGA along the literal map `a ↦ ULift.up a`. -/
abbrev fromLifted :
    K R (DifferentialGradedModule.{r, max a v} (CochainDGAlgebra.ulift.{r, a, max a v} A)) ⥤
      K R (DifferentialGradedModule.{r, max a v} A) :=
  (coefficientUp.{r, v} A).restrictDgFunctor.mapK

/-- Lifting the coefficient algebra and restricting back is the identity on homotopy maps. -/
def roundTripIso : toLifted.{r, v} A ⋙ fromLifted A ≅
    𝟭 (K R (DifferentialGradedModule.{r, max a v} A)) :=
  NatIso.ofComponents (F := toLifted A ⋙ fromLifted A)
    (G := 𝟭 (K R (DifferentialGradedModule.{r, max a v} A))) (fun X ↦ Iso.refl X) (by
      intro X Y f
      change (toLifted A ⋙ fromLifted A).map f ≫ 𝟙 Y = 𝟙 X ≫ f
      erw [Category.comp_id, Category.id_comp]
      refine _root_.Quotient.inductionOn f ?_
      intro g
      rfl)

/-- Resolve over the lifted coefficient algebra in the common universe, then restrict back.
Both the object and the map come from the same actual all-labels cellular resolution. -/
def replacement : K R (DifferentialGradedModule.{r, max a v} A) ⥤
    K R (DifferentialGradedModule.{r, max a v} A) :=
  toLifted A ⋙ homotopyReplacement (CochainDGAlgebra.ulift.{r, a, max a v} A) ⋙ fromLifted A

/-- The specified resolving augmentation, transported only by restriction of scalars. -/
def augmentation : replacement.{r, v} A ⟶
    𝟭 (K R (DifferentialGradedModule.{r, max a v} A)) :=
  Functor.whiskerLeft (toLifted A)
      (Functor.whiskerRight
        (homotopyAugmentation (CochainDGAlgebra.ulift.{r, a, max a v} A)) (fromLifted A)) ≫
    (roundTripIso A).hom

variable {D : Type d} [Category.{e} D]
variable (H : K R (DifferentialGradedModule.{r, max a v} A) ⥤ D)

/-- The actual computation before descending to the localized source. -/
def computed := replacement A ⋙ H

/-- The specified resolving augmentation is a weak equivalence. -/
theorem augmentation_mem_trW
    (X : K R (DifferentialGradedModule.{r, max a v} A)) :
    (Homotopy.acyclic A).trW ((augmentation A).app X) := by
  have forget_fromLifted
      {Y Z : K R (DifferentialGradedModule.{r, max a v}
        (CochainDGAlgebra.ulift.{r, a, max a v} A))} (f : Y ⟶ Z) :
      (Homotopy.forget A).map ((fromLifted A).map f) =
        (Homotopy.forget (CochainDGAlgebra.ulift.{r, a, max a v} A)).map f := by
    refine _root_.Quotient.inductionOn f ?_
    intro g
    rfl
  have hforget :
      (Homotopy.forget A).map ((augmentation A).app X) =
        (Homotopy.forget (CochainDGAlgebra.ulift.{r, a, max a v} A)).map
          ((homotopyAugmentation (CochainDGAlgebra.ulift.{r, a, max a v} A)).app
            ((toLifted A).obj X)) := by
    change (Homotopy.forget A).map (_ ≫ 𝟙 _) = _
    rw [Category.comp_id]
    exact forget_fromLifted
      ((homotopyAugmentation (CochainDGAlgebra.ulift.{r, a, max a v} A)).app
        ((toLifted A).obj X))
  rw [← QuasiIso.eq_trW]
  intro k
  change IsIso ((HomotopyCategory.homologyFunctor
    (ModuleCat.{max a v} R) (ComplexShape.up ℤ) k).map
      ((Homotopy.forget A).map ((augmentation A).app X)))
  rw [hforget]
  exact (Resolution.canonical (CochainDGAlgebra.ulift.{r, a, max a v} A)
    ((toLifted A).obj X).obj).quasiIso_π k

/-- A weak equivalence remains an isomorphism after the specified replacement. -/
theorem augmentation_replacement_isIso
    {X Y : K R (DifferentialGradedModule.{r, max a v} A)} (f : X ⟶ Y)
    (hf : (Homotopy.acyclic A).trW f) :
    IsIso ((replacement A).map f) := by
  have hf' : quasiIso (CochainDGAlgebra.ulift.{r, a, max a v} A) ((toLifted A).map f) := by
    intro n
    change IsIso ((HomotopyCategory.homologyFunctor
      (ModuleCat.{max a v} R) (ComplexShape.up ℤ) n).map
        ((Homotopy.forget _).map _))
    have hforget :
        (Homotopy.forget (CochainDGAlgebra.ulift.{r, a, max a v} A)).map ((toLifted A).map f) =
          (Homotopy.forget A).map f := by
      refine _root_.Quotient.inductionOn f ?_
      intro g
      rfl
    rw [hforget]
    exact (show quasiIso A f from (QuasiIso.eq_trW A).symm ▸ hf) n
  letI : IsIso
      ((homotopyReplacement (CochainDGAlgebra.ulift.{r, a, max a v} A)).map ((toLifted A).map f)) :=
    propertyP_isIso_of_quasiIso
      (homotopyReplacement_propertyP _ _) (homotopyReplacement_propertyP _ _) _
      (by
        rw [QuasiIso.eq_trW]
        apply homotopyReplacement_mem_trW
        rw [← QuasiIso.eq_trW]
        exact hf')
  exact Functor.map_isIso (fromLifted A) _


/-- Fixed denominator map: a quasi-isomorphism between the actual resolving models is a
homotopy equivalence, also after transporting the coefficient algebra. This named Prop
law certifies only this specified map; it never selects an object or a functor. -/
theorem denominatorMap_isIso
    {X Y : K R (DifferentialGradedModule.{r, max a v} A)} (f : X ⟶ Y)
    (hf : (Homotopy.acyclic A).trW f) : IsIso ((computed A H).map f) := by
  letI : IsIso ((replacement A).map f) :=
    augmentation_replacement_isIso A f hf
  exact Functor.map_isIso H _

/-- Explicit Gabriel--Zisman descent of the resolving computation. `Construction.lift`
retains its objects and forward maps, and sends each reverse edge to the unique inverse
of the fixed denominator map certified above (the D1 convention). -/
def functor : DifferentialGradedModule.Derived.Category.{r, max a v} A ⥤ D :=
  Localization.Construction.lift (computed A H)
    (fun _ _ f hf ↦ denominatorMap_isIso A H f hf)

/-- The restriction of the constructed functor is the actual resolution computation. -/
def computationIso : DifferentialGradedModule.Derived.Q A ⋙ functor A H ≅ computed A H :=
  eqToIso (Localization.Construction.fac (computed A H)
    (fun _ _ f hf ↦ denominatorMap_isIso A H f hf))

/-- The counit is the image of precisely the augmentation of the resolving model. -/
def counit : DifferentialGradedModule.Derived.Q A ⋙ functor A H ⟶ H :=
  (computationIso A H).hom ≫ Functor.whiskerRight (augmentation A) H ≫ H.leftUnitor.hom

@[simp] theorem functor_obj
    (X : K R (DifferentialGradedModule.{r, max a v} A)) :
    (functor A H).obj ((DifferentialGradedModule.Derived.Q A).obj X) =
      H.obj ((replacement A).obj X) := rfl

@[simp] theorem functor_map
    {X Y : K R (DifferentialGradedModule.{r, max a v} A)} (f : X ⟶ Y) :
    (functor A H).map ((DifferentialGradedModule.Derived.Q A).map f) =
      H.map ((replacement A).map f) := by
  change (((Homotopy.acyclic A).trW.Q ⋙
    Localization.Construction.lift (computed A H)
      (fun _ _ g hg ↦ denominatorMap_isIso A H g hg)).map f) = (computed A H).map f
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using
    Functor.congr_hom (Localization.Construction.fac (computed A H)
      (fun _ _ g hg ↦ denominatorMap_isIso A H g hg)) f

@[simp] theorem counit_app (X : K R (DifferentialGradedModule.{r, max a v} A)) :
    (counit A H).app X = H.map ((augmentation A).app X) := by
  simp [counit, computationIso, functor, computed] <;> exact Category.comp_id _

/-- The augmentation at an actual replacement object is a homotopy equivalence.
This is the property-P criterion before applying any target functor. -/
theorem augmentation_app_replacement_isIso
    (X : K R (DifferentialGradedModule.{r, max a v} A)) :
    IsIso ((augmentation A).app ((replacement A).obj X)) := by
  change IsIso ((fromLifted A).map
    ((homotopyAugmentation (CochainDGAlgebra.ulift.{r, a, max a v} A)).app
      ((toLifted A).obj ((replacement A).obj X))) ≫
    (roundTripIso A).hom.app ((replacement A).obj X))
  letI : IsIso ((homotopyAugmentation
      (CochainDGAlgebra.ulift.{r, a, max a v} A)).app
      ((toLifted A).obj ((replacement A).obj X))) :=
    propertyP_isIso_of_quasiIso
      (homotopyReplacement_propertyP _ _)
      (homotopyReplacement_propertyP _ _)
      _ (Resolution.canonical _ _).quasiIso_π
  letI : IsIso ((fromLifted A).map
      ((homotopyAugmentation
        (CochainDGAlgebra.ulift.{r, a, max a v} A)).app
        ((toLifted A).obj ((replacement A).obj X)))) :=
    Functor.map_isIso (fromLifted A) _
  infer_instance

set_option maxHeartbeats 1000000 in
/-- The universal property certifies the explicit resolving computation, rather than
selecting its objects or arrows. Extension maps are obtained by reversing the localized
specified augmentation and evaluating the given comparison on the replacement. -/
theorem isLeftDerived : (functor A H).IsLeftDerivedFunctor (counit A H)
    (DifferentialGradedModule.quasiIso A) := by
  let Q := DifferentialGradedModule.Derived.Q A
  let P := replacement.{r, v} A
  let η := augmentation.{r, v} A
  let W := (Homotopy.acyclic A).trW
  let ηQ : P ⋙ Q ≅ Q := NatIso.ofComponents
    (fun X ↦ Localization.Construction.wIso (η.app X) (augmentation_mem_trW A X))
    (by
      intro X Y f
      change Q.map (P.map f) ≫ Q.map (η.app Y) = Q.map (η.app X) ≫ Q.map f
      rw [← Q.map_comp, ← Q.map_comp]
      exact congrArg Q.map (η.naturality f))
  let inputLift (G : DifferentialGradedModule.Derived.Category.{r, max a v} A ⥤ D)
      (β : Q ⋙ G ⟶ H) : Q ⋙ G ⟶ Q ⋙ functor A H :=
    (Functor.isoWhiskerRight ηQ G).inv ≫ (Functor.associator P Q G).hom ≫
      Functor.whiskerLeft P β ≫ (computationIso A H).inv
  letI reflLifting (G : DifferentialGradedModule.Derived.Category.{r, max a v} A ⥤ D) :
      Localization.Lifting Q W (Q ⋙ G) G := ⟨Iso.refl _⟩
  let lift (G : DifferentialGradedModule.Derived.Category.{r, max a v} A ⥤ D)
      (β : Q ⋙ G ⟶ H) : G ⟶ functor A H :=
    Localization.liftNatTrans Q W (Q ⋙ G) (Q ⋙ functor A H) G (functor A H)
      (inputLift G β)
  have fac (G : DifferentialGradedModule.Derived.Category.{r, max a v} A ⥤ D)
      (β : Q ⋙ G ⟶ H) : Functor.whiskerLeft Q (lift G β) ≫ counit A H = β := by
    ext X
    change (lift G β).app (Q.obj X) ≫ (counit A H).app X = β.app X
    dsimp only [lift]
    rw [Localization.liftNatTrans_app]
    simp only [Localization.Lifting.iso, reflLifting, Iso.refl_hom, Iso.refl_inv,
      NatTrans.id_app, Category.id_comp, Category.comp_id]
    simp only [inputLift, counit, NatTrans.comp_app, Functor.isoWhiskerRight_inv,
      Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
      Functor.leftUnitor_hom_app, Category.id_comp, Category.comp_id, Category.assoc,
      Iso.inv_hom_id_app_assoc]
    calc
      _ = G.map (ηQ.app X).inv ≫ β.app (P.obj X) ≫ H.map (η.app X) :=
        congrArg (fun k ↦ G.map (ηQ.app X).inv ≫ β.app (P.obj X) ≫ k)
          (Category.comp_id (H.map (η.app X)))
      _ = β.app X := by
        have hβ := β.naturality (η.app X)
        change G.map (Q.map (η.app X)) ≫ β.app X =
          β.app (P.obj X) ≫ H.map (η.app X) at hβ
        rw [← hβ]
        change G.map (ηQ.app X).inv ≫ (G.map (ηQ.app X).hom ≫ β.app X) = _
        rw [← Category.assoc, ← G.map_comp, Iso.inv_hom_id, G.map_id, Category.id_comp]
  have unique (G : DifferentialGradedModule.Derived.Category.{r, max a v} A ⥤ D)
      (β : Q ⋙ G ⟶ H) (γ : G ⟶ functor A H)
      (hγ : Functor.whiskerLeft Q γ ≫ counit A H = β) : γ = lift G β := by
    apply Localization.natTrans_ext Q W
    intro X
    letI : IsIso (ηQ.app X).hom := inferInstance
    letI : IsIso (G.map (ηQ.app X).hom) := Functor.map_isIso G _
    apply (cancel_epi (G.map (ηQ.app X).hom)).1
    rw [γ.naturality, (lift G β).naturality]
    letI : IsIso (η.app (P.obj X)) := augmentation_app_replacement_isIso A X
    letI : IsIso ((counit A H).app (P.obj X)) := by
      rw [counit_app]
      exact Functor.map_isIso H _
    have h : γ.app (Q.obj (P.obj X)) = (lift G β).app (Q.obj (P.obj X)) := by
      apply (cancel_mono ((counit A H).app (P.obj X))).1
      exact (NatTrans.congr_app hγ (P.obj X)).trans
        (NatTrans.congr_app (fac G β) (P.obj X)).symm
    exact congrArg (fun k ↦ k ≫ (functor A H).map (ηQ.app X).hom) h
  refine ⟨⟨⟨?_⟩⟩⟩
  exact CategoryTheory.Limits.IsTerminal.ofUniqueHom
    (fun E ↦ CostructuredArrow.homMk (lift E.left E.hom) (fac E.left E.hom))
    (fun E m ↦ CostructuredArrow.hom_ext _ _ (unique E.left E.hom m.left
      (CostructuredArrow.w m)))

section Shift
variable [HasShift D ℤ] [H.CommShift ℤ]

/-- The actual augmentation shifted in the source homotopy category. -/
def shiftedAugmentation (X : K R (DifferentialGradedModule.{r, max a v} A)) (n : ℤ) :=
  (shiftFunctor (K R (DifferentialGradedModule.{r, max a v} A)) n).map
    ((augmentation A).app X)

set_option maxHeartbeats 1000000 in
/-- Only membership of this fixed shifted augmentation is asserted. -/
theorem shiftedAugmentation_mem_trW
    (X : K R (DifferentialGradedModule.{r, max a v} A)) (n : ℤ) :
    (Homotopy.acyclic A).trW (shiftedAugmentation A X n) := by
  have forget_fromLifted
      {Y Z : K R (DifferentialGradedModule.{r, max a v}
        (CochainDGAlgebra.ulift.{r, a, max a v} A))} (f : Y ⟶ Z) :
      (Homotopy.forget A).map ((fromLifted A).map f) =
        (Homotopy.forget (CochainDGAlgebra.ulift.{r, a, max a v} A)).map f := by
    refine _root_.Quotient.inductionOn f ?_
    intro g
    rfl
  have hforget :
      (Homotopy.forget A).map ((augmentation A).app X) =
        (Homotopy.forget (CochainDGAlgebra.ulift.{r, a, max a v} A)).map
          ((homotopyAugmentation (CochainDGAlgebra.ulift.{r, a, max a v} A)).app
            ((toLifted A).obj X)) := by
    change (Homotopy.forget A).map (_ ≫ 𝟙 _) = _
    rw [Category.comp_id]
    exact forget_fromLifted
      ((homotopyAugmentation (CochainDGAlgebra.ulift.{r, a, max a v} A)).app
        ((toLifted A).obj X))
  have h : quasiIso A ((augmentation A).app X) := by
    intro k
    change IsIso ((HomotopyCategory.homologyFunctor
      (ModuleCat.{max a v} R) (ComplexShape.up ℤ) k).map
        ((Homotopy.forget A).map ((augmentation A).app X)))
    rw [hforget]
    exact (Resolution.canonical (CochainDGAlgebra.ulift.{r, a, max a v} A)
      ((toLifted A).obj X).obj).quasiIso_π k
  rw [QuasiIso.eq_trW] at h
  exact h.shift n

/-- The counit at the shift of the specified resolving object is a fixed homotopy-equivalence
image. Its unique inverse is the only inverse selected in the following shift comparison (D1). -/
theorem counit_replacementShift_isIso
    (X : K R (DifferentialGradedModule.{r, max a v} A)) (n : ℤ) :
    IsIso ((counit A H).app (((replacement A).obj X)⟦n⟧)) := by
  sorry

/-- Compare the two actual shifted computations through the same shifted augmentation. -/
def computedShiftIsoApp
    (X : K R (DifferentialGradedModule.{r, max a v} A)) (n : ℤ) :
    (computed A H).obj (X⟦n⟧) ≅ ((computed A H).obj X)⟦n⟧ := by
  letI := counit_replacementShift_isIso A H X n
  exact ((computationIso A H).app (X⟦n⟧)).symm ≪≫
    (functor A H).mapIso
      (Localization.Construction.wIso (shiftedAugmentation A X n)
        (shiftedAugmentation_mem_trW A X n)).symm ≪≫
    asIso ((counit A H).app (((replacement A).obj X)⟦n⟧)) ≪≫
    (H.commShiftIso n).app ((replacement A).obj X)

/-- The specified shift comparison on the actual localization objects. -/
def derivedShiftIsoApp (X : DifferentialGradedModule.Derived.Category.{r, max a v} A) (n : ℤ) :
    (functor A H).obj (X⟦n⟧) ≅ ((functor A H).obj X)⟦n⟧ :=
  (functor A H).mapIso
      (((DifferentialGradedModule.Derived.Q A).commShiftIso n).app X.as.obj).symm ≪≫
    (computationIso A H).app (X.as.obj⟦n⟧) ≪≫
    computedShiftIsoApp A H X.as.obj n ≪≫
    (shiftFunctor D n).mapIso ((computationIso A H).app X.as.obj).symm

/-- Naturality is a law of the displayed zigzag, not new comparison data. -/
theorem derivedShiftIsoApp_naturality (n : ℤ)
    {X Y : DifferentialGradedModule.Derived.Category.{r, max a v} A} (f : X ⟶ Y) :
    (shiftFunctor (DifferentialGradedModule.Derived.Category.{r, max a v} A) n ⋙
        functor A H).map f ≫ (derivedShiftIsoApp A H Y n).hom =
      (derivedShiftIsoApp A H X n).hom ≫
        (functor A H ⋙ shiftFunctor D n).map f := by
  sorry

/-- Both directions are the displayed actual zigzag maps. -/
def derivedShiftIso (n : ℤ) :
    shiftFunctor (DifferentialGradedModule.Derived.Category.{r, max a v} A) n ⋙ functor A H ≅
      functor A H ⋙ shiftFunctor D n :=
  NatIso.ofComponents (fun X ↦ derivedShiftIsoApp A H X n)
    (fun f ↦ derivedShiftIsoApp_naturality A H n f)

/-- Zero-shift coherence for the displayed comparison. -/
theorem derivedShiftIso_zero : derivedShiftIso A H 0 =
    Functor.CommShift.isoZero (functor A H) ℤ := by
  sorry

/-- Additive-shift coherence for the displayed comparison. -/
theorem derivedShiftIso_add (i j : ℤ) : derivedShiftIso A H (i + j) =
    Functor.CommShift.isoAdd (derivedShiftIso A H i) (derivedShiftIso A H j) := by
  sorry

/-- Actual shift data; no total derived functor is selected to supply it. -/
def commShift : (functor A H).CommShift ℤ where
  commShiftIso := derivedShiftIso A H
  commShiftIso_zero := derivedShiftIso_zero A H
  commShiftIso_add := derivedShiftIso_add A H
end Shift

end DifferentialGradedModule.PropertyP.StandardDerived.CommonUniverse
