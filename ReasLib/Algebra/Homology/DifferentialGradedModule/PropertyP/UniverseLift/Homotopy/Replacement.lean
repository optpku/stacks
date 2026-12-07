module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.UniverseLift.Homotopy

/-!
# Independent-universe property-P replacement on homotopy classes

Objects, closed representatives and augmentation components come from the specified strict
replacement. Representative independence is transported from the existing common-universe
replacement through the explicit carrier lift and scalar restriction equivalence. No resolution
or inverse is selected from an existence assertion. The target module universe is `max uA uM`;
no comparison of derived categories across carrier universes is assumed.
-/

@[expose] public section

noncomputable section

universe u uA uM

open CategoryTheory DifferentialGradedCategory

namespace DifferentialGradedModule.PropertyP.UniverseLift

variable {R : Type u} [CommRing R] (A : CochainDGAlgebra.{u, uA} R)

private theorem lift_castLinearMap {X Y Z : ModuleCat.{uM} R} (h : Y = Z)
    (h' : (ModuleCat.uliftFunctor.{max uA uM} R).obj Y =
      (ModuleCat.uliftFunctor.{max uA uM} R).obj Z)
    (f : X →ₗ[R] Y) (x : ULift.{max uA uM} X) :
    ModuleCat.castLinearMap h'
        (((ModuleCat.uliftFunctor.{max uA uM} R).map (ModuleCat.ofHom f)).hom) x =
      ULift.up (ModuleCat.castLinearMap h f x.down) := by
  cases h
  rfl

private theorem uliftCompHom_toHom
    {M N : DifferentialGradedModule.{u, uM} A} (f : CompHom M N) :
    compHomToHom
        ((uliftDgFunctor.{u, uM, uA, max uA uM} A).mapCompHom f) =
      uliftHom.{u, uM, uA, max uA uM} (compHomToHom f) := by
  apply DifferentialGradedModule.hom_ext
  intro n x
  exact lift_castLinearMap (congrArg N.X (add_zero n))
    (congrArg (ulift.{u, uM, uA, max uA uM} N).X (add_zero n)) (f.val.1 n) x

/-- The specified simultaneous lift of a closed representative. -/
abbrev moduleCompHom {M N : DifferentialGradedModule.{u, uM} A} (f : CompHom M N) :
    CompHom (module A M) (module A N) :=
  (algebraDown.{u, uA, uM} A).restrictDgFunctor.mapCompHom
    ((uliftDgFunctor.{u, uM, uA, max uA uM} A).mapCompHom f)

/-- Forgetting the lifted closed presentation gives the existing strict lifted map. -/
@[simp] theorem moduleCompHom_toHom
    {M N : DifferentialGradedModule.{u, uM} A} (f : CompHom M N) :
    compHomToHom (moduleCompHom A f) = moduleHom A (compHomToHom f) := by
  exact congrArg ((algebraDown.{u, uA, uM} A).restrictHom) (uliftCompHom_toHom A f)

/-- Strict replacement maps of homotopic closed representatives have the same class.
This transports the common-universe descent law through `restrictKEquivalence`, without
claiming that the nonadditive strict replacement preserves a chosen homotopy witness. -/
theorem replacement_homotopy_sound {M N : DifferentialGradedModule.{u, uM} A}
    (f g : CompHom M N) (h : DifferentialGradedCategory.Homotopic M N f g) :
    (toK A).map (map A (compHomToHom f)) =
      (toK A).map (map A (compHomToHom g)) := by
  have h' := DgFunctor.map_homotopy
    (F := uliftDgFunctor.{u, uM, uA, max uA uM} A) h
  have h'' := DgFunctor.map_homotopy
    (F := (algebraDown.{u, uA, uM} A).restrictDgFunctor) h'
  have e := DifferentialGradedModule.PropertyP.replacement_homotopy_sound
    (algebra.{u, uA, uM} A) (moduleCompHom A f) (moduleCompHom A g) h''
  have e' := congrArg ((restrictKEquivalence.{u, uA, uM} A).functor.map) e
  change (restrictK A).map _ = (restrictK A).map _ at e'
  rw [restrictK_map_toK, restrictK_map_toK] at e'
  simp only [moduleCompHom_toHom] at e'
  exact e'

/-- Replace a homotopy class by applying the actual strict map to any closed representative. -/
def homotopyReplacement :
    K R (DifferentialGradedModule.{u, uM} A) ⥤
      K R (DifferentialGradedModule.{u, max uA uM} A) where
  obj X := ⟨obj A X.obj⟩
  map {X Y} f := _root_.Quotient.lift
    (fun a : CompHom X.obj Y.obj ↦ (toK A).map (map A (compHomToHom a)))
    (fun a b h ↦ replacement_homotopy_sound A a b h) f
  map_id X := by
    change (toK A).map ((replacement A).map
      ((fromComp A).map (𝟙 (⟨X.obj⟩ : Comp R (DifferentialGradedModule.{u, uM} A))))) = _
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
    rfl
  map_comp {X Y Z} f g := by
    refine Quotient.inductionOn₂ f g ?_
    intro a b
    change (toK A).map ((replacement A).map
        (compHomToHom (CompHom.comp a b))) =
      (toK A).map ((replacement A).map (compHomToHom a)) ≫
        (toK A).map ((replacement A).map (compHomToHom b))
    have hab : compHomToHom (CompHom.comp a b) = compHomToHom a ≫ compHomToHom b :=
      (fromComp A).map_comp (X := ⟨X.obj⟩) (Y := ⟨Y.obj⟩) (Z := ⟨Z.obj⟩) a b
    erw [hab, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]

/-- The resolving object is exactly the existing restricted telescope quotient. -/
@[simp] theorem homotopyReplacement_obj
    (X : K R (DifferentialGradedModule.{u, uM} A)) :
    (homotopyReplacement A).obj X = ⟨obj A X.obj⟩ := rfl

/-- Closed representatives use the existing strict map, with no new choice of a lift. -/
@[simp] theorem homotopyReplacement_map_compHom
    {M N : DifferentialGradedModule.{u, uM} A} (f : CompHom M N) :
    (homotopyReplacement A).map f.toHomotopyClass =
      (toK A).map (map A (compHomToHom f)) := rfl

/-- Ordinary representatives have the same strict-map computation rule. -/
@[simp] theorem homotopyReplacement_map_toK
    {M N : DifferentialGradedModule.{u, uM} A} (f : M ⟶ N) :
    (homotopyReplacement A).map ((toK A).map f) = (toK A).map (map A f) := by
  change (toK A).map (map A (compHomToHom (homToCompHom f))) = _
  exact congrArg (fun g ↦ (toK A).map (map A g)) ((Hom.compEquiv M N).left_inv f)

private theorem toK_compHomToHom
    {B : CochainDGAlgebra.{u, uA} R} {M N : DifferentialGradedModule.{u, uM} B}
    (f : CompHom M N) : (toK B).map (compHomToHom f) = f.toHomotopyClass := by
  exact congrArg CompHom.toHomotopyClass ((Hom.compEquiv M N).right_inv f)

private theorem uliftK_map_compHom
    {M N : DifferentialGradedModule.{u, uM} A} (f : CompHom M N) :
    (uliftDgFunctor.{u, uM, uA, max uA uM} A).mapK.map f.toHomotopyClass =
      (toK A).map (uliftHom.{u, uM, uA, max uA uM} (compHomToHom f)) := by
  calc
    _ = ((uliftDgFunctor.{u, uM, uA, max uA uM} A).mapCompHom f).toHomotopyClass := rfl
    _ = (toK A).map (compHomToHom
        ((uliftDgFunctor.{u, uM, uA, max uA uM} A).mapCompHom f)) :=
      (toK_compHomToHom _).symm
    _ = _ := congrArg ((toK A).map) (uliftCompHom_toHom A f)

set_option maxHeartbeats 1000000 in
/-- The specified replacement map factors through the common-universe homotopy
replacement and the explicit scalar restrictions. -/
private theorem homotopyReplacement_map_factorization
    {X Y : K R (DifferentialGradedModule.{u, uM} A)} (f : X ⟶ Y) :
    (homotopyReplacement A).map f =
      ((uliftDgFunctor.{u, uM, uA, max uA uM} A).mapK ⋙
        restrictDownK.{u, uA, uM} A ⋙
        DifferentialGradedModule.PropertyP.homotopyReplacement (algebra.{u, uA, uM} A) ⋙
        restrictK.{u, uA, uM} A).map f := by
  refine Quotient.inductionOn f ?_
  intro a
  change (toK A).map (map A (compHomToHom a)) =
    (restrictK A).map ((toK (algebra A)).map
      ((replacementFunctor (algebra A)).map (compHomToHom (moduleCompHom A a))))
  rw [restrictK_map_toK, moduleCompHom_toHom]
  rfl

/-- The actual independent-universe replacement is additive on homotopy classes.
The strict relabelling maps are retained; additivity is inherited only after descent. -/
instance homotopyReplacement_additive : (homotopyReplacement.{u, uA, uM} A).Additive where
  map_add := by
    intro X Y f g
    rw [homotopyReplacement_map_factorization, homotopyReplacement_map_factorization,
      homotopyReplacement_map_factorization]
    exact Functor.map_add
      ((uliftDgFunctor.{u, uM, uA, max uA uM} A).mapK ⋙ restrictDownK.{u, uA, uM} A ⋙
        DifferentialGradedModule.PropertyP.homotopyReplacement (algebra.{u, uA, uM} A) ⋙
        restrictK.{u, uA, uM} A)

/-- The same replacement is `R`-linear, with target carrier universe `max uA uM`. -/
instance homotopyReplacement_linear : (homotopyReplacement.{u, uA, uM} A).Linear R where
  map_smul := by
    intro X Y f r
    rw [homotopyReplacement_map_factorization, homotopyReplacement_map_factorization]
    exact Functor.map_smul
      ((uliftDgFunctor.{u, uM, uA, max uA uM} A).mapK ⋙ restrictDownK.{u, uA, uM} A ⋙
        DifferentialGradedModule.PropertyP.homotopyReplacement (algebra.{u, uA, uM} A) ⋙
        restrictK.{u, uA, uM} A) r f

/-- The augmentation is the class of the specified strict augmentation, with target the
carrier-lift functor on the original DGA's homotopy category. -/
def homotopyAugmentation : homotopyReplacement A ⟶
    (uliftDgFunctor.{u, uM, uA, max uA uM} A).mapK where
  app X := (toK A).map (π A X.obj)
  naturality X Y f := by
    refine Quotient.inductionOn f ?_
    intro a
    change (toK A).map (map A (compHomToHom a)) ≫ (toK A).map (π A Y.obj) =
      (toK A).map (π A X.obj) ≫
        (uliftDgFunctor.{u, uM, uA, max uA uM} A).mapK.map a.toHomotopyClass
    erw [uliftK_map_compHom A a, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp]
    exact congrArg ((toK A).map) (map_π A (compHomToHom a))

/-- The augmentation retains the existing telescope-quotient component. -/
@[simp] theorem homotopyAugmentation_app
    (X : K R (DifferentialGradedModule.{u, uM} A)) :
    (homotopyAugmentation A).app X = (toK A).map (π A X.obj) := rfl

/-- The actual augmentation is a quasi-isomorphism in the original DGA universe. -/
theorem homotopyAugmentation_quasiIso
    (X : K R (DifferentialGradedModule.{u, uM} A)) :
    quasiIso A ((homotopyAugmentation A).app X) := by
  rw [homotopyAugmentation_app]
  exact π_quasiIso A X.obj

/-- The image object retains the actual lifted-cell filtration over the original DGA. -/
abbrev homotopyReplacementFiltration
    (X : K R (DifferentialGradedModule.{u, uM} A)) :
    SequentialFiltration ((homotopyReplacement A).obj X).obj (admissibleMonomorphisms A)
      (IsCoproductOfLiftedShifts.{u, uA, uM} A) :=
  restrictedFiltration A X.obj

end DifferentialGradedModule.PropertyP.UniverseLift
