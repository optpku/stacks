module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.UniverseLift

/-!
# Scalar carrier lifts on the DG homotopy category

The algebra universe and the input-module universe are independent. In their common
universe, restriction along `algebraUp` and `algebraDown` gives inverse functors on
homotopy categories. Their unit and counit are the images of the explicit
identity-component isomorphisms of `restrictEquivalence`; no carrier equality or
choice of an equivalence is used. Restriction leaves each homotopy component unchanged.
-/

@[expose] public section

noncomputable section

universe u uA uM

open CategoryTheory DifferentialGradedCategory

namespace DifferentialGradedModule.PropertyP.UniverseLift

variable {R : Type u} [CommRing R] (A : CochainDGAlgebra.{u, uA} R)

/-- Restriction along the specified raising map on the actual DG homotopy category. -/
abbrev restrictK :
    K R (DifferentialGradedModule.{u, max uA uM} (algebra.{u, uA, uM} A)) ⥤
      K R (DifferentialGradedModule.{u, max uA uM} A) :=
  (algebraUp.{u, uA, uM} A).restrictDgFunctor.mapK

/-- The inverse scalar restriction uses the specified lowering map. -/
abbrev restrictDownK :
    K R (DifferentialGradedModule.{u, max uA uM} A) ⥤
      K R (DifferentialGradedModule.{u, max uA uM} (algebra.{u, uA, uM} A)) :=
  (algebraDown.{u, uA, uM} A).restrictDgFunctor.mapK

/-- The concrete degree-minus-one witness is unchanged by restriction along raising. -/
def restrictHomotopy
    {M N : DifferentialGradedModule.{u, max uA uM} (algebra.{u, uA, uM} A)}
    {f g : M ⟶ N} (h : DifferentialGradedModule.Homotopy f g) :
    DifferentialGradedModule.Homotopy ((restrict.{u, uA, uM} A).map f) ((restrict.{u, uA, uM} A).map g) where
  hom := (algebraUp.{u, uA, uM} A).restrictGradedHom h.hom
  condition := congrArg ((algebraUp.{u, uA, uM} A).restrictGradedHom) h.condition

/-- Restriction along lowering also preserves the specified homotopy witness. -/
def restrictDownHomotopy
    {M N : DifferentialGradedModule.{u, max uA uM} A}
    {f g : M ⟶ N} (h : DifferentialGradedModule.Homotopy f g) :
    DifferentialGradedModule.Homotopy
      ((algebraDown.{u, uA, uM} A).restrictHom f)
      ((algebraDown.{u, uA, uM} A).restrictHom g) where
  hom := (algebraDown.{u, uA, uM} A).restrictGradedHom h.hom
  condition := congrArg ((algebraDown.{u, uA, uM} A).restrictGradedHom) h.condition

@[simp] theorem restrictHomotopy_apply
    {M N : DifferentialGradedModule.{u, max uA uM} (algebra.{u, uA, uM} A)}
    {f g : M ⟶ N} (h : DifferentialGradedModule.Homotopy f g) (n : ℤ) (x : M.X n) :
    (restrictHomotopy.{u, uA, uM} A h).hom n x = h.hom n x := rfl

@[simp] theorem restrictDownHomotopy_apply
    {M N : DifferentialGradedModule.{u, max uA uM} A}
    {f g : M ⟶ N} (h : DifferentialGradedModule.Homotopy f g) (n : ℤ) (x : M.X n) :
    (restrictDownHomotopy.{u, uA, uM} A h).hom n x = h.hom n x := rfl

/-- Restriction on `K` is the descent of ordinary restriction on represented maps. -/
@[simp] theorem restrictK_map_toK
    {M N : DifferentialGradedModule.{u, max uA uM} (algebra.{u, uA, uM} A)}
    (f : M ⟶ N) :
    (restrictK.{u, uA, uM} A).map ((toK (algebra.{u, uA, uM} A)).map f) = (toK A).map ((restrict.{u, uA, uM} A).map f) := rfl

/-- The inverse restriction has the same compatibility with represented ordinary maps. -/
@[simp] theorem restrictDownK_map_toK
    {M N : DifferentialGradedModule.{u, max uA uM} A} (f : M ⟶ N) :
    (restrictDownK.{u, uA, uM} A).map ((toK A).map f) =
      (toK (algebra.{u, uA, uM} A)).map ((algebraDown.{u, uA, uM} A).restrictHom f) := rfl

/-- The unit is the image of the ordinary identity-component unit. -/
def restrictKUnitIso :
    𝟭 (K R (DifferentialGradedModule.{u, max uA uM} (algebra.{u, uA, uM} A))) ≅
      restrictK.{u, uA, uM} A ⋙ restrictDownK.{u, uA, uM} A :=
  NatIso.ofComponents
    (fun ⟨M⟩ ↦ (toK (algebra.{u, uA, uM} A)).mapIso ((restrictEquivalence.{u, uA, uM} A).unitIso.app M))
    (by
      rintro ⟨M⟩ ⟨N⟩ f
      change f ≫ 𝟙 _ = 𝟙 _ ≫ (restrictDownK.{u, uA, uM} A).map ((restrictK.{u, uA, uM} A).map f)
      rw [Category.comp_id, Category.id_comp]
      refine Quotient.inductionOn f ?_
      intro g
      rfl)

/-- The counit is the image of the ordinary identity-component counit. -/
def restrictKCounitIso :
    restrictDownK.{u, uA, uM} A ⋙ restrictK.{u, uA, uM} A ≅
      𝟭 (K R (DifferentialGradedModule.{u, max uA uM} A)) :=
  NatIso.ofComponents
    (fun ⟨M⟩ ↦ (toK A).mapIso ((restrictEquivalence.{u, uA, uM} A).counitIso.app M))
    (by
      rintro ⟨M⟩ ⟨N⟩ f
      change (restrictK.{u, uA, uM} A).map ((restrictDownK.{u, uA, uM} A).map f) ≫ 𝟙 _ = 𝟙 _ ≫ f
      rw [Category.comp_id, Category.id_comp]
      refine Quotient.inductionOn f ?_
      intro g
      rfl)

/-- The homotopy scalar equivalence is built from the two specified restrictions and
explicit identity-component unit and counit. -/
def restrictKEquivalence :
    K R (DifferentialGradedModule.{u, max uA uM} (algebra.{u, uA, uM} A)) ≌
      K R (DifferentialGradedModule.{u, max uA uM} A) where
  functor := restrictK.{u, uA, uM} A
  inverse := restrictDownK.{u, uA, uM} A
  unitIso := restrictKUnitIso.{u, uA, uM} A
  counitIso := restrictKCounitIso.{u, uA, uM} A
  functor_unitIso_comp := by
    rintro ⟨M⟩
    change (restrictK.{u, uA, uM} A).map (𝟙 _) ≫ 𝟙 _ = 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]

@[simp] theorem restrictKUnitIso_hom_app
    (M : DifferentialGradedModule.{u, max uA uM} (algebra.{u, uA, uM} A)) :
    (restrictKUnitIso.{u, uA, uM} A).hom.app ⟨M⟩ = 𝟙 ((toK (algebra.{u, uA, uM} A)).obj M) := rfl

@[simp] theorem restrictKUnitIso_inv_app
    (M : DifferentialGradedModule.{u, max uA uM} (algebra.{u, uA, uM} A)) :
    (restrictKUnitIso.{u, uA, uM} A).inv.app ⟨M⟩ = 𝟙 ((toK (algebra.{u, uA, uM} A)).obj M) := rfl

@[simp] theorem restrictKCounitIso_hom_app
    (M : DifferentialGradedModule.{u, max uA uM} A) :
    (restrictKCounitIso.{u, uA, uM} A).hom.app ⟨M⟩ = 𝟙 ((toK A).obj M) := rfl

@[simp] theorem restrictKCounitIso_inv_app
    (M : DifferentialGradedModule.{u, max uA uM} A) :
    (restrictKCounitIso.{u, uA, uM} A).inv.app ⟨M⟩ = 𝟙 ((toK A).obj M) := rfl

end DifferentialGradedModule.PropertyP.UniverseLift
