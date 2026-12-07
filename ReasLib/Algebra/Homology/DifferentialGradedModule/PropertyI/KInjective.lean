module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy.Orthogonal
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyI.Milnor
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyI.Resolution
public import Mathlib.CategoryTheory.Triangulated.Orthogonal

/-!
# Property I modules are K-injective
-/

@[expose] public section

universe u v

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace DifferentialGradedModule.HasPropertyI

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

/-- A right DG module with property I is K-injective in the intrinsic homotopy category. -/
@[stacks 09KS "property-I modules are K-injective"]
theorem kInjective {I : DifferentialGradedModule.{u, v} A} (hI : HasPropertyI A I) :
    Homotopy.kInjective A ((toK A).obj I) := sorry

/-- Lemma 22.21.2 (09KS): every morphism from an acyclic right DG module to a property I
module is zero in the intrinsic homotopy category. -/
@[stacks 09KS]
theorem hom_eq_zero_of_acyclic {N I : DifferentialGradedModule.{u, v} A}
    (hI : HasPropertyI A I) (hN : Homotopy.acyclic A ((toK A).obj N))
    (f : (toK A).obj N ⟶ (toK A).obj I) : f = 0 :=
  (Homotopy.kInjective_iff A ((toK A).obj I)).mp (kInjective hI) f hN

/-- Property-I targets detect equality after precomposition with a quasi-isomorphism. -/
theorem isLocal {I : DifferentialGradedModule.{u, v} A} (hI : HasPropertyI A I) :
    (quasiIso A).isLocal ((toK A).obj I) := by
  rw [QuasiIso.eq_trW A, CategoryTheory.ObjectProperty.isLocal_trW]
  exact kInjective hI

/-- A quasi-isomorphism between property-I modules has a unique inverse in the homotopy
category. This is a property of the specified arrow, not a choice of a comparison map. -/
theorem isIso_of_quasiIso
    {X Y : K R (DifferentialGradedModule.{u, v} A)} (s : X ⟶ Y)
    (hX : HasPropertyI A X.obj) (hY : HasPropertyI A Y.obj)
    (hs : quasiIso A s) : IsIso s := by
  have hx := isLocal hX
  have hy := isLocal hY
  change (quasiIso A).isLocal X at hx
  change (quasiIso A).isLocal Y at hy
  obtain ⟨r, hr⟩ := (hx s hs).surjective (𝟙 X)
  change s ≫ r = 𝟙 X at hr
  have hr' : r ≫ s = 𝟙 Y := by
    apply (hy s hs).injective
    change s ≫ (r ≫ s) = s ≫ 𝟙 Y
    calc
      s ≫ (r ≫ s) = (s ≫ r) ≫ s := (Category.assoc _ _ _).symm
      _ = (𝟙 X) ≫ s := congrArg (fun t : X ⟶ X ↦ t ≫ s) hr
      _ = s ≫ 𝟙 Y := by rw [Category.id_comp, Category.comp_id]
  exact ⟨⟨r, hr, hr'⟩⟩

end DifferentialGradedModule.HasPropertyI

noncomputable section

namespace DifferentialGradedModule.PropertyI.Resolution

variable {R : Type u} [CommRing R] (A : CochainDGAlgebra.{u, v} R)

/-- Recovering a strict map from a closed representative preserves its homotopy class. -/
theorem toK_compHomToHom {M N : DifferentialGradedModule.{u, v} A} (f : CompHom M N) :
    (toK A).map (compHomToHom f) = f.toHomotopyClass := by
  exact congrArg CompHom.toHomotopyClass ((Hom.compEquiv M N).apply_symm_apply f)

/-- The explicit total comparison is independent of the closed representative. Naturality
reduces this to equality after the quasi-isomorphic augmentation into a local target. -/
theorem totalMap_homotopy_sound {M N : DifferentialGradedModule.{u, v} A}
    (f g : CompHom M N) (h : DifferentialGradedCategory.Homotopic M N f g) :
    (toK A).map (totalMap A (compHomToHom f)) =
      (toK A).map (totalMap A (compHomToHom g)) := by
  have hI : HasPropertyI A (total A N) := propertyI_obj A (ofModule A N)
  apply ((HasPropertyI.isLocal hI)
    ((toK A).map (augmentation A M)) (augmentation_quasiIso A M)).injective
  change (toK A).map (augmentation A M) ≫ _ = (toK A).map (augmentation A M) ≫ _
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    augmentation_naturality, augmentation_naturality, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    toK_compHomToHom, toK_compHomToHom,
    CompHom.toHomotopyClass_eq_of_homotopic h]

/-- The actual total-resolution functor on the homotopy category. Its map is quotient descent
of the strict coordinate comparisons; no representative or resolving object is selected. -/
def homotopyResolution : K R (DifferentialGradedModule.{u, v} A) ⥤
    K R (DifferentialGradedModule.{u, v} A) where
  obj X := (toK A).obj (total A X.obj)
  map {X Y} s := Quotient.lift
    (fun f : CompHom X.obj Y.obj ↦ (toK A).map (totalMap A (compHomToHom f)))
    (fun f g h ↦ totalMap_homotopy_sound A f g h) s
  map_id X := by
    change ((fromComp A) ⋙ totalFunctor A ⋙ toK A).map (𝟙 (X.inComp)) = _
    exact CategoryTheory.Functor.map_id ((fromComp A) ⋙ totalFunctor A ⋙ toK A) X.inComp
  map_comp {X Y Z} s t := by
    induction s using Quotient.inductionOn with
    | h s =>
      induction t using Quotient.inductionOn with
      | h t =>
        exact CategoryTheory.Functor.map_comp ((fromComp A) ⋙ totalFunctor A ⋙ toK A)
          (X := X.inComp) (Y := Y.inComp) (Z := Z.inComp) s t

/-- The map on a represented strict arrow is the given total comparison. -/
@[simp] theorem homotopyResolution_map {M N : DifferentialGradedModule.{u, v} A}
    (f : M ⟶ N) :
    (homotopyResolution A).map ((toK A).map f) = (toK A).map (totalMap A f) := by
  change (toK A).map (totalMap A (compHomToHom (homToCompHom f))) = _
  exact congrArg (fun g ↦ (toK A).map (totalMap A g))
    ((Hom.compEquiv M N).symm_apply_apply f)

set_option backward.isDefEq.respectTransparency false in
/-- The actual augmentation descends to the homotopy category. -/
def homotopyAugmentation : 𝟭 (K R (DifferentialGradedModule.{u, v} A)) ⟶
    homotopyResolution A where
  app X := (toK A).map (augmentation A X.obj)
  naturality X Y s := by
    rcases X with ⟨M⟩
    rcases Y with ⟨N⟩
    induction s using Quotient.inductionOn with
    | h s =>
      change s.toHomotopyClass ≫ (toK A).map (augmentation A N) =
        (toK A).map (augmentation A M) ≫ (toK A).map (totalMap A (compHomToHom s))
      have h := congrArg (toK A).map (augmentation_naturality A (compHomToHom s))
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
        toK_compHomToHom] at h
      exact h.symm

/-- Each value retains the explicit total filtration. -/
theorem homotopyResolution_propertyI (X : K R (DifferentialGradedModule.{u, v} A)) :
    HasPropertyI A ((homotopyResolution A).obj X).obj :=
  propertyI_obj A (ofModule A X.obj)

/-- The augmentation of the specified homotopy resolution is a quasi-isomorphism. -/
theorem homotopyAugmentation_quasiIso (X : K R (DifferentialGradedModule.{u, v} A)) :
    quasiIso A ((homotopyAugmentation A).app X) := augmentation_quasiIso A X.obj

/-- Two-out-of-three and the natural augmentation show that resolutions preserve
quasi-isomorphisms. Their property-I endpoints then make these maps invertible already in K. -/
theorem homotopyResolution_inverts : (quasiIso A).IsInvertedBy (homotopyResolution A) := by
  intro X Y s hs
  apply HasPropertyI.isIso_of_quasiIso _ (homotopyResolution_propertyI A X)
    (homotopyResolution_propertyI A Y)
  apply (quasiIso A).of_precomp (W' := quasiIso A)
    ((homotopyAugmentation A).app X) _ (homotopyAugmentation_quasiIso A X)
  rw [← (homotopyAugmentation A).naturality s]
  exact (quasiIso A).comp_mem _ _ hs (homotopyAugmentation_quasiIso A Y)

end DifferentialGradedModule.PropertyI.Resolution
