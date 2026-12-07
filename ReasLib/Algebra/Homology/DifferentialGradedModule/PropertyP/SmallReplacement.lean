module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.FromModules
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Shrink
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.UniverseLift

/-! # The specified replacement in the source module universe

Shrink only the algebra carriers, apply the public all-labels replacement there, and
restrict the result back. No resolving object is selected from an existence theorem.
The comparison with the larger public replacement is in the derived category: the
strict all-labels constructions need not be isomorphic as strict modules.
-/
@[expose] public section
noncomputable section
universe u v x
open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace DifferentialGradedModule.PropertyP.SmallReplacement
variable {R : Type u} [CommRing R] (A : CochainDGAlgebra.{u, x} R)
variable [∀ n : ℤ, Small.{v} (A.X n)]

abbrev algebra : CochainDGAlgebra.{u, v} R := CochainDGAlgebra.shrink.{u, x, v} A

/-- Restrict to the specified small algebra, run the public replacement, and restrict back. -/
def replacement : DifferentialGradedModule.{u, v} A ⥤ DifferentialGradedModule.{u, v} A :=
  (CochainDGAlgebra.shrinkDown.{u, x, v} A).restrictFunctor ⋙
    replacementFunctor (algebra A) ⋙
      (CochainDGAlgebra.shrinkUp.{u, x, v} A).restrictFunctor

abbrev obj (M : DifferentialGradedModule.{u, v} A) : DifferentialGradedModule.{u, v} A :=
  (replacement A).obj M

abbrev map {M N : DifferentialGradedModule.{u, v} A} (f : M ⟶ N) :
    obj A M ⟶ obj A N := (replacement A).map f

/-- The complete public cellular filtration remains available over the small scalar algebra. -/
abbrev resolution (M : DifferentialGradedModule.{u, v} A) :=
  Resolution.canonical (algebra A)
    ((CochainDGAlgebra.shrinkDown.{u, x, v} A).restrictModule M)

/-- The very same quotient augmentation, with its original target action restored. -/
def π (M : DifferentialGradedModule.{u, v} A) : obj A M ⟶ M where
  hom := (replacementAugmentation (algebra A)).app
    ((CochainDGAlgebra.shrinkDown.{u, x, v} A).restrictModule M) |>.hom
  comm_d := ((replacementAugmentation (algebra A)).app
    ((CochainDGAlgebra.shrinkDown.{u, x, v} A).restrictModule M)).comm_d
  comm_smul := by
    intro p i z a
    have h := ((replacementAugmentation (algebra A)).app
      ((CochainDGAlgebra.shrinkDown.{u, x, v} A).restrictModule M)).comm_smul
        p i z ((CochainDGAlgebra.shrinkUp.{u, x, v} A).map i a)
    change _ = M.smul p i _
      ((CochainDGAlgebra.shrinkDown.{u, x, v} A).map i
        ((CochainDGAlgebra.shrinkUp.{u, x, v} A).map i a)) at h
    rw [CochainDGAlgebra.shrinkDown_shrinkUp] at h
    exact h

@[reassoc] theorem map_π {M N : DifferentialGradedModule.{u, v} A} (f : M ⟶ N) :
    map A f ≫ π A N = π A M ≫ f := by
  apply DifferentialGradedModule.hom_ext
  intro n z
  exact congrArg (fun g ↦ g.hom n z)
    ((replacementAugmentation (algebra A)).naturality
      ((CochainDGAlgebra.shrinkDown.{u, x, v} A).restrictHom f))

def augmentation : replacement A ⟶ 𝟭 _ where
  app := π A
  naturality _ _ f := map_π A f

/-- Homotopy descent is the composite of actual restriction functors and the public descent. -/
def homotopyReplacement : K R (DifferentialGradedModule.{u, v} A) ⥤
    K R (DifferentialGradedModule.{u, v} A) :=
  (CochainDGAlgebra.shrinkDown.{u, x, v} A).restrictDgFunctor.mapK ⋙
    PropertyP.homotopyReplacement (algebra A) ⋙
      (CochainDGAlgebra.shrinkUp.{u, x, v} A).restrictDgFunctor.mapK

@[simp] theorem homotopyReplacement_obj (M : DifferentialGradedModule.{u, v} A) :
    (homotopyReplacement A).obj ((toK A).obj M) = (toK A).obj (obj A M) := rfl

/-- Descent retains the actual replacement map on every strict representative. -/
@[simp] theorem homotopyReplacement_map_toK
    {M N : DifferentialGradedModule.{u, v} A} (f : M ⟶ N) :
    (homotopyReplacement A).map ((toK A).map f) = (toK A).map (map A f) := by
  change (toK A).map
    ((CochainDGAlgebra.shrinkUp.{u, x, v} A).restrictHom
      ((replacementFunctor (algebra A)).map
        ((CochainDGAlgebra.shrinkDown.{u, x, v} A).restrictHom
          (compHomToHom (homToCompHom f))))) = _
  rw [show compHomToHom (homToCompHom f) = f from (Hom.compEquiv M N).left_inv f]
  rfl

/-- Naturality after homotopy descent, for the specified quotient augmentation. -/
theorem homotopyAugmentation_naturality
    {X Y : K R (DifferentialGradedModule.{u, v} A)} (f : X ⟶ Y) :
    (homotopyReplacement A).map f ≫ (toK A).map (π A Y.obj) =
      (toK A).map (π A X.obj) ≫ f := by
  rcases X with ⟨M⟩
  rcases Y with ⟨N⟩
  refine Quotient.inductionOn f ?_
  intro g
  have hg : (toK A).map (compHomToHom g) = g.toHomotopyClass := by
    change (homToCompHom (compHomToHom g)).toHomotopyClass = _
    rw [show homToCompHom (compHomToHom g) = g from
      (Hom.compEquiv M N).right_inv g]
  have h := congrArg ((toK A).map) (map_π A (compHomToHom g))
  rw [Functor.map_comp, Functor.map_comp, ← homotopyReplacement_map_toK] at h
  exact Eq.mp (congrArg (fun k : (toK A).obj M ⟶ (toK A).obj N ↦
    (homotopyReplacement A).map k ≫ (toK A).map (π A N) =
      (toK A).map (π A M) ≫ k) hg) h

def homotopyAugmentation : homotopyReplacement A ⟶ 𝟭 _ where
  app X := (toK A).map (π A X.obj)
  naturality _ _ f := homotopyAugmentation_naturality A f

/-- Small algebra transport preserves the quasi-isomorphism of the quotient augmentation. -/
theorem π_quasiIso (M : DifferentialGradedModule.{u, v} A) :
    quasiIso A ((toK A).map (π A M)) := by
  intro n
  exact (resolution A M).quasiIso_π n

/-- The specified small replacement resolves the original input in its own universe. -/
theorem derived_π_isIso (M : DifferentialGradedModule.{u, v} A) :
    IsIso ((Derived.Q.{u, v, x} A).map ((toK A).map (π A M))) :=
  Localization.inverts (Derived.Q A) (quasiIso A) _ (π_quasiIso A M)

/-- Localized Hom comparison induced by the same augmentation, without a new resolution.
The inverse uses only the unique inverse of that specified localized augmentation. -/
theorem derived_π_precomp_bijective (M : DifferentialGradedModule.{u, v} A)
    (Z : Derived.Category.{u, v} A) :
    Function.Bijective (fun f : (Derived.fromModules A).obj M ⟶ Z ↦
      (Derived.Q A).map ((toK A).map (π A M)) ≫ f) := by
  let p := (Derived.Q A).map ((toK A).map (π A M))
  have hp : IsIso p := derived_π_isIso A M
  letI := hp
  constructor
  · intro f g h
    exact (cancel_epi p).mp h
  · intro f
    let q := @inv _ _ _ _ p hp
    refine ⟨q ≫ f, ?_⟩
    change p ≫ q ≫ f = f
    have h : p ≫ q = 𝟙 _ := @IsIso.hom_inv_id _ _ _ _ p hp
    rw [← Category.assoc, h, Category.id_comp]

/-- The replacement still inverts weak equivalences after homotopy descent. -/
theorem homotopyReplacement_inverts :
    (Homotopy.acyclic.{u, v} A).trW.IsInvertedBy (homotopyReplacement A) := by
  sorry

/-- The replacement of the shifted augmentation is a fixed homotopy equivalence. -/
theorem shiftedAugmentation_isIso
    (X : K R (DifferentialGradedModule.{u, v} A)) (n : ℤ) :
    IsIso ((homotopyReplacement A).map (((homotopyAugmentation A).app X)⟦n⟧')) := by
  apply homotopyReplacement_inverts A
  rw [← QuasiIso.eq_trW]
  exact (quasiIso A).shift (π_quasiIso A X.obj) n

/-- Compare replacement of a shift with shift of the replacement through the same augmentation.
The only inverse is that of replacement applied to the shifted augmentation. -/
def shiftComparison (X : K R (DifferentialGradedModule.{u, v} A)) (n : ℤ) :
    (homotopyReplacement A).obj (X⟦n⟧) ⟶ ((homotopyReplacement A).obj X)⟦n⟧ := by
  exact (@inv _ _ _ _
    ((homotopyReplacement A).map (((homotopyAugmentation A).app X)⟦n⟧'))
    (shiftedAugmentation_isIso A X n)) ≫
    (homotopyAugmentation A).app (((homotopyReplacement A).obj X)⟦n⟧)

set_option backward.isDefEq.respectTransparency false in
private theorem augmentationShiftComparison_naturality {C : Type*} [Category C]
    (P S : C ⥤ C) (e : P ⟶ 𝟭 C)
    {X Y : C} (f : X ⟶ Y)
    [hX : IsIso (P.map (S.map (e.app X)))]
    [hY : IsIso (P.map (S.map (e.app Y)))] :
    P.map (S.map f) ≫ ((@inv _ _ _ _ (P.map (S.map (e.app Y))) hY) ≫ e.app (S.obj (P.obj Y))) =
      ((@inv _ _ _ _ (P.map (S.map (e.app X))) hX) ≫ e.app (S.obj (P.obj X))) ≫ S.map (P.map f) := by
  have h : P.map (S.map (e.app X)) ≫ P.map (S.map f) =
      P.map (S.map (P.map f)) ≫ P.map (S.map (e.app Y)) := by
    rw [← P.map_comp, ← P.map_comp, ← S.map_comp, ← S.map_comp]
    exact congrArg (fun g ↦ P.map (S.map g)) (e.naturality f).symm
  apply (cancel_epi (P.map (S.map (e.app X)))).mp
  change P.map (S.map (e.app X)) ≫
      (P.map (S.map f) ≫ (@inv _ _ _ _ (P.map (S.map (e.app Y))) hY) ≫ e.app (S.obj (P.obj Y))) =
    P.map (S.map (e.app X)) ≫
      (((@inv _ _ _ _ (P.map (S.map (e.app X))) hX) ≫ e.app (S.obj (P.obj X))) ≫ S.map (P.map f))
  calc
    _ = (P.map (S.map (P.map f)) ≫ P.map (S.map (e.app Y))) ≫
        (@inv _ _ _ _ (P.map (S.map (e.app Y))) hY) ≫ e.app (S.obj (P.obj Y)) := by
      rw [← Category.assoc (P.map (S.map (e.app X))) (P.map (S.map f)), h]
    _ = P.map (S.map (P.map f)) ≫ e.app (S.obj (P.obj Y)) := by
      simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    _ = e.app (S.obj (P.obj X)) ≫ S.map (P.map f) := e.naturality _
    _ = _ := by simp only [Category.assoc, IsIso.hom_inv_id_assoc]

theorem shiftComparison_naturality (n : ℤ)
    {X Y : K R (DifferentialGradedModule.{u, v} A)} (f : X ⟶ Y) :
    (homotopyReplacement A).map (f⟦n⟧') ≫ shiftComparison A Y n =
      shiftComparison A X n ≫ ((homotopyReplacement A).map f)⟦n⟧' := by
  let P := homotopyReplacement A
  let S := shiftFunctor (K R (DifferentialGradedModule.{u, v} A)) n
  exact @augmentationShiftComparison_naturality _ _ P S (homotopyAugmentation A) X Y f
    (shiftedAugmentation_isIso A X n) (shiftedAugmentation_isIso A Y n)

theorem shiftComparison_isIso (X : K R (DifferentialGradedModule.{u, v} A)) (n : ℤ) :
    IsIso (shiftComparison A X n) := by
  sorry

def shiftIso (n : ℤ) :
    shiftFunctor (K R (DifferentialGradedModule.{u, v} A)) n ⋙ homotopyReplacement A ≅
      homotopyReplacement A ⋙ shiftFunctor _ n :=
  NatIso.ofComponents (fun X ↦ @asIso _ _ _ _ (shiftComparison A X n)
    (shiftComparison_isIso A X n)) (fun f ↦ shiftComparison_naturality A n f)

/-- The specified public augmentation in the larger universe becomes invertible. -/
theorem publicAugmentation_isIso (M : DifferentialGradedModule.{u, v} A) :
    IsIso ((Derived.Q.{u, max x v, x} A).map
      ((toK A).map (UniverseLift.π.{u, x, v} A M))) :=
  Localization.inverts (Derived.Q A) (quasiIso A) _ (UniverseLift.π_quasiIso A M)

/-- Compare the two specified models through their augmentations to the lifted input.
Only the inverse of that fixed public augmentation is used (D1). -/
def publicComparison (M : DifferentialGradedModule.{u, v} A) :
    (Derived.Q.{u, max x v, x} A).obj
        ((uliftDgFunctor.{u, v, x, max x v} A).mapK.obj ((toK A).obj (obj A M))) ⟶
      (Derived.Q A).obj ((toK A).obj (UniverseLift.obj A M)) := by
  exact (Derived.Q A).map
      ((uliftDgFunctor.{u, v, x, max x v} A).mapK.map ((toK A).map (π A M))) ≫
    (@inv _ _ _ _ ((Derived.Q A).map ((toK A).map (UniverseLift.π.{u, x, v} A M)))
      (publicAugmentation_isIso A M))

@[reassoc] theorem publicComparison_augmentation (M : DifferentialGradedModule.{u, v} A) :
    publicComparison A M ≫ (Derived.Q A).map ((toK A).map (UniverseLift.π.{u, x, v} A M)) =
      (Derived.Q A).map
        ((uliftDgFunctor.{u, v, x, max x v} A).mapK.map ((toK A).map (π A M))) := by
  unfold publicComparison
  rw [Category.assoc]
  exact (congrArg (fun g ↦
    (Derived.Q A).map
      ((uliftDgFunctor.{u, v, x, max x v} A).mapK.map ((toK A).map (π A M))) ≫ g)
    (@IsIso.inv_hom_id _ _ _ _
      ((Derived.Q.{u, max x v, x} A).map
        ((toK A).map (UniverseLift.π.{u, x, v} A M)))
      (publicAugmentation_isIso A M))).trans (Category.comp_id _)

/-- Both models resolve the same input, so the augmentation-normalized comparison is invertible. -/
theorem publicComparison_isIso (M : DifferentialGradedModule.{u, v} A) :
    IsIso (publicComparison A M) := by
  sorry


end DifferentialGradedModule.PropertyP.SmallReplacement
