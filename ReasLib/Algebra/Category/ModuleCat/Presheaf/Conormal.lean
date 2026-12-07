module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.Tactic.CrossRefAttribute

/-!
# Kernel-cotangent module presheaves

A morphism of presheaves of commutative rings determines the presheaf whose value is the
cotangent module `ker(f) / ker(f) ^ 2`. This file owns that construction independently of any
topology, sheafification, or chosen presentation.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe c v w

namespace PresheafOfModules.KernelCotangent

variable {C : Type c} [Category.{v} C]
variable {R S : Cᵒᵖ ⥤ CommRingCat.{w}}

/-- The objectwise kernel ideal of a morphism of commutative-ring presheaves. -/
abbrev ideal (f : R ⟶ S) (U : Cᵒᵖ) : Ideal (R.obj U) :=
  RingHom.ker ((f.app U).hom)

/-- The objectwise kernel-cotangent module `ker(f_U) / ker(f_U) ^ 2`. -/
abbrev obj (f : R ⟶ S) (U : Cᵒᵖ) : ModuleCat (R.obj U) :=
  ModuleCat.of (R.obj U) (ideal f U).Cotangent

/-- Restriction along a presheaf morphism sends the source kernel ideal into the pullback of the
target kernel ideal. -/
theorem ideal_le_comap (f : R ⟶ S) {U V : Cᵒᵖ} (i : U ⟶ V) :
    ideal f U ≤ (ideal f V).comap ((R.map i).hom) := by
  intro x hx
  change f.app V (R.map i x) = 0
  exact (CategoryTheory.congr_fun (f.naturality i) x).trans
    ((congrArg (S.map i) hx).trans ((S.map i).hom.map_zero))

/-- The restriction morphism on objectwise kernel-cotangent modules. -/
abbrev map (f : R ⟶ S) {U V : Cᵒᵖ} (i : U ⟶ V) :
    obj f U ⟶
      (ModuleCat.restrictScalars ((R.map i).hom)).obj (obj f V) :=
  ConcreteCategory.ofHom (C := ModuleCat (R.obj U))
    (@Ideal.mapCotangent
      (R.obj U) _ (R.obj U) (R.obj V) _ _
      (Algebra.id (R.obj U)) ((R.map i).hom.toAlgebra)
      (ideal f U) (ideal f V)
      (@Algebra.ofId (R.obj U) (R.obj V) _ _ ((R.map i).hom.toAlgebra))
      (ideal_le_comap f i))

/-- Restriction sends a kernel-cotangent generator to the generator represented by its image. -/
theorem map_toCotangent (f : R ⟶ S) {U V : Cᵒᵖ} (i : U ⟶ V)
    (x : ideal f U) :
    map f i ((ideal f U).toCotangent x) =
      (ideal f V).toCotangent ⟨(R.map i).hom x, ideal_le_comap f i x.2⟩ := rfl

/-- Identity restriction acts trivially on an objectwise kernel-cotangent module. -/
theorem map_id (f : R ⟶ S) (U : Cᵒᵖ) :
    map f (𝟙 U) =
      (ModuleCat.restrictScalarsId'
        ((R.map (𝟙 U)).hom) (congrArg CommRingCat.Hom.hom (R.map_id U))).inv.app _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨z, rfl⟩ := (ideal f U).toCotangent_surjective z
  rw [map_toCotangent]
  change (ideal f U).toCotangent _ = (ideal f U).toCotangent z
  congr 1
  apply Subtype.ext
  exact ConcreteCategory.congr_hom (R.map_id U) z

/-- Kernel-cotangent restriction morphisms compose functorially. -/
theorem map_comp (f : R ⟶ S) {U V W : Cᵒᵖ} (i : U ⟶ V) (j : V ⟶ W) :
    map f (i ≫ j) =
      map f i ≫ (ModuleCat.restrictScalars ((R.map i).hom)).map (map f j) ≫
        (ModuleCat.restrictScalarsComp'
          ((R.map i).hom) ((R.map j).hom) ((R.map (i ≫ j)).hom)
          (congrArg CommRingCat.Hom.hom (R.map_comp i j))).inv.app _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨z, rfl⟩ := (ideal f U).toCotangent_surjective z
  change map f (i ≫ j) ((ideal f U).toCotangent z) =
    map f j (map f i ((ideal f U).toCotangent z))
  rw [map_toCotangent, map_toCotangent, map_toCotangent]
  congr 1
  apply Subtype.ext
  exact ConcreteCategory.congr_hom (R.map_comp i j) z

/-- The presheaf of kernel-cotangent modules attached to a morphism of commutative-ring
presheaves. -/
@[stacks 08TF "kernel-cotangent presheaf", stacks 08TS "kernel-cotangent presheaf"]
def presheaf (f : R ⟶ S) :
    PresheafOfModules (R ⋙ forget₂ CommRingCat RingCat.{w}) where
  obj := obj f
  map := map f
  map_id := map_id f
  map_comp := map_comp f

/-- The kernel ideal acts trivially on its conormal module. This is the reason
extension of scalars along a quotient can preserve this particular module. -/
theorem smul_eq_zero_of_mem (f : R ⟶ S) (U : Cᵒᵖ)
    {r : R.obj U} (hr : r ∈ ideal f U) (x : obj f U) : r • x = 0 :=
  Ideal.Cotangent.smul_eq_zero_of_mem hr x

section Square

variable {R' S' : Cᵒᵖ ⥤ CommRingCat.{w}}
variable {f : R ⟶ S} {g : R' ⟶ S'} {a : R ⟶ R'} {b : S ⟶ S'}

/-- A commuting square carries kernel elements to kernel elements. -/
theorem square_le_comap (sq : CommSq a f g b) (U : Cᵒᵖ) :
    ideal f U ≤ (ideal g U).comap (a.app U).hom := by
  intro x hx
  change g.app U (a.app U x) = 0
  have h := congrArg (fun k : R ⟶ S' => k.app U x) sq.w
  exact h.trans ((congrArg (b.app U) hx).trans (map_zero _))

/-- The canonical map on conormal sections induced by a commuting square. -/
def mapOfSquareApp (sq : CommSq a f g b) (U : Cᵒᵖ) :
    obj f U ⟶ (ModuleCat.restrictScalars (a.app U).hom).obj (obj g U) :=
  ConcreteCategory.ofHom (C := ModuleCat (R.obj U)) <|
    @Ideal.mapCotangent (R.obj U) _ (R.obj U) (R'.obj U) _ _
      (Algebra.id _) (a.app U).hom.toAlgebra (ideal f U) (ideal g U)
      (@Algebra.ofId _ _ _ _ (a.app U).hom.toAlgebra) (square_le_comap sq U)

@[simp]
theorem mapOfSquareApp_toCotangent (sq : CommSq a f g b) (U : Cᵒᵖ)
    (x : ideal f U) :
    mapOfSquareApp sq U ((ideal f U).toCotangent x) =
      (ideal g U).toCotangent ⟨a.app U x, square_le_comap sq U x.2⟩ := rfl

/-- Naturality follows by checking the quotient generators. -/
theorem mapOfSquareApp_naturality (sq : CommSq a f g b) {U V : Cᵒᵖ}
    (i : U ⟶ V) :
    (presheaf f).map i ≫ (ModuleCat.restrictScalars (R.map i).hom).map
        (mapOfSquareApp sq V) =
      mapOfSquareApp sq U ≫
        ((PresheafOfModules.restrictScalars
          (Functor.whiskerRight a (forget₂ CommRingCat RingCat))).obj (presheaf g)).map i := by
  ext x
  obtain ⟨x, rfl⟩ := (ideal f U).toCotangent_surjective x
  change (ideal g V).toCotangent _ = (ideal g V).toCotangent _
  congr 1
  apply Subtype.ext
  exact CategoryTheory.congr_fun (a.naturality i) x.val

/-- The natural conormal map, with scalars restricted along the left vertical map. -/
def mapOfSquare (sq : CommSq a f g b) :
    presheaf f ⟶
      (PresheafOfModules.restrictScalars
        (Functor.whiskerRight a (forget₂ CommRingCat RingCat))).obj (presheaf g) where
  app := mapOfSquareApp sq
  naturality := mapOfSquareApp_naturality sq

/-- A locally bijective source-ring map and a locally injective target-ring map
induce a locally injective conormal map. -/
theorem mapOfSquare_isLocallyInjective (J : GrothendieckTopology C)
    (sq : CommSq a f g b)
    [Presheaf.IsLocallyInjective J a] [Presheaf.IsLocallySurjective J a]
    [Presheaf.IsLocallyInjective J b] :
    Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf _).map (mapOfSquare sq)) := by sorry

/-- A locally surjective source-ring map and a locally injective target-ring map
induce a locally surjective conormal map. -/
theorem mapOfSquare_isLocallySurjective (J : GrothendieckTopology C)
    (sq : CommSq a f g b)
    [Presheaf.IsLocallySurjective J a]
    [Presheaf.IsLocallyInjective J b] :
    Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf _).map (mapOfSquare sq)) := by sorry

end Square

end PresheafOfModules.KernelCotangent
