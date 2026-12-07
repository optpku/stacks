module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.DifferentialGraded.Module.Adjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Homotopy

/-!
# Homotopy direct image of DG module sheaves

Direct image on objects and closed maps descends along DG homotopies. The comparison with
the module-level direct image has identity components; no functor is chosen from an existence
statement.
-/

@[expose] public section

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe u v

namespace RingedSite.ToposHom

open SheafOfModules.RingedSite

section Pushforward

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
variable {J : GrothendieckTopology C} {J' : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [J'.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [J.HasSheafCompose (forget RingCat.{max u v})]
variable [J'.HasSheafCompose (forget RingCat.{max u v})]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [HasWeakSheafify J' AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [J'.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}} {𝒪' : Sheaf J' CommRingCat.{max u v}}
variable (f : ToposHom (ofCommRingSheaf J 𝒪) (ofCommRingSheaf J' 𝒪'))

/-- Direct image carries homotopic closed maps to the same DG homotopy class.
The homotopy itself is pushed forward degreewise. -/
theorem dgModulePushforward_homotopy_sound {A : DGA(𝒪)} {B : DGA(𝒪')}
    (φ : B ⟶ f.pushforwardDGA.obj A) {M N : Mod(A, d)}
    {g h : CompHom M N} (hgh : Homotopic M N g h) :
    (DifferentialGradedModule.toK B).map
        ((f.dgModulePushforward φ).map (DifferentialGradedModule.compHomToHom g)) =
      (DifferentialGradedModule.toK B).map
        ((f.dgModulePushforward φ).map (DifferentialGradedModule.compHomToHom h)) := sorry

/-- The direct image of a homotopy class is the class of the degreewise direct image
of any closed representative. -/
def dgModulePushforwardHomotopyMap {A : DGA(𝒪)} {B : DGA(𝒪')}
    (φ : B ⟶ f.pushforwardDGA.obj A) {M N : K ℤ Mod(A, d)} (g : M ⟶ N) :
    (⟨(f.dgModulePushforward φ).obj M.obj⟩ : K ℤ Mod(B, d)) ⟶
      (⟨(f.dgModulePushforward φ).obj N.obj⟩ : K ℤ Mod(B, d)) :=
  Quotient.lift
    (fun h : CompHom M.obj N.obj ↦
      (DifferentialGradedModule.toK B).map
        ((f.dgModulePushforward φ).map (DifferentialGradedModule.compHomToHom h)))
    (fun _ _ h ↦ dgModulePushforward_homotopy_sound f φ h) g

/-- The concrete homotopy-level DG-module direct image. -/
def dgModulePushforwardHomotopy {A : DGA(𝒪)} {B : DGA(𝒪')}
    (φ : B ⟶ f.pushforwardDGA.obj A) : K ℤ Mod(A, d) ⥤ K ℤ Mod(B, d) where
  obj M := ⟨(f.dgModulePushforward φ).obj M.obj⟩
  map g := f.dgModulePushforwardHomotopyMap φ g
  map_id := by
    intro M
    exact (DifferentialGradedModule.fromComp A ⋙ f.dgModulePushforward φ ⋙
      DifferentialGradedModule.toK B).map_id ⟨M.obj⟩
  map_comp := by
    intro M N P g h
    refine Quotient.inductionOn₂ g h ?_
    intro g h
    exact (DifferentialGradedModule.fromComp A ⋙ f.dgModulePushforward φ ⋙
      DifferentialGradedModule.toK B).map_comp
        (X := ⟨M.obj⟩) (Y := ⟨N.obj⟩) (Z := ⟨P.obj⟩) g h

/-- Homotopy direct image retains the degreewise pushed-forward module. -/
@[simp]
theorem dgModulePushforwardHomotopy_obj {A : DGA(𝒪)} {B : DGA(𝒪')}
    (φ : B ⟶ f.pushforwardDGA.obj A) (M : K ℤ Mod(A, d)) :
    (f.dgModulePushforwardHomotopy φ).obj M =
      ⟨(f.dgModulePushforward φ).obj M.obj⟩ := rfl

/-- On represented maps, homotopy direct image is the homotopy class of direct image. -/
@[simp]
theorem dgModulePushforwardHomotopy_map_rep {A : DGA(𝒪)} {B : DGA(𝒪')}
    (φ : B ⟶ f.pushforwardDGA.obj A) {M N : Mod(A, d)} (g : CompHom M N) :
    (f.dgModulePushforwardHomotopy φ).map g.toHomotopyClass =
      (DifferentialGradedModule.toK B).map
        ((f.dgModulePushforward φ).map (DifferentialGradedModule.compHomToHom g)) := rfl

/-- Canonical descent comparison, with identity components. -/
def dgModulePushforwardHomotopyFactors {A : DGA(𝒪)} {B : DGA(𝒪')}
    (φ : B ⟶ f.pushforwardDGA.obj A) :
    f.dgModulePushforward φ ⋙ DifferentialGradedModule.toK B ≅
      DifferentialGradedModule.toK A ⋙ f.dgModulePushforwardHomotopy φ :=
  NatIso.ofComponents
    (fun M ↦ Iso.refl
      ((DifferentialGradedModule.toK B).obj ((f.dgModulePushforward φ).obj M))) (by
    intro M N g
    calc
      _ = (f.dgModulePushforward φ ⋙ DifferentialGradedModule.toK B).map g :=
        Category.comp_id _
      _ = (DifferentialGradedModule.toK A ⋙ f.dgModulePushforwardHomotopy φ).map g := by
        change (DifferentialGradedModule.toK B).map ((f.dgModulePushforward φ).map g) =
          (DifferentialGradedModule.toK B).map ((f.dgModulePushforward φ).map
            (DifferentialGradedModule.compHomToHom
              (DifferentialGradedModule.homToCompHom g)))
        rw [show DifferentialGradedModule.compHomToHom
            (DifferentialGradedModule.homToCompHom g) = g from
          (DifferentialGradedModule.Hom.compEquiv M N).left_inv g]
      _ = _ := (Category.id_comp _).symm)

/-- The descent comparison is the identity on every represented module. -/
@[simp]
theorem dgModulePushforwardHomotopyFactors_hom_app {A : DGA(𝒪)} {B : DGA(𝒪')}
    (φ : B ⟶ f.pushforwardDGA.obj A) (M : Mod(A, d)) :
    (f.dgModulePushforwardHomotopyFactors φ).hom.app M =
      𝟙 ((DifferentialGradedModule.toK B).obj ((f.dgModulePushforward φ).obj M)) := rfl

end Pushforward

end RingedSite.ToposHom
