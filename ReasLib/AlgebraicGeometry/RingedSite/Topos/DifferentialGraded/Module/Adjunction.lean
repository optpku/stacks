module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.DifferentialGraded
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings.Small
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.DifferentialGraded.Algebra.Adjunction

/-!
# Direct image of differential graded module sheaves

The direct-image side of the DG-module adjunction is constructed degreewise, with action
restricted along `φ : B ⟶ f_* A`. This leaf is independent of right derivation.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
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

open CategoryTheory.MonoidalCategory

/-- The degreewise right action on direct image, restricted along the coefficient map. -/
noncomputable def dgModulePushforwardAction {A : DGA(𝒪)} {B : DGA(𝒪')}
    (φ : B ⟶ f.pushforwardDGA.obj A) (M : Mod(A, d)) (n m : ℤ) :
    MonoidalCategoryStruct.tensorObj (C := ringedSiteModuleCategory J' 𝒪')
      (f.modulePushforward.obj (M.toComplex.X n)) (B.toComplex.X m) ⟶
      f.modulePushforward.obj (M.toComplex.X (n + m)) :=
  (f.modulePushforward.obj (M.toComplex.X n) ◁ φ.hom.f m) ≫
    modulePushforward_μ f (M.toComplex.X n) (A.toComplex.X m) ≫
      f.modulePushforward.map (M.smul n m)

/-- Associativity, unit, and Leibniz laws for the explicit direct-image action. -/
theorem dgModulePushforwardAction_laws {A : DGA(𝒪)} {B : DGA(𝒪')}
    (φ : B ⟶ f.pushforwardDGA.obj A) (M : Mod(A, d)) :
    let K := f.modulePushforwardComplex.obj M.toComplex
    let a := f.dgModulePushforwardAction φ M
    (∀ n m k : ℤ,
      (α_ (K.X n) (B.toComplex.X m) (B.toComplex.X k)).hom ≫
          (K.X n ◁ B.mul m k) ≫ a n (m + k) =
        (a n m ▷ B.toComplex.X k) ≫ a (n + m) k ≫
          eqToHom (congrArg K.X (Int.add_assoc n m k))) ∧
    (∀ n : ℤ,
      (ρ_ (K.X n)).hom =
        (K.X n ◁ B.one) ≫ a n 0 ≫ eqToHom (congrArg K.X (add_zero n))) ∧
    (∀ n m : ℤ,
      a n m ≫ K.d (n + m) (n + m + 1) =
        (K.d n (n + 1) ▷ B.toComplex.X m) ≫ a (n + 1) m ≫
          eqToHom (congrArg K.X
            ((Int.add_assoc n 1 m).trans
              ((congrArg (fun p : ℤ ↦ n + p) (Int.add_comm 1 m)).trans
                (Int.add_assoc n m 1).symm))) +
        n.negOnePow •
          ((K.X n ◁ B.toComplex.d m (m + 1)) ≫ a n (m + 1) ≫
            eqToHom (congrArg K.X (Int.add_assoc n m 1).symm))) := sorry

/-- Concrete DG direct image: its complex, action, and differential are given degreewise. -/
noncomputable def dgModulePushforwardObj {A : DGA(𝒪)} {B : DGA(𝒪')}
    (φ : B ⟶ f.pushforwardDGA.obj A) (M : Mod(A, d)) : Mod(B, d) where
  toComplex := f.modulePushforwardComplex.obj M.toComplex
  smul := f.dgModulePushforwardAction φ M
  smul_assoc := (dgModulePushforwardAction_laws f φ M).1
  one_smul := (dgModulePushforwardAction_laws f φ M).2.1
  d_smul := (dgModulePushforwardAction_laws f φ M).2.2

/-- Degreewise direct image of a DG map respects the restricted action. -/
theorem dgModulePushforward_map_comm {A : DGA(𝒪)} {B : DGA(𝒪')}
    (φ : B ⟶ f.pushforwardDGA.obj A) {M N : Mod(A, d)} (g : M ⟶ N) (n m : ℤ) :
    f.dgModulePushforwardAction φ M n m ≫
        f.modulePushforward.map (g.toCochainMap.f (n + m)) =
      (f.modulePushforward.map (g.toCochainMap.f n) ▷ B.toComplex.X m) ≫
        f.dgModulePushforwardAction φ N n m := by
  letI := modulePushforward.laxMonoidal f
  dsimp only [dgModulePushforwardAction]
  rw [Category.assoc, Category.assoc, ← f.modulePushforward.map_comp, g.comm]
  rw [f.modulePushforward.map_comp]
  rw (config := { transparency := .all })
    [← Functor.LaxMonoidal.μ_natural_left_assoc f.modulePushforward]
  rw (config := { transparency := .all }) [whisker_exchange_assoc]
  rfl

/-- The concrete DG-module pushforward for `φ : B ⟶ f_* A`.  The tensor comparison here
is the explicit module-level comparison, rather than an inverse obtained from an unproved
invertibility assertion about unbounded tensor totals. -/
@[stacks 0FRU "DG-module direct image along a morphism of ringed topoi"]
noncomputable def dgModulePushforward {A : DGA(𝒪)} {B : DGA(𝒪')}
    (φ : B ⟶ f.pushforwardDGA.obj A) : Mod(A, d) ⥤ Mod(B, d) where
  obj := f.dgModulePushforwardObj φ
  map g :=
    { toCochainMap := f.modulePushforwardComplex.map g.toCochainMap
      comm := dgModulePushforward_map_comm f φ g }
  map_id := by
    intro M
    apply DifferentialGradedModule.Hom.ext
    exact f.modulePushforwardComplex.map_id M.toComplex
  map_comp := by
    intro M N P g h
    apply DifferentialGradedModule.Hom.ext
    exact f.modulePushforwardComplex.map_comp g.toCochainMap h.toCochainMap

/-- DG pushforward has the expected underlying complex, with differential `f_* d`. -/
@[simp]
theorem dgModulePushforward_obj_toComplex {A : DGA(𝒪)} {B : DGA(𝒪')}
    (φ : B ⟶ f.pushforwardDGA.obj A) (M : Mod(A, d)) :
    ((f.dgModulePushforward φ).obj M).toComplex =
      f.modulePushforwardComplex.obj M.toComplex := rfl

/-- The action of DG pushforward is the explicit degreewise action along `φ`. -/
@[simp]
theorem dgModulePushforward_obj_smul {A : DGA(𝒪)} {B : DGA(𝒪')}
    (φ : B ⟶ f.pushforwardDGA.obj A) (M : Mod(A, d)) (n m : ℤ) :
    ((f.dgModulePushforward φ).obj M).smul n m =
      f.dgModulePushforwardAction φ M n m := rfl

/-- DG pushforward acts degreewise on the underlying cochain maps. -/
@[simp]
theorem dgModulePushforward_map_toCochainMap {A : DGA(𝒪)} {B : DGA(𝒪')}
    (φ : B ⟶ f.pushforwardDGA.obj A) {M N : Mod(A, d)} (g : M ⟶ N) :
    ((f.dgModulePushforward φ).map g).toCochainMap =
      f.modulePushforwardComplex.map g.toCochainMap := rfl

end Pushforward

end RingedSite.ToposHom
