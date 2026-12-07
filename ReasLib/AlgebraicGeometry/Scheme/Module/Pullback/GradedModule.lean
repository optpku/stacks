module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.GradedAlgebra

/-!
# Pullback of graded module sheaves

The action on pullback modules is obtained from the original sectionwise action by tensor
 descent and the canonical `pullbackTensorMap`. Algebra and module degree monoids may differ;
in particular this includes integer-graded modules over nonnegative-graded algebras (01O6).
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.GradedModule

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable {ι κ : Type} [AddMonoid ι] [AddMonoid κ]
variable {𝒜 : GradedAlgebraSheaf.{u, u} Y.sheaf ι} {σ : ι →+ κ}
variable (ℳ : GradedModuleSheafAlong.{u, u} 𝒜 σ)

/-- Tensor descent of the original graded action, with no choice of a new action. -/
def smulHom (n : κ) (m : ι) : ℳ.obj n ⊗ 𝒜 m ⟶ ℳ.obj (n + σ m) :=
  BilinearMap.hom.{u, u, u}
    ({ app := fun U ↦ ℳ.smul n m U
       naturality := fun g x a ↦ ℳ.map_smul g x a } :
      SectionBilinearMap.{u, u} Y.sheaf (ℳ.obj n) (𝒜 m) (ℳ.obj (n + σ m)))

/-- The actual pulled-back action morphism, using the strong monoidal tensor comparison. -/
def pullbackSmulHom (n : κ) (m : ι) :
    (Scheme.Modules.pullback f).obj (ℳ.obj n) ⊗
        (Scheme.Modules.pullback f).obj (𝒜 m) ⟶
      (Scheme.Modules.pullback f).obj (ℳ.obj (n + σ m)) :=
  pullbackTensorMap f (smulHom ℳ n m)

/-- The sectionwise action represented by the pulled-back tensor morphism. -/
def pullbackSmul (n : κ) (m : ι) (U : (X.Opens)ᵒᵖ) :
    ((Scheme.Modules.pullback f).obj (ℳ.obj n)).val.obj U →ₗ[X.sheaf.obj.obj U]
      ((Scheme.Modules.pullback f).obj (𝒜 m)).val.obj U →ₗ[X.sheaf.obj.obj U]
        ((Scheme.Modules.pullback f).obj (ℳ.obj (n + σ m))).val.obj U :=
  (BilinearMap.ofHom.{u, u, u} (pullbackSmulHom f ℳ n m)).app U

/-- The action evaluates the specified pullback morphism on pure tensor sections. -/
@[simp] theorem pullbackSmul_apply (n : κ) (m : ι) (U : (X.Opens)ᵒᵖ)
    (x : ((Scheme.Modules.pullback f).obj (ℳ.obj n)).val.obj U)
    (a : ((Scheme.Modules.pullback f).obj (𝒜 m)).val.obj U) :
    pullbackSmul f ℳ n m U x a =
      ((pullbackTensorMap f (smulHom ℳ n m)).val.app U).hom
        (tensorSection X.sheaf U x a) :=
  SectionBilinearMap.ofHom_app.{u, u, u} _ U x a

/-- The pulled-back action commutes with restriction maps. -/
theorem pullbackSmul_map {n : κ} {m : ι} {U V : (X.Opens)ᵒᵖ} (g : U ⟶ V)
    (x : ((Scheme.Modules.pullback f).obj (ℳ.obj n)).val.obj U)
    (a : ((Scheme.Modules.pullback f).obj (𝒜 m)).val.obj U) :
    (((Scheme.Modules.pullback f).obj (ℳ.obj (n + σ m))).val.map g).hom
        (pullbackSmul f ℳ n m U x a) =
      pullbackSmul f ℳ n m V
        ((((Scheme.Modules.pullback f).obj (ℳ.obj n)).val.map g).hom x)
        ((((Scheme.Modules.pullback f).obj (𝒜 m)).val.map g).hom a) :=
  (BilinearMap.ofHom.{u, u, u} (pullbackSmulHom f ℳ n m)).naturality g x a

/-- Strong monoidal pullback preserves the associativity of the original module action. -/
theorem pullbackSmul_assoc (n : κ) (m l : ι) (U : (X.Opens)ᵒᵖ)
    (x : ((Scheme.Modules.pullback f).obj (ℳ.obj n)).val.obj U)
    (a : ((Scheme.Modules.pullback f).obj (𝒜 m)).val.obj U)
    (b : ((Scheme.Modules.pullback f).obj (𝒜 l)).val.obj U) :
    HEq (pullbackSmul f ℳ (n + σ m) l U (pullbackSmul f ℳ n m U x a) b)
      (pullbackSmul f ℳ n (m + l) U x (GradedAlgebra.pullbackMul f 𝒜 U m l a b)) :=
  sorry

/-- Strong monoidal pullback preserves the unit action. -/
theorem pullbackSmul_one (n : κ) (U : (X.Opens)ᵒᵖ)
    (x : ((Scheme.Modules.pullback f).obj (ℳ.obj n)).val.obj U) :
    HEq (pullbackSmul f ℳ n 0 U x (GradedAlgebra.pullbackOne f 𝒜 U)) x :=
  sorry

/-- Pullback of a graded module, retaining the original degree-shift homomorphism. -/
def pullbackAlong : GradedModuleSheafAlong.{u, u} (GradedAlgebra.pullback f 𝒜) σ where
  obj n := (Scheme.Modules.pullback f).obj (ℳ.obj n)
  smul := pullbackSmul f ℳ
  map_smul := pullbackSmul_map f ℳ
  smul_assoc := pullbackSmul_assoc f ℳ
  smul_one := pullbackSmul_one f ℳ

@[simp] theorem pullbackAlong_obj (n : κ) :
    (pullbackAlong f ℳ).obj n = (Scheme.Modules.pullback f).obj (ℳ.obj n) := rfl

/-- Pullback for the established same-degree graded module interface. -/
def pullback (ℳ : GradedModuleSheaf.{u, u} 𝒜) :
    GradedModuleSheaf.{u, u} (GradedAlgebra.pullback f 𝒜) where
  obj := (pullbackAlong f ℳ.toAlong).obj
  smul := (pullbackAlong f ℳ.toAlong).smul
  map_smul := (pullbackAlong f ℳ.toAlong).map_smul
  smul_assoc := (pullbackAlong f ℳ.toAlong).smul_assoc
  smul_one := (pullbackAlong f ℳ.toAlong).smul_one

@[simp] theorem pullback_obj (ℳ : GradedModuleSheaf.{u, u} 𝒜) (n : ι) :
    (pullback f ℳ).obj n = (Scheme.Modules.pullback f).obj (ℳ.obj n) := rfl

/-- Pullback for integer-graded modules over nonnegative-graded algebras. -/
abbrev pullbackNat {𝒜 : GradedAlgebraSheaf.{u, u} Y.sheaf ℕ}
    (ℳ : NatGradedModuleSheaf.{u, u} 𝒜) : NatGradedModuleSheaf.{u, u} (GradedAlgebra.pullback f 𝒜) :=
  pullbackAlong f ℳ

end AlgebraicGeometry.Scheme.Modules.GradedModule
