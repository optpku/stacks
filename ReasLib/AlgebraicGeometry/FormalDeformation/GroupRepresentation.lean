module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Residue
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import ReasLib.RingTheory.Finiteness.Projective
public import ReasLib.RingTheory.Finiteness.Projective.BaseChange

/-! Finite projective representations over Artinian local algebras. -/

@[expose] public section

open CategoryTheory
open Functor
open scoped ChangeOfRings

universe u

variable (Γ Λ k : Type u) [Group Γ] [CommRing Λ] [IsNoetherianRing Λ] [Field k]
  [Algebra Λ k] [Module.Finite Λ k]

/-- A finite projective module over an Artinian local algebra with a `Γ`-action. -/
def GroupRepCat :=
  Σ' base : ArtinianLocalAlgCat Λ k, Σ' module : Type u,
    Σ' addCommGroup : AddCommGroup module,
      Σ' isModule : @Module base.carrier module _ addCommGroup.toAddCommMonoid,
        Σ' _ :
          @Module.FiniteProjective base.carrier module _ addCommGroup.toAddCommMonoid isModule,
          Γ →* @LinearMap.GeneralLinearGroup base.carrier module _
            addCommGroup.toAddCommMonoid isModule

namespace GroupRepCat

variable {Γ Λ k}

/-- The underlying Artinian local algebra of a representation. -/
def base (X : GroupRepCat Γ Λ k) : ArtinianLocalAlgCat Λ k := X.1

/-- The underlying module carrier of a representation. -/
def module (X : GroupRepCat Γ Λ k) : Type u := X.2.1

/-- The stored additive group structure of the representation module. -/
instance addCommGroup (X : GroupRepCat Γ Λ k) : AddCommGroup X.module := X.2.2.1

/-- The stored module structure over the base algebra. -/
instance isModule (X : GroupRepCat Γ Λ k) : Module X.base.carrier X.module := X.2.2.2.1

/-- Finite projectivity of the representation module over its base algebra. -/
theorem finiteProjective (X : GroupRepCat Γ Λ k) :
    Module.FiniteProjective X.base.carrier X.module := X.2.2.2.2.1

/-- The action of the group by invertible linear maps. -/
def rho (X : GroupRepCat Γ Λ k) :
    Γ →* LinearMap.GeneralLinearGroup X.base.carrier X.module := X.2.2.2.2.2

/-- Bundle a base algebra, a finite projective module, and a `Γ`-action. -/
def of (A : ArtinianLocalAlgCat Λ k) (M : Type u)
    [addCommGroup : AddCommGroup M] [isModule : Module A.carrier M]
    (hM : Module.FiniteProjective A.carrier M)
    (ρ : Γ →* LinearMap.GeneralLinearGroup A.carrier M) : GroupRepCat Γ Λ k :=
  ⟨A, M, addCommGroup, isModule, hM, ρ⟩

/-- Finite generation of the underlying module. -/
instance instModuleFinite (X : GroupRepCat Γ Λ k) : Module.Finite X.base.carrier X.module :=
  Module.FiniteProjective.finite X.finiteProjective

/-- Projectivity of the underlying module. -/
instance instModuleProjective (X : GroupRepCat Γ Λ k) :
    Module.Projective X.base.carrier X.module :=
  Module.FiniteProjective.projective X.finiteProjective

noncomputable section

/-- The semilinear map underlying a morphism over `f`. -/
def linearAlongHom {X Y : GroupRepCat Γ Λ k} (f : X.base ⟶ Y.base)
    (g : X.module → Y.module)
    (map_add : ∀ m₁ m₂, g (m₁ + m₂) = g m₁ + g m₂)
    (map_smul : ∀ (a : X.base.carrier) (m : X.module),
      g (a • m) = ArtinianLocalAlgCat.Hom.toRingHom f a • g m) :
    X.module →ₗ[X.base.carrier]
      ((ModuleCat.restrictScalars (ArtinianLocalAlgCat.Hom.toRingHom f)).obj
        (ModuleCat.of Y.base.carrier Y.module)) where
  toFun := g
  map_add' := map_add
  map_smul' := map_smul

/-- The module-category morphism induced by a semilinear map over `f`. -/
def linearAlong {X Y : GroupRepCat Γ Λ k} (f : X.base ⟶ Y.base)
    (g : X.module → Y.module)
    (map_add : ∀ m₁ m₂, g (m₁ + m₂) = g m₁ + g m₂)
    (map_smul : ∀ (a : X.base.carrier) (m : X.module),
      g (a • m) = ArtinianLocalAlgCat.Hom.toRingHom f a • g m) :
    ModuleCat.of X.base.carrier X.module ⟶
      (ModuleCat.restrictScalars (ArtinianLocalAlgCat.Hom.toRingHom f)).obj
        (ModuleCat.of Y.base.carrier Y.module) :=
  ConcreteCategory.ofHom (linearAlongHom f g map_add map_smul)

/-- The scalar-extension morphism adjunct to a semilinear map over `f`. -/
def induced {X Y : GroupRepCat Γ Λ k} (f : X.base ⟶ Y.base)
    (g : X.module → Y.module)
    (map_add : ∀ m₁ m₂, g (m₁ + m₂) = g m₁ + g m₂)
    (map_smul : ∀ (a : X.base.carrier) (m : X.module),
      g (a • m) = ArtinianLocalAlgCat.Hom.toRingHom f a • g m) :
    (ModuleCat.extendScalars (ArtinianLocalAlgCat.Hom.toRingHom f)).obj
      (ModuleCat.of X.base.carrier X.module) ⟶ ModuleCat.of Y.base.carrier Y.module :=
  ((ModuleCat.extendRestrictScalarsAdj (ArtinianLocalAlgCat.Hom.toRingHom f)).homEquiv
      (ModuleCat.of X.base.carrier X.module) (ModuleCat.of Y.base.carrier Y.module)).symm
    (linearAlong f g map_add map_smul)

/-- A morphism consists of a base arrow and an equivariant scalar-compatible map. -/
def Hom (X Y : GroupRepCat Γ Λ k) :=
  Σ' base : X.base ⟶ Y.base, Σ' toFun : X.module → Y.module,
    Σ' map_add : ∀ m₁ m₂, toFun (m₁ + m₂) = toFun m₁ + toFun m₂,
      Σ' map_smul : ∀ (a : X.base.carrier) (m : X.module),
        toFun (a • m) = ArtinianLocalAlgCat.Hom.toRingHom base a • toFun m,
        (∀ (γ : Γ) (m : X.module),
          toFun ((X.rho γ).val m) = (Y.rho γ).val (toFun m)) ∧
          IsIso (induced base toFun map_add map_smul)

namespace Hom

/-- The base arrow of a morphism of representations. -/
def base {X Y : GroupRepCat Γ Λ k} (f : Hom X Y) : X.base ⟶ Y.base := f.1

/-- The underlying function of a morphism of representations. -/
def toFun {X Y : GroupRepCat Γ Λ k} (f : Hom X Y) : X.module → Y.module := f.2.1

/-- A morphism of representations preserves addition. -/
theorem map_add {X Y : GroupRepCat Γ Λ k} (f : Hom X Y) :
    ∀ m₁ m₂, f.toFun (m₁ + m₂) = f.toFun m₁ + f.toFun m₂ := f.2.2.1

/-- A morphism of representations is semilinear over its base arrow. -/
theorem map_smul {X Y : GroupRepCat Γ Λ k} (f : Hom X Y) :
    ∀ (a : X.base.carrier) (m : X.module),
      f.toFun (a • m) = ArtinianLocalAlgCat.Hom.toRingHom f.base a • f.toFun m := f.2.2.2.1

/-- A morphism of representations commutes with the group actions. -/
theorem equivariant {X Y : GroupRepCat Γ Λ k} (f : Hom X Y) :
    ∀ (γ : Γ) (m : X.module),
      f.toFun ((X.rho γ).val m) = (Y.rho γ).val (f.toFun m) := f.2.2.2.2.1

/-- A morphism of representations becomes an isomorphism after extending scalars. -/
theorem inducesIso {X Y : GroupRepCat Γ Λ k} (f : Hom X Y) :
    IsIso (GroupRepCat.induced f.base f.toFun f.map_add f.map_smul) := f.2.2.2.2.2

/-- Package the data of a morphism of representations. -/
def of {X Y : GroupRepCat Γ Λ k} (base : X.base ⟶ Y.base) (toFun : X.module → Y.module)
    (map_add : ∀ m₁ m₂, toFun (m₁ + m₂) = toFun m₁ + toFun m₂)
    (map_smul : ∀ (a : X.base.carrier) (m : X.module),
      toFun (a • m) = ArtinianLocalAlgCat.Hom.toRingHom base a • toFun m)
    (equivariant : ∀ (γ : Γ) (m : X.module),
      toFun ((X.rho γ).val m) = (Y.rho γ).val (toFun m))
    (inducesIso : IsIso (GroupRepCat.induced base toFun map_add map_smul)) : Hom X Y :=
  ⟨base, toFun, map_add, map_smul, equivariant, inducesIso⟩

/-- The identity function on a representation module preserves addition. -/
theorem id_map_add (X : GroupRepCat Γ Λ k) :
    ∀ m₁ m₂ : X.module, (fun m => m) (m₁ + m₂) = (fun m => m) m₁ + (fun m => m) m₂ := by
  intro m₁ m₂
  rfl

/-- The identity function is semilinear over the identity base arrow. -/
theorem id_map_smul (X : GroupRepCat Γ Λ k) :
    ∀ (a : X.base.carrier) (m : X.module),
      (fun m => m) (a • m) = ArtinianLocalAlgCat.Hom.toRingHom (𝟙 X.base) a • (fun m => m) m := by
  intro a m
  change a • m = a • m
  rfl

/-- The identity function commutes with the representation action. -/
theorem id_equivariant (X : GroupRepCat Γ Λ k) :
    ∀ γ m, (fun m => m) ((X.rho γ).val m) = (X.rho γ).val ((fun m => m) m) := by
  intro γ m
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Scalar extension along the identity carries the identity function to an isomorphism. -/
theorem id_inducesIso (X : GroupRepCat Γ Λ k) :
    IsIso (GroupRepCat.induced (𝟙 X.base) (fun m => m) (id_map_add X) (id_map_smul X)) := by
  have h : GroupRepCat.induced (𝟙 X.base) (fun m => m) (id_map_add X) (id_map_smul X) =
      (ModuleCat.extendScalarsId X.base.carrier).hom.app
        (ModuleCat.of X.base.carrier X.module) := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    erw [ModuleCat.extendScalarsId_hom_app_one_tmul]
  rw [h]
  infer_instance

/-- The identity morphism of a representation. -/
def id (X : GroupRepCat Γ Λ k) : Hom X X :=
  of (𝟙 X.base) (fun m => m) (id_map_add X) (id_map_smul X)
    (id_equivariant X) (id_inducesIso X)

/-- The composite function of two representation morphisms preserves addition. -/
theorem comp_map_add {X Y Z : GroupRepCat Γ Λ k} (f : Hom X Y) (g : Hom Y Z) :
    ∀ m₁ m₂, (g.toFun ∘ f.toFun) (m₁ + m₂) =
      (g.toFun ∘ f.toFun) m₁ + (g.toFun ∘ f.toFun) m₂ := by
  intro m₁ m₂
  dsimp [Function.comp_def]
  rw [f.map_add, g.map_add]

/-- The composite function is semilinear over the composite base arrow. -/
theorem comp_map_smul {X Y Z : GroupRepCat Γ Λ k} (f : Hom X Y) (g : Hom Y Z) :
    ∀ (a : X.base.carrier) (m : X.module),
      (g.toFun ∘ f.toFun) (a • m) =
        ArtinianLocalAlgCat.Hom.toRingHom (f.base ≫ g.base) a • (g.toFun ∘ f.toFun) m := by
  intro a m
  dsimp [Function.comp_def]
  rw [f.map_smul, g.map_smul]
  rfl

/-- Composition of the underlying functions preserves equivariance. -/
theorem comp_equivariant {X Y Z : GroupRepCat Γ Λ k} (f : Hom X Y) (g : Hom Y Z) :
    ∀ γ m, (g.toFun ∘ f.toFun) ((X.rho γ).val m) =
      (Z.rho γ).val ((g.toFun ∘ f.toFun) m) := by
  intro γ m
  dsimp [Function.comp_def]
  rw [f.equivariant, g.equivariant]

set_option backward.isDefEq.respectTransparency false in
/-- Composition of the underlying functions preserves scalar-extension invertibility. -/
theorem comp_inducesIso {X Y Z : GroupRepCat Γ Λ k} (f : Hom X Y) (g : Hom Y Z) :
    IsIso (GroupRepCat.induced (f.base ≫ g.base) (g.toFun ∘ f.toFun)
      (comp_map_add f g) (comp_map_smul f g)) := by
  letI := f.inducesIso
  letI := g.inducesIso
  have h : GroupRepCat.induced (f.base ≫ g.base) (g.toFun ∘ f.toFun)
      (comp_map_add f g) (comp_map_smul f g) =
      (ModuleCat.extendScalarsComp (ArtinianLocalAlgCat.Hom.toRingHom f.base)
        (ArtinianLocalAlgCat.Hom.toRingHom g.base)).hom.app
          (ModuleCat.of X.base.carrier X.module) ≫
        (ModuleCat.extendScalars (ArtinianLocalAlgCat.Hom.toRingHom g.base)).map
          (GroupRepCat.induced f.base f.toFun f.map_add f.map_smul) ≫
        GroupRepCat.induced g.base g.toFun g.map_add g.map_smul := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    change (1 : Z.base.carrier) • g.toFun (f.toFun m) =
      GroupRepCat.induced g.base g.toFun g.map_add g.map_smul
        ((ModuleCat.extendScalars (ArtinianLocalAlgCat.Hom.toRingHom g.base)).map
          (GroupRepCat.induced f.base f.toFun f.map_add f.map_smul)
          (((ModuleCat.extendScalarsComp (ArtinianLocalAlgCat.Hom.toRingHom f.base)
            (ArtinianLocalAlgCat.Hom.toRingHom g.base)).hom.app
              (ModuleCat.of X.base.carrier X.module))
            ((1 : Z.base.carrier) ⊗ₜ[X.base.carrier,
              (ArtinianLocalAlgCat.Hom.toRingHom g.base).comp
                (ArtinianLocalAlgCat.Hom.toRingHom f.base)] m)))
    erw [ModuleCat.extendScalarsComp_hom_app_one_tmul
      (ArtinianLocalAlgCat.Hom.toRingHom f.base)
      (ArtinianLocalAlgCat.Hom.toRingHom g.base)
      (ModuleCat.of X.base.carrier X.module) m]
    erw [ModuleCat.ExtendScalars.map_tmul
      (ArtinianLocalAlgCat.Hom.toRingHom g.base)
      (GroupRepCat.induced f.base f.toFun f.map_add f.map_smul)]
    change (1 : Z.base.carrier) • g.toFun (f.toFun m) =
      (1 : Z.base.carrier) • g.toFun ((1 : Y.base.carrier) • f.toFun m)
    simp only [one_smul]
  rw [h]
  infer_instance

/-- Composition of morphisms of representations. -/
def comp {X Y Z : GroupRepCat Γ Λ k} (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  of (f.base ≫ g.base) (g.toFun ∘ f.toFun) (comp_map_add f g) (comp_map_smul f g)
    (comp_equivariant f g) (comp_inducesIso f g)

/-- The scalar-extension morphism attached to a categorical morphism. -/
def induced {X Y : GroupRepCat Γ Λ k} (f : Hom X Y) :
    (ModuleCat.extendScalars (ArtinianLocalAlgCat.Hom.toRingHom f.base)).obj
      (ModuleCat.of X.base.carrier X.module) ⟶ ModuleCat.of Y.base.carrier Y.module :=
  GroupRepCat.induced f.base f.toFun f.map_add f.map_smul

/-- Equality follows from equality of base arrows and underlying functions. -/
theorem ext {X Y : GroupRepCat Γ Λ k} {f g : Hom X Y} (hbase : f.base = g.base)
    (hfun : f.toFun = g.toFun) : f = g := by
  cases f with
  | mk fb fr =>
    cases g with
    | mk gb gr =>
      change fb = gb at hbase
      subst gb
      cases fr with
      | mk ff fr2 =>
        cases gr with
        | mk gf gr2 =>
          change ff = gf at hfun
          subst gf
          cases fr2 with
          | mk fadd fr3 =>
            cases gr2 with
            | mk gadd gr3 =>
              have hadd : fadd = gadd := Subsingleton.elim _ _
              cases hadd
              cases fr3 with
              | mk fsm fr4 =>
                cases gr3 with
                | mk gsm gr4 =>
                  have hsm : fsm = gsm := Subsingleton.elim _ _
                  cases hsm
                  have hlast : fr4 = gr4 := Subsingleton.elim _ _
                  cases hlast
                  rfl

/-- The defining properties of a representation morphism. -/
theorem spec {X Y : GroupRepCat Γ Λ k} (f : Hom X Y) :
    (∀ a m, f.toFun (a • m) = ArtinianLocalAlgCat.Hom.toRingHom f.base a • f.toFun m) ∧
      (∀ γ m, f.toFun ((X.rho γ).val m) = (Y.rho γ).val (f.toFun m)) ∧
      IsIso f.induced := by
  exact ⟨f.map_smul, f.equivariant, f.inducesIso⟩

/-- The base of an identity morphism. -/
theorem id_base (X : GroupRepCat Γ Λ k) : (id X).base = 𝟙 X.base := rfl

/-- The base of a composite is the composite base morphism. -/
theorem comp_base {X Y Z : GroupRepCat Γ Λ k} (f : Hom X Y) (g : Hom Y Z) :
    (comp f g).base = f.base ≫ g.base := rfl

/-- Composition with an identity on the left is the original morphism. -/
theorem id_comp {X Y : GroupRepCat Γ Λ k} (f : Hom X Y) : comp (id X) f = f := by
  apply ext
  · rfl
  · funext m
    rfl

/-- Composition with an identity on the right is the original morphism. -/
theorem comp_id {X Y : GroupRepCat Γ Λ k} (f : Hom X Y) : comp f (id Y) = f := by
  apply ext
  · rfl
  · funext m
    rfl

/-- Composition of representation morphisms is associative. -/
theorem assoc {W X Y Z : GroupRepCat Γ Λ k} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z) :
    comp (comp f g) h = comp f (comp g h) := by
  apply ext
  · rfl
  · rfl

end Hom

/-- The endomorphism-valued representation associated to `rho`. -/
def toRepresentation (X : GroupRepCat Γ Λ k) :
    Representation X.base.carrier Γ X.module :=
  (Units.coeHom _).comp X.rho

/-- The `GL`-valued action is recovered from the endomorphism representation. -/
theorem toRepresentation_asGroupHom (X : GroupRepCat Γ Λ k) :
    (toRepresentation X).asGroupHom = X.rho := by
  ext γ
  rfl

/-- The category structure on finite projective representations. -/
instance category : Category.{u} (GroupRepCat Γ Λ k) where
  Hom := Hom
  id := Hom.id
  comp f g := Hom.comp f g
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.assoc

section Forget

variable (Γ Λ k)

/-- The projection from representations to Artinian local algebras. -/
def forget : GroupRepCat Γ Λ k ⥤ ArtinianLocalAlgCat Λ k where
  obj X := X.base
  map f := f.base
  map_id := Hom.id_base
  map_comp := Hom.comp_base

/-- The object map of the projection. -/
theorem forget_obj (X : GroupRepCat Γ Λ k) : (forget Γ Λ k).obj X = X.base := rfl

/-- The morphism map of the projection. -/
theorem forget_map {X Y : GroupRepCat Γ Λ k} (f : X ⟶ Y) :
    (forget Γ Λ k).map f = f.base := rfl

section BaseChange

variable {Γ Λ k}

set_option backward.isDefEq.respectTransparency false in
/-- Extension of scalars on the endomorphism monoid of a representation module. -/
def baseChangeEnd (X : GroupRepCat Γ Λ k) {A : ArtinianLocalAlgCat Λ k}
    (f : X.base ⟶ A) : Module.End X.base.carrier X.module →*
      Module.End A.carrier ((ModuleCat.extendScalars f.toRingHom).obj
        (ModuleCat.of X.base.carrier X.module)) :=
  (ModuleCat.endRingEquiv ((ModuleCat.extendScalars f.toRingHom).obj
    (ModuleCat.of X.base.carrier X.module))).toMonoidHom.comp
    (((ModuleCat.extendScalars f.toRingHom).mapEnd _).comp
      (ModuleCat.endRingEquiv (ModuleCat.of X.base.carrier X.module)).symm.toMonoidHom)

set_option backward.isDefEq.respectTransparency false in
/-- Extend a finite projective representation along a morphism of base algebras. -/
def baseChangeObj (X : GroupRepCat Γ Λ k) {A : ArtinianLocalAlgCat Λ k}
    (f : X.base ⟶ A) : GroupRepCat Γ Λ k := by
  letI := f.toRingHom.toAlgebra
  exact of A ((ModuleCat.extendScalars f.toRingHom).obj
    (ModuleCat.of X.base.carrier X.module))
    (Module.FiniteProjective.baseChange X.finiteProjective)
    ((Units.map (baseChangeEnd X f)).comp X.rho)

/-- Scalar extension lies over its target base algebra. -/
theorem baseChangeObj_base (X : GroupRepCat Γ Λ k) {A : ArtinianLocalAlgCat Λ k}
    (f : X.base ⟶ A) : (baseChangeObj X f).base = A := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The extended action acts on the representation factor of a pure tensor. -/
theorem baseChangeObj_rho_tmul (X : GroupRepCat Γ Λ k) {A : ArtinianLocalAlgCat Λ k}
    (f : X.base ⟶ A) (γ : Γ) (a : A.carrier) (m : X.module) :
    ((baseChangeObj X f).rho γ).val (a ⊗ₜ[X.base.carrier,f.toRingHom] m) =
      a ⊗ₜ[X.base.carrier,f.toRingHom] (X.rho γ).val m := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The canonical morphism to the scalar extension, given by `m ↦ 1 ⊗ m`. -/
def baseChangeIncl (X : GroupRepCat Γ Λ k) {A : ArtinianLocalAlgCat Λ k}
    (f : X.base ⟶ A) : X ⟶ baseChangeObj X f := by
  let η := (ModuleCat.extendRestrictScalarsAdj f.toRingHom).unit.app
    (ModuleCat.of X.base.carrier X.module)
  refine Hom.of f η (fun m n => η.hom.map_add m n)
    (fun a m => η.hom.map_smul a m) ?_ ?_
  · intro γ m
    rfl
  · have h : induced (X := X) (Y := baseChangeObj X f) f η
        (fun m n => η.hom.map_add m n) (fun a m => η.hom.map_smul a m) =
        𝟙 ((ModuleCat.extendScalars f.toRingHom).obj
          (ModuleCat.of X.base.carrier X.module)) := by
      apply ModuleCat.ExtendScalars.hom_ext
      intro m
      change (1 : A.carrier) • ((1 : A.carrier) ⊗ₜ[X.base.carrier,f.toRingHom] m) = _
      exact one_smul _ _
    rw [h]
    infer_instance

/-- The canonical scalar-extension morphism lies over the specified base arrow. -/
theorem baseChangeIncl_base (X : GroupRepCat Γ Λ k) {A : ArtinianLocalAlgCat Λ k}
    (f : X.base ⟶ A) : (baseChangeIncl X f).base = f := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The canonical scalar-extension morphism is the tensor inclusion. -/
theorem baseChangeIncl_apply (X : GroupRepCat Γ Λ k) {A : ArtinianLocalAlgCat Λ k}
    (f : X.base ⟶ A) (m : X.module) :
    (baseChangeIncl X f).toFun m = (1 : A.carrier) ⊗ₜ[X.base.carrier,f.toRingHom] m := rfl


set_option backward.isDefEq.respectTransparency false in
/-- Linear maps out of a representation module agree if they agree after a representation morphism. -/
theorem linear_hom_ext {X Y : GroupRepCat Γ Λ k} (f : X ⟶ Y)
    {N : ModuleCat Y.base.carrier}
    {v w : ModuleCat.of Y.base.carrier Y.module ⟶ N}
    (h : ∀ m, v (f.toFun m) = w (f.toFun m)) : v = w := by
  letI : IsIso f.induced := f.inducesIso
  apply (cancel_epi f.induced).mp
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  change v ((1 : Y.base.carrier) • f.toFun m) =
    w ((1 : Y.base.carrier) • f.toFun m)
  simpa only [one_smul] using h m

set_option backward.isDefEq.respectTransparency false in
/-- A linear factor of two equivariant representation morphisms is equivariant. -/
theorem equivariant_of_fac {X Y Z : GroupRepCat Γ Λ k} (f : X ⟶ Y) (t : X ⟶ Z)
    (g : Y.base ⟶ Z.base)
    (v : ModuleCat.of Y.base.carrier Y.module ⟶
      (ModuleCat.restrictScalars g.toRingHom).obj (ModuleCat.of Z.base.carrier Z.module))
    (h : ∀ m, v (f.toFun m) = t.toFun m) :
    ∀ γ m, v ((Y.rho γ).val m) = (Z.rho γ).val (v m) := by
  intro γ m
  have heq : ModuleCat.ofHom (Y.rho γ).val ≫ v =
      v ≫ (ModuleCat.restrictScalars g.toRingHom).map (ModuleCat.ofHom (Z.rho γ).val) := by
    apply linear_hom_ext f
    intro x
    change v ((Y.rho γ).val (f.toFun x)) = (Z.rho γ).val (v (f.toFun x))
    rw [← f.equivariant, h, t.equivariant, h]
  exact congrArg (fun w => w m) heq

set_option backward.isDefEq.respectTransparency false in
/-- Every representation morphism is strongly cocartesian over its base arrow. -/
theorem op_isStronglyCartesian {X Y : GroupRepCat Γ Λ k} (φ : X ⟶ Y) :
    (forget Γ Λ k).op.IsStronglyCartesian φ.base.op φ.op := by
  let p := forget Γ Λ k
  letI : IsIso φ.induced := φ.inducesIso
  refine { toIsHomLift := IsHomLift.map _ φ.op, universal_property' := ?_ }
  intro Z g τ hτ
  change Opposite.op Z.unop.base ⟶ Opposite.op Y.base at g
  have hbase : τ.unop.base = φ.base ≫ g.unop := by
    have ht := IsHomLift.eq_of_isHomLift p.op (g ≫ φ.base.op) τ
    exact (congrArg Quiver.Hom.unop ht).symm
  let F := ModuleCat.extendScalars g.unop.toRingHom
  let c := (ModuleCat.extendScalarsComp φ.base.toRingHom g.unop.toRingHom).app
    (ModuleCat.of X.base.carrier X.module)
  let t := induced (X := X) (Y := Z.unop) (φ.base ≫ g.unop)
    τ.unop.toFun τ.unop.map_add
    (fun a m => by rw [τ.unop.map_smul, hbase])
  have htIso (f : X.base ⟶ Z.unop.base) (hf : τ.unop.base = f) :
      IsIso (induced (X := X) (Y := Z.unop) f τ.unop.toFun τ.unop.map_add
        (fun a m => by rw [τ.unop.map_smul, hf])) := by
    subst f
    exact τ.unop.inducesIso
  haveI : IsIso t := htIso _ hbase
  let ℓ := inv (F.map φ.induced) ≫ c.inv ≫ t
  let v := (ModuleCat.extendRestrictScalarsAdj g.unop.toRingHom).homEquiv
    (ModuleCat.of Y.base.carrier Y.module)
    (ModuleCat.of Z.unop.base.carrier Z.unop.module) ℓ
  have hfac : ∀ m, v (φ.toFun m) = τ.unop.toFun m := by
    intro m
    change t (c.inv ((inv (F.map φ.induced))
      ((1 : Z.unop.base.carrier) ⊗ₜ[Y.base.carrier,g.unop.toRingHom] φ.toFun m))) = _
    have hφ : F.map φ.induced
        ((1 : Z.unop.base.carrier) ⊗ₜ[Y.base.carrier,g.unop.toRingHom]
          ((1 : Y.base.carrier) ⊗ₜ[X.base.carrier,φ.base.toRingHom] m)) =
        (1 : Z.unop.base.carrier) ⊗ₜ[Y.base.carrier,g.unop.toRingHom] φ.toFun m := by
      change (1 : Z.unop.base.carrier) ⊗ₜ[Y.base.carrier,g.unop.toRingHom]
        ((1 : Y.base.carrier) • φ.toFun m) = _
      rw [one_smul]
    rw [← hφ]
    erw [ModuleCat.inv_hom_apply (asIso (F.map φ.induced))]
    erw [← ModuleCat.extendScalarsComp_hom_app_one_tmul
      φ.base.toRingHom g.unop.toRingHom (ModuleCat.of X.base.carrier X.module) m]
    erw [ModuleCat.inv_hom_apply c]
    change (1 : Z.unop.base.carrier) • τ.unop.toFun m = τ.unop.toFun m
    exact one_smul _ _
  let χ : Y ⟶ Z.unop := Hom.of g.unop v
    (fun m n => v.hom.map_add m n) (fun a m => v.hom.map_smul a m)
    (equivariant_of_fac φ τ.unop g.unop v hfac) (by
      change IsIso (((ModuleCat.extendRestrictScalarsAdj g.unop.toRingHom).homEquiv _ _).symm v)
      dsimp only [v]
      rw [Equiv.symm_apply_apply]
      infer_instance)
  have hχ : φ ≫ χ = τ.unop := by
    apply Hom.ext (f := φ ≫ χ) (g := τ.unop) hbase.symm
    funext m
    exact hfac m
  refine ⟨χ.op, ⟨IsHomLift.map _ χ.op, ?_⟩, ?_⟩
  · exact Quiver.Hom.unop_inj hχ
  · rintro χ' ⟨hχ', hχ'fac⟩
    have hb : g.unop = χ'.unop.base := by
      exact congrArg Quiver.Hom.unop (IsHomLift.eq_of_isHomLift p.op g χ')
    apply Quiver.Hom.unop_inj
    apply Hom.ext (f := χ'.unop) (g := χ) hb.symm
    let v' := linearAlong g.unop χ'.unop.toFun χ'.unop.map_add
      (fun a m => by rw [χ'.unop.map_smul, hb])
    have hv : v' = v := by
      apply linear_hom_ext φ
      intro m
      change χ'.unop.toFun (φ.toFun m) = v (φ.toFun m)
      rw [hfac]
      exact congrArg (fun f : X ⟶ Z.unop => f.toFun m)
        (congrArg Quiver.Hom.unop hχ'fac)
    exact congrArg (fun w => fun m => w m) hv

end BaseChange

set_option backward.isDefEq.respectTransparency false in
/-- The projection is cofibered in groupoids. -/
instance instIsFiberedInGroupoids_forget : IsFibered.InGroupoids (forget Γ Λ k).op where
  toIsFibered := IsFibered.of_exists_isStronglyCartesian (by
    intro X A f
    let Y := baseChangeObj X.unop f.unop
    let φ := baseChangeIncl X.unop f.unop
    exact ⟨Opposite.op Y, φ.op, op_isStronglyCartesian φ⟩)
  all_isCartesian φ := by
    letI := op_isStronglyCartesian φ.unop
    exact IsStronglyCartesian.isCartesian_of_isStronglyCartesian
      _ φ.unop.base.op φ.unop.op

/-- The residue representation as an object of the representation category. -/
def ofResidue {V : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) : GroupRepCat Γ Λ k :=
  of (ArtinianLocalAlgCat.residue Λ k) V (isModule := (inferInstance : Module k V))
    ⟨(inferInstance : Module.Finite k V), (inferInstance : Module.Projective k V)⟩ ρ0

/-- The base of the residue representation. -/
theorem ofResidue_base {V : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) :
    (ofResidue Γ Λ k ρ0).base = ArtinianLocalAlgCat.residue Λ k := by
  simp [ofResidue, of, base]

/-- The residue representation as an object of the residue fibre. -/
def residueObj {V : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) :
  (forget Γ Λ k).Fiber (ArtinianLocalAlgCat.residue Λ k) :=
  Fiber.mk (a := ofResidue Γ Λ k ρ0) (ofResidue_base Γ Λ k ρ0)

/-- The deformation category associated to a residue representation. -/
abbrev deformation {V : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) :=
  Over (Fiber.fiberInclusion.obj (residueObj Γ Λ k ρ0))

/-- The tensor generator formula for the induced morphism. -/
theorem induced_tmul {X Y : GroupRepCat Γ Λ k} (f : X.base ⟶ Y.base)
    (g : X.module → Y.module)
    (map_add : ∀ m₁ m₂, g (m₁ + m₂) = g m₁ + g m₂)
    (map_smul : ∀ (a : X.base.carrier) (m : X.module),
      g (a • m) = ArtinianLocalAlgCat.Hom.toRingHom f a • g m)
    (a : Y.base.carrier) (m : X.module) :
    induced f g map_add map_smul
      (a ⊗ₜ[X.base.carrier, ArtinianLocalAlgCat.Hom.toRingHom f] m) = a • g m := by
  dsimp [induced, linearAlong, linearAlongHom]
  rfl

end Forget

end

end GroupRepCat
