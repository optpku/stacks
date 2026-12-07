module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.LocallyConstant.Basic
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import ReasLib.RingTheory.Finiteness.Projective
public import ReasLib.RingTheory.Finiteness.Projective.BaseChange
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Residue

/-!
# Continuous GL-representations over Artinian local algebras

The total category of triples `(A, M, ρ)` with `A` in `ArtinianLocalAlgCat`,
`M` a finite projective `A`-module, and a homomorphism
`ρ : Γ →* LinearMap.GeneralLinearGroup A M` that is continuous for the discrete
topology on `GL`, together with the forgetful projection to `ArtinianLocalAlgCat`.
-/

@[expose] public section

open CategoryTheory
open Functor
open scoped ChangeOfRings

universe u

variable (Γ Λ k : Type u) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k] [Module.Finite Λ k]

/-- Continuity of `ρ : Γ →* LinearMap.GeneralLinearGroup R M` when `GL` is discrete,
encoded as local constancy of the underlying map. -/
def ContinuousRep.IsContinuousDiscrete {Γ R M : Type u}
    [Group Γ] [TopologicalSpace Γ] [Semiring R] [AddCommMonoid M] [Module R M]
    (ρ : Γ →* LinearMap.GeneralLinearGroup R M) : Prop :=
  IsLocallyConstant fun γ ↦ ρ γ

/-- Local constancy of a discrete-`GL` representation. -/
theorem ContinuousRep.isContinuousDiscrete_iff {Γ R M : Type u}
    [Group Γ] [TopologicalSpace Γ] [Semiring R] [AddCommMonoid M] [Module R M]
    (ρ : Γ →* LinearMap.GeneralLinearGroup R M) :
    ContinuousRep.IsContinuousDiscrete ρ ↔ IsLocallyConstant fun γ ↦ ρ γ := Iff.rfl

/-- A finite projective `A`-module with a discrete-continuous `GL`-valued action of a
topological group `Γ`, for `A` an Artinian local `Λ`-algebra with residue identification
to `k`. -/
def ContinuousRep :=
  Σ' base : ArtinianLocalAlgCat Λ k,
    Σ' module : ModuleCat base.carrier,
      Σ' finiteProjective : Module.FiniteProjective base.carrier module,
        Σ' ρ : Γ →* LinearMap.GeneralLinearGroup base.carrier module,
          ContinuousRep.IsContinuousDiscrete ρ

namespace ContinuousRep

variable {Γ Λ k}

/-- The underlying object of `ArtinianLocalAlgCat Λ k` in a representation. -/
def base (X : ContinuousRep Γ Λ k) : ArtinianLocalAlgCat Λ k := X.1

/-- The underlying bundled module in a representation. -/
def module (X : ContinuousRep Γ Λ k) : ModuleCat X.base.carrier := X.2.1

/-- The stored finite-projectivity proof of a representation module. -/
def finiteProjective (X : ContinuousRep Γ Λ k) :
    Module.FiniteProjective X.base.carrier X.module := X.2.2.1

/-- The stored `Γ`-valued general-linear representation. -/
def ρ (X : ContinuousRep Γ Λ k) :
    Γ →* LinearMap.GeneralLinearGroup X.base.carrier X.module := X.2.2.2.1

/-- The stored continuity proof for the discrete general-linear representation. -/
def continuous_ρ (X : ContinuousRep Γ Λ k) : IsContinuousDiscrete X.ρ := X.2.2.2.2

/-- Bundle a finite projective module with a discrete-continuous `GL`-valued `Γ`-action
over an object of `ArtinianLocalAlgCat`. -/
def of (A : ArtinianLocalAlgCat Λ k) (M : ModuleCat A.carrier)
    (hM : Module.FiniteProjective A.carrier M)
    (ρ : Γ →* LinearMap.GeneralLinearGroup A.carrier M)
    (hρ : IsContinuousDiscrete ρ) : ContinuousRep Γ Λ k := ⟨A, M, hM, ρ, hρ⟩

/-- The bundled object recovers the supplied Artinian base. -/
theorem of_base (A : ArtinianLocalAlgCat Λ k) (M : ModuleCat A.carrier)
    (hM : Module.FiniteProjective A.carrier M)
    (ρ : Γ →* LinearMap.GeneralLinearGroup A.carrier M)
    (hρ : IsContinuousDiscrete ρ) :
    (of A M hM ρ hρ).base = A := rfl

/-- The bundled object recovers the supplied module. -/
theorem of_module (A : ArtinianLocalAlgCat Λ k) (M : ModuleCat A.carrier)
    (hM : Module.FiniteProjective A.carrier M)
    (ρ : Γ →* LinearMap.GeneralLinearGroup A.carrier M)
    (hρ : IsContinuousDiscrete ρ) :
    (of A M hM ρ hρ).module = M := rfl

/-- The bundled object recovers the supplied representation. -/
theorem of_ρ (A : ArtinianLocalAlgCat Λ k) (M : ModuleCat A.carrier)
    (hM : Module.FiniteProjective A.carrier M)
    (ρ : Γ →* LinearMap.GeneralLinearGroup A.carrier M)
    (hρ : IsContinuousDiscrete ρ) :
    (of A M hM ρ hρ).ρ = ρ := rfl

/-- Finite generation of the underlying module. -/
@[reducible]
def moduleFinite (X : ContinuousRep Γ Λ k) :
    Module.Finite X.base.carrier X.module :=
  Module.FiniteProjective.finite X.finiteProjective

/-- Projectivity of the underlying module. -/
@[reducible]
def moduleProjective (X : ContinuousRep Γ Λ k) :
    Module.Projective X.base.carrier X.module :=
  Module.FiniteProjective.projective X.finiteProjective

noncomputable section

/-- The `f`-linear map `g : N → M` as a morphism into restriction of scalars along `f`. -/
def restrictAlong {X Y : ContinuousRep Γ Λ k} (f : X.base ⟶ Y.base)
    (g : X.module → Y.module)
    (map_add : ∀ m₁ m₂, g (m₁ + m₂) = g m₁ + g m₂)
    (map_smul : ∀ (a : X.base.carrier) (m : X.module), g (a • m) = ArtinianLocalAlgCat.Hom.toRingHom f a • g m) :
    X.module ⟶ (ModuleCat.restrictScalars (ArtinianLocalAlgCat.Hom.toRingHom f)).obj Y.module :=
  (ModuleCat.semilinearMapAddEquiv (ArtinianLocalAlgCat.Hom.toRingHom f)
      X.module Y.module)
    { toFun := g
      map_add' := map_add
      map_smul' := map_smul }

/-- The adjunct of `restrictAlong`, witnessing the induced map `A ⊗[B, f] N ⟶ M`. -/
def inducedAlong {X Y : ContinuousRep Γ Λ k} (f : X.base ⟶ Y.base)
    (g : X.module → Y.module)
    (map_add : ∀ m₁ m₂, g (m₁ + m₂) = g m₁ + g m₂)
    (map_smul : ∀ (a : X.base.carrier) (m : X.module), g (a • m) = ArtinianLocalAlgCat.Hom.toRingHom f a • g m) :
    (ModuleCat.extendScalars (ArtinianLocalAlgCat.Hom.toRingHom f)).obj X.module ⟶ Y.module :=
  ((ModuleCat.extendRestrictScalarsAdj (ArtinianLocalAlgCat.Hom.toRingHom f)).homEquiv
      X.module Y.module).symm
    (restrictAlong f g map_add map_smul)

/-- The adjunct agrees with the supplied map on the scalar-extension unit. -/
theorem inducedAlong_unit {X Y : ContinuousRep Γ Λ k} (f : X.base ⟶ Y.base)
    (g : X.module → Y.module)
    (map_add : ∀ m₁ m₂, g (m₁ + m₂) = g m₁ + g m₂)
    (map_smul : ∀ (a : X.base.carrier) (m : X.module),
      g (a • m) = ArtinianLocalAlgCat.Hom.toRingHom f a • g m) (m : X.module) :
    inducedAlong f g map_add map_smul
      ((ModuleCat.extendRestrictScalarsAdj
        (ArtinianLocalAlgCat.Hom.toRingHom f)).unit.app X.module m) = g m := by
  exact congrArg (fun φ : X.module ⟶
      (ModuleCat.restrictScalars (ArtinianLocalAlgCat.Hom.toRingHom f)).obj Y.module => φ m)
    (((ModuleCat.extendRestrictScalarsAdj (ArtinianLocalAlgCat.Hom.toRingHom f)).homEquiv
      X.module Y.module).apply_symm_apply (restrictAlong f g map_add map_smul))

/-- The map `g : N → M` induces the canonical identification `N ⊗[B, f] A ≅ M`. -/
def IsBaseChangeAlong {X Y : ContinuousRep Γ Λ k} (f : X.base ⟶ Y.base)
    (g : X.module → Y.module)
    (map_add : ∀ m₁ m₂, g (m₁ + m₂) = g m₁ + g m₂)
    (map_smul : ∀ (a : X.base.carrier) (m : X.module), g (a • m) = ArtinianLocalAlgCat.Hom.toRingHom f a • g m) :
    Prop :=
  IsIso (inducedAlong f g map_add map_smul)

/-- `IsBaseChangeAlong` means the canonical adjunct `A ⊗[B, f] N ⟶ M` is an isomorphism. -/
theorem isBaseChangeAlong_spec {X Y : ContinuousRep Γ Λ k} (f : X.base ⟶ Y.base)
    (g : X.module → Y.module)
    (map_add : ∀ m₁ m₂, g (m₁ + m₂) = g m₁ + g m₂)
    (map_smul : ∀ (a : X.base.carrier) (m : X.module), g (a • m) = ArtinianLocalAlgCat.Hom.toRingHom f a • g m) :
    IsBaseChangeAlong f g map_add map_smul ↔
      IsIso (inducedAlong f g map_add map_smul) := Iff.rfl

/-- A morphism of triples is a base arrow `f` together with an `f`-linear
`Γ`-equivariant map inducing the canonical isomorphism `N ⊗[B, f] A ≅ M`. -/
def Hom (X Y : ContinuousRep Γ Λ k) :=
  Σ' base : X.base ⟶ Y.base,
    Σ' toFun : X.module → Y.module,
      Σ' map_add : ∀ m₁ m₂, toFun (m₁ + m₂) = toFun m₁ + toFun m₂,
        Σ' map_smul : ∀ (a : X.base.carrier) (m : X.module),
          toFun (a • m) = ArtinianLocalAlgCat.Hom.toRingHom base a • toFun m,
          Σ' map_equivariant : ∀ (γ : Γ) (n : X.module),
            toFun ((X.ρ γ).val n) = (Y.ρ γ).val (toFun n),
            IsBaseChangeAlong base toFun map_add map_smul

namespace Hom

/-- The underlying arrow of Artinian local algebras of a representation morphism. -/
def base {X Y : ContinuousRep Γ Λ k} : Hom X Y → (X.base ⟶ Y.base)
  | f => f.1

/-- The underlying module map of a representation morphism. -/
def toFun {X Y : ContinuousRep Γ Λ k} : Hom X Y → (X.module → Y.module)
  | f => f.2.1

/-- The underlying module map of a representation morphism is additive. -/
def map_add {X Y : ContinuousRep Γ Λ k} (f : Hom X Y) :
    ∀ m₁ m₂, f.toFun (m₁ + m₂) = f.toFun m₁ + f.toFun m₂ :=
  f.2.2.1

/-- The underlying module map is semilinear over the stored base arrow. -/
def map_smul {X Y : ContinuousRep Γ Λ k} (f : Hom X Y) :
    ∀ (a : X.base.carrier) (m : X.module),
      f.toFun (a • m) = ArtinianLocalAlgCat.Hom.toRingHom f.base a • f.toFun m :=
  f.2.2.2.1

/-- The underlying module map intertwines the two group actions. -/
def map_equivariant {X Y : ContinuousRep Γ Λ k} (f : Hom X Y) :
    ∀ (γ : Γ) (n : X.module), f.toFun ((X.ρ γ).val n) = (Y.ρ γ).val (f.toFun n) :=
  f.2.2.2.2.1

/-- A representation morphism induces an isomorphism after extension of scalars. -/
def isBaseChange {X Y : ContinuousRep Γ Λ k} (f : Hom X Y) :
    IsBaseChangeAlong f.base f.toFun f.map_add f.map_smul :=
  f.2.2.2.2.2

/-- Package a base morphism and an `f`-linear `Γ`-equivariant map inducing the
canonical base-change isomorphism. -/
def of {X Y : ContinuousRep Γ Λ k} (base : X.base ⟶ Y.base)
    (toFun : X.module → Y.module)
    (map_add : ∀ m₁ m₂, toFun (m₁ + m₂) = toFun m₁ + toFun m₂)
    (map_smul : ∀ (a : X.base.carrier) (m : X.module),
      toFun (a • m) = ArtinianLocalAlgCat.Hom.toRingHom base a • toFun m)
    (map_equivariant : ∀ (γ : Γ) (n : X.module),
      toFun ((X.ρ γ).val n) = (Y.ρ γ).val (toFun n))
    (isBaseChange : IsBaseChangeAlong base toFun map_add map_smul) : Hom X Y :=
  ⟨base, toFun, map_add, map_smul, map_equivariant, isBaseChange⟩

/-- Morphisms agree when their base arrows and underlying functions agree. -/
@[ext]
theorem ext {X Y : ContinuousRep Γ Λ k} {f g : Hom X Y}
    (hbase : f.base = g.base) (hfun : f.toFun = g.toFun) : f = g := by
  rcases f with ⟨f, vf, hfa, hfs, hfe, hfb⟩
  rcases g with ⟨g, vg, hga, hgs, hge, hgb⟩
  dsimp only [base, toFun] at hbase hfun
  subst g
  subst vg
  rfl

/-- The canonical scalar-extension map associated to a representation morphism. -/
def induced {X Y : ContinuousRep Γ Λ k} (f : Hom X Y) :
    (ModuleCat.extendScalars (ArtinianLocalAlgCat.Hom.toRingHom f.base)).obj X.module ⟶
      Y.module :=
  inducedAlong f.base f.toFun f.map_add f.map_smul

/-- The canonical scalar-extension map of a representation morphism is invertible. -/
theorem inducesIso {X Y : ContinuousRep Γ Λ k} (f : Hom X Y) :
    IsIso f.induced := f.isBaseChange

set_option backward.isDefEq.respectTransparency false in
/-- Extension along the identity identifies the adjunct of the identity map with
the canonical scalar-extension isomorphism. -/
theorem id_isBaseChange (X : ContinuousRep Γ Λ k)
    (map_add : ∀ m₁ m₂ : X.module, (m₁ + m₂) = m₁ + m₂)
    (map_smul : ∀ (a : X.base.carrier) (m : X.module),
      a • m = ArtinianLocalAlgCat.Hom.toRingHom (𝟙 X.base) a • m) :
    IsBaseChangeAlong (𝟙 X.base) (fun m ↦ m) map_add map_smul := by
  change IsIso (inducedAlong (𝟙 X.base) (fun m ↦ m) map_add map_smul)
  have h : inducedAlong (𝟙 X.base) (fun m ↦ m) map_add map_smul =
      (ModuleCat.extendScalarsId X.base.carrier).hom.app X.module := by
    apply ((ModuleCat.extendRestrictScalarsAdj (RingHom.id X.base.carrier)).homEquiv
      X.module X.module).injective
    dsimp only [inducedAlong]
    erw [Equiv.apply_symm_apply]
  rw [h]
  exact ((ModuleCat.extendScalarsId X.base.carrier).app X.module).isIso_hom

set_option backward.isDefEq.respectTransparency false in
/-- The composite of two base-change maps is again a base-change map. -/
theorem comp_isBaseChange {X Y Z : ContinuousRep Γ Λ k} (f : Hom X Y) (g : Hom Y Z)
    (map_add : ∀ m₁ m₂, (Function.comp g.toFun f.toFun) (m₁ + m₂) =
      (Function.comp g.toFun f.toFun) m₁ + (Function.comp g.toFun f.toFun) m₂)
    (map_smul : ∀ (a : X.base.carrier) (m : X.module),
      (Function.comp g.toFun f.toFun) (a • m) =
        ArtinianLocalAlgCat.Hom.toRingHom (f.base ≫ g.base) a •
          (Function.comp g.toFun f.toFun) m) :
    IsBaseChangeAlong (f.base ≫ g.base) (Function.comp g.toFun f.toFun)
      map_add map_smul := by
  let F := ModuleCat.extendScalars (ArtinianLocalAlgCat.Hom.toRingHom g.base)
  haveI : IsIso (inducedAlong f.base f.toFun f.map_add f.map_smul) := f.isBaseChange
  haveI : IsIso (inducedAlong g.base g.toFun g.map_add g.map_smul) := g.isBaseChange
  haveI : IsIso
      ((ModuleCat.extendScalarsComp (ArtinianLocalAlgCat.Hom.toRingHom f.base)
        (ArtinianLocalAlgCat.Hom.toRingHom g.base)).hom.app X.module) :=
    ((ModuleCat.extendScalarsComp (ArtinianLocalAlgCat.Hom.toRingHom f.base)
      (ArtinianLocalAlgCat.Hom.toRingHom g.base)).app X.module).isIso_hom
  change IsIso (inducedAlong (f.base ≫ g.base) (Function.comp g.toFun f.toFun)
    map_add map_smul)
  have h : inducedAlong (f.base ≫ g.base) (Function.comp g.toFun f.toFun)
      map_add map_smul =
      (ModuleCat.extendScalarsComp (ArtinianLocalAlgCat.Hom.toRingHom f.base)
        (ArtinianLocalAlgCat.Hom.toRingHom g.base)).hom.app X.module ≫
      F.map (inducedAlong f.base f.toFun f.map_add f.map_smul) ≫
      inducedAlong g.base g.toFun g.map_add g.map_smul := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    have hc := ModuleCat.extendScalarsComp_hom_app_one_tmul
      (ArtinianLocalAlgCat.Hom.toRingHom f.base)
      (ArtinianLocalAlgCat.Hom.toRingHom g.base) X.module m
    have hm := ModuleCat.ExtendScalars.map_tmul
      (ArtinianLocalAlgCat.Hom.toRingHom g.base)
      (inducedAlong f.base f.toFun f.map_add f.map_smul) (1 : Z.base.carrier)
      ((ModuleCat.extendRestrictScalarsAdj
        (ArtinianLocalAlgCat.Hom.toRingHom f.base)).unit.app X.module m)
    change inducedAlong (f.base ≫ g.base) (Function.comp g.toFun f.toFun)
      map_add map_smul ((ModuleCat.extendRestrictScalarsAdj
        (ArtinianLocalAlgCat.Hom.toRingHom (f.base ≫ g.base))).unit.app X.module m) =
      inducedAlong g.base g.toFun g.map_add g.map_smul
        (F.map (inducedAlong f.base f.toFun f.map_add f.map_smul)
          ((ModuleCat.extendScalarsComp (ArtinianLocalAlgCat.Hom.toRingHom f.base)
            (ArtinianLocalAlgCat.Hom.toRingHom g.base)).hom.app X.module
              ((ModuleCat.extendRestrictScalarsAdj
                (ArtinianLocalAlgCat.Hom.toRingHom (f.base ≫ g.base))).unit.app X.module m)))
    calc
      _ = g.toFun (f.toFun m) :=
        inducedAlong_unit (f.base ≫ g.base) (Function.comp g.toFun f.toFun)
          map_add map_smul m
      _ = inducedAlong g.base g.toFun g.map_add g.map_smul
          ((ModuleCat.extendRestrictScalarsAdj
            (ArtinianLocalAlgCat.Hom.toRingHom g.base)).unit.app Y.module
              (inducedAlong f.base f.toFun f.map_add f.map_smul
                ((ModuleCat.extendRestrictScalarsAdj
                  (ArtinianLocalAlgCat.Hom.toRingHom f.base)).unit.app X.module m))) := by
        rw [inducedAlong_unit, inducedAlong_unit]
      _ = _ := congrArg (inducedAlong g.base g.toFun g.map_add g.map_smul) hm.symm
      _ = _ := congrArg (fun t => inducedAlong g.base g.toFun g.map_add g.map_smul
        (F.map (inducedAlong f.base f.toFun f.map_add f.map_smul) t)) hc.symm
  rw [h]
  infer_instance

/-- Identity morphism of a triple. -/
def id (X : ContinuousRep Γ Λ k) : Hom X X :=
  of (𝟙 X.base) (fun m ↦ m)
    (by intro m₁ m₂; rfl)
    (by intro a m; change a • m = a • m; rfl)
    (by intro γ n; rfl) (id_isBaseChange X _ _)

/-- Composition of morphisms of triples. -/
def comp {X Y Z : ContinuousRep Γ Λ k} (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  of (f.base ≫ g.base) (Function.comp g.toFun f.toFun)
    (by intro m₁ m₂; simp [Function.comp, f.map_add, g.map_add])
    (by intro a m
        change g.toFun (f.toFun (a • m)) = _
        rw [f.map_smul, g.map_smul]
        rfl)
    (by intro γ n; simp [Function.comp, f.map_equivariant, g.map_equivariant])
    (comp_isBaseChange f g _ _)

/-- The identity morphism has identity base arrow. -/
theorem id_base (X : ContinuousRep Γ Λ k) : (id X).base = 𝟙 X.base := rfl

/-- Composition of morphisms has composed base arrows. -/
theorem comp_base {X Y Z : ContinuousRep Γ Λ k} (f : Hom X Y) (g : Hom Y Z) :
    (comp f g).base = f.base ≫ g.base := rfl

/-- Pointwise `Γ`-equivariance of a morphism of triples. -/
theorem equivariant_apply {X Y : ContinuousRep Γ Λ k} (f : Hom X Y)
    (γ : Γ) (n : X.module) :
    f.toFun ((X.ρ γ).val n) = (Y.ρ γ).val (f.toFun n) := f.map_equivariant γ n

/-- The module map of a morphism induces the canonical base-change isomorphism. -/
theorem isBaseChangeAlong_spec {X Y : ContinuousRep Γ Λ k} (f : Hom X Y) :
    IsBaseChangeAlong f.base f.toFun f.map_add f.map_smul := f.isBaseChange

end Hom

/-- Category of discrete-continuous finite projective representations of `Γ`
over objects of `ArtinianLocalAlgCat Λ k`. -/
instance category : Category.{u} (ContinuousRep Γ Λ k) where
  Hom := Hom
  id := Hom.id
  comp f g := Hom.comp f g
  id_comp := by intros X Y f; cases f; rfl
  comp_id := by intros X Y f; cases f; rfl
  assoc := by intros W X Y Z f g h; cases f; cases g; cases h; rfl

end

section Forget

variable (Γ Λ k)

/-- The functor `p` sending `(A, M, ρ)` to `A` and `(f, g)` to `f`. -/
def forget : ContinuousRep Γ Λ k ⥤ ArtinianLocalAlgCat Λ k where
  obj X := X.base
  map f := f.base
  map_id := by intros X; rfl
  map_comp := by intros X Y Z f g; rfl

/-- The forgetful functor evaluates to the stored base algebra. -/
theorem forget_obj (X : ContinuousRep Γ Λ k) : (forget Γ Λ k).obj X = X.base := rfl

/-- The forgetful functor sends a morphism to its base arrow. -/
theorem forget_map {X Y : ContinuousRep Γ Λ k} (f : X ⟶ Y) :
    (forget Γ Λ k).map f = f.base := rfl

section BaseChange

variable {Γ Λ k}

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- Extension of scalars on the endomorphism monoid of a representation module. -/
def baseChangeEnd (X : ContinuousRep Γ Λ k) {A : ArtinianLocalAlgCat Λ k}
    (f : X.base ⟶ A) : Module.End X.base.carrier X.module →*
      Module.End A.carrier ((ModuleCat.extendScalars f.toRingHom).obj X.module) :=
  (ModuleCat.endRingEquiv ((ModuleCat.extendScalars f.toRingHom).obj X.module)).toMonoidHom.comp
    (((ModuleCat.extendScalars f.toRingHom).mapEnd _).comp
      (ModuleCat.endRingEquiv X.module).symm.toMonoidHom)

set_option backward.isDefEq.respectTransparency false in
/-- Scalar extension, with the action extended on the module factor of the tensor product.
Local constancy is preserved by postcomposition with extension of scalars. -/
def baseChangeObj (X : ContinuousRep Γ Λ k) {A : ArtinianLocalAlgCat Λ k}
    (f : X.base ⟶ A) : ContinuousRep Γ Λ k := by
  letI := f.toRingHom.toAlgebra
  exact of A ((ModuleCat.extendScalars f.toRingHom).obj X.module)
    (Module.FiniteProjective.baseChange X.finiteProjective)
    ((Units.map (baseChangeEnd X f)).comp X.ρ)
    (X.continuous_ρ.comp (Units.map (baseChangeEnd X f)))

/-- Scalar extension lies over its target base algebra. -/
theorem baseChangeObj_base (X : ContinuousRep Γ Λ k) {A : ArtinianLocalAlgCat Λ k}
    (f : X.base ⟶ A) : (baseChangeObj X f).base = A := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The extended action acts on the representation factor of a pure tensor. -/
theorem baseChangeObj_ρ_tmul (X : ContinuousRep Γ Λ k) {A : ArtinianLocalAlgCat Λ k}
    (f : X.base ⟶ A) (γ : Γ) (a : A.carrier) (m : X.module) :
    ((baseChangeObj X f).ρ γ).val (a ⊗ₜ[X.base.carrier,f.toRingHom] m) =
      a ⊗ₜ[X.base.carrier,f.toRingHom] (X.ρ γ).val m := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The canonical morphism to scalar extension is the tensor inclusion `m ↦ 1 ⊗ m`. -/
def baseChangeIncl (X : ContinuousRep Γ Λ k) {A : ArtinianLocalAlgCat Λ k}
    (f : X.base ⟶ A) : X ⟶ baseChangeObj X f := by
  let η := (ModuleCat.extendRestrictScalarsAdj f.toRingHom).unit.app X.module
  refine Hom.of f η (fun m n => η.hom.map_add m n)
    (fun a m => η.hom.map_smul a m) ?_ ?_
  · intro γ m
    rfl
  · change IsIso (inducedAlong (X := X) (Y := baseChangeObj X f) f η _ _)
    have h : inducedAlong (X := X) (Y := baseChangeObj X f) f η
        (fun m n => η.hom.map_add m n) (fun a m => η.hom.map_smul a m) =
        𝟙 ((ModuleCat.extendScalars f.toRingHom).obj X.module) := by
      apply ModuleCat.ExtendScalars.hom_ext
      intro m
      exact inducedAlong_unit (X := X) (Y := baseChangeObj X f) f η _ _ m
    rw [h]
    infer_instance

/-- The canonical scalar-extension morphism lies over the specified base arrow. -/
theorem baseChangeIncl_base (X : ContinuousRep Γ Λ k) {A : ArtinianLocalAlgCat Λ k}
    (f : X.base ⟶ A) : (baseChangeIncl X f).base = f := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The scalar-extension morphism sends `m` to `1 ⊗ m`. -/
theorem baseChangeIncl_apply (X : ContinuousRep Γ Λ k) {A : ArtinianLocalAlgCat Λ k}
    (f : X.base ⟶ A) (m : X.module) :
    (baseChangeIncl X f).toFun m = (1 : A.carrier) ⊗ₜ[X.base.carrier,f.toRingHom] m := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Linear maps out of a representation module agree if they agree after a representation
morphism, since its scalar-extension map is an isomorphism. -/
theorem linear_hom_ext {X Y : ContinuousRep Γ Λ k} (f : X ⟶ Y)
    {N : ModuleCat Y.base.carrier} {v w : Y.module ⟶ N}
    (h : ∀ m, v (f.toFun m) = w (f.toFun m)) : v = w := by
  letI : IsIso f.induced := f.inducesIso
  apply (cancel_epi f.induced).mp
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  change v (f.induced ((ModuleCat.extendRestrictScalarsAdj f.base.toRingHom).unit.app
    X.module m)) = w (f.induced ((ModuleCat.extendRestrictScalarsAdj
      f.base.toRingHom).unit.app X.module m))
  simpa only [Hom.induced, inducedAlong_unit] using h m

set_option backward.isDefEq.respectTransparency false in
/-- A linear factor of two equivariant representation morphisms is equivariant. -/
theorem equivariant_of_fac {X Y Z : ContinuousRep Γ Λ k} (f : X ⟶ Y) (t : X ⟶ Z)
    (g : Y.base ⟶ Z.base)
    (v : Y.module ⟶ (ModuleCat.restrictScalars g.toRingHom).obj Z.module)
    (h : ∀ m, v (f.toFun m) = t.toFun m) :
    ∀ γ m, v ((Y.ρ γ).val m) = (Z.ρ γ).val (v m) := by
  intro γ m
  have heq : ModuleCat.ofHom (Y.ρ γ).val ≫ v =
      v ≫ (ModuleCat.restrictScalars g.toRingHom).map (ModuleCat.ofHom (Z.ρ γ).val) := by
    apply linear_hom_ext f
    intro x
    change v ((Y.ρ γ).val (f.toFun x)) = (Z.ρ γ).val (v (f.toFun x))
    rw [← f.map_equivariant, h, t.map_equivariant, h]
  exact congrArg (fun w => w m) heq

set_option backward.isDefEq.respectTransparency false in
/-- Every representation morphism is strongly cocartesian over its base arrow. -/
theorem op_isStronglyCartesian {X Y : ContinuousRep Γ Λ k} (φ : X ⟶ Y) :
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
  let c := (ModuleCat.extendScalarsComp φ.base.toRingHom g.unop.toRingHom).app X.module
  let t := inducedAlong (X := X) (Y := Z.unop) (φ.base ≫ g.unop)
    τ.unop.toFun τ.unop.map_add
    (fun a m => by rw [τ.unop.map_smul, hbase])
  have htIso (f : X.base ⟶ Z.unop.base) (hf : τ.unop.base = f) :
      IsIso (inducedAlong (X := X) (Y := Z.unop) f τ.unop.toFun τ.unop.map_add
        (fun a m => by rw [τ.unop.map_smul, hf])) := by
    subst f
    exact τ.unop.inducesIso
  haveI : IsIso t := htIso _ hbase
  let ℓ := inv (F.map φ.induced) ≫ c.inv ≫ t
  let v := (ModuleCat.extendRestrictScalarsAdj g.unop.toRingHom).homEquiv
    Y.module Z.unop.module ℓ
  have hfac : ∀ m, v (φ.toFun m) = τ.unop.toFun m := by
    intro m
    change t (c.inv ((inv (F.map φ.induced))
      ((1 : Z.unop.base.carrier) ⊗ₜ[Y.base.carrier,g.unop.toRingHom] φ.toFun m))) = _
    have hφ : F.map φ.induced
        ((1 : Z.unop.base.carrier) ⊗ₜ[Y.base.carrier,g.unop.toRingHom]
          ((1 : Y.base.carrier) ⊗ₜ[X.base.carrier,φ.base.toRingHom] m)) =
        (1 : Z.unop.base.carrier) ⊗ₜ[Y.base.carrier,g.unop.toRingHom] φ.toFun m := by
      rw [ModuleCat.ExtendScalars.map_tmul]
      exact congrArg (fun n => (1 : Z.unop.base.carrier) ⊗ₜ[Y.base.carrier,
        g.unop.toRingHom] n) (inducedAlong_unit φ.base φ.toFun φ.map_add φ.map_smul m)
    rw [← hφ]
    erw [ModuleCat.inv_hom_apply (asIso (F.map φ.induced))]
    erw [← ModuleCat.extendScalarsComp_hom_app_one_tmul
      φ.base.toRingHom g.unop.toRingHom X.module m]
    erw [ModuleCat.inv_hom_apply c]
    exact inducedAlong_unit (φ.base ≫ g.unop) τ.unop.toFun _ _ m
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
    let v' := restrictAlong g.unop χ'.unop.toFun χ'.unop.map_add
      (fun a m => by rw [χ'.unop.map_smul, hb])
    have hv : v' = v := by
      apply linear_hom_ext φ
      intro m
      change χ'.unop.toFun (φ.toFun m) = v (φ.toFun m)
      rw [hfac]
      exact congrArg (fun f : X ⟶ Z.unop => f.toFun m)
        (congrArg Quiver.Hom.unop hχ'fac)
    exact congrArg (fun w => fun m => w m) hv

end

end BaseChange

/-- The projection `p : ContinuousRep ⥤ ArtinianLocalAlgCat` is cofibered in groupoids. -/
instance instIsCofiberedInGroupoids :
    Functor.IsFibered.InGroupoids (forget Γ Λ k).op where
  toIsFibered := IsFibered.of_exists_isStronglyCartesian (by
    intro X A f
    let Y := baseChangeObj X.unop f.unop
    let φ := baseChangeIncl X.unop f.unop
    exact ⟨Opposite.op Y, φ.op, op_isStronglyCartesian φ⟩)
  all_isCartesian φ := by
    letI := op_isStronglyCartesian φ.unop
    exact IsStronglyCartesian.isCartesian_of_isStronglyCartesian
      _ φ.unop.base.op φ.unop.op

end Forget

section Residue

variable (Γ Λ k)

/-- The residue object associated to a finite-dimensional continuous representation. -/
def ofResidue {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0) :
    ContinuousRep Γ Λ k :=
  of (ArtinianLocalAlgCat.residue Λ k)
    (ModuleCat.of (ArtinianLocalAlgCat.residue Λ k).carrier V)
    (by exact ⟨inferInstance, Module.Projective.of_free⟩) ρ0 hρ0

/-- The projection of a residue representation is the residue base object. -/
theorem ofResidue_base {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) (hρ0 : IsContinuousDiscrete ρ0) :
    (forget Γ Λ k).obj (ofResidue Γ Λ k ρ0 hρ0) = ArtinianLocalAlgCat.residue Λ k := rfl

/-- The deformation category of a residue representation is its Over category. -/
abbrev deformationCategory {V : Type u} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V)
    (hρ0 : IsContinuousDiscrete ρ0) :=
  Over (ofResidue Γ Λ k ρ0 hρ0)

/-- The deformation category is the Over category at the residue representation. -/
theorem deformationCategory_spec {V : Type u} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V)
    (hρ0 : IsContinuousDiscrete ρ0) :
    deformationCategory Γ Λ k ρ0 hρ0 = Over (ofResidue Γ Λ k ρ0 hρ0) := rfl

end Residue

end ContinuousRep
