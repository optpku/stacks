module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Module

/-!
# Preadditive graded module sheaves

The additive operations on graded module morphisms are computed in every degree using the
existing additive structure on module-sheaf morphisms. They do not require sheafification.
-/

@[expose] public section

open CategoryTheory
open scoped SheafOfModules.RingedSite.GradedModuleSheaf

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.GradedModuleSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}
variable {ι : Type} [AddMonoid ι]

theorem hom_family_injective {𝒜 : GradedAlgebraSheaf 𝒪 ι}
    {M N : Mod(𝒜)} : Function.Injective (fun f : Hom M N ↦ f.hom) := by
  rintro ⟨f, hf⟩ ⟨g, hg⟩ h
  cases h
  rfl

/-- The zero graded-module morphism is computed in every degree. -/
instance instZeroHom {𝒜 : GradedAlgebraSheaf 𝒪 ι} (M N : Mod(𝒜)) : Zero (Hom M N) where
  zero :=
    { hom := fun _ ↦ 0
      comm := by
        intro n m U x a
        change ((0 : M (n + m) ⟶ N (n + m)).val.app U).hom (M.smul n m U x a) =
          N.smul n m U (((0 : M n ⟶ N n).val.app U).hom x) a
        change 0 = N.smul n m U 0 a
        exact congrArg (fun q ↦ q a) ((N.smul n m U).map_zero).symm }

/-- Addition of graded-module morphisms is computed in every degree. -/
instance instAddHom {𝒜 : GradedAlgebraSheaf 𝒪 ι} (M N : Mod(𝒜)) : Add (Hom M N) where
  add f g :=
    { hom := fun n ↦ f.hom n + g.hom n
      comm := by
        intro n m U x a
        change ((f.hom (n + m)).val.app U).hom (M.smul n m U x a) +
            ((g.hom (n + m)).val.app U).hom (M.smul n m U x a) =
          N.smul n m U (((f.hom n).val.app U).hom x + ((g.hom n).val.app U).hom x) a
        calc
          _ = N.smul n m U (((f.hom n).val.app U).hom x) a +
              N.smul n m U (((g.hom n).val.app U).hom x) a := by rw [f.comm, g.comm]
          _ = _ := by
            exact congrArg (fun q ↦ q a)
              ((N.smul n m U).map_add _ _).symm }

/-- Negation of graded-module morphisms is computed in every degree. -/
instance instNegHom {𝒜 : GradedAlgebraSheaf 𝒪 ι} (M N : Mod(𝒜)) : Neg (Hom M N) where
  neg f :=
    { hom := fun n ↦ -f.hom n
      comm := by
        intro n m U x a
        change -((f.hom (n + m)).val.app U).hom (M.smul n m U x a) =
          N.smul n m U (-((f.hom n).val.app U).hom x) a
        calc
          _ = -N.smul n m U (((f.hom n).val.app U).hom x) a := by rw [f.comm]
          _ = _ := by
            exact congrArg (fun q ↦ q a)
              ((N.smul n m U).map_neg _).symm }

/-- Subtraction of graded-module morphisms is computed in every degree. -/
instance instSubHom {𝒜 : GradedAlgebraSheaf 𝒪 ι} (M N : Mod(𝒜)) : Sub (Hom M N) where
  sub f g :=
    { hom := fun n ↦ f.hom n - g.hom n
      comm := by
        intro n m U x a
        change ((f.hom (n + m)).val.app U).hom (M.smul n m U x a) -
            ((g.hom (n + m)).val.app U).hom (M.smul n m U x a) =
          N.smul n m U (((f.hom n).val.app U).hom x - ((g.hom n).val.app U).hom x) a
        calc
          _ = N.smul n m U (((f.hom n).val.app U).hom x) a -
              N.smul n m U (((g.hom n).val.app U).hom x) a := by rw [f.comm, g.comm]
          _ = _ := by
            exact congrArg (fun q ↦ q a)
              ((N.smul n m U).map_sub _ _).symm }

/-- Natural scalar multiplication of graded-module morphisms is computed in every degree. -/
instance instSMulNatHom {𝒜 : GradedAlgebraSheaf 𝒪 ι} (M N : Mod(𝒜)) :
    SMul ℕ (Hom M N) where
  smul k f :=
    { hom := fun n ↦ k • f.hom n
      comm := by
        intro n m U x a
        induction k with
        | zero =>
            change ((0 : M (n + m) ⟶ N (n + m)).val.app U).hom (M.smul n m U x a) =
              N.smul n m U (((0 : M n ⟶ N n).val.app U).hom x) a
            change 0 = N.smul n m U 0 a
            exact congrArg (fun q ↦ q a) ((N.smul n m U).map_zero).symm
        | succ k ih => simp [succ_nsmul, map_add, f.comm, ih] }

/-- Integer scalar multiplication of graded-module morphisms is computed in every degree. -/
instance instSMulIntHom {𝒜 : GradedAlgebraSheaf 𝒪 ι} (M N : Mod(𝒜)) :
    SMul ℤ (Hom M N) where
  smul k f :=
    { hom := fun n ↦ k • f.hom n
      comm := by
        intro n m U x a
        have h₁ : (k • f.hom (n + m)).val = k • (f.hom (n + m)).val := by
          exact (SheafOfModules.forget _).map_zsmul
        have h₂ : (k • f.hom n).val = k • (f.hom n).val := by
          exact (SheafOfModules.forget _).map_zsmul
        rw [h₁, h₂]
        rw [PresheafOfModules.zsmul_app, PresheafOfModules.zsmul_app]
        simp only [ModuleCat.hom_zsmul, LinearMap.smul_apply, map_zsmul, f.comm]
    }

/-- Graded-module morphisms inherit their additive commutative group from degreewise maps. -/
instance instAddCommGroupHom {𝒜 : GradedAlgebraSheaf 𝒪 ι} (M N : Mod(𝒜)) :
    AddCommGroup (Hom M N) :=
  Function.Injective.addCommGroup
    (fun f : Hom M N ↦ f.hom)
    hom_family_injective
    rfl
    (fun _ _ ↦ rfl)
    (fun _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)

/-- The zero graded-module morphism has zero components. -/
@[simp]
theorem zero_hom {𝒜 : GradedAlgebraSheaf 𝒪 ι} (M N : Mod(𝒜)) (n : ι) :
    (0 : Hom M N).hom n = 0 := rfl

/-- Addition of graded-module morphisms adds their components. -/
@[simp]
theorem add_hom {𝒜 : GradedAlgebraSheaf 𝒪 ι} {M N : Mod(𝒜)}
    (f g : Hom M N) (n : ι) : (f + g).hom n = f.hom n + g.hom n := rfl

/-- Negation of a graded-module morphism negates its components. -/
@[simp]
theorem neg_hom {𝒜 : GradedAlgebraSheaf 𝒪 ι} {M N : Mod(𝒜)}
    (f : Hom M N) (n : ι) : (-f).hom n = -f.hom n := rfl

/-- Subtraction of graded-module morphisms subtracts their components. -/
@[simp]
theorem sub_hom {𝒜 : GradedAlgebraSheaf 𝒪 ι} {M N : Mod(𝒜)}
    (f g : Hom M N) (n : ι) : (f - g).hom n = f.hom n - g.hom n := rfl

/-- Natural scalar multiplication of a graded-module morphism scales its components. -/
@[simp]
theorem nsmul_hom {𝒜 : GradedAlgebraSheaf 𝒪 ι} {M N : Mod(𝒜)}
    (k : ℕ) (f : Hom M N) (n : ι) : (k • f).hom n = k • f.hom n := rfl

/-- Integer scalar multiplication of a graded-module morphism scales its components. -/
@[simp]
theorem zsmul_hom {𝒜 : GradedAlgebraSheaf 𝒪 ι} {M N : Mod(𝒜)}
    (k : ℤ) (f : Hom M N) (n : ι) : (k • f).hom n = k • f.hom n := rfl

/-- Graded module sheaves form a preadditive category with degreewise Hom operations. -/
instance instPreadditive (𝒜 : GradedAlgebraSheaf 𝒪 ι) : Preadditive (Mod(𝒜)) where
  homGroup M N := instAddCommGroupHom M N
  add_comp := by
    intro P Q R f g h
    apply hom_family_injective
    funext n
    exact Preadditive.add_comp _ _ _ _ _ _
  comp_add := by
    intro P Q R f g h
    apply hom_family_injective
    funext n
    exact Preadditive.comp_add _ _ _ _ _ _

end SheafOfModules.RingedSite.GradedModuleSheaf
