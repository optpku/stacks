module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Algebra
import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact

/-!
# Differential graded module sheaves

This leaf owns right modules over a differential graded algebra sheaf on an arbitrary ringed site,
together with their category and the forgetful functor to cochain complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {𝒪 : Sheaf J CommRingCat.{w}}

-- Local declaration justification (parser conflict): this lexical alias avoids introducing a
-- public `Mod(𝒪)` notation overlapping the established differential-graded `Mod(...)` scope; it
-- carries no local choice or instance.
local notation "ModO" => ringedSiteModuleCategory J 𝒪
-- Local declaration justification (parser conflict): this complex alias is tied to the preceding
-- ambient-module parser boundary and carries no local choice or instance.
local notation "CpxO" => CochainComplex ModO ℤ

/-- A differential graded `𝒜`-module sheaf is a cochain complex of
`𝒪`-modules with a degreewise right `𝒜`-action satisfying associativity, the unit law, and the
Leibniz rule. -/
@[stacks 0FRI]
structure DifferentialGradedModule (𝒜 : DGA(𝒪)) where
  /-- The underlying cochain complex of `𝒪`-modules. -/
  toComplex : CpxO
  /-- The degreewise right action. -/
  smul : ∀ n m : ℤ, tensorObj (toComplex.X n) (𝒜.toComplex.X m) ⟶ toComplex.X (n + m)
  /-- Compatibility of the action with multiplication on `𝒜`. -/
  smul_assoc :
    ∀ n m k : ℤ,
      (α_ (toComplex.X n) (𝒜.toComplex.X m) (𝒜.toComplex.X k)).hom ≫
          (toComplex.X n ◁ 𝒜.mul m k) ≫
          smul n (m + k) =
        (smul n m ▷ 𝒜.toComplex.X k) ≫
          smul (n + m) k ≫
          eqToHom (congrArg toComplex.X (Int.add_assoc n m k))
  /-- The unit of `𝒜` acts by the identity. -/
  one_smul :
    ∀ n : ℤ,
      (ρ_ (toComplex.X n)).hom =
        (toComplex.X n ◁ 𝒜.one) ≫
          smul n 0 ≫
          eqToHom (congrArg toComplex.X (add_zero n))
  /-- Compatibility of the differential with the action. -/
  d_smul :
    ∀ n m : ℤ,
      smul n m ≫ toComplex.d (n + m) (n + m + 1) =
        ((toComplex.d n (n + 1)) ▷ 𝒜.toComplex.X m) ≫
          smul (n + 1) m ≫
          eqToHom
            (congrArg toComplex.X
              ((Int.add_assoc n 1 m).trans
                ((congrArg (fun p : ℤ ↦ n + p) (Int.add_comm 1 m)).trans
                  (Int.add_assoc n m 1).symm))) +
        n.negOnePow •
          ((toComplex.X n ◁ 𝒜.toComplex.d m (m + 1)) ≫
            smul n (m + 1) ≫
            eqToHom
              (congrArg toComplex.X
                (Int.add_assoc n m 1).symm))

namespace DifferentialGradedModule

/-- Scoped notation for differential graded right module sheaves. -/
scoped[SheafOfModules.RingedSite.DifferentialGradedModule] notation:max
    "Mod(" 𝒜:arg ", " "d" ")" =>
  _root_.SheafOfModules.RingedSite.DifferentialGradedModule 𝒜

end DifferentialGradedModule

open scoped SheafOfModules.RingedSite.DifferentialGradedModule

/-- A differential graded module sheaf coerces to its underlying cochain complex. -/
instance instCoeOutDifferentialGradedModule (𝒜 : DGA(𝒪)) :
    CoeOut (Mod(𝒜, d)) CpxO where
  coe ℳ := ℳ.toComplex

namespace DifferentialGradedModule

/-- A differential graded module sheaf evaluates degreewise on its underlying cochain complex. -/
instance instCoeFun {𝒜 : DGA(𝒪)} :
    CoeFun (Mod(𝒜, d)) (fun _ ↦ ℤ → ModO) where
  coe ℳ := ℳ.toComplex.X

/-- Coercion of a differential graded module sheaf recovers its degree-`n` component. -/
@[simp]
theorem coe_apply {𝒜 : DGA(𝒪)} (ℳ : Mod(𝒜, d)) (n : ℤ) :
    ℳ n = ℳ.toComplex.X n := rfl

/-- The underlying cochain complex evaluates to the degree-`n` component of the module sheaf. -/
theorem toComplex_X {𝒜 : DGA(𝒪)} (ℳ : Mod(𝒜, d)) (n : ℤ) :
    ℳ.toComplex.X n = ℳ n := rfl

/-- A homomorphism of differential graded `𝒜`-module sheaves is a
cochain map compatible with the right action. -/
@[stacks 0FRI, ext]
structure Hom {𝒜 : DGA(𝒪)} (ℳ N : Mod(𝒜, d)) where
  /-- The underlying morphism of cochain complexes. -/
  toCochainMap : ℳ.toComplex ⟶ N.toComplex
  /-- Compatibility with the right `𝒜`-action. -/
  comm :
    ∀ n m : ℤ,
      ℳ.smul n m ≫ toCochainMap.f (n + m) =
        ((toCochainMap.f n) ▷ 𝒜.toComplex.X m) ≫ N.smul n m

/-- A differential graded module homomorphism coerces to its underlying cochain map. -/
instance instCoeOutHom {𝒜 : DGA(𝒪)} (ℳ N : Mod(𝒜, d)) :
    CoeOut (Hom ℳ N) (ℳ.toComplex ⟶ N.toComplex) where
  coe f := f.toCochainMap

/-- A differential graded module homomorphism evaluates degreewise. -/
instance instCoeFunHom {𝒜 : DGA(𝒪)} {ℳ N : Mod(𝒜, d)} :
    CoeFun (Hom ℳ N) (fun _ ↦ ∀ n : ℤ, ℳ n ⟶ N n) where
  coe f := f.toCochainMap.f

/-- Coercion of a differential graded module homomorphism recovers its degree-`n` component. -/
@[simp]
theorem hom_coe_apply {𝒜 : DGA(𝒪)} {ℳ N : Mod(𝒜, d)} (f : Hom ℳ N) (n : ℤ) :
    f n = f.toCochainMap.f n := rfl

/-- The cochain-map component of a differential graded module homomorphism is its degreewise
component. -/
theorem toCochainMap_f {𝒜 : DGA(𝒪)} {ℳ N : Mod(𝒜, d)} (f : Hom ℳ N) (n : ℤ) :
    f.toCochainMap.f n = f n := rfl

/-- Two differential graded module homomorphisms are equal when their degreewise components
agree. -/
@[ext]
theorem hom_ext {𝒜 : DGA(𝒪)} {ℳ N : Mod(𝒜, d)} (f g : Hom ℳ N)
    (h : ∀ n : ℤ, f n = g n) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      congr 1
      apply HomologicalComplex.hom_ext
      intro n
      exact h n

/-- The underlying cochain map determines a differential graded module homomorphism. -/
theorem toCochainMap_injective {𝒜 : DGA(𝒪)} {ℳ N : Mod(𝒜, d)} :
    Function.Injective (fun f : Hom ℳ N ↦ f.toCochainMap) := by
  intro f g hfg
  apply hom_ext f g
  intro n
  exact congrArg (fun k => k.f n) hfg

namespace Hom

/-- The identity homomorphism of a differential graded module sheaf. -/
def id {𝒜 : DGA(𝒪)} (ℳ : Mod(𝒜, d)) : Hom ℳ ℳ where
  toCochainMap := 𝟙 ℳ.toComplex
  comm := by
    intro n m
    change ℳ.smul n m ≫ HomologicalComplex.Hom.f (𝟙 ℳ.toComplex) (n + m) =
      (HomologicalComplex.Hom.f (𝟙 ℳ.toComplex) n ▷ 𝒜.toComplex.X m) ≫ ℳ.smul n m
    rw [HomologicalComplex.id_f, HomologicalComplex.id_f]
    rw [MonoidalCategory.id_whiskerRight, Category.comp_id, Category.id_comp]

/-- The composite of differential graded module homomorphisms. -/
def comp {𝒜 : DGA(𝒪)} {ℳ N P : Mod(𝒜, d)} (f : Hom ℳ N) (g : Hom N P) : Hom ℳ P where
  toCochainMap := f.toCochainMap ≫ g.toCochainMap
  comm := by
    intro n m
    change ℳ.smul n m ≫ (f.toCochainMap.f (n + m) ≫ g.toCochainMap.f (n + m)) =
      ((f.toCochainMap.f n ≫ g.toCochainMap.f n) ▷ 𝒜.toComplex.X m) ≫ P.smul n m
    rw [← Category.assoc, f.comm, Category.assoc, g.comm,
      MonoidalCategory.comp_whiskerRight, Category.assoc]

/-- The underlying cochain map of the identity module homomorphism is the identity. -/
@[simp]
theorem id_toCochainMap {𝒜 : DGA(𝒪)} (ℳ : Mod(𝒜, d)) :
    (id ℳ).toCochainMap = 𝟙 ℳ.toComplex := rfl

/-- The degree-`n` component of the identity module homomorphism is the identity. -/
@[simp]
theorem id_apply {𝒜 : DGA(𝒪)} (ℳ : Mod(𝒜, d)) (n : ℤ) :
    id ℳ n = 𝟙 (ℳ n) := by rfl

/-- The underlying cochain map of a composite is the composite of underlying cochain maps. -/
@[simp]
theorem comp_toCochainMap {𝒜 : DGA(𝒪)} {ℳ N P : Mod(𝒜, d)}
    (f : Hom ℳ N) (g : Hom N P) :
    (comp f g).toCochainMap = f.toCochainMap ≫ g.toCochainMap := rfl

/-- The degree-`n` component of a composite is the composite of degree-`n` components. -/
@[simp]
theorem comp_apply {𝒜 : DGA(𝒪)} {ℳ N P : Mod(𝒜, d)}
    (f : Hom ℳ N) (g : Hom N P) (n : ℤ) :
    comp f g n = f n ≫ g n := by rfl

end Hom

/-- The zero compatible cochain map between differential graded modules. -/
instance instZeroHom {𝒜 : DGA(𝒪)} (ℳ N : Mod(𝒜, d)) : Zero (Hom ℳ N) where
  zero :=
    { toCochainMap := 0
      comm := by
        intro n m
        simp only [HomologicalComplex.zero_f, MonoidalPreadditive.zero_whiskerRight,
          comp_zero, zero_comp] }

/-- Compatible cochain maps make differential graded module sheaves into a category. -/
instance instCategory (𝒜 : DGA(𝒪)) : Category (Mod(𝒜, d)) where
  Hom ℳ N := Hom ℳ N
  id := Hom.id
  comp := Hom.comp
  id_comp := by
    intro ℳ N f
    apply toCochainMap_injective
    change 𝟙 ℳ.toComplex ≫ f.toCochainMap = f.toCochainMap
    exact Category.id_comp _
  comp_id := by
    intro ℳ N f
    apply toCochainMap_injective
    change f.toCochainMap ≫ 𝟙 N.toComplex = f.toCochainMap
    exact Category.comp_id _
  assoc := by
    intro ℳ N P Q f g h
    apply toCochainMap_injective
    change (f.toCochainMap ≫ g.toCochainMap) ≫ h.toCochainMap =
      f.toCochainMap ≫ (g.toCochainMap ≫ h.toCochainMap)
    exact Category.assoc _ _ _

/-- Differential graded module sheaves have canonical zero morphisms induced by zero cochain
maps. -/
@[stacks 0FSC "zero morphisms of differential graded modules"]
noncomputable instance hasZeroMorphisms (𝒜 : DGA(𝒪)) : HasZeroMorphisms Mod(𝒜, d) where
  zero ℳ N := instZeroHom ℳ N
  comp_zero := by
    intro ℳ N f P
    apply toCochainMap_injective
    change f.toCochainMap ≫ 0 = 0
    exact comp_zero
  zero_comp := by
    intro ℳ N P f
    apply toCochainMap_injective
    change 0 ≫ f.toCochainMap = 0
    exact zero_comp

/-- The underlying cochain map of the zero DG-module morphism is zero. -/
@[simp]
theorem zero_toCochainMap {𝒜 : DGA(𝒪)} (ℓ N : Mod(𝒜, d)) :
    (0 : ℓ ⟶ N).toCochainMap = 0 := rfl

/-- The category of differential graded `𝒜`-module sheaves. -/
@[stacks 0FRI]
abbrev moduleCategory (𝒜 : DGA(𝒪)) := Mod(𝒜, d)

/-- The named module category is definitionally the bundled differential graded module type. -/
@[simp]
theorem moduleCategory_def (𝒜 : DGA(𝒪)) :
    moduleCategory 𝒜 = Mod(𝒜, d) := rfl

/-- Forget the differential graded module structure while retaining the cochain complex. -/
def forgetToComplex (𝒜 : DGA(𝒪)) : Mod(𝒜, d) ⥤ CpxO where
  obj ℳ := ℳ.toComplex
  map f := f.toCochainMap
  map_id := by intro ℳ; rfl
  map_comp := by intro ℳ N P f g; rfl

/-- Forgetting a differential graded module sheaf recovers its underlying cochain complex. -/
@[simp]
theorem forgetToComplex_obj {𝒜 : DGA(𝒪)} (ℳ : Mod(𝒜, d)) :
    (forgetToComplex 𝒜).obj ℳ = ℳ.toComplex := rfl

/-- Forgetting a differential graded module map recovers its underlying cochain map. -/
@[simp]
theorem forgetToComplex_map {𝒜 : DGA(𝒪)} {ℳ N : Mod(𝒜, d)} (f : ℳ ⟶ N) :
    (forgetToComplex 𝒜).map f = f.toCochainMap := rfl

/-- The degree-`n` component of the forgotten cochain map is the original degree-`n` component. -/
@[simp]
theorem forgetToComplex_map_f {𝒜 : DGA(𝒪)} {ℳ N : Mod(𝒜, d)} (f : ℳ ⟶ N) (n : ℤ) :
    ((forgetToComplex 𝒜).map f).f n = f.toCochainMap.f n := rfl

/-- Forgetting to cochain complexes is faithful. -/
instance forgetToComplex_faithful (𝒜 : DGA(𝒪)) : Functor.Faithful (forgetToComplex 𝒜) where
  map_injective := by
    intro ℳ N f g h
    apply hom_ext
    intro n
    exact congrArg (fun k => k.f n) h

end DifferentialGradedModule

end

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}

namespace DifferentialGradedModule

/-- The regular right differential graded module of an algebra sheaf has the algebra's
underlying cochain complex and multiplication as its right action. -/
@[reducible]
def regular (𝒜 : DGA(𝒪)) : DifferentialGradedModule 𝒜 where
  toComplex := 𝒜.toComplex
  smul := 𝒜.mul
  smul_assoc := 𝒜.mul_assoc
  one_smul := 𝒜.mul_one
  d_smul := 𝒜.d_mul

end DifferentialGradedModule

end

end SheafOfModules.RingedSite
