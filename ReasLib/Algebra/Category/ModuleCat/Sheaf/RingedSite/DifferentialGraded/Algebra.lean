module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.ComplexShapeSigns
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSiteTensorUnit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Differential graded algebra sheaves

This leaf owns differential graded algebra objects in sheaves of modules over a commutative ring
sheaf on an arbitrary site.  It uses the canonical monoidal structure on module sheaves, while
keeping the cochain-complex differential and monoidal unit explicit rather than identifying a
differential graded algebra with an ordinary graded algebra sheaf.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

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
-- public `Mod(𝒪)` notation overlapping the established graded-module `Mod(...)` scopes; it
-- installs neither mathematical data nor typeclass instances.
local notation "ModO" => ringedSiteModuleCategory J 𝒪
-- Local declaration justification (parser conflict): this complex alias is tied to the preceding
-- ambient-module parser boundary and installs neither mathematical data nor a typeclass instance.
local notation "CpxO" => CochainComplex ModO ℤ

/-- Transport the left Leibniz term of a differential graded algebra sheaf to degree
`n + m + 1`. -/
theorem differentialGradedAlgebra_leftLeibniz_index (n m : ℤ) :
    (n + 1) + m = n + m + 1 := by omega

/-- Transport the right Leibniz term of a differential graded algebra sheaf to degree
`n + m + 1`. -/
theorem differentialGradedAlgebra_rightLeibniz_index (n m : ℤ) :
    n + (m + 1) = n + m + 1 := by omega

/-- A sheaf of differential graded `𝒪`-algebras is a cochain complex of
`𝒪`-modules equipped with degreewise multiplication, a unit, and the graded Leibniz rule. -/
@[stacks 0FRF]
structure DifferentialGradedAlgebra where
  /-- The underlying cochain complex of `𝒪`-modules. -/
  toComplex : CpxO
  /-- The degreewise multiplication map. -/
  mul : ∀ n m : ℤ, toComplex.X n ⊗ toComplex.X m ⟶ toComplex.X (n + m)
  /-- The unit map from the monoidal unit to degree zero. -/
  one : (𝟙_ ModO) ⟶ toComplex.X 0
  /-- Associativity of the multiplication. -/
  mul_assoc :
    ∀ n m k : ℤ,
      (α_ (toComplex.X n) (toComplex.X m) (toComplex.X k)).hom ≫
          (toComplex.X n ◁ mul m k) ≫
          mul n (m + k) =
        (mul n m ▷ toComplex.X k) ≫
          mul (n + m) k ≫
          eqToHom (congrArg toComplex.X (Int.add_assoc n m k))
  /-- The unit acts as a left identity. -/
  one_mul :
    ∀ n : ℤ,
      (λ_ (toComplex.X n)).hom =
        (one ▷ toComplex.X n) ≫
          mul 0 n ≫
          eqToHom (congrArg toComplex.X (zero_add n))
  /-- The unit acts as a right identity. -/
  mul_one :
    ∀ n : ℤ,
      (ρ_ (toComplex.X n)).hom =
        (toComplex.X n ◁ one) ≫
          mul n 0 ≫
          eqToHom (congrArg toComplex.X (add_zero n))
  /-- Compatibility of the differential with multiplication. -/
  d_mul :
    ∀ n m : ℤ,
      mul n m ≫ toComplex.d (n + m) (n + m + 1) =
        ((toComplex.d n (n + 1)) ▷ toComplex.X m) ≫
          mul (n + 1) m ≫
          eqToHom
            (congrArg toComplex.X
              ((Int.add_assoc n 1 m).trans
                ((congrArg (fun p : ℤ ↦ n + p) (Int.add_comm 1 m)).trans
                  (Int.add_assoc n m 1).symm))) +
        n.negOnePow •
          ((toComplex.X n ◁ toComplex.d m (m + 1)) ≫
            mul n (m + 1) ≫
            eqToHom
              (congrArg toComplex.X
                (Int.add_assoc n m 1).symm))

namespace DifferentialGradedAlgebra

/-- Scoped notation for differential graded algebra sheaves over a commutative ring sheaf. -/
scoped syntax:max "DGA(" term ")" : term

scoped macro_rules
  | `(DGA($O)) =>
    `(_root_.SheafOfModules.RingedSite.DifferentialGradedAlgebra (𝒪 := $O))

/-- The canonical coefficient-universe category of module sheaves used by differential graded
algebras and their monoidal constructions. -/
@[stacks 0FRF "ambient module category for differential graded algebras"]
abbrev moduleCategory :=
  ringedSiteModuleCategory.{u, v, w, w} J 𝒪

end DifferentialGradedAlgebra

open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra

/-- A differential graded algebra sheaf coerces to its underlying cochain complex. -/
instance instCoeOutDifferentialGradedAlgebra :
    CoeOut DGA(𝒪) CpxO where
  coe 𝒜 := 𝒜.toComplex

namespace DifferentialGradedAlgebra

/-- The underlying integer-graded object of a differential graded algebra, obtained by forgetting
its differential while retaining every homogeneous component. -/
abbrev toGradedObject (A : DGA(𝒪)) : GradedObject ℤ ModO :=
  A.toComplex.X

/-- Evaluation of the underlying graded object recovers the corresponding homogeneous part. -/
@[simp]
theorem toGradedObject_apply (A : DGA(𝒪)) (n : ℤ) :
    A.toGradedObject n = A.toComplex.X n := rfl

/-- A differential graded algebra sheaf evaluates degreewise on its underlying cochain complex. -/
instance instCoeFun : CoeFun DGA(𝒪) (fun _ ↦ ℤ → ModO) where
  coe A := A.toComplex.X

/-- Coercion of a differential graded algebra sheaf recovers its degree-`n` component. -/
@[simp]
theorem coe_apply (A : DGA(𝒪)) (n : ℤ) :
    A n = A.toComplex.X n := rfl

/-- The underlying cochain complex evaluates to the degree-`n` component of the algebra sheaf. -/
@[simp]
theorem toComplex_X (A : DGA(𝒪)) (n : ℤ) :
    A.toComplex.X n = A n := rfl

/-- A multiplication-preserving morphism of differential graded `𝒪`-algebra sheaves is a
morphism of cochain complexes compatible with the homogeneous multiplication maps. -/
@[stacks 0FRF, ext]
structure MulHom (A B : DGA(𝒪)) where
  /-- The underlying morphism of cochain complexes. -/
  hom : A.toComplex ⟶ B.toComplex
  /-- The degreewise components commute with multiplication. -/
  comm_mul :
    ∀ n m : ℤ,
      A.mul n m ≫ hom.f (n + m) =
        ((hom.f n) ▷ A.toComplex.X m) ≫
          (B.toComplex.X n ◁ hom.f m) ≫
          B.mul n m

namespace MulHom

/-- The degree-`n` component of a multiplication-preserving morphism of differential graded
algebra sheaves. -/
def component {A B : DGA(𝒪)} (f : MulHom A B) (n : ℤ) :
    A.toComplex.X n ⟶ B.toComplex.X n :=
  f.hom.f n

/-- Evaluation of a multiplication-preserving morphism recovers its degree-`n` component. -/
@[simp]
theorem component_eq {A B : DGA(𝒪)} (f : MulHom A B) (n : ℤ) :
    f.component n = f.hom.f n := rfl

/-- The underlying cochain map has the same components as the multiplication-preserving map. -/
@[simp]
theorem hom_f {A B : DGA(𝒪)} (f : MulHom A B) (n : ℤ) :
    f.hom.f n = f.component n := rfl

/-- The identity multiplication-preserving morphism of a differential graded algebra sheaf. -/
def id (A : DGA(𝒪)) : MulHom A A where
  hom := 𝟙 A.toComplex
  comm_mul := by
    intro n m
    simp only [HomologicalComplex.id_f, id_whiskerRight, whiskerLeft_id,
      Category.id_comp, Category.comp_id]

/-- The composite of multiplication-preserving morphisms of differential graded algebra sheaves. -/
def comp {A B D : DGA(𝒪)} (f : MulHom A B) (g : MulHom B D) : MulHom A D where
  hom := f.hom ≫ g.hom
  comm_mul := by
    intro n m
    simp only [HomologicalComplex.comp_f, ← tensorHom_def_assoc]
    have hf := f.comm_mul n m
    have hg := g.comm_mul n m
    simp only [← tensorHom_def_assoc] at hf hg
    rw [← Category.assoc, hf, Category.assoc, hg, ← Category.assoc,
      ← tensorHom_comp_tensorHom]

/-- The underlying cochain map of the identity multiplication-preserving map is the identity. -/
@[simp]
theorem id_hom (A : DGA(𝒪)) : (id A).hom = 𝟙 A.toComplex := rfl

/-- The underlying cochain map of a composite is the composite of underlying cochain maps. -/
@[simp]
theorem comp_hom {A B D : DGA(𝒪)} (f : MulHom A B) (g : MulHom B D) :
    (comp f g).hom = f.hom ≫ g.hom := rfl

end MulHom

/-- A unit-preserving homomorphism of differential graded `𝒪`-algebra sheaves is a
morphism of cochain complexes that preserves the unit and multiplication. -/
@[stacks 0FRF, ext]
structure Hom (A B : DGA(𝒪)) where
  /-- The underlying morphism of cochain complexes. -/
  hom : A.toComplex ⟶ B.toComplex
  /-- The degree-zero component preserves the unit map. -/
  comm_one : A.one ≫ hom.f 0 = B.one
  /-- The degreewise components commute with multiplication. -/
  comm_mul :
    ∀ n m : ℤ,
      A.mul n m ≫ hom.f (n + m) =
        ((hom.f n) ▷ A.toComplex.X m) ≫
          (B.toComplex.X n ◁ hom.f m) ≫
          B.mul n m

/-- A differential graded algebra homomorphism coerces to its underlying cochain map. -/
instance instCoeOutHom {A B : DGA(𝒪)} :
    CoeOut (Hom A B) (A.toComplex ⟶ B.toComplex) where
  coe f := f.hom

/-- A differential graded algebra homomorphism evaluates degreewise. -/
instance instCoeFunHom {A B : DGA(𝒪)} :
    CoeFun (Hom A B) (fun _ ↦ ∀ n : ℤ, A n ⟶ B n) where
  coe f := f.hom.f

/-- Coercion of a differential graded algebra homomorphism recovers its degree-`n` component. -/
@[simp]
theorem hom_coe_apply {A B : DGA(𝒪)} (f : Hom A B) (n : ℤ) :
    f n = f.hom.f n := rfl

/-- The cochain-map component of a differential graded algebra homomorphism is its degreewise
component. -/
@[simp]
theorem hom_f {A B : DGA(𝒪)} (f : Hom A B) (n : ℤ) :
    f.hom.f n = f n := rfl

namespace Hom

/-- The identity homomorphism of a differential graded algebra sheaf. -/
def id (A : DGA(𝒪)) : Hom A A where
  hom := 𝟙 A.toComplex
  comm_one := by simp only [HomologicalComplex.id_f, Category.comp_id]
  comm_mul := (MulHom.id A).comm_mul

/-- The composite of differential graded algebra homomorphisms. -/
def comp {A B D : DGA(𝒪)} (f : Hom A B) (g : Hom B D) : Hom A D where
  hom := f.hom ≫ g.hom
  comm_one := by
    simp only [HomologicalComplex.comp_f, ← Category.assoc, f.comm_one, g.comm_one]
  comm_mul := (MulHom.comp ⟨f.hom, f.comm_mul⟩ ⟨g.hom, g.comm_mul⟩).comm_mul

/-- The underlying cochain map of the identity homomorphism is the identity. -/
@[simp]
theorem id_hom (A : DGA(𝒪)) : (id A).hom = 𝟙 A.toComplex := rfl

/-- The underlying cochain map of a composite is the composite of underlying cochain maps. -/
@[simp]
theorem comp_hom {A B D : DGA(𝒪)} (f : Hom A B) (g : Hom B D) :
    (comp f g).hom = f.hom ≫ g.hom := rfl

/-- Forget unit preservation while retaining the cochain map and multiplication compatibility. -/
def toMulHom {A B : DGA(𝒪)} (f : Hom A B) : MulHom A B where
  hom := f.hom
  comm_mul := f.comm_mul

/-- Forgetting unit preservation leaves the underlying cochain map unchanged. -/
@[simp]
theorem toMulHom_hom {A B : DGA(𝒪)} (f : Hom A B) :
    f.toMulHom.hom = f.hom := rfl

/-- Forgetting unit preservation leaves every homogeneous component unchanged. -/
@[simp]
theorem toMulHom_f {A B : DGA(𝒪)} (f : Hom A B) (n : ℤ) :
    f.toMulHom.component n = f.hom.f n := rfl

/-- Forgetting unit preservation carries the unital identity to the multiplication-preserving
identity. -/
@[simp]
theorem id_toMulHom (A : DGA(𝒪)) : (id A).toMulHom = MulHom.id A := rfl

/-- Forgetting unit preservation commutes with composition. -/
@[simp]
theorem comp_toMulHom {A B D : DGA(𝒪)} (f : Hom A B) (g : Hom B D) :
    (comp f g).toMulHom = MulHom.comp f.toMulHom g.toMulHom := rfl

end Hom

/-- Two differential graded algebra homomorphisms are equal when their underlying cochain maps
agree. -/
@[ext]
theorem hom_ext {A B : DGA(𝒪)} (f g : Hom A B) (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

/-- The underlying cochain map determines a differential graded algebra homomorphism. -/
theorem hom_injective {A B : DGA(𝒪)} : Function.Injective (fun f : Hom A B ↦ f.hom) := by
  intro f g h; exact hom_ext f g h

/-- Differential graded algebra sheaves and their homomorphisms form a category. -/
instance instCategory : Category DGA(𝒪) where
  Hom A B := Hom A B
  id := Hom.id
  comp f g := Hom.comp f g
  id_comp := by
    intro A B f
    apply hom_ext
    exact Category.id_comp f.hom
  comp_id := by
    intro A B f
    apply hom_ext
    exact Category.comp_id f.hom
  assoc := by
    intro A B D E f g h
    apply hom_ext
    exact Category.assoc f.hom g.hom h.hom

/-- Forget the multiplication and unit of a differential graded algebra sheaf. -/
def forgetToComplex : DGA(𝒪) ⥤ CpxO where
  obj A := A.toComplex
  map f := f.hom
  map_id := by intro A; rfl
  map_comp := by intros; rfl

/-- Forgetting a differential graded algebra sheaf recovers its underlying cochain complex. -/
@[simp]
theorem forgetToComplex_obj (A : DGA(𝒪)) :
    forgetToComplex.obj A = A.toComplex := rfl

/-- Forgetting a differential graded algebra homomorphism recovers its underlying cochain map. -/
@[simp]
theorem forgetToComplex_map {A B : DGA(𝒪)} (f : A ⟶ B) :
    forgetToComplex.map f = f.hom := rfl

/-- The degree-`n` component of a forgotten differential graded algebra map is its original
degree-`n` component. -/
@[simp]
theorem forgetToComplex_map_f {A B : DGA(𝒪)} (f : A ⟶ B) (n : ℤ) :
    (forgetToComplex.map f).f n = f.hom.f n := rfl

/-- Forgetting to cochain complexes is faithful. -/
instance forgetToComplex_faithful :
    Functor.Faithful (forgetToComplex (J := J) (𝒪 := 𝒪)) where
  map_injective := fun h ↦ hom_ext _ _ h

/-- The unit of a differential graded algebra sheaf viewed as a map from the structure module,
using its canonical identification with the ambient monoidal unit. -/
abbrev oneFromUnitModule (A : DGA(𝒪)) : unitModule J 𝒪 ⟶ A.toComplex.X 0 :=
  unitIsoTensorUnit.hom ≫ A.one

/-- Transport a differential graded algebra structure along an isomorphism of its underlying
cochain complex, conjugating multiplication and carrying the unit forward. -/
def transport (A : DifferentialGradedAlgebra (𝒪 := 𝒪))
    (K : CochainComplex (ringedSiteModuleCategory J 𝒪) ℤ)
    (e : A.toComplex ≅ K) : DifferentialGradedAlgebra (𝒪 := 𝒪) where
  toComplex := K
  mul n m := (e.inv.f n ⊗ₘ e.inv.f m) ≫ A.mul n m ≫ e.hom.f (n + m)
  one := A.one ≫ e.hom.f 0
  mul_assoc := sorry
  one_mul := by
    intro n
    have hi (i : ℤ) : e.hom.f i ≫ e.inv.f i = 𝟙 _ :=
      (HomologicalComplex.Hom.isoApp e i).hom_inv_id
    have ih (i : ℤ) : e.inv.f i ≫ e.hom.f i = 𝟙 _ :=
      (HomologicalComplex.Hom.isoApp e i).inv_hom_id
    have hu := A.one_mul n
    rw [← tensorHom_id]
    try simp only [Category.assoc]
    rw [tensorHom_comp_tensorHom_assoc]
    simp only [Category.assoc, hi, Category.comp_id, Category.id_comp]
    rw [tensorHom_def']
    rw [eqToHom_naturality (fun i ↦ e.hom.f i) (Int.zero_add n)]
    calc
      (λ_ (K.X n)).hom =
          (𝟙_ ModO ◁ e.inv.f n) ≫ (λ_ (A.toComplex.X n)).hom ≫ e.hom.f n := by
        simp only [id_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc, ih,
          Category.comp_id]
      _ = _ := by rw [hu]; simp only [Category.assoc]
  mul_one := by
    intro n
    have hi (i : ℤ) : e.hom.f i ≫ e.inv.f i = 𝟙 _ :=
      (HomologicalComplex.Hom.isoApp e i).hom_inv_id
    have ih (i : ℤ) : e.inv.f i ≫ e.hom.f i = 𝟙 _ :=
      (HomologicalComplex.Hom.isoApp e i).inv_hom_id
    have hu := A.mul_one n
    rw [← id_tensorHom]
    try simp only [Category.assoc]
    rw [tensorHom_comp_tensorHom_assoc]
    simp only [Category.assoc, hi, Category.comp_id, Category.id_comp]
    rw [tensorHom_def]
    rw [eqToHom_naturality (fun i ↦ e.hom.f i) (Int.add_zero n)]
    calc
      (ρ_ (K.X n)).hom =
          (e.inv.f n ▷ 𝟙_ ModO) ≫ (ρ_ (A.toComplex.X n)).hom ≫ e.hom.f n := by
        simp only [whiskerRight_id, Category.assoc, Iso.inv_hom_id_assoc, ih,
          Category.comp_id]
      _ = _ := by rw [hu]; simp only [Category.assoc]
  d_mul := sorry

end DifferentialGradedAlgebra

end

end SheafOfModules.RingedSite
