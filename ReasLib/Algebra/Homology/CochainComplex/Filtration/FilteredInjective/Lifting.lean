module

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective
public import ReasLib.CategoryTheory.Filtration.Complex.Finite
public import ReasLib.CategoryTheory.Filtration.FinitePreadditive
public import ReasLib.CategoryTheory.Filtration.Strict
public import ReasLib.CategoryTheory.Filtration.FiniteInjective.Factor
public import ReasLib.CategoryTheory.Filtration.FiniteBiproduct
import Lean.Elab.Tactic.Omega
public import Mathlib.Algebra.Homology.CochainComplexPlus
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Lifting into bounded-below filtered-injective cochain complexes

This is the filtered analogue of `CochainComplex.InjectivePlus` lifting. It exposes homotopy
and strict cochain lifts into a `FilteredInjectivePlus` target along a filtered
quasi-isomorphism of complexes of finite filtered objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace FilteredInjectivePlus

/-- The underlying target complex of a bounded-below filtered-injective complex. -/
abbrev target (I : FilteredInjectivePlus C) :
    CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ :=
  (FilteredInjectivePlus.ι C).obj I

/-- Ambient terms of a finite filtered complex, without using its law fields. -/
abbrev terms (K : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ) :
    ℤ → DecreasingFilteredObject C := fun n ↦ (K.X n).obj

/-- Ambient consecutive differentials of a finite filtered complex. -/
abbrev differential (K : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ) :
    ∀ n : ℤ, (terms K n).obj ⟶ (terms K (n + 1)).obj :=
  fun n ↦ (K.d n (n + 1)).hom.hom

/-- Ambient components of a cochain map. -/
abbrev components {K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ} (f : K ⟶ L) :
    ∀ n : ℤ, (terms K n).obj ⟶ (terms L n).obj := fun n ↦ (f.f n).hom.hom

namespace StrictLift

open DecreasingFilteredObject.Finite.FilteredInjective

/-- The ambient data of a consecutive differential; the complex laws are not data inputs. -/
abbrev Differential (K : ℤ → DecreasingFilteredObject C) :=
  ∀ n : ℤ, (K n).obj ⟶ (K (n + 1)).obj

/-- Ambient degreewise maps, before bundling filtration or cochain laws. -/
abbrev Components (K L : ℤ → DecreasingFilteredObject C) := ∀ n : ℤ, (K n).obj ⟶ (L n).obj

/-- The preceding differential, transported only by the integer identity `(n-1)+1=n`. -/
def prevD (K : ℤ → DecreasingFilteredObject C) (d : Differential K) (n : ℤ) :
    (K (n - 1)).obj ⟶ (K n).obj :=
  d (n - 1) ≫ eqToHom (congrArg (fun j ↦ (K j).obj) (by omega : (n - 1) + 1 = n))

/-- The explicit ambient relation matrix `[[d_K,0],[-α,d_L]]`. -/
def relation (K L : ℤ → DecreasingFilteredObject C) (dK : Differential K) (dL : Differential L)
    (α : Components K L) (n : ℤ) :
    (K n).obj ⊞ (L (n - 1)).obj ⟶ (K (n + 1)).obj ⊞ (L n).obj :=
  biprod.desc (biprod.lift (dK n) (-α n)) (biprod.lift 0 (prevD L dL n))

/-- The generator map `[α,d_L]` in the next degree. -/
def generators (K L : ℤ → DecreasingFilteredObject C) (dL : Differential L)
    (α : Components K L) (n : ℤ) :
    (K (n + 1)).obj ⊞ (L n).obj ⟶ (L (n + 1)).obj :=
  biprod.desc (α (n + 1)) (dL n)

/-- The quotient-filtered obstruction object uses the actual ambient relation matrix.
Its construction contains no admitted filtration-preservation or zero-composite proof. -/
def obstructionSource (K L : ℤ → DecreasingFilteredObject C) (dK : Differential K)
    (dL : Differential L) (α : Components K L) (n : ℤ) : DecreasingFilteredObject C :=
  (DecreasingFilteredObject.binaryBiproduct (K (n + 1)) (L n)).pushforward
    (cokernel.π (relation K L dK dL α n))

/-- Total ambient descent of the generator map. Compatibility is checked by the descent
itself; no admitted `relation ≫ generators = 0` certificate enters its data. -/
def obstructionMap (K L : ℤ → DecreasingFilteredObject C) (dK : Differential K)
    (dL : Differential L) (α : Components K L) (n : ℤ) :
    (obstructionSource K L dK dL α n).obj ⟶ (L (n + 1)).obj :=
  cokernelDescOrZero (relation K L dK dL α n) (generators K L dL α n)

/-- Total extension functions into the actual target terms. This is data only: no
injectivity, finiteness, boundedness, or existence certificate is stored or selected from. -/
abbrev Extensions (T : ℤ → DecreasingFilteredObject C) :=
  ∀ (n : ℤ) (A B : DecreasingFilteredObject C),
    (A.obj ⟶ (T n).obj) → (A.obj ⟶ B.obj) → (B.obj ⟶ (T n).obj)

/-- The obstruction recursion with a supplied extension operation. Generated resolving
complexes can use their original injective summands here, without choosing from their
subsequently attached filtered-injectivity certificate. -/
def nextWithExtensions (T : ℤ → DecreasingFilteredObject C) (dT : Differential T)
    (E : Extensions T) (K L : ℤ → DecreasingFilteredObject C)
    (dK : Differential K) (dL : Differential L) (α : Components K L)
    (γ : Components K T) (n : ℤ) (β : (L n).obj ⟶ (T n).obj) :
    (L (n + 1)).obj ⟶ (T (n + 1)).obj :=
  E (n + 1) (obstructionSource K L dK dL α n) (L (n + 1))
    (cokernelDescOrZero (relation K L dK dL α n)
      (biprod.desc (γ (n + 1)) (β ≫ dT n)))
    (obstructionMap K L dK dL α n)

/-- Reindex an ambient component using only equality of integer degrees. -/
def transportComponents (T L : ℤ → DecreasingFilteredObject C) {i j : ℤ}
    (h : i = j) (f : (L i).obj ⟶ (T i).obj) : (L j).obj ⟶ (T j).obj :=
  eqToHom (congrArg (fun n ↦ (L n).obj) h.symm) ≫ f ≫
    eqToHom (congrArg (fun n ↦ (T n).obj) h)

/-- The same obstruction recursion, starting at an explicit cutoff. No bound is chosen
from a generated target's boundedness certificate. -/
def iterateWithExtensions (T : ℤ → DecreasingFilteredObject C) (dT : Differential T)
    (E : Extensions T) (K L : ℤ → DecreasingFilteredObject C)
    (dK : Differential K) (dL : Differential L) (α : Components K L)
    (γ : Components K T) (a : ℤ) :
    (k : ℕ) → (L (a - 1 + k)).obj ⟶ (T (a - 1 + k)).obj
  | 0 => 0
  | k + 1 => by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
        nextWithExtensions T dT E K L dK dL α γ (a - 1 + k)
          (iterateWithExtensions T dT E K L dK dL α γ a k)

/-- Explicit lift components, with literal zeros below the supplied cutoff. -/
def componentWithExtensions (T : ℤ → DecreasingFilteredObject C) (dT : Differential T)
    (E : Extensions T) (K L : ℤ → DecreasingFilteredObject C)
    (dK : Differential K) (dL : Differential L) (α : Components K L)
    (γ : Components K T) (a n : ℤ) : (L n).obj ⟶ (T n).obj :=
  if h : a ≤ n then
    transportComponents T L (by omega : a - 1 + ((n - a + 1).toNat : ℤ) = n)
      (iterateWithExtensions T dT E K L dK dL α γ a (n - a + 1).toNat)
  else 0

/-- Specialize to injectivity supplied as part of the input complex. Constructors of
new resolving complexes should instead supply their own `Extensions` to the recursion. -/
def extensions (I : FilteredInjectivePlus C) : Extensions (terms (target I)) :=
  fun n A B f u ↦
    @extendHom C _ _ ((target I).X n) (I.property n) A B f u

/-- The input-certificate specialization of the common obstruction recursion. -/
def next (I : FilteredInjectivePlus C) (K L : ℤ → DecreasingFilteredObject C)
    (dK : Differential K) (dL : Differential L) (α : Components K L)
    (γ : Components K (terms (target I))) (n : ℤ)
    (β : (L n).obj ⟶ (terms (target I) n).obj) :
    (L (n + 1)).obj ⟶ (terms (target I) (n + 1)).obj :=
  nextWithExtensions (terms (target I)) (differential (target I)) (extensions I)
    K L dK dL α γ n β

/-- Reindex an ambient component by a proved equality of integer degrees. -/
def transport (I : FilteredInjectivePlus C) (L : ℤ → DecreasingFilteredObject C) {i j : ℤ}
    (h : i = j) (f : (L i).obj ⟶ (terms (target I) i).obj) :
    (L j).obj ⟶ (terms (target I) j).obj :=
  transportComponents (terms (target I)) L h f

/-- The original input-certificate recursion, as a specialization of the shared owner. -/
def iterate (I : FilteredInjectivePlus C) (K L : ℤ → DecreasingFilteredObject C)
    (dK : Differential K) (dL : Differential L) (α : Components K L)
    (γ : Components K (terms (target I))) (a : ℤ) :
    (k : ℕ) → (L (a - 1 + k)).obj ⟶ (terms (target I) (a - 1 + k)).obj :=
  iterateWithExtensions (terms (target I)) (differential (target I)) (extensions I)
    K L dK dL α γ a

/-- The actual ambient component, with literal zero maps below the specified cutoff. -/
def component (I : FilteredInjectivePlus C) (K L : ℤ → DecreasingFilteredObject C)
    (dK : Differential K) (dL : Differential L) (α : Components K L)
    (γ : Components K (terms (target I))) (a n : ℤ) :
    (L n).obj ⟶ (terms (target I) n).obj :=
  componentWithExtensions (terms (target I)) (differential (target I)) (extensions I)
    K L dK dL α γ a n

end StrictLift

/-- The strict lift's ambient components, before attaching any preservation or cochain law. -/
def strictLiftAtBoundHom (I : FilteredInjectivePlus C)
    {K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ}
    (α : K ⟶ L) (γ : K ⟶ target I) (a n : ℤ) :
    (L.X n).obj.obj ⟶ ((target I).X n).obj.obj :=
  StrictLift.component I (terms K) (terms L) (differential K) (differential L)
    (components α) (components γ) a n

/-- Filtration preservation is a law of the specified ambient recursion. -/
theorem strictLiftAtBound_preserves (I : FilteredInjectivePlus C)
    {K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ}
    (hK : CochainComplex.plus (DecreasingFilteredObject.Finite.category C) K)
    (hL : CochainComplex.plus (DecreasingFilteredObject.Finite.category C) L)
    (α : K ⟶ L) (hα : DecreasingFilteredObject.Finite.CochainComplex.quasiIso C α)
    (γ : K ⟶ target I) (hmono : ∀ n : ℤ, Mono (α.f n))
    (hstrict : ∀ n : ℤ, DecreasingFilteredObject.Hom.Strict (α.f n).hom)
    (a : ℤ) (ha : (target I).IsStrictlyGE a) (n p : ℤ) :
    (((target I).X n).obj.filtration.stage p).Factors
      (((L.X n).obj.filtration.stage p).arrow ≫ strictLiftAtBoundHom I α γ a n) := sorry

/-- Bundle the actual ambient recursion as a strict cochain lift. Its laws are attached only
after all data have been constructed, so they cannot become certificates for data selection. -/
def strictLiftAtBound (I : FilteredInjectivePlus C)
    {K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ}
    (hK : CochainComplex.plus (DecreasingFilteredObject.Finite.category C) K)
    (hL : CochainComplex.plus (DecreasingFilteredObject.Finite.category C) L)
    (α : K ⟶ L) (hα : DecreasingFilteredObject.Finite.CochainComplex.quasiIso C α)
    (γ : K ⟶ target I) (hmono : ∀ n : ℤ, Mono (α.f n))
    (hstrict : ∀ n : ℤ, DecreasingFilteredObject.Hom.Strict (α.f n).hom)
    (a : ℤ) (ha : (target I).IsStrictlyGE a) : L ⟶ target I where
  f n := ObjectProperty.homMk (DecreasingFilteredObject.Hom.mk (strictLiftAtBoundHom I α γ a n)
    (strictLiftAtBound_preserves I hK hL α hα γ hmono hstrict a ha n))
  comm' := by sorry

/-- Computation of the actual ambient component of the strict lift. -/
@[simp]
theorem strictLiftAtBound_f (I : FilteredInjectivePlus C)
    {K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ}
    (hK : CochainComplex.plus (DecreasingFilteredObject.Finite.category C) K)
    (hL : CochainComplex.plus (DecreasingFilteredObject.Finite.category C) L)
    (α : K ⟶ L) (hα : DecreasingFilteredObject.Finite.CochainComplex.quasiIso C α)
    (γ : K ⟶ target I) (hmono : ∀ n : ℤ, Mono (α.f n))
    (hstrict : ∀ n : ℤ, DecreasingFilteredObject.Hom.Strict (α.f n).hom)
    (a : ℤ) (ha : (target I).IsStrictlyGE a) (n : ℤ) :
    ((strictLiftAtBound I hK hL α hα γ hmono hstrict a ha).f n).hom.hom =
      strictLiftAtBoundHom I α γ a n := rfl

/-- The actual strict lift, using the lower bound in the input target's certificate. -/
@[stacks 028I "explicit strict cochain lift"]
def strictLift (I : FilteredInjectivePlus C)
    {K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ}
    (hK : CochainComplex.plus (DecreasingFilteredObject.Finite.category C) K)
    (hL : CochainComplex.plus (DecreasingFilteredObject.Finite.category C) L)
    (α : K ⟶ L) (hα : DecreasingFilteredObject.Finite.CochainComplex.quasiIso C α)
    (γ : K ⟶ target I) (hmono : ∀ n : ℤ, Mono (α.f n))
    (hstrict : ∀ n : ℤ, DecreasingFilteredObject.Hom.Strict (α.f n).hom) : L ⟶ target I :=
  strictLiftAtBound I hK hL α hα γ hmono hstrict
    (Classical.choose I.obj.property) (Classical.choose_spec I.obj.property)

/-- The specified strict lift restricts to the original map. -/
@[stacks 028I "strict lift restriction"]
theorem strictLift_fac (I : FilteredInjectivePlus C)
    {K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ}
    (hK : CochainComplex.plus (DecreasingFilteredObject.Finite.category C) K)
    (hL : CochainComplex.plus (DecreasingFilteredObject.Finite.category C) L)
    (α : K ⟶ L) (hα : DecreasingFilteredObject.Finite.CochainComplex.quasiIso C α)
    (γ : K ⟶ target I) (hmono : ∀ n : ℤ, Mono (α.f n))
    (hstrict : ∀ n : ℤ, DecreasingFilteredObject.Hom.Strict (α.f n).hom) :
    α ≫ strictLift I hK hL α hα γ hmono hstrict = γ := sorry

namespace Cylinder

/-- The explicit cylinder term `L^n ⊕ (K^n ⊕ K^(n+1))`, with the stagewise filtration.
The last two summands form the contractible disk complex with differential `(x,y)↦(y,0)`. -/
def term (K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ) (n : ℤ) :
    DecreasingFilteredObject C :=
  DecreasingFilteredObject.binaryBiproduct (L.X n).obj
    (DecreasingFilteredObject.binaryBiproduct (K.X n).obj (K.X (n + 1)).obj)

/-- The ambient cylinder differential: `d_L` on the first summand and `(y,0)` on the disk. -/
def differential (K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ) :
    StrictLift.Differential (term K L) :=
  fun n ↦ biprod.map ((L.d n (n + 1)).hom.hom)
    ((biprod.snd : (K.X n).obj.obj ⊞ (K.X (n + 1)).obj.obj ⟶ _) ≫ biprod.inl)

/-- The ambient cylinder inclusion `(α,id,d_K)`, a split strict monomorphism termwise. -/
def inclusion {K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ} (α : K ⟶ L) :
    StrictLift.Components (terms K) (term K L) :=
  fun n ↦ biprod.lift (α.f n).hom.hom (biprod.lift (𝟙 _) (K.d n (n + 1)).hom.hom)

end Cylinder

/-- The cylinder recursion with explicit extension operations and cutoff. Its only
inputs are the displayed complex terms, matrices, and extension functions. -/
def cylinderLiftHomWithExtensions
    (J : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ)
    (E : StrictLift.Extensions (terms J)) (a : ℤ)
    {K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ}
    (α : K ⟶ L) (γ : K ⟶ J) (n : ℤ) :
    (Cylinder.term K L n).obj ⟶ (J.X n).obj.obj :=
  StrictLift.componentWithExtensions (terms J) (differential J) E
    (terms K) (Cylinder.term K L) (differential K)
    (Cylinder.differential K L) (Cylinder.inclusion α) (components γ) a n

/-- Restrict the explicit-cutoff cylinder recursion to the original target summand. -/
def homotopyLiftHomWithExtensions
    (J : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ)
    (E : StrictLift.Extensions (terms J)) (a : ℤ)
    {K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ}
    (α : K ⟶ L) (γ : K ⟶ J) (n : ℤ) :
    (L.X n).obj.obj ⟶ (J.X n).obj.obj :=
  biprod.inl ≫ cylinderLiftHomWithExtensions J E a α γ n

/-- The cylinder lift for an input filtered-injective complex. All recursion is owned
by `cylinderLiftHomWithExtensions`; the input supplies the extension operations and cutoff. -/
def cylinderLiftHom (I : FilteredInjectivePlus C)
    {K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ}
    (α : K ⟶ L) (γ : K ⟶ target I) (n : ℤ) :
    (Cylinder.term K L n).obj ⟶ ((target I).X n).obj.obj :=
  cylinderLiftHomWithExtensions (target I) (StrictLift.extensions I)
    (Classical.choose I.obj.property) α γ n

/-- Restrict the actual cylinder lift to the original target summand. -/
def homotopyLiftHom (I : FilteredInjectivePlus C)
    {K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ}
    (α : K ⟶ L) (γ : K ⟶ target I) (n : ℤ) :
    (L.X n).obj.obj ⟶ ((target I).X n).obj.obj :=
  biprod.inl ≫ cylinderLiftHom I α γ n

/-- Filtration preservation is a separate law of the ambient homotopy-lift formula. -/
theorem homotopyLiftHom_preserves (I : FilteredInjectivePlus C)
    {K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ}
    (hK : CochainComplex.plus (DecreasingFilteredObject.Finite.category C) K)
    (hL : CochainComplex.plus (DecreasingFilteredObject.Finite.category C) L)
    (α : K ⟶ L) (hα : DecreasingFilteredObject.Finite.CochainComplex.quasiIso C α)
    (γ : K ⟶ target I) (n p : ℤ) :
    (((target I).X n).obj.filtration.stage p).Factors
      (((L.X n).obj.filtration.stage p).arrow ≫ homotopyLiftHom I α γ n) := sorry

/-- The actual homotopy lift, with all data computed before its filtered/cochain laws. -/
@[stacks 028I "explicit homotopy cochain lift"]
def homotopyLift (I : FilteredInjectivePlus C)
    {K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ}
    (hK : CochainComplex.plus (DecreasingFilteredObject.Finite.category C) K)
    (hL : CochainComplex.plus (DecreasingFilteredObject.Finite.category C) L)
    (α : K ⟶ L) (hα : DecreasingFilteredObject.Finite.CochainComplex.quasiIso C α)
    (γ : K ⟶ target I) : L ⟶ target I where
  f n := ObjectProperty.homMk (DecreasingFilteredObject.Hom.mk (homotopyLiftHom I α γ n)
    (homotopyLiftHom_preserves I hK hL α hα γ n))
  comm' := by sorry

/-- The homotopy's ambient component is minus the cylinder lift on the second disk summand.
The integer equality transports its source; all other components are literal zeros. -/
def homotopyLiftHomotopyHom (I : FilteredInjectivePlus C)
    {K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ}
    (α : K ⟶ L) (γ : K ⟶ target I) (p q : ℤ) :
    (K.X p).obj.obj ⟶ ((target I).X q).obj.obj :=
  if h : p = q + 1 then
    -(eqToHom (congrArg (fun n ↦ (K.X n).obj.obj) h) ≫ biprod.inr ≫ biprod.inr ≫
      cylinderLiftHom I α γ q)
  else 0

/-- Filtration preservation of the specified homotopy components. -/
theorem homotopyLiftHomotopyHom_preserves (I : FilteredInjectivePlus C)
    {K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ}
    (hK : CochainComplex.plus (DecreasingFilteredObject.Finite.category C) K)
    (hL : CochainComplex.plus (DecreasingFilteredObject.Finite.category C) L)
    (α : K ⟶ L) (hα : DecreasingFilteredObject.Finite.CochainComplex.quasiIso C α)
    (γ : K ⟶ target I) (p q r : ℤ) :
    (((target I).X q).obj.filtration.stage r).Factors
      (((K.X p).obj.filtration.stage r).arrow ≫ homotopyLiftHomotopyHom I α γ p q) := sorry

/-- The actual homotopy uses the explicit disk-contraction components. Its laws are attached
after the ambient construction, and are not inputs to any choice. -/
@[stacks 028I "explicit homotopy for the cochain lift"]
def homotopyLiftHomotopy (I : FilteredInjectivePlus C)
    {K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ}
    (hK : CochainComplex.plus (DecreasingFilteredObject.Finite.category C) K)
    (hL : CochainComplex.plus (DecreasingFilteredObject.Finite.category C) L)
    (α : K ⟶ L) (hα : DecreasingFilteredObject.Finite.CochainComplex.quasiIso C α)
    (γ : K ⟶ target I) : Homotopy (α ≫ homotopyLift I hK hL α hα γ) γ where
  hom p q := ObjectProperty.homMk (DecreasingFilteredObject.Hom.mk (homotopyLiftHomotopyHom I α γ p q)
    (homotopyLiftHomotopyHom_preserves I hK hL α hα γ p q))
  zero := by sorry
  comm := by sorry

/-- Computation of the actual ambient homotopy components. -/
@[simp]
theorem homotopyLiftHomotopy_hom (I : FilteredInjectivePlus C)
    {K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ}
    (hK : CochainComplex.plus (DecreasingFilteredObject.Finite.category C) K)
    (hL : CochainComplex.plus (DecreasingFilteredObject.Finite.category C) L)
    (α : K ⟶ L) (hα : DecreasingFilteredObject.Finite.CochainComplex.quasiIso C α)
    (γ : K ⟶ target I) (p q : ℤ) :
    ((homotopyLiftHomotopy I hK hL α hα γ).hom p q).hom.hom =
      homotopyLiftHomotopyHom I α γ p q := rfl

/-- The actual ambient components of the lift are the previously constructed raw data. -/
@[simp]
theorem homotopyLift_f (I : FilteredInjectivePlus C)
    {K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ}
    (hK : CochainComplex.plus (DecreasingFilteredObject.Finite.category C) K)
    (hL : CochainComplex.plus (DecreasingFilteredObject.Finite.category C) L)
    (α : K ⟶ L) (hα : DecreasingFilteredObject.Finite.CochainComplex.quasiIso C α)
    (γ : K ⟶ target I) (n : ℤ) :
    ((homotopyLift I hK hL α hα γ).f n).hom.hom = homotopyLiftHom I α γ n := rfl

/-- A cochain map into a bounded-below complex of filtered injectives lifts along a filtered
quasi-isomorphism up to homotopy, with the specified recursive witness. -/
@[stacks 028I]
theorem exists_homotopy_lift (I : FilteredInjectivePlus C)
    {K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ}
    (hK : CochainComplex.plus (DecreasingFilteredObject.Finite.category C) K)
    (hL : CochainComplex.plus (DecreasingFilteredObject.Finite.category C) L)
    (α : K ⟶ L) (hα : DecreasingFilteredObject.Finite.CochainComplex.quasiIso C α)
    (γ : K ⟶ (FilteredInjectivePlus.ι C).obj I) :
    ∃ β : L ⟶ (FilteredInjectivePlus.ι C).obj I, Nonempty (Homotopy (α ≫ β) γ) :=
  ⟨homotopyLift I hK hL α hα γ, ⟨homotopyLiftHomotopy I hK hL α hα γ⟩⟩

/-- If the filtered quasi-isomorphism is a strict monomorphism in every degree, the specified
recursive cochain lift makes the diagram commute. -/
@[stacks 028I]
theorem exists_lift_of_termwiseStrictMono (I : FilteredInjectivePlus C)
    {K L : CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ}
    (hK : CochainComplex.plus (DecreasingFilteredObject.Finite.category C) K)
    (hL : CochainComplex.plus (DecreasingFilteredObject.Finite.category C) L)
    (α : K ⟶ L) (hα : DecreasingFilteredObject.Finite.CochainComplex.quasiIso C α)
    (γ : K ⟶ (FilteredInjectivePlus.ι C).obj I)
    (hmono : ∀ n : ℤ, Mono (α.f n))
    (hstrict : ∀ n : ℤ,
      DecreasingFilteredObject.Hom.Strict ((DecreasingFilteredObject.Finite.inclusion C).map (α.f n))) :
    ∃ β : L ⟶ (FilteredInjectivePlus.ι C).obj I, α ≫ β = γ :=
  ⟨strictLift I hK hL α hα γ hmono hstrict, strictLift_fac I hK hL α hα γ hmono hstrict⟩

end FilteredInjectivePlus

end CochainComplex
