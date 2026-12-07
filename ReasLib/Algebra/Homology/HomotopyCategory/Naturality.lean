module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Natural isomorphisms on homotopy categories

The natural-isomorphism construction below is vendored from
`Mathlib.Algebra.Homology.HomotopyCategory` at commit `d0207795ac79`, with the same
binders, hypotheses and definition body. It stays here because this migration's scope
does not include a new Compat module; register this exact copy in the vendored allowlist.
At the next mathlib bump, remove the vendored declaration (including its generated simp
lemmas) and turn this module into an import/alias facade for the upstream owner.
-/

open CategoryTheory

universe v u

namespace CategoryTheory

variable {ι : Type*} {V : Type u} [Category.{v} V] [Preadditive V]
  {W : Type*} [Category* W] [Preadditive W]

/-- A natural isomorphism induces a natural isomorphism between
  the induced functors on the homotopy category. -/
@[stacks 014X "naturality of the induced homotopy-category functor", simps!]
def NatIso.mapHomotopyCategory {F G : V ⥤ W} [F.Additive] [G.Additive] (e : F ≅ G)
    (c : ComplexShape ι) : F.mapHomotopyCategory c ≅ G.mapHomotopyCategory c :=
  Quotient.natIsoLift _ (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e c)
    (HomotopyCategory.quotient W c))

namespace NatIso.mapHomotopyCategory

/-- The forward map of `NatIso.mapHomotopyCategory` is induced by the forward ambient
natural transformation. -/
@[simp]
theorem hom {F G : V ⥤ W} [F.Additive] [G.Additive]
    (e : F ≅ G) (c : ComplexShape ι) :
    (NatIso.mapHomotopyCategory e c).hom =
      NatTrans.mapHomotopyCategory e.hom c := by
  apply NatTrans.ext
  funext K
  cases K
  rfl

/-- The inverse map of `NatIso.mapHomotopyCategory` is induced by the inverse ambient
natural transformation. -/
@[simp]
theorem inv {F G : V ⥤ W} [F.Additive] [G.Additive]
    (e : F ≅ G) (c : ComplexShape ι) :
    (NatIso.mapHomotopyCategory e c).inv =
      NatTrans.mapHomotopyCategory e.inv c := by
  apply NatTrans.ext
  funext K
  cases K
  rfl

/-- The forward component of `NatIso.mapHomotopyCategory` is the corresponding component
of `NatTrans.mapHomotopyCategory`. -/
@[simp]
theorem hom_app {F G : V ⥤ W} [F.Additive] [G.Additive]
    (e : F ≅ G) (c : ComplexShape ι)
    (K : HomologicalComplex V c) :
    (NatIso.mapHomotopyCategory e c).hom.app
        ((HomotopyCategory.quotient V c).obj K) =
      (NatTrans.mapHomotopyCategory e.hom c).app
        ((HomotopyCategory.quotient V c).obj K) := rfl

/-- The inverse component of `NatIso.mapHomotopyCategory` is the corresponding component
of `NatTrans.mapHomotopyCategory`. -/
@[simp]
theorem inv_app {F G : V ⥤ W} [F.Additive] [G.Additive]
    (e : F ≅ G) (c : ComplexShape ι)
    (K : HomologicalComplex V c) :
    (NatIso.mapHomotopyCategory e c).inv.app
        ((HomotopyCategory.quotient V c).obj K) =
      (NatTrans.mapHomotopyCategory e.inv c).app
        ((HomotopyCategory.quotient V c).obj K) := rfl

end NatIso.mapHomotopyCategory



end CategoryTheory
