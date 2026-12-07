module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.Construction
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section
noncomputable section
open CategoryTheory
universe u v
namespace DerivedCategory
section
variable {A : Type u} [CommRing A]
namespace DerivedCompletion
variable {I : Ideal A}

/-- A finitely generated ideal admits a reflector from `D(A)` onto the full subcategory of
derived-complete objects. -/
@[stacks 0G3E "existence of derived completion"]
theorem existsReflector (I : Ideal A) (hI : I.FG) :
    Nonempty (Reflector I) := ⟨Construction.reflector I hI⟩

/-- The powered-Koszul mapping-cocone reflector for a finitely generated ideal. -/
@[stacks 0G3E "selected derived-completion reflector"]
noncomputable def chosenReflector (I : Ideal A) (hI : I.FG) : Reflector I :=
  Construction.reflector I hI

/-- The selected derived-completion reflector has the defining reflection adjunction. -/
@[stacks 0G3E "selected derived-completion reflector specification"]
noncomputable def chosenReflector_spec (I : Ideal A) (hI : I.FG) :
    (chosenReflector I hI).toFullSubcategory ⊣ (derivedCompleteObjectProperty I).ι :=
  (chosenReflector I hI).adjunction

/-- The completion functor of the selected reflector is canonically isomorphic to that of any
other reflector onto the derived-complete subcategory. -/
@[stacks 0G3E "selected derived-completion reflector independence"]
noncomputable def chosenReflectorIso (I : Ideal A) (hI : I.FG) (R : Reflector I) :
    (chosenReflector I hI).completion ≅ R.completion :=
  (chosenReflector I hI).completionIso R

/-- The comparison from the selected reflector to any other reflector preserves the universal
completion map. -/
@[stacks 0G3E "selected derived-completion unit independence"]
theorem chosenReflectorIso_unit (I : Ideal A) (hI : I.FG) (R : Reflector I) :
    (chosenReflector I hI).unit ≫ (chosenReflectorIso I hI R).hom = R.unit :=
  Reflector.unit_comp_completionIso_hom _ _

end DerivedCompletion

/-- The derived-completion endofunctor selected by a finite generating proof for `I`. -/
@[stacks 0G3E "derived-completion endofunctor"]
noncomputable def derivedCompletion (I : Ideal A) (hI : I.FG) :
    DerivedCategory (ModuleCat A) ⥤ DerivedCategory (ModuleCat A) :=
  (DerivedCompletion.chosenReflector I hI).completion

/-- The derived completion of `K` with respect to a finitely generated ideal `I`. -/
@[stacks 0G3E "derived-completion object"]
noncomputable def derivedCompletionOf (I : Ideal A) (hI : I.FG)
    (K : DerivedCategory (ModuleCat A)) : DerivedCategory (ModuleCat A) :=
  (derivedCompletion I hI).obj K

-- The textbook notation records both the ideal and the finite-generation witness used by the
-- selected reflector.
notation:max K:max "^∧[" I:max ", " hI:max "]" => derivedCompletionOf I hI K

/-- The universal map from `K` to its selected derived completion. -/
@[stacks 0G3E "map to derived completion"]
noncomputable def toDerivedCompletion (I : Ideal A) (hI : I.FG)
    (K : DerivedCategory (ModuleCat A)) : K ⟶ K^∧[I, hI] :=
  (DerivedCompletion.chosenReflector I hI).unit.app K

/-- The universal maps to derived completion are functorial in the source object. -/
@[stacks 0G3E "functoriality of the map to derived completion"]
theorem toDerivedCompletion_naturality (I : Ideal A) (hI : I.FG)
    {K L : DerivedCategory (ModuleCat A)} (f : K ⟶ L) :
    f ≫ toDerivedCompletion I hI L =
      toDerivedCompletion I hI K ≫ (derivedCompletion I hI).map f :=
  (DerivedCompletion.chosenReflector I hI).unit.naturality f

/-- The selected derived completion is derived complete with respect to its defining ideal. -/
@[stacks 0G3E "derived completeness of derived completion"]
theorem derivedCompletionOf_isDerivedComplete (I : Ideal A) (hI : I.FG)
    (K : DerivedCategory (ModuleCat A)) :
    (K^∧[I, hI]).IsDerivedCompleteWithRespectTo I :=
  (DerivedCompletion.chosenReflector I hI).isDerivedComplete K

namespace DerivedCompletion

/-- The canonical factorization of a morphism from `K` to a derived-complete target through the
selected derived completion of `K`. -/
@[stacks 0G3E "selected derived-completion universal lift"]
noncomputable def lift (I : Ideal A) (hI : I.FG)
    {K L : DerivedCategory (ModuleCat A)}
    (hL : L.IsDerivedCompleteWithRespectTo I) (f : K ⟶ L) :
    derivedCompletionOf I hI K ⟶ L :=
  (chosenReflector I hI).lift hL f

/-- The selected completion unit followed by the canonical lift is the original morphism. -/
@[stacks 0G3E "selected derived-completion universal lift specification"]
theorem toDerivedCompletion_comp_lift (I : Ideal A) (hI : I.FG)
    {K L : DerivedCategory (ModuleCat A)}
    (hL : L.IsDerivedCompleteWithRespectTo I) (f : K ⟶ L) :
    toDerivedCompletion I hI K ≫ lift I hI hL f = f :=
  (chosenReflector I hI).unit_comp_lift hL f

end DerivedCompletion

end

end DerivedCategory

