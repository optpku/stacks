module

public import Mathlib.Data.List.TFAE
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.LocallyFree
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Local
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.LocallyFree
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite locally free models of perfect derived modules

The local-model properties in this file use the canonical derived restriction functor.  They do
not choose a global complex representative of a derived object.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X : RingedSpace.{u}}

namespace LocalModel

/-- The generic local-model property specialized to bounded finite locally free complexes. -/
abbrev finiteLocallyFreeOn (K : ModuleDerived X) (U : Opens X.carrier) : Prop :=
  on U
    (fun P : ComplexOn X U ↦
      SheafOfModules.CochainComplex.IsBoundedFiniteLocallyFree P) K

/-- The explicit bounded finite locally free representative described by
`finiteLocallyFreeOn K U`. -/
theorem finiteLocallyFreeOn_iff (K : ModuleDerived X) (U : Opens X.carrier) :
    finiteLocallyFreeOn K U ↔
      ∃ P : _root_.CochainComplex (Modules (X.restrict U.isOpenEmbedding)) ℤ,
        ∃ _ : (moduleRestrictionToOpenDerived X U).obj K ≅ DerivedCategory.Q.obj P,
          SheafOfModules.CochainComplex.IsBoundedFiniteLocallyFree P := Iff.rfl

/-- The object property of admitting bounded finite locally free representatives on an open
cover. -/
@[stacks 0BCJ "(2)"]
abbrev finiteLocallyFree : ObjectProperty (ModuleDerived X) :=
  onCover fun U ↦
    fun P : ComplexOn X U ↦
      SheafOfModules.CochainComplex.IsBoundedFiniteLocallyFree P

/-- The open-cover description of `finiteLocallyFree`. -/
theorem mem_finiteLocallyFree_iff (K : ModuleDerived X) :
    finiteLocallyFree K ↔
      ∃ (I : Type u) (U : I → Opens X.carrier), IsOpenCover U ∧
        ∀ i : I, finiteLocallyFreeOn K (U i) := Iff.rfl

/-- The generic local-model property specialized to bounded finite free complexes. -/
abbrev finiteFreeOn (K : ModuleDerived X) (U : Opens X.carrier) : Prop :=
  on U
    (fun P : ComplexOn X U ↦
      SheafOfModules.CochainComplex.IsBoundedFiniteFree P) K

/-- The explicit bounded finite free representative described by `finiteFreeOn K U`. -/
theorem finiteFreeOn_iff (K : ModuleDerived X) (U : Opens X.carrier) :
    finiteFreeOn K U ↔
      ∃ P : _root_.CochainComplex (Modules (X.restrict U.isOpenEmbedding)) ℤ,
        ∃ _ : (moduleRestrictionToOpenDerived X U).obj K ≅ DerivedCategory.Q.obj P,
          SheafOfModules.CochainComplex.IsBoundedFiniteFree P := Iff.rfl

/-- The object property of admitting bounded finite free representatives on an open cover. -/
@[stacks 0BCJ "(3)"]
abbrev finiteFree : ObjectProperty (ModuleDerived X) :=
  onCover fun U ↦
    fun P : ComplexOn X U ↦
      SheafOfModules.CochainComplex.IsBoundedFiniteFree P

/-- The open-cover description of `finiteFree`. -/
theorem mem_finiteFree_iff (K : ModuleDerived X) :
    finiteFree K ↔
      ∃ (I : Type u) (U : I → Opens X.carrier), IsOpenCover U ∧
        ∀ i : I, finiteFreeOn K (U i) := Iff.rfl

/-- A bounded finite free local model is a bounded finite locally free local model. -/
theorem finiteLocallyFreeOn_of_finiteFreeOn
    {K : ModuleDerived X} {U : Opens X.carrier} (hK : finiteFreeOn K U) :
    finiteLocallyFreeOn K U := by
  obtain ⟨P, e, hP⟩ := hK
  refine ⟨P, e, hP.1, ?_⟩
  intro i
  letI := hP.2 i
  exact SheafOfModules.isFiniteLocallyFree_of_isFiniteFree (P.X i)

/-- An open cover by bounded finite free models is an open cover by bounded finite locally free
models. -/
theorem finiteFree_le_finiteLocallyFree :
    finiteFree (X := X) ≤ finiteLocallyFree (X := X) := by
  rintro K ⟨I, U, hU, hK⟩
  exact ⟨I, U, hU, fun i ↦ finiteLocallyFreeOn_of_finiteFreeOn (hK i)⟩

/-- Over a ringed space with local stalk rings, perfectness, local bounded finite locally free
models, and local bounded finite free models are equivalent. -/
@[stacks 0BCJ]
theorem perfect_tfae_localModels (K : ModuleDerived X)
    (h_local : ∀ x : X, IsLocalRing (X.presheaf.stalk x)) :
    ([ IsPerfect K, finiteLocallyFree K, finiteFree K ] : List Prop).TFAE := sorry

/-- Over a ringed space with local stalk rings, perfectness is equivalent to admitting bounded
finite locally free models on an open cover. -/
theorem isPerfect_iff_finiteLocallyFree (K : ModuleDerived X)
    (h_local : ∀ x : X, IsLocalRing (X.presheaf.stalk x)) :
    IsPerfect K ↔ finiteLocallyFree K :=
  (perfect_tfae_localModels K h_local).out 0 1

/-- Over a ringed space with local stalk rings, perfectness is equivalent to admitting bounded
finite free models on an open cover. -/
theorem isPerfect_iff_finiteFree (K : ModuleDerived X)
    (h_local : ∀ x : X, IsLocalRing (X.presheaf.stalk x)) :
    IsPerfect K ↔ finiteFree K :=
  (perfect_tfae_localModels K h_local).out 0 2

/-- Over a ringed space with local stalk rings, bounded finite locally free and bounded finite
free local models give equivalent open-cover conditions. -/
theorem finiteLocallyFree_iff_finiteFree (K : ModuleDerived X)
    (h_local : ∀ x : X, IsLocalRing (X.presheaf.stalk x)) :
    finiteLocallyFree K ↔ finiteFree K :=
  (perfect_tfae_localModels K h_local).out 1 2

end LocalModel

end AlgebraicGeometry.RingedSpace.ModuleDerived

namespace SheafOfModules.IsFiniteLocallyFree

variable {X : AlgebraicGeometry.RingedSpace.{u}}

/-- A finite locally free module sheaf, placed in degree zero, is a perfect derived module. -/
@[stacks 01E8 "degree-zero perfectness"]
theorem isPerfect (E : AlgebraicGeometry.RingedSpace.Modules X) [E.IsFiniteLocallyFree] :
    SheafOfModules.IsPerfect E := by
  classical
  let S := HomologicalComplex.single (AlgebraicGeometry.RingedSpace.Modules X)
    (ComplexShape.up ℤ) (0 : ℤ)
  refine ⟨S.obj E, Iso.refl _, ?_⟩
  obtain ⟨q, hq, hfin⟩ := (inferInstance : E.IsFiniteLocallyFree).exists_data
  letI := hq
  letI := hfin
  intro U
  refine ⟨⟨Sieve.ofObjects q.X U, q.coversTop U⟩, ?_⟩
  intro a
  obtain ⟨i, ⟨f⟩⟩ := a.hf
  let R := AlgebraicGeometry.RingedSpace.ringCatSheaf X
  letI : HasSheafify ((Opens.grothendieckTopology X).over a.Y) AddCommGrpCat.{u} :=
    Equivalence.hasSheafify ((Opens.grothendieckTopology X).over a.Y)
      (Opens.grothendieckTopology a.Y) a.Y.overEquivalence AddCommGrpCat.{u}
  let F := SheafOfModules.overMap R f
  letI := hfin.isFiniteType i
  let B := (q.generators i).I
  let e : E.over a.Y ≅ SheafOfModules.free B :=
    ((SheafOfModules.overFunctorMap R f).app E).symm ≪≫
      F.mapIso (asIso (q.generators i).π).symm ≪≫
        (SheafOfModules.mapFreeIso F B (SheafOfModules.overMapUnitIso (R := R) f).symm).symm
  let T := HomologicalComplex.single (SheafOfModules (R.over a.Y))
    (ComplexShape.up ℤ) (0 : ℤ)
  let P := T.obj (SheafOfModules.free B)
  let G := SheafOfModules.overFunctor R a.Y
  letI : G.Additive := SheafOfModules.pushforward_additive (𝟙 (R.over a.Y))
  let eP : P ≅ (SheafOfModules.CochainComplex.localizedRestrictionComplex a.Y).obj
      (S.obj E) :=
    T.mapIso e.symm ≪≫ (HomologicalComplex.singleMapHomologicalComplex G
      (ComplexShape.up ℤ) 0).symm.app E
  refine ⟨P, eP.hom, ?_, inferInstance⟩
  refine ⟨?_, ?_⟩
  · exact (_root_.CochainComplex.bounded_iff _ P).mpr
      ⟨(_root_.CochainComplex.plus_iff _ P).mpr ⟨0, inferInstance⟩,
        (_root_.CochainComplex.minus_iff _ P).mpr ⟨0, inferInstance⟩⟩
  · intro n
    refine ⟨SheafOfModules.free B, ⟨B, inferInstance, ⟨Iso.refl _⟩⟩, ?_⟩
    by_cases hn : n = 0
    · subst n
      exact ⟨Retract.ofIso (HomologicalComplex.singleObjXSelf _ _ _)⟩
    · have hz : Limits.IsZero (P.X n) :=
        HomologicalComplex.isZero_single_obj_X _ _ _ _ hn
      exact ⟨⟨0, 0, hz.eq_of_src _ _⟩⟩

end SheafOfModules.IsFiniteLocallyFree
