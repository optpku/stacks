module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.StrictlyPerfect
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Localization
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization
public import Mathlib.Algebra.Homology.Additive

/-!
# Perfect complexes on algebraic spaces

Perfectness of complexes of `𝒪_X`-modules and of objects of `D(𝒪_X)` on the small étale
ringed site of an algebraic space.

The generic ringed-site perfectness predicates require `UnivLE` between the site universe and
the ring universe, which fails for the small étale site of an algebraic space. Perfectness
below is the same local strictly perfect quasi-isomorphism condition, stated directly on
complexes of `𝒪_X`-modules and on `D(𝒪_X)`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- Slice restriction carries a finite-free retract to a finite-free retract, in the
original coefficient universe. The free-module comparison is the finite-coproduct comparison
for the actual restriction functor. -/
theorem finiteFreeRetract_restriction {S : Scheme.{u}} {X : AlgebraicSpace S}
    (U : smallEtaleSite X) (M : Modules X)
    (hM : SheafOfModules.finiteFreeRetractModuleProperty (structureSheaf X) M) :
    SheafOfModules.finiteFreeRetractModuleProperty ((structureSheaf X).over U)
      ((SheafOfModules.Localization.restriction (structureSheaf X) U).obj M) := by
  obtain ⟨I, hI, ⟨r⟩⟩ := (SheafOfModules.finiteFreeRetractModuleProperty_iff M).mp hM
  letI := hI
  let F := SheafOfModules.Localization.restriction (structureSheaf X) U
  let e := SheafOfModules.mapFreeIso F I (Iso.refl _)
  exact SheafOfModules.finiteFreeRetractModuleProperty_of_retract_free
    ((r.map F).trans (Retract.ofIso e.symm))

namespace CochainComplex

/-- The actual exact slice restriction preserves quasi-isomorphisms. -/
theorem quasiIso_restriction {S : Scheme.{u}} {X : AlgebraicSpace S}
    (U : smallEtaleSite X) {E F : _root_.CochainComplex (Modules X) ℤ}
    (f : E ⟶ F) [QuasiIso f] :
    QuasiIso (((SheafOfModules.Localization.restriction (structureSheaf X) U).mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  infer_instance

/-- Strictly perfect models remain strictly perfect after actual slice restriction. -/
theorem isStrictlyPerfect_restriction {S : Scheme.{u}} {X : AlgebraicSpace S}
    (U : smallEtaleSite X) (E : _root_.CochainComplex (Modules X) ℤ)
    (hE : SheafOfModules.CochainComplex.IsStrictlyPerfect E) :
    SheafOfModules.CochainComplex.IsStrictlyPerfect
      (((SheafOfModules.Localization.restriction (structureSheaf X) U).mapHomologicalComplex (ComplexShape.up ℤ)).obj E) := by
  obtain ⟨a, b, ha, hb⟩ := hE.bounded
  letI := ha
  letI := hb
  apply SheafOfModules.CochainComplex.isStrictlyPerfect_of_bounds_of_term_retractClosure
  · exact ⟨a, b, inferInstance, inferInstance⟩
  · intro i
    exact finiteFreeRetract_restriction U (E.X i) (hE.term_retractClosure i)


/-- A complex of `𝒪_X`-modules is perfect if every object of the small étale site has a
cover on which the restricted complex receives a map from a strictly perfect complex
inducing cohomology isomorphisms in every degree. -/
def IsPerfect {S : Scheme.{u}} {X : AlgebraicSpace S}
    (E : _root_.CochainComplex (Modules X) ℤ) : Prop :=
  ∀ U : smallEtaleSite X, ∃ T : (smallEtaleTopology X).Cover U, ∀ I : T.Arrow,
    ∃ E' : _root_.CochainComplex
        (SheafOfModules.{u} ((structureSheaf X).over I.Y)) ℤ,
      SheafOfModules.CochainComplex.IsStrictlyPerfect E' ∧
        ∃ alpha :
            E' ⟶ ((SheafOfModules.Localization.restriction (structureSheaf X) I.Y).mapHomologicalComplex
                  (ComplexShape.up ℤ)).obj E,
          ∀ j : ℤ, IsIso (HomologicalComplex.homologyMap alpha j)

/-- Perfectness of a complex of `𝒪_X`-modules unfolds to strictly perfect local models
inducing cohomology isomorphisms on a cover of every étale object. -/
theorem isPerfect_iff {S : Scheme.{u}} {X : AlgebraicSpace S}
    (E : _root_.CochainComplex (Modules X) ℤ) :
    IsPerfect E ↔
      ∀ U : smallEtaleSite X, ∃ T : (smallEtaleTopology X).Cover U, ∀ I : T.Arrow,
        ∃ E' : _root_.CochainComplex
            (SheafOfModules.{u} ((structureSheaf X).over I.Y)) ℤ,
          SheafOfModules.CochainComplex.IsStrictlyPerfect E' ∧
            ∃ alpha :
                E' ⟶ ((SheafOfModules.Localization.restriction (structureSheaf X) I.Y).mapHomologicalComplex
                  (ComplexShape.up ℤ)).obj E,
              ∀ j : ℤ, IsIso (HomologicalComplex.homologyMap alpha j) := Iff.rfl

/-- A quasi-isomorphism transports local strictly perfect models on the same cover. -/
theorem IsPerfect.of_quasiIso {S : Scheme.{u}} {X : AlgebraicSpace S}
    {E F : _root_.CochainComplex (Modules X) ℤ} (hE : IsPerfect E)
    (f : E ⟶ F) [QuasiIso f] : IsPerfect F := by
  intro U
  obtain ⟨T, hT⟩ := hE U
  refine ⟨T, fun I ↦ ?_⟩
  obtain ⟨A, hA, alpha, hAlpha⟩ := hT I
  haveI : QuasiIso alpha := ⟨fun j ↦
    (quasiIsoAt_iff_isIso_homologyMap alpha j).mpr (hAlpha j)⟩
  let R := (SheafOfModules.Localization.restriction (structureSheaf X) I.Y).mapHomologicalComplex
    (ComplexShape.up ℤ)
  haveI : QuasiIso (R.map f) := quasiIso_restriction I.Y f
  haveI : QuasiIso (alpha ≫ R.map f) := _root_.quasiIso_comp _ _
  exact ⟨A, hA, alpha ≫ R.map f, fun j ↦ inferInstance⟩

end CochainComplex

namespace ModuleDerived

/-- An object of `D(𝒪_X)` is perfect when it is isomorphic to the image of a perfect
complex of `𝒪_X`-modules. -/
abbrev IsPerfect {S : Scheme.{u}} {X : AlgebraicSpace S} (P : ModuleDerived X) : Prop :=
  ∃ F : _root_.CochainComplex (Modules X) ℤ, ∃ _ : P ≅ DerivedCategory.Q.obj F,
    CochainComplex.IsPerfect F

/-- Perfectness of a derived `𝒪_X`-module is equivalent to the existence of a perfect
complex representative. -/
theorem isPerfect_iff {S : Scheme.{u}} {X : AlgebraicSpace S} (P : ModuleDerived X) :
    IsPerfect P ↔
      ∃ F : _root_.CochainComplex (Modules X) ℤ, ∃ _ : P ≅ DerivedCategory.Q.obj F,
        CochainComplex.IsPerfect F := Iff.rfl

/-- Transport a perfect representative along an isomorphism of derived modules. -/
theorem IsPerfect.of_iso {S : Scheme.{u}} {X : AlgebraicSpace S}
    {P Q : ModuleDerived X} (hP : IsPerfect P) (e : P ≅ Q) : IsPerfect Q := by
  obtain ⟨E, i, hE⟩ := hP
  exact ⟨E, e.symm ≪≫ i, hE⟩

/-- Derived perfectness is unchanged by an isomorphism. -/
theorem isPerfect_iff_of_iso {S : Scheme.{u}} {X : AlgebraicSpace S}
    {P Q : ModuleDerived X} (e : P ≅ Q) : IsPerfect P ↔ IsPerfect Q :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Every perfect derived module on an algebraic space has quasi-coherent cohomology. -/
theorem IsPerfect.quasiCoherent {S : Scheme.{u}} {X : AlgebraicSpace S}
    {E : ModuleDerived X} (hE : IsPerfect E) :
    derivedQuasiCoherentModuleProperty X E := sorry

end ModuleDerived

end AlgebraicGeometry.AlgebraicSpace
