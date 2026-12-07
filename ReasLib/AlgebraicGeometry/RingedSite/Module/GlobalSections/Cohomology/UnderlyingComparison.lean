module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.UnderlyingComparison
public import ReasLib.CategoryTheory.Abelian.Extension.Ext
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Integer
public import ReasLib.CategoryTheory.Sites.Cohomology.Terminal
public import ReasLib.CategoryTheory.Sites.Derived.InverseImage
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology after forgetting module scalars

This file owns the cohomology-group consequences of the derived comparison between module global
sections and global sections of the underlying additive sheaf.  The localized statement combines
the global comparison on the slice site with the canonical restriction to that slice.
@stack 091E
-/

@[expose] public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Abelian.Ext CategoryTheory.Limits Opposite

noncomputable section

universe u v

variable {C : Type u} [Category.{max u v} C] {J : GrothendieckTopology C}
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [HasSheafify J AddCommGrpCat.{max u v}]
variable [HasExt (Sheaf J AddCommGrpCat.{max u v})]
variable {R : Sheaf J RingCat.{max u v}}

namespace SheafOfModules.Cohomology

/-! The map below is the source-facing comparison used by the two cohomology statements.  Its
construction is entirely explicit: the map from the constant integer sheaf to the underlying
unit module is induced by the integer action on the ring-sheaf global section `1`, and the Ext
map is then the exact-forgetful map followed by precomposition with that map. -/

/-- The canonical map from the constant integer sheaf to the underlying additive sheaf of the
unit module.  The component on global sections sends `n` to `n • 1`. -/
noncomputable def integerToUnitUnderlying
    (R : Sheaf J RingCat.{max u v}) :
    constantIntegerSheaf J ⟶
      (SheafOfModules.toSheaf R).obj (SheafOfModules.unit R) := by
  exact integerToUnitUnderlyingOnSite R

/-- The canonical forgetful Ext-to-cohomology map. -/
@[stacks 03FD "canonical forgetful Ext-to-cohomology comparison"]
noncomputable def underlyingComparison
    [HasExt (SheafOfModules R)] (F : SheafOfModules R) (i : ℕ) :
    AddCommGrpCat.of (Ext (SheafOfModules.unit R) F i) ⟶
      AddCommGrpCat.of (((SheafOfModules.toSheaf R).obj F).H i) := by
  letI : PreservesFiniteColimits (SheafOfModules.toSheaf.{max u v} R) :=
    toSheafFiniteColimitsOnSite R
  let map := (SheafOfModules.toSheaf R).mapExtAddHom
    (SheafOfModules.unit R) F i
  let pre := (Ext.mk₀ (integerToUnitUnderlying (J := J) R)).precomp
    ((SheafOfModules.toSheaf R).obj F) (zero_add i)
  exact AddCommGrpCat.ofHom (pre.comp map)

/-- The zero-degree native comparison with its explicit inverse on sections.
The forward map is the same exact-forgetful Ext map as `underlyingComparison`. -/
def underlyingComparisonZeroIso
    [HasExt (SheafOfModules R)] (F : SheafOfModules R) :
    AddCommGrpCat.of (Ext (SheafOfModules.unit R) F 0) ≅
      AddCommGrpCat.of (((SheafOfModules.toSheaf R).obj F).H 0) :=
  (underlyingExtZeroAddEquivOnSite R F).toAddCommGrpIso

@[simp]
theorem underlyingComparisonZeroIso_hom
    [HasExt (SheafOfModules R)] (F : SheafOfModules R) :
    (underlyingComparisonZeroIso (J := J) F).hom = underlyingComparison F 0 := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  exact underlyingExtZeroEquivOnSite_apply R F x

/-- The degree-zero invertibility certificate is proved using the specified
inverse, independently of the deferred all-degree comparison theorem. -/
theorem underlyingComparison_zero_isIso
    [HasExt (SheafOfModules R)] (F : SheafOfModules R) :
    IsIso (underlyingComparison F 0) := by
  rw [← underlyingComparisonZeroIso_hom]
  infer_instance

/- The Ext comparison is invertible.  The proof is deferred, but the map being asserted is the
actual forgetful map above rather than an arbitrary isomorphism between the two groups. -/
@[stacks 03FD "invertibility of the canonical forgetful Ext comparison"]
theorem underlyingComparison_isIso
    [HasExt (SheafOfModules R)] (F : SheafOfModules R) (i : ℕ) :
    IsIso (underlyingComparison (J := J) (R := R) F i) := sorry

/-- The class of an extension of the unit module by `F` is sent to the corresponding
cohomology boundary class of `1` by the canonical comparison. -/
@[stacks 0B3A "extension class maps to the boundary of one"]
noncomputable def underlyingBoundaryOne
    [HasExt (SheafOfModules R)] (F : SheafOfModules R)
    (E : CategoryTheory.Extension F (SheafOfModules.unit R)) :
    (((SheafOfModules.toSheaf R).obj F).H 1) :=
  (Ext.mk₀ (integerToUnitUnderlying (J := J) R)).comp
    (E.extClass.mapExactFunctor (SheafOfModules.toSheaf R)) (zero_add 1)

@[stacks 0B3A "boundary one via the underlying short exact extension"]
theorem underlyingBoundaryOne_eq_mapped_extClass
    [HasExt (SheafOfModules R)] (F : SheafOfModules R)
    (E : CategoryTheory.Extension F (SheafOfModules.unit R)) :
    underlyingBoundaryOne (J := J) (R := R) F E =
      (Ext.mk₀ (integerToUnitUnderlying (J := J) R)).comp
        ((E.shortExact.map_of_exact (SheafOfModules.toSheaf R)).extClass) (zero_add 1) := by
  rw [underlyingBoundaryOne, CategoryTheory.Abelian.Ext.mapExactFunctor_extClass]
  congr 2

@[stacks 0B3A "the canonical Ext/cohomology comparison computes the extension boundary"]
theorem underlyingComparison_extClass_eq_boundary_one
    [HasExt (SheafOfModules R)] (F : SheafOfModules R)
    (E : CategoryTheory.Extension F (SheafOfModules.unit R)) :
    (underlyingComparison (J := J) (R := R) F 1).hom E.extClass =
      underlyingBoundaryOne (J := J) (R := R) F E := by
  rfl

/- The localized source-facing view uses the same canonical map on the slice ringed site.  The
objectwise `H'` view is bridged below by the explicit inverse-image/precomposition comparison. -/
@[stacks 03FD "localized canonical forgetful Ext-to-cohomology comparison"]
noncomputable def underlyingOverComparison
    (U : C)
    [HasWeakSheafify (J.over U) AddCommGrpCat.{max u v}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [HasSheafify (J.over U) AddCommGrpCat.{max u v}]
    [HasExt (Sheaf (J.over U) AddCommGrpCat.{max u v})]
    [HasExt (SheafOfModules (R.over U))]
    (F : SheafOfModules R) (i : ℕ) :
    AddCommGrpCat.of
        (Ext (SheafOfModules.unit (R.over U)) (F.over U) i) ⟶
      AddCommGrpCat.of
        (((SheafOfModules.toSheaf (R.over U)).obj (F.over U)).H i) :=
  underlyingComparison (J := J.over U) (R := R.over U) (F.over U) i

@[stacks 03FD "invertibility of the localized canonical forgetful comparison"]
theorem underlyingOverComparison_isIso
    (U : C)
    [HasWeakSheafify (J.over U) AddCommGrpCat.{max u v}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [HasSheafify (J.over U) AddCommGrpCat.{max u v}]
    [HasExt (Sheaf (J.over U) AddCommGrpCat.{max u v})]
    [HasExt (SheafOfModules (R.over U))]
    (F : SheafOfModules R) (i : ℕ) :
    IsIso (underlyingOverComparison (J := J) (R := R) U F i) :=
  underlyingComparison_isIso (J := J.over U) (R := R.over U) (F.over U) i

@[stacks 03FD "localized canonical Ext/cohomology isomorphism"]
theorem underlyingOverComparison_isomorphic
    (U : C)
    [HasWeakSheafify (J.over U) AddCommGrpCat.{max u v}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [HasSheafify (J.over U) AddCommGrpCat.{max u v}]
    [HasExt (Sheaf (J.over U) AddCommGrpCat.{max u v})]
    [HasExt (SheafOfModules (R.over U))]
    (F : SheafOfModules R) (i : ℕ) :
    IsIsomorphic
      (AddCommGrpCat.of ((((SheafOfModules.toSheaf (R.over U)).obj (F.over U)).H i)))
      (AddCommGrpCat.of (Ext (SheafOfModules.unit (R.over U)) (F.over U) i)) := by
  letI : IsIso (underlyingOverComparison (C := C) (J := J) (R := R) U F i) :=
    underlyingOverComparison_isIso (C := C) (J := J) (R := R) U F i
  exact ⟨(asIso (underlyingOverComparison (C := C) (J := J) (R := R) U F i)).symm⟩

/-! The objectwise cohomology group `H'` has a canonical comparison to the cohomology group on
the terminal object of the slice.  The source map is obtained from the identity generator of the
representable `U`; no inverse is chosen from the proposition-valued localization theorem. -/
@[stacks 03FD "canonical objectwise-to-slice cohomology comparison"]
noncomputable def underlyingOverHComparison
    (U : C)
    [HasWeakSheafify (J.over U) AddCommGrpCat.{max u v}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [HasSheafify (J.over U) AddCommGrpCat.{max u v}]
    [HasExt (Sheaf (J.over U) AddCommGrpCat.{max u v})]
    (F : SheafOfModules R) (i : ℕ) :
    AddCommGrpCat.of (((SheafOfModules.toSheaf R).obj F).H' i U) ⟶
      AddCommGrpCat.of ((((SheafOfModules.toSheaf (R.over U)).obj (F.over U)).H i)) := by
  let P := siteAbelianInverseImageExact (J.over U) J (Over.forget U)
  let A : Sheaf J AddCommGrpCat.{max u v} :=
    GrothendieckTopology.FreeAbelianYoneda.obj J U
  let sourceMap : constantIntegerSheaf (J.over U) ⟶ P.obj.obj A :=
    (GrothendieckTopology.FreeAbelianYoneda.terminalIsoInteger
      (J.over U) (Over.mk (𝟙 U)) (CategoryTheory.Over.mkIdTerminal)).inv ≫
      ((GrothendieckTopology.FreeAbelianYoneda.homAddEquiv (J := J.over U)
        (Over.mk (𝟙 U)) (P.obj.obj A)).symm
        (by
          change A.obj.obj (op U)
          exact GrothendieckTopology.FreeAbelianYoneda.homAddEquiv J U A (𝟙 _)))
  let map := P.obj.mapExtAddHom A ((SheafOfModules.toSheaf R).obj F) i
  let pre := (Ext.mk₀ sourceMap).precomp
    (P.obj.obj ((SheafOfModules.toSheaf R).obj F)) (zero_add i)
  exact AddCommGrpCat.ofHom (pre.comp map)

/-- Lemma 21.12.4 (1): global cohomology of the underlying additive sheaf of an `R`-module
sheaf is isomorphic to `Ext` from the unit `R`-module. -/
@[stacks 03FD, stacks 091E "global underlying-module cohomology comparison"]
theorem underlying_isomorphic
    [HasExt (SheafOfModules R)] (F : SheafOfModules R) (i : ℕ) :
    IsIsomorphic
      (AddCommGrpCat.of (((SheafOfModules.toSheaf R).obj F).H i))
      (AddCommGrpCat.of (Ext (SheafOfModules.unit R) F i)) := by
  letI := underlyingComparison_isIso (J := J) (R := R) F i
  exact ⟨(asIso (underlyingComparison (J := J) (R := R) F i)).symm⟩

/-- Lemma 21.12.4 (2): cohomology over `U` of the underlying additive sheaf of an `R`-module
sheaf is isomorphic to `Ext` from the unit module on the localized ringed site. -/
@[stacks 03FD "localized underlying-module cohomology comparison"]
theorem underlyingOver_isomorphic
    (U : C)
    [HasWeakSheafify (J.over U) AddCommGrpCat.{max u v}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [HasSheafify (J.over U) AddCommGrpCat.{max u v}]
    [HasExt (Sheaf (J.over U) AddCommGrpCat.{max u v})]
    [HasExt (SheafOfModules (R.over U))]
    (F : SheafOfModules R) (i : ℕ) :
    IsIsomorphic
      (((SheafOfModules.toSheaf R).obj F).H' i U)
      (AddCommGrpCat.of
        (Ext (SheafOfModules.unit (R.over U)) (F.over U) i)) := sorry

/-!
The following two declarations are source-facing degree-one views.  The all-degree comparison
above is the reusable core, while these views keep the two textbook orientations visible without
choosing an inverse from a proposition.  The actual derived natural-isomorphism data lives in
`RingedSite.Hom.ModuleSections.globalIso`.
-/

/-- Lemma 21.5.1 (03F1): the degree-one extension class and the cohomology class of a module
sheaf are identified after forgetting to additive sheaves. -/
@[stacks 03F1 "degree-one Ext/cohomology comparison"]
theorem ext_isomorphic_underlyingCohomology_one
    (R : Sheaf J RingCat.{max u v})
    [HasExt (SheafOfModules R)]
    (F : SheafOfModules R) :
    IsIsomorphic
      (AddCommGrpCat.of (Ext (SheafOfModules.unit R) F 1))
      (AddCommGrpCat.of (((SheafOfModules.toSheaf R).obj F).H 1)) := by
  letI := underlyingComparison_isIso (J := J) (R := R) F 1
  exact ⟨asIso (underlyingComparison (J := J) (R := R) F 1)⟩

/-- Lemma 21.5.2 (03F2): first cohomology is unchanged by forgetting the module structure. -/
@[stacks 03F2 "underlying/module degree-one cohomology comparison"]
theorem underlyingCohomology_isomorphic_ext_one
    (R : Sheaf J RingCat.{max u v})
    [HasExt (SheafOfModules R)]
    (F : SheafOfModules R) :
    IsIsomorphic
      (AddCommGrpCat.of (((SheafOfModules.toSheaf R).obj F).H 1))
      (AddCommGrpCat.of (Ext (SheafOfModules.unit R) F 1)) := by
  letI := underlyingComparison_isIso (J := J) (R := R) F 1
  exact ⟨(asIso (underlyingComparison (J := J) (R := R) F 1)).symm⟩

/-- The underlying additive and module-valued first-cohomology functors are isomorphic as
functors.  This is the reusable functorial view of Lemma 21.5.2; it deliberately remains a
proposition until a canonical natural-isomorphism construction is available. -/
@[stacks 03F2 "functorial degree-one cohomology comparison"]
theorem underlyingCohomologyFunctor_isomorphic_extFunctor_one
    (R : Sheaf J RingCat.{max u v})
    [HasExt (SheafOfModules R)] :
    IsIsomorphic
      (SheafOfModules.toSheaf R ⋙ Sheaf.functorH J 1)
      (Abelian.extFunctorObj (SheafOfModules.unit R) 1) := sorry

end SheafOfModules.Cohomology
