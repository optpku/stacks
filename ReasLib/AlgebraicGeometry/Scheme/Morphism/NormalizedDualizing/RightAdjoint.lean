module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Gluing.OpenFamily

/-!
# Normalized dualizing complexes and proper right adjoints

This module relates normalized dualizing complexes to right adjoints of derived
quasicoherent pushforward along proper morphisms.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom.NormalizedDualizingComplex.RelativeTo

/-- A right adjoint to derived quasicoherent pushforward along a proper morphism sends a
normalized dualizing complex on the target to a normalized dualizing complex on the source,
up to isomorphism. -/
theorem isIsomorphic_rightAdjoint_of_isProper
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y : Scheme.FiniteTypeOver S} (f : X ⟶ Y) [IsProper f.hom.left] :
    let X' : Scheme := X.obj.left
    let Y' : Scheme := Y.obj.left
    let f' : X' ⟶ Y' := f.hom.left
    ∀ [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)]
      (HS : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace))
      [MonoidalCategory (RingedSpace.ModuleDerived X'.toRingedSpace)]
      (HX : MonoidalClosed (RingedSpace.ModuleDerived X'.toRingedSpace))
      [MonoidalCategory (RingedSpace.ModuleDerived Y'.toRingedSpace)]
      (HY : MonoidalClosed (RingedSpace.ModuleDerived Y'.toRingedSpace))
      (ωS : RingedSpace.ModuleDerived S.toRingedSpace) (hωS : ωS.IsDualizingComplex HS)
      (ωX : Scheme.DerivedQCoh X') (ωY : Scheme.DerivedQCoh Y')
      (hX : @RelativeTo _ _ _ X.obj.hom (Scheme.FiniteTypeOver.instFiniteType X)
        _ HS _ HX ωS hωS ωX.obj)
      (hY : @RelativeTo _ _ _ Y.obj.hom (Scheme.FiniteTypeOver.instFiniteType Y)
        _ HS _ HY ωS hωS ωY.obj)
      (a : Scheme.DerivedQCoh Y' ⥤ Scheme.DerivedQCoh X')
      (aAdjunction : Scheme.DerivedQCoh.pushforwardCohomologyIn f' ⊣ a),
      IsIsomorphic (a.obj ωY) ωX := sorry

end AlgebraicGeometry.Scheme.Hom.NormalizedDualizingComplex.RelativeTo

noncomputable section

namespace AlgebraicGeometry.Scheme.DerivedQCoh.NormalizedComparison

open Scheme.Hom
open RingedSpace.ModuleDerived
open RingedSpace.ModuleDerived.Gluing

variable {X Y : Scheme.{u}} [IsNoetherian Y] [IsNoetherian X]
  (f : X ⟶ Y) [IsProper f]
  [MonoidalCategory (RingedSpace.ModuleDerived Y.toRingedSpace)]
  (HY : MonoidalClosed (RingedSpace.ModuleDerived Y.toRingedSpace))
  [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
  (HX : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace))
  (ωX : DerivedQCoh X) (ωY : DerivedQCoh Y)
  (hY : RingedSpace.ModuleDerived.IsDualizingComplex ωY.obj HY)
  (N : Hom.NormalizedDualizingComplex.RelativeData f HY HX ωY.obj hY ωX.obj)
  (A : PlusRightAdjoint f)

/-- The given proper morphism compactifies each member of the normalization cover:
the interior is its actual open inclusion and the ambient scheme is `X`. -/
abbrev localCompactification (i : N.cover.index) :
    Compactification.Of Y (Over.mk ((N.cover.opens i).ι ≫ f)) := by
  let j : Over.mk ((N.cover.opens i).ι ≫ f) ⟶ Over.mk f :=
    Over.homMk (N.cover.opens i).ι (by rfl)
  letI : IsOpenImmersion j.left := by
    change IsOpenImmersion (N.cover.opens i).ι
    infer_instance
  letI : QuasiCompact j.left := by
    change QuasiCompact (N.cover.opens i).ι
    infer_instance
  letI : IsProper (Over.mk f).hom := by
    change IsProper f
    infer_instance
  exact Compactification.Of.mk Y (Over.mk f) j

/-- The local upper shriek is computed using the specified right adjoint and restriction
from the actual proper ambient `X`. Both directions are canonical compactification
comparison maps, never an isomorphism selected from `IsIsomorphic`. -/
def localUpperShriekIso (i : N.cover.index) :
    A.plus ⋙ OpenImmersion.pullbackPlus (N.cover.opens i).ι ≅
      N.onCover.upperShriek.map (FiniteTypeSeparatedOver.toBase
        (FiniteSeparatedOpenCover.openObject f (N.cover.opens i) (N.cover.isSeparated i))) :=
  let g := FiniteTypeSeparatedOver.toBase
    (FiniteSeparatedOpenCover.openObject f (N.cover.opens i) (N.cover.isSeparated i))
  let E := N.onCover.upperShriek
  FiniteSeparatedOpenCover.upperShriekComparisonIso g (E.comparisonSystem g)
      (localCompactification f HY HX ωX ωY hY N i) (E.compactification g)
      A ((E.comparisonSystem g).model (E.compactification g)) ≪≫
    eqToIso (E.map_spec g).symm

/-- The actual right-adjoint object has a specified local normalization. The formula uses
its bounded-below model, the base normalization, and the open-interior compactification. -/
def localNormalizationIso (i : N.cover.index) :
    (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (N.cover.opens i)).obj
        (A.right.obj ωY).obj ≅ (N.duality.exceptionalPullback i).obj ωY.obj :=
  let B := N.onCover.basePlus
  let eB : (DerivedCategory.Plus.CohomologyIn.toUnbounded
      (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)).obj B ≅ ωY :=
    (ObjectProperty.fullyFaithfulι (DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace))).preimageIso
        N.onCover.baseIso
  let R := RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (N.cover.opens i)
  R.mapIso ((inclusion X).mapIso (A.right.mapIso eB)).symm ≪≫
    R.mapIso (A.compatibility.app B).symm ≪≫
    ((FiniteSeparatedOpenCover.openPullbackAmbientIso (N.cover.opens i)).app
      (A.plus.obj B)).symm ≪≫
    (DerivedCategory.Plus.CohomologyIn.ambient
      (RingedSpace.quasiCoherentModuleProperty
        (N.cover.opens i : Scheme.{u}).toRingedSpace)).mapIso
          ((localUpperShriekIso f HY HX ωX ωY hY N A i).app B) ≪≫
    (N.onCover.localUpperShriekIso i).symm

/-- The prescribed comparison on a member of the cover is the right-adjoint normalization
followed by the inverse of the given source normalization. -/
def localHom (i : N.cover.index) :
    (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (N.cover.opens i)).obj
        (A.right.obj ωY).obj ⟶
      (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (N.cover.opens i)).obj
        N.onCover.complex :=
  (localNormalizationIso f HY HX ωX ωY hY N A i).hom ≫
    (N.onCover.normalizationIso i).inv

/-- Canonical compactification mates commute with the prescribed overlap transitions.
This is an equality obligation about the displayed maps, not a new comparison datum. -/
theorem localHom_compatible :
    ∀ i j,
      (RingedSpace.OpenSubspace.Restriction.derivedBetween X.toRingedSpace
        (inf_le_left : N.cover.opens i ⊓ N.cover.opens j ≤ N.cover.opens i)).map
          (localHom f HY HX ωX ωY hY N A i) ≫
        ((RingedSpace.OpenSubspace.Restriction.derivedCompIso X.toRingedSpace
          (inf_le_left : N.cover.opens i ⊓ N.cover.opens j ≤ N.cover.opens i)).app N.onCover.complex ≪≫
          ((RingedSpace.OpenSubspace.Restriction.derivedCompIso X.toRingedSpace
            (inf_le_right : N.cover.opens i ⊓ N.cover.opens j ≤ N.cover.opens j)).app
              N.onCover.complex).symm).hom =
      ((RingedSpace.OpenSubspace.Restriction.derivedCompIso X.toRingedSpace
          (inf_le_left : N.cover.opens i ⊓ N.cover.opens j ≤ N.cover.opens i)).app (A.right.obj ωY).obj ≪≫
          ((RingedSpace.OpenSubspace.Restriction.derivedCompIso X.toRingedSpace
            (inf_le_right : N.cover.opens i ⊓ N.cover.opens j ≤ N.cover.opens j)).app
              (A.right.obj ωY).obj).symm).hom ≫
        (RingedSpace.OpenSubspace.Restriction.derivedBetween X.toRingedSpace
          (inf_le_right : N.cover.opens i ⊓ N.cover.opens j ≤ N.cover.opens j)).map
            (localHom f HY HX ωX ωY hY N A j) := sorry

/-- These local objects are dualizing, so their negative local Ext groups vanish. -/
theorem negativeExt :
    HomDescent.NegativeExt N.cover.opens (A.right.obj ωY).obj N.onCover.complex := sorry

/-- The global comparison is descent of the prescribed local maps, followed by the
specified identification of the normalized source object. -/
def hom : A.right.obj ωY ⟶ ωX :=
  ObjectProperty.homMk
    (HomDescent.hom N.cover.opens N.cover.iSup_opens
      (A.right.obj ωY).obj N.onCover.complex
      (negativeExt f HY HX ωX ωY hY N A)
      ⟨localHom f HY HX ωX ωY hY N A,
        localHom_compatible f HY HX ωX ωY hY N A⟩ ≫ eqToHom N.complex_eq)

/-- The supplied source normalization, transported only across its underlying-object
equality. This retains the normalization even when the same derived object carries
different normalizations. -/
def sourceNormalizationIso (i : N.cover.index) :
    (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (N.cover.opens i)).obj
        ωX.obj ≅ (N.duality.exceptionalPullback i).obj ωY.obj :=
  (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace
    (N.cover.opens i)).mapIso (eqToIso N.complex_eq).symm ≪≫
      N.onCover.normalizationIso i

/-- Restriction computes the global comparison using the prescribed local map. -/
theorem hom_restrict (i : N.cover.index) :
    (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (N.cover.opens i)).map
        (hom f HY HX ωX ωY hY N A).hom =
      localHom f HY HX ωX ωY hY N A i ≫
        (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (N.cover.opens i)).map
          (eqToHom N.complex_eq) := by
  change (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (N.cover.opens i)).map
      (_ ≫ eqToHom N.complex_eq) = _
  rw [Functor.map_comp, HomDescent.hom_restrict]

/-- Every local normalization square of the comparison commutes. -/
theorem hom_normalization (i : N.cover.index) :
    (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (N.cover.opens i)).map
        (hom f HY HX ωX ωY hY N A).hom ≫
      (sourceNormalizationIso f HY HX ωX ωY hY N i).hom =
        (localNormalizationIso f HY HX ωX ωY hY N A i).hom := by
  rw [hom_restrict]
  simp [sourceNormalizationIso, localHom, Category.assoc]

/-- The comparison is unique among morphisms preserving the supplied local normalizations.
No unqualified uniqueness of arbitrary isomorphisms is asserted. -/
theorem hom_unique (g : A.right.obj ωY ⟶ ωX)
    (hg : ∀ i,
      (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (N.cover.opens i)).map
          g.hom ≫ (sourceNormalizationIso f HY HX ωX ωY hY N i).hom =
        (localNormalizationIso f HY HX ωX ωY hY N A i).hom) :
    g = hom f HY HX ωX ωY hY N A := by
  apply ObjectProperty.hom_ext
  have hneg : HomDescent.NegativeExt N.cover.opens (A.right.obj ωY).obj ωX.obj := by
    exact Eq.mp (congrArg (HomDescent.NegativeExt N.cover.opens (A.right.obj ωY).obj)
      N.complex_eq) (negativeExt f HY HX ωX ωY hY N A)
  apply HomDescent.hom_ext N.cover.opens N.cover.iSup_opens
    (A.right.obj ωY).obj ωX.obj hneg
  intro i
  apply (cancel_mono (sourceNormalizationIso f HY HX ωX ωY hY N i).hom).mp
  exact (hg i).trans (hom_normalization f HY HX ωX ωY hY N A i).symm

/-- The fixed descended morphism is invertible, since all its local maps are isomorphisms.
Only its unique inverse is used when the comparison is packaged as an isomorphism. -/
theorem hom_isIso : IsIso (hom f HY HX ωX ωY hY N A) := by
  have hneg : HomDescent.NegativeExt N.cover.opens (A.right.obj ωY).obj ωX.obj :=
    Eq.mp (congrArg (HomDescent.NegativeExt N.cover.opens (A.right.obj ωY).obj)
      N.complex_eq) (negativeExt f HY HX ωX ωY hY N A)
  letI : IsIso ((inclusion X).map (hom f HY HX ωX ωY hY N A)) := by
    change IsIso (hom f HY HX ωX ωY hY N A).hom
    exact HomDescent.isIso_of_restrict_iso N.cover.opens N.cover.iSup_opens hneg
      (hom f HY HX ωX ωY hY N A).hom
      (fun i ↦ localNormalizationIso f HY HX ωX ωY hY N A i ≪≫
        (sourceNormalizationIso f HY HX ωX ωY hY N i).symm)
      (by
        intro i
        apply (cancel_mono (sourceNormalizationIso f HY HX ωX ωY hY N i).hom).mp
        simpa [Category.assoc] using hom_normalization f HY HX ωX ωY hY N A i)
  exact isIso_of_reflects_iso (hom f HY HX ωX ωY hY N A) (inclusion X)

end AlgebraicGeometry.Scheme.DerivedQCoh.NormalizedComparison
