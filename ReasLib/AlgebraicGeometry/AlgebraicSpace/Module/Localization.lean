module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

/-!
# Module sheaves on slices of the small étale site

Abelian-group-valued sheafification on slice sites supplies the native abelian category
structure on sheaves of modules over the restricted structure sheaf.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- Sheafification of abelian-group-valued presheaves on every slice of the small étale site of
an algebraic space is left exact. The adjunction is the actual dense-subsite construction
`smallEtaleTopology_over_hasWeakSheafify`. -/
instance smallEtaleTopology_over_hasSheafify_addCommGrp {S : Scheme.{u}}
    (X : AlgebraicSpace S) (U : smallEtaleSite X) :
    HasSheafify ((smallEtaleTopology X).over U) AddCommGrpCat.{u} := by
  let V := AtlasInput.scheme X
  let a := AtlasInput.map X
  letI : AlgebraicSpace.Etale a := AtlasInput.etale X
  let G := CostructuredArrow.toOver (PullbackFactory.SmallAtlas.inclusion V a) U
  let K := (smallEtaleTopology X).over U
  letI : G.IsCoverDense K :=
    PullbackFactory.SmallAtlas.over_coverDense V a (AtlasInput.locallySurjective X) U
  exact (CategoryTheory.additiveSheafification_of_small_coverDense G K).1

end AlgebraicGeometry.AlgebraicSpace
