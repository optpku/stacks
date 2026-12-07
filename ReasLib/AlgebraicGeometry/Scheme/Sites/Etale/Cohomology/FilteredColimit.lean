module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.AbelianCoefficientComparison
public import ReasLib.CategoryTheory.Sites.Cohomology.Map
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.HigherDirectImage.ModuleFilteredColimit

/-!
# Filtered colimits of global étale cohomology

Global étale cohomology of abelian sheaves on a quasi-compact and quasi-separated
scheme commutes with directed colimits through the canonical comparison morphism.
For a fixed commutative ring, the module-valued version uses ordinary right-derived
global sections and applies to every small filtered category.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X : Scheme.{u}}
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable {I : Type u} [Preorder I]
variable (F : I ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
variable (p : ℕ)

/-- The diagram of global degree-`p` étale cohomology groups of a diagram of
abelian sheaves on the small étale site of a fixed scheme. -/
def sheafCohomologyDiagram : I ⥤ AddCommGrpCat.{u} where
  obj i := (F.obj i).H' p (globalEtale X)
  map {i j} hij := Sheaf.cohomologyMap (F.map hij) p (globalEtale X)
  map_id i := by
    rw [F.map_id, Sheaf.cohomologyMap_id]
  map_comp f g := by
    rw [F.map_comp, Sheaf.cohomologyMap_comp]

/-- Evaluating the cohomology diagram gives global étale cohomology of the stage sheaf. -/
theorem sheafCohomologyDiagram_obj (i : I) :
    (sheafCohomologyDiagram F p).obj i = (F.obj i).H' p (globalEtale X) := rfl

/-- The canonical comparison from the colimit of global degree-`p` étale cohomology
groups to global degree-`p` étale cohomology of the colimit sheaf. -/
def sheafCohomologyComparison [HasColimit F] [HasColimit (sheafCohomologyDiagram F p)] :
    colimit (sheafCohomologyDiagram F p) ⟶ (colimit F).H' p (globalEtale X) :=
  colimit.desc (sheafCohomologyDiagram F p)
    { pt := (colimit F).H' p (globalEtale X)
      ι :=
        { app := fun i => Sheaf.cohomologyMap (colimit.ι F i) p (globalEtale X)
          naturality := by
            intro i j f
            change Sheaf.cohomologyMap (F.map f) p (globalEtale X) ≫
              Sheaf.cohomologyMap (colimit.ι F j) p (globalEtale X) =
                Sheaf.cohomologyMap (colimit.ι F i) p (globalEtale X) ≫ 𝟙 _
            rw [Category.comp_id, ← Sheaf.cohomologyMap_comp, colimit.w] } }

/-- Composing a cohomology colimit injection with the comparison gives the
cohomology map induced by the corresponding sheaf colimit injection. -/
theorem sheafCohomologyComparison_ι [HasColimit F] [HasColimit (sheafCohomologyDiagram F p)]
    (i : I) :
    colimit.ι (sheafCohomologyDiagram F p) i ≫ sheafCohomologyComparison F p =
      Sheaf.cohomologyMap (colimit.ι F i) p (globalEtale X) :=
  colimit.ι_desc _ i

variable [CompactSpace X] [QuasiSeparatedSpace X]
variable [Nonempty I] [IsDirected I (· ≤ ·)]
variable [HasColimit F] [HasColimit (sheafCohomologyDiagram F p)]

set_option backward.isDefEq.respectTransparency false in
/-- Global étale cohomology on a quasi-compact and quasi-separated scheme commutes
with directed colimits of abelian sheaves in every natural-number degree. -/
theorem etaleCohomology_colimit : IsIso (sheafCohomologyComparison F p) := by
  let J := X.smallEtaleTopology
  let L := AbelianCoefficientComparison.toIntegerSheaf J
  let E := AbelianCoefficientComparison.integerEvaluation J (globalEtale X)
  let H := AbelianCoefficientComparison.abelianCohomology J (globalEtale X) p
  letI : HasSheafify J (ModuleCat.{u} (ULift.{u} ℤ)) := inferInstance
  letI : HasInjectiveResolutions (Sheaf J AddCommGrpCat.{u}) := inferInstance
  letI : HasInjectiveResolutions (Sheaf J (ModuleCat.{u} (ULift.{u} ℤ))) := inferInstance
  letI : HasColimit (F ⋙ L) := inferInstance
  letI : CompactSpace (globalEtale X).left := ‹CompactSpace X›
  letI : QuasiSeparatedSpace (globalEtale X).left := ‹QuasiSeparatedSpace X›
  letI : IsIso (colimit.post (F ⋙ L) (E.rightDerived p)) :=
    HigherDirectImage.ModuleFilteredColimit.ordinary_cohomologyComparison_isIso
      (ULift.{u} ℤ) (F ⋙ L) (globalEtale X) p
  letI : PreservesColimit (F ⋙ L) (E.rightDerived p) :=
    preservesColimit_of_isIso_post (F := F ⋙ L) (G := E.rightDerived p)
  letI : PreservesColimit F
      ((L ⋙ E.rightDerived p) ⋙ forget₂ (ModuleCat.{u} (ULift.{u} ℤ)) AddCommGrpCat.{u}) :=
    inferInstance
  letI : PreservesColimit F H := preservesColimit_of_natIso F
    (AbelianCoefficientComparison.cohomologyIso J (globalEtale X) p)
  have h : sheafCohomologyComparison F p = colimit.post F H := by
    apply colimit.hom_ext
    intro i
    rw [sheafCohomologyComparison_ι]
    change H.map (colimit.ι F i) = colimit.ι (F ⋙ H) i ≫ colimit.post F H
    exact (colimit.ι_post F H i).symm
  rw [h]
  infer_instance

end AlgebraicGeometry.Scheme.Etale

namespace AlgebraicGeometry.Scheme.Etale

section ModuleCoefficients

variable (X : Scheme.{u}) (Λ : Type u) [CommRing Λ]

/-- Global sections of fixed-coefficient module sheaves, evaluated at the identity
étale object. This functor requires no geometric compactness assumptions. -/
def moduleGlobalSectionsFunctor :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ) ⥤ ModuleCat.{u} Λ :=
  sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ) ⋙
    (CategoryTheory.evaluation X.Etaleᵒᵖ (ModuleCat.{u} Λ)).obj
      (Opposite.op (globalEtale X))

/-- Evaluation of module sheaves preserves addition of morphisms. -/
instance moduleGlobalSectionsFunctor_additive :
    (moduleGlobalSectionsFunctor X Λ).Additive := by
  dsimp [moduleGlobalSectionsFunctor]
  infer_instance

variable {X}
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasInjectiveResolutions (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
variable {J : Type u} [SmallCategory J]
variable (D : J ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (q : ℕ)

/-- The diagram of ordinary global module cohomology in degree `q`. -/
def moduleCohomologyDiagram : J ⥤ ModuleCat.{u} Λ :=
  D ⋙ (moduleGlobalSectionsFunctor X Λ).rightDerived q

/-- The canonical comparison induced by the sheaf colimit injections. -/
def moduleCohomologyComparison [HasColimit D]
    [HasColimit (moduleCohomologyDiagram Λ D q)] :
    colimit (moduleCohomologyDiagram Λ D q) ⟶
      ((moduleGlobalSectionsFunctor X Λ).rightDerived q).obj (colimit D) :=
  colimit.post D ((moduleGlobalSectionsFunctor X Λ).rightDerived q)

/-- The global module comparison sends each injection to its derived image. -/
@[reassoc]
theorem moduleCohomologyComparison_ι [HasColimit D]
    [HasColimit (moduleCohomologyDiagram Λ D q)] (j : J) :
    colimit.ι (moduleCohomologyDiagram Λ D q) j ≫
        moduleCohomologyComparison Λ D q =
      ((moduleGlobalSectionsFunctor X Λ).rightDerived q).map (colimit.ι D j) :=
  colimit.ι_post D ((moduleGlobalSectionsFunctor X Λ).rightDerived q) j

/-- Global étale module cohomology on a qcqs scheme commutes with small filtered
colimits, for any commutative coefficient ring and in every natural degree.
The local input is the finite affine étale Čech comparison on qcqs objects. -/
theorem moduleEtaleCohomology_colimit [CompactSpace X] [QuasiSeparatedSpace X]
    [IsFiltered J] [HasColimit D] [HasColimit (moduleCohomologyDiagram Λ D q)] :
    IsIso (moduleCohomologyComparison Λ D q) := by
  letI : CompactSpace (globalEtale X).left := ‹CompactSpace X›
  letI : QuasiSeparatedSpace (globalEtale X).left := ‹QuasiSeparatedSpace X›
  exact HigherDirectImage.ModuleFilteredColimit.ordinary_cohomologyComparison_isIso
    Λ D (globalEtale X) q

end ModuleCoefficients

end AlgebraicGeometry.Scheme.Etale

end
