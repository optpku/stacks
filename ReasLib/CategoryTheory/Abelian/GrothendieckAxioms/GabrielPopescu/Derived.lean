module

public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.CategoryTheory.Abelian.GrothendieckAxioms.GabrielPopescu
public import ReasLib.CategoryTheory.Adjunction.HomotopyCategory
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
public import ReasLib.CategoryTheory.Functor.Derived.Exact.Cochain
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Derived Gabriel-Popescu embedding

The exact Gabriel-Popescu left adjoint induces a functor on derived categories. Its
right adjoint is the K-injective total right derived functor of the canonical module
embedding. This file owns the resulting adjunction and its full-faithfulness API.
-/

open CategoryTheory Limits ComplexShape

noncomputable section

universe w v u

namespace CategoryTheory.IsGrothendieckAbelian.GabrielPopescu.Derived

variable (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{v} C]

/-- The module category associated to the distinguished separator of `C`. -/
@[stacks 0F5V "module category"]
abbrev Modules := ModuleCat (End (separator C))ᵐᵒᵖ

variable [HasDerivedCategory.{w} C]

/-- The exact Gabriel-Popescu functor on derived categories. -/
@[stacks 0F5V "left derived functor"]
noncomputable abbrev left : DerivedCategory (Modules C) ⥤ DerivedCategory C :=
  (tensorObj (separator C)).mapDerivedCategory

/-- The K-injective total right derived Gabriel-Popescu embedding. -/
@[stacks 0F5V "right derived functor"]
noncomputable abbrev right : DerivedCategory C ⥤ DerivedCategory (Modules C) :=
  Functor.RightDerived.KInjective.functor (preadditiveCoyonedaObj (separator C))

/-- The Gabriel-Popescu left adjoint applied degreewise to cochain complexes. -/
@[stacks 0F5V "left adjoint on complexes"]
abbrev complexLeft : CochainComplex (Modules C) ℤ ⥤ CochainComplex C ℤ :=
  (tensorObj (separator C)).mapHomologicalComplex (up ℤ)

/-- The Gabriel-Popescu embedding applied degreewise to cochain complexes. -/
@[stacks 0F5V "right adjoint on complexes"]
abbrev complexRight : CochainComplex C ℤ ⥤ CochainComplex (Modules C) ℤ :=
  (preadditiveCoyonedaObj (separator C)).mapHomologicalComplex (up ℤ)

/-- The Gabriel-Popescu adjunction lifted degreewise to cochain complexes. -/
@[stacks 0F5V "adjunction on complexes"]
noncomputable def complexAdjunction : complexLeft C ⊣ complexRight C :=
  Adjunction.mapHomologicalComplexAdjunction
    (tensorObjPreadditiveCoyonedaObjAdjunction (separator C)) (up ℤ)

/-- The comparison exhibiting `left C` as the cochain-level left derived functor. -/
@[stacks 0F5V "left derived comparison"]
noncomputable abbrev leftComparison :
    (DerivedCategory.Q : CochainComplex (Modules C) ℤ ⥤ DerivedCategory (Modules C)) ⋙
        left C ⟶
      complexLeft C ⋙ (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C) :=
  (tensorObj (separator C)).mapDerivedCategoryFactors.hom

/-- The comparison exhibiting `right C` as the K-injective right derived functor. -/
@[stacks 0F5V "right derived comparison"]
noncomputable abbrev rightComparison :
    complexRight C ⋙
        (DerivedCategory.Q : CochainComplex (Modules C) ℤ ⥤ DerivedCategory (Modules C)) ⟶
      (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C) ⋙ right C :=
  Functor.RightDerived.KInjective.unit (preadditiveCoyonedaObj (separator C))

/-- The comparison for the composite of the left and right derived Gabriel-Popescu functors. -/
@[stacks 0F5V "left-right derived comparison"]
noncomputable abbrev leftRightComparison :
    (DerivedCategory.Q : CochainComplex (Modules C) ℤ ⥤ DerivedCategory (Modules C)) ⋙
        (left C ⋙ right C) ⟶
      (complexLeft C ⋙
          (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C)) ⋙ right C :=
  (Functor.associator
      (DerivedCategory.Q : CochainComplex (Modules C) ℤ ⥤ DerivedCategory (Modules C))
      (left C) (right C)).inv ≫
    Functor.whiskerRight (leftComparison C) (right C)

/-- The comparison for the composite of the right and left derived Gabriel-Popescu functors. -/
@[stacks 0F5V "right-left derived comparison"]
noncomputable abbrev rightLeftComparison :
    (complexRight C ⋙
        (DerivedCategory.Q : CochainComplex (Modules C) ℤ ⥤ DerivedCategory (Modules C))) ⋙
        left C ⟶
      (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C) ⋙
        (right C ⋙ left C) :=
  Functor.whiskerRight (rightComparison C) (left C) ≫
    (Functor.associator
      (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C)
      (right C) (left C)).hom

/-- The exact Gabriel-Popescu lift satisfies the left-derived universal property. -/
@[stacks 0F5V "left derived universal property"]
noncomputable instance leftIsDerived :
    (left C).IsLeftDerivedFunctor (leftComparison C)
      (HomologicalComplex.quasiIso (Modules C) (up ℤ)) := by
  exact Functor.LeftDerived.Exact.Cochain.isLeftDerived (tensorObj (separator C))

/-- The K-injective Gabriel-Popescu lift satisfies the right-derived universal property. -/
@[stacks 0F5V "right derived universal property"]
noncomputable instance rightIsDerived :
    (right C).IsRightDerivedFunctor (rightComparison C)
      (HomologicalComplex.quasiIso C (up ℤ)) := by
  exact Functor.RightDerived.KInjective.isRightDerived (preadditiveCoyonedaObj (separator C))

/-- The composite of the two derived models has the left-derived universal property needed
to derive the Gabriel-Popescu adjunction. -/
@[stacks 0F5V "left-right derived universal property"]
noncomputable instance leftRightIsDerived :
    (left C ⋙ right C).IsLeftDerivedFunctor
      (leftRightComparison C)
      (HomologicalComplex.quasiIso (Modules C) (up ℤ)) := by
  letI : IsIso (leftComparison C) := by infer_instance
  exact Functor.isLeftDerivedFunctor_of_inverts
    (HomologicalComplex.quasiIso (Modules C) (up ℤ))
    (left C ⋙ right C) (asIso (leftRightComparison C))

set_option backward.isDefEq.respectTransparency false in
/-- The reverse composite has the right-derived universal property needed to derive the
Gabriel-Popescu adjunction. -/
@[stacks 0F5V "right-left derived universal property"]
noncomputable instance rightLeftIsDerived :
    (right C ⋙ left C).IsRightDerivedFunctor
      (rightLeftComparison C)
      (HomologicalComplex.quasiIso C (up ℤ)) := by
  let F := preadditiveCoyonedaObj (separator C)
  let q := HomotopyCategory.quotient C (up ℤ)
  let L := DerivedCategory.Qh (C := C)
  let W := HomotopyCategory.quasiIso C (up ℤ)
  let U := HomologicalComplex.quasiIso C (up ℤ)
  let β := Functor.RightDerived.Homotopy.unit F
  let γ := Functor.whiskerRight β (left C) ≫
    (Functor.associator L (right C) (left C)).hom
  letI : (right C).IsRightDerivedFunctor β W :=
    Functor.instIsRightDerivedFunctorTotalRightDerivedTotalRightDerivedUnit
      (Functor.Homotopy.toDerived F) L W
  letI : (right C ⋙ left C).IsRightDerivedFunctor γ W :=
    Functor.KInjectiveModel.Homotopy.postcompose F (right C) β (left C)
  letI : (q ⋙ L).IsLocalization U :=
    Functor.IsLocalization.of_iso _ (DerivedCategory.quotientCompQhIso C).symm
  let δ := Functor.whiskerLeft q γ ≫
    (Functor.associator q L (right C ⋙ left C)).inv
  letI : (right C ⋙ left C).IsRightDerivedFunctor δ U :=
    Functor.RightDerived.Composition.isRightDerivedFunctor_precomp_total
      q (HomologicalComplex.homotopyEquivalences C (up ℤ)) L W U
      (Functor.Homotopy.toDerived F ⋙ left C) (right C ⋙ left C) γ
  let δ' := δ ≫ Functor.whiskerRight (DerivedCategory.quotientCompQhIso C).hom
    (right C ⋙ left C)
  letI hδ' : (right C ⋙ left C).IsRightDerivedFunctor δ' U :=
    Functor.RightDerived.Composition.isRightDerivedFunctor_of_iso_localization_total
      U (DerivedCategory.quotientCompQhIso C) _ _ δ
  let e := (Functor.associator q (Functor.Homotopy.toDerived F) (left C)).symm ≪≫
    Functor.isoWhiskerRight (Functor.Homotopy.cochainIso F) (left C)
  apply (Functor.isRightDerivedFunctor_iff_isLeftKanExtension _ _ U).mpr
  apply (Functor.isLeftKanExtension_iff_of_iso₂ δ' (rightLeftComparison C)
    e (Iso.refl _) ?_).mp
    (Functor.IsRightDerivedFunctor.isLeftKanExtension _ δ' U)
  ext K
  simp [δ', δ, γ, β, e, F, q, L, rightLeftComparison, rightComparison,
    Functor.RightDerived.KInjective.unit, Functor.RightDerived.Homotopy.cochainUnit,
    Category.assoc]
  let b : (Functor.Homotopy.toDerived F).obj (q.obj K) ⟶
      (right C).obj (L.obj (q.obj K)) := β.app (q.obj K)
  let t : (right C).obj (L.obj (q.obj K)) ⟶
      (right C).obj (DerivedCategory.Q.obj K) :=
    (right C).map ((DerivedCategory.quotientCompQhIso C).hom.app K)
  let eK : (Functor.Homotopy.toDerived F).obj (q.obj K) ≅
      DerivedCategory.Q.obj ((complexRight C).obj K) :=
    (Functor.Homotopy.cochainIso F).app K
  change (left C).map b ≫ 𝟙 _ ≫ (left C).map t =
    (left C).map eK.hom ≫ (left C).map eK.inv ≫
      (left C).map b ≫ (left C).map (𝟙 _) ≫ 𝟙 _ ≫ (left C).map t
  simp only [Functor.map_id, Category.id_comp, Category.comp_id,
    Iso.map_hom_inv_id_assoc]


/-- Lemma 19.14.4: the derived Gabriel-Popescu functor is left adjoint to the
K-injective right derived embedding. -/
@[stacks 0F5V "derived adjunction"]
noncomputable def adjunction : left C ⊣ right C :=
  Adjunction.derived (complexAdjunction C)
    (HomologicalComplex.quasiIso (Modules C) (up ℤ))
    (HomologicalComplex.quasiIso C (up ℤ))
    (leftComparison C) (rightComparison C)

set_option backward.isDefEq.respectTransparency false in
/-- The counit of the derived Gabriel-Popescu adjunction is invertible. Equivalently,
`right C ⋙ left C` is canonically isomorphic to the identity. -/
@[stacks 0F5V "derived counit"]
noncomputable instance counitIsIso : IsIso (adjunction C).counit := by
  have hI (I : CochainComplex C ℤ) [I.IsKInjective] :
      IsIso ((adjunction C).counit.app (DerivedCategory.Q.obj I)) := by
    letI : IsIso ((rightComparison C).app I) :=
      Functor.RightDerived.Homotopy.cochainUnit_isIso_of_isKInjective
        (preadditiveCoyonedaObj (separator C)) I
    letI : ∀ i, IsIso (((complexAdjunction C).counit.app I).f i) := fun i ↦ by
      change IsIso ((tensorObjPreadditiveCoyonedaObjAdjunction
        (separator C)).counit.app (I.X i))
      infer_instance
    letI : IsIso ((complexAdjunction C).counit.app I) :=
      HomologicalComplex.Hom.isIso_of_components _
    have h := (complexAdjunction C).derivedε_fac_app
      (HomologicalComplex.quasiIso C (up ℤ))
      (leftComparison C) (rightComparison C) I
    change (left C).map ((rightComparison C).app I) ≫
        (adjunction C).counit.app (DerivedCategory.Q.obj I) =
      (leftComparison C).app ((complexRight C).obj I) ≫
        DerivedCategory.Q.map ((complexAdjunction C).counit.app I) at h
    exact IsIso.of_isIso_fac_left h
  letI := Localization.essSurj (DerivedCategory.Q (C := C))
    (HomologicalComplex.quasiIso C (up ℤ))
  classical
  letI : ∀ X, IsIso ((adjunction C).counit.app X) := by
    intro X
    let K := (DerivedCategory.Q (C := C)).objPreimage X
    let R := CochainComplex.KInjectiveResolution.Construction.replacement.{v} C
    let η := CochainComplex.KInjectiveResolution.Construction.augmentation.{v} C
    letI : (R.obj K).IsKInjective :=
      CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective C K
    letI : QuasiIso (η.app K) :=
      CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso C K
    have hK : IsIso ((adjunction C).counit.app (DerivedCategory.Q.obj K)) :=
      (NatTrans.isIso_app_iff_of_iso (adjunction C).counit
        (asIso (DerivedCategory.Q.map (η.app K)))).mpr (hI (R.obj K))
    exact (NatTrans.isIso_app_iff_of_iso (adjunction C).counit
      ((DerivedCategory.Q (C := C)).objObjPreimageIso X)).mp hK
  exact NatIso.isIso_of_isIso_app (adjunction C).counit

/-- The derived Gabriel-Popescu embedding is full. -/
@[stacks 0F5V "derived fullness"]
noncomputable instance rightFull : (right C).Full := by
  exact (adjunction C).full_R_of_isSplitMono_counit_app

/-- The derived Gabriel-Popescu embedding is faithful. -/
@[stacks 0F5V "derived faithfulness"]
noncomputable instance rightFaithful : (right C).Faithful := by
  exact (adjunction C).faithful_R_of_epi_counit_app

/-- The derived Gabriel-Popescu embedding induces a bijection on every hom-set. -/
@[stacks 0F5V "derived hom bijection"]
theorem map_bijective (X Y : DerivedCategory C) :
    Function.Bijective
      ((right C).map : (X ⟶ Y) → ((right C).obj X ⟶ (right C).obj Y)) := by
  exact ⟨(right C).map_injective, (right C).map_surjective⟩

end CategoryTheory.IsGrothendieckAbelian.GabrielPopescu.Derived
