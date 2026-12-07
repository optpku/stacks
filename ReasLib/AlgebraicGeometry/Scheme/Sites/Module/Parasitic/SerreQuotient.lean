module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy.Adjunction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy.Category
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Parasitic.Adequate
public import ReasLib.CategoryTheory.Abelian.SerreQuotient
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Basic

/-!
# The Serre quotient by parasitic adequate modules

This module records exactness of Zariski restriction, identifies its kernel with
the parasitic object property, and constructs the induced equivalence from the
corresponding Serre quotient to quasicoherent modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace SheafOfModules.Adeq

namespace ZariskiRestriction

/-- Zariski restriction from adequate modules to quasicoherent modules is exact. -/
theorem exact (S : Scheme.{u}) (τ : StandardTopology) :
    exactFunctor
      (Adeq ModuleValuedFunctor.tensorExtensionFunctor
        (@SheafOfModules.affineEvaluationBundled S τ))
      (Scheme.QCoh S) (zariskiRestriction S τ) := sorry

/-- Zariski restriction bundled as an exact functor. -/
noncomputable def exactFunctor (S : Scheme.{u}) (τ : StandardTopology) :
    Adeq ModuleValuedFunctor.tensorExtensionFunctor
        (@SheafOfModules.affineEvaluationBundled S τ) ⥤ₑ Scheme.QCoh S :=
  ⟨zariskiRestriction S τ, exact S τ⟩

/-- The kernel of Zariski restriction is the property of being parasitic. -/
theorem kernel_eq (S : Scheme.{u}) (τ : StandardTopology) :
    (zariskiRestriction S τ).kernel =
      parasitic ModuleValuedFunctor.tensorExtensionFunctor
        (@SheafOfModules.affineEvaluationBundled S τ) := sorry

end ZariskiRestriction

namespace Parasitic

/-- Parasitic adequate modules form a Serre class. -/
theorem isSerreClass (S : Scheme.{u}) (τ : StandardTopology) :
    @ObjectProperty.IsSerreClass _ _ (instAbelian S τ)
      (parasitic ModuleValuedFunctor.tensorExtensionFunctor
        (@SheafOfModules.affineEvaluationBundled S τ)) := sorry

/-- The exact functor induced by Zariski restriction on the parasitic Serre quotient. -/
noncomputable def quotientExactFunctor (S : Scheme.{u}) (τ : StandardTopology) :
    (@ObjectProperty.isoModSerre _ _ (instAbelian S τ)
        (parasitic ModuleValuedFunctor.tensorExtensionFunctor
          (@SheafOfModules.affineEvaluationBundled S τ))
        (isSerreClass S τ)).Localization ⥤ₑ
      Scheme.QCoh S :=
  @ObjectProperty.SerreClassLocalization.inducedExactFunctor _ _
    (instAbelian S τ)
    (parasitic ModuleValuedFunctor.tensorExtensionFunctor
      (@SheafOfModules.affineEvaluationBundled S τ))
    (isSerreClass S τ) _ _ _
    (ZariskiRestriction.exactFunctor S τ) (ZariskiRestriction.kernel_eq S τ).ge

/-- The functor underlying Zariski restriction on the parasitic Serre quotient. -/
noncomputable abbrev quotientFunctor (S : Scheme.{u}) (τ : StandardTopology) :
    (@ObjectProperty.isoModSerre _ _ (instAbelian S τ)
        (parasitic ModuleValuedFunctor.tensorExtensionFunctor
          (@SheafOfModules.affineEvaluationBundled S τ))
        (isSerreClass S τ)).Localization ⥤
      Scheme.QCoh S :=
  (quotientExactFunctor S τ).obj

/-- The quotient functor followed by induced Zariski restriction recovers Zariski
restriction itself. -/
noncomputable def quotientCompIso (S : Scheme.{u}) (τ : StandardTopology) :
    (@ObjectProperty.isoModSerre _ _ (instAbelian S τ)
          (parasitic ModuleValuedFunctor.tensorExtensionFunctor
            (@SheafOfModules.affineEvaluationBundled S τ))
          (isSerreClass S τ)).Q ⋙
        quotientFunctor S τ ≅
      zariskiRestriction S τ :=
  Localization.fac (ZariskiRestriction.exactFunctor S τ).obj
    (((@ObjectProperty.isoModSerre_isInvertedBy_iff _ _ (instAbelian S τ) _ _ _
        (parasitic ModuleValuedFunctor.tensorExtensionFunctor
          (@SheafOfModules.affineEvaluationBundled S τ))
        (isSerreClass S τ)
        (ZariskiRestriction.exactFunctor S τ).obj).2
      (ZariskiRestriction.kernel_eq S τ).ge))
    (@ObjectProperty.isoModSerre _ _ (instAbelian S τ)
      (parasitic ModuleValuedFunctor.tensorExtensionFunctor
        (@SheafOfModules.affineEvaluationBundled S τ))
      (isSerreClass S τ)).Q

/-- Association followed by the canonical quotient is the concrete quasi-inverse to
induced Zariski restriction. -/
noncomputable def quasiInverse (S : Scheme.{u}) (τ : StandardTopology) :
    Scheme.QCoh S ⥤
      (@ObjectProperty.isoModSerre _ _ (instAbelian S τ)
        (parasitic ModuleValuedFunctor.tensorExtensionFunctor
          (@SheafOfModules.affineEvaluationBundled S τ))
        (isSerreClass S τ)).Localization :=
  associated S τ ⋙
    (@ObjectProperty.isoModSerre _ _ (instAbelian S τ)
      (parasitic ModuleValuedFunctor.tensorExtensionFunctor
        (@SheafOfModules.affineEvaluationBundled S τ))
      (isSerreClass S τ)).Q

/-- The association--restriction counit descends to the quotient. On an
adequate module its component is the quotient of the specified adjunction counit,
transported along `quotientCompIso`. No preimage objects are chosen. -/
noncomputable def quotientCounit (S : Scheme.{u}) (τ : StandardTopology) :
    quotientFunctor S τ ⋙ quasiInverse S τ ⟶ 𝟭 _ :=
  Localization.Construction.natTransExtension
    ((Functor.associator _ _ _).inv ≫
      (Functor.isoWhiskerRight (quotientCompIso S τ) (quasiInverse S τ)).hom ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (adjunction S τ).counit _ ≫
      (Functor.leftUnitor _).hom ≫ (Functor.rightUnitor _).inv)

set_option backward.isDefEq.respectTransparency false in
/-- On a localized adequate module, the descended counit is the quotient of
the original counit, transported along the specified factorization. -/
@[simp] theorem quotientCounit_app (S : Scheme.{u}) (τ : StandardTopology)
    (X : Adeq ModuleValuedFunctor.tensorExtensionFunctor
      (@SheafOfModules.affineEvaluationBundled S τ)) :
    (quotientCounit S τ).app
        ((@ObjectProperty.isoModSerre _ _ (instAbelian S τ)
          (parasitic ModuleValuedFunctor.tensorExtensionFunctor
            (@SheafOfModules.affineEvaluationBundled S τ))
          (isSerreClass S τ)).Q.obj X) =
      (quasiInverse S τ).map ((quotientCompIso S τ).hom.app X) ≫
        (@ObjectProperty.isoModSerre _ _ (instAbelian S τ)
          (parasitic ModuleValuedFunctor.tensorExtensionFunctor
            (@SheafOfModules.affineEvaluationBundled S τ))
          (isSerreClass S τ)).Q.map ((adjunction S τ).counit.app X) := by
  simp [quotientCounit, quasiInverse]
  erw [Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The association--restriction counit becomes invertible modulo parasitic
modules. This is the invertibility obligation for this specified morphism. -/
theorem quotientCounitIsIso (S : Scheme.{u}) (τ : StandardTopology) :
    IsIso (quotientCounit S τ) := by
  letI := instAbelian S τ
  letI := isSerreClass S τ
  let R := zariskiRestriction S τ
  let P := parasitic ModuleValuedFunctor.tensorExtensionFunctor
    (@SheafOfModules.affineEvaluationBundled S τ)
  let Q := P.isoModSerre.Q
  have hR := (CategoryTheory.exactFunctor_iff R).1 (ZariskiRestriction.exact S τ)
  letI : PreservesFiniteLimits R := hR.1
  letI : PreservesFiniteColimits R := hR.2
  have hquot (X : Adeq ModuleValuedFunctor.tensorExtensionFunctor
      (@SheafOfModules.affineEvaluationBundled S τ)) :
      IsIso (Q.map ((adjunction S τ).counit.app X)) := by
    have heq : R.map ((adjunction S τ).counit.app X) =
        inv ((adjunction S τ).unit.app (R.obj X)) :=
      (IsIso.inv_eq_of_hom_inv_id ((adjunction S τ).right_triangle_components X)).symm
    haveI : IsIso (R.map ((adjunction S τ).counit.app X)) := by
      rw [heq]
      infer_instance
    apply (ObjectProperty.SerreClassLocalization.isIso_map_iff Q P _).2
    change P (kernel ((adjunction S τ).counit.app X)) ∧
      P (cokernel ((adjunction S τ).counit.app X))
    change (parasitic _ _) _ ∧ (parasitic _ _) _
    rw [← ZariskiRestriction.kernel_eq S τ]
    constructor
    · exact (PreservesKernel.iso R ((adjunction S τ).counit.app X)).isZero_iff.2
        (isZero_kernel_of_mono (R.map ((adjunction S τ).counit.app X)))
    · exact (PreservesCokernel.iso R ((adjunction S τ).counit.app X)).isZero_iff.2
        (isZero_cokernel_of_epi (R.map ((adjunction S τ).counit.app X)))
  letI : ∀ X, IsIso ((quotientCounit S τ).app X) := by
    rintro ⟨⟨X⟩⟩
    haveI := hquot X
    change IsIso ((quotientCounit S τ).app (Q.obj X))
    rw [quotientCounit_app]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- The quotient unit is the unique inverse of the descended adjunction counit. -/
noncomputable def quotientUnitIso (S : Scheme.{u}) (τ : StandardTopology) :
    𝟭 _ ≅ quotientFunctor S τ ⋙ quasiInverse S τ := by
  letI := quotientCounitIsIso S τ
  exact (asIso (quotientCounit S τ)).symm

/-- The quotient counit is the inverse of the original association--restriction
unit, using the canonical factorization of Zariski restriction. -/
noncomputable def quotientCounitIso (S : Scheme.{u}) (τ : StandardTopology) :
    quasiInverse S τ ⋙ quotientFunctor S τ ≅ 𝟭 (Scheme.QCoh S) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (associated S τ) (quotientCompIso S τ) ≪≫
    (asIso (adjunction S τ).unit).symm

set_option backward.isDefEq.respectTransparency false in
/-- Applying induced restriction to the descended counit gives the specified
quotient counit. This transports the original adjunction triangle to the quotient. -/
theorem quotientFunctor_map_quotientCounit (S : Scheme.{u}) (τ : StandardTopology)
    (X : (@ObjectProperty.isoModSerre _ _ (instAbelian S τ)
      (parasitic ModuleValuedFunctor.tensorExtensionFunctor
        (@SheafOfModules.affineEvaluationBundled S τ))
      (isSerreClass S τ)).Localization) :
    (quotientFunctor S τ).map ((quotientCounit S τ).app X) =
      (quotientCounitIso S τ).hom.app ((quotientFunctor S τ).obj X) := by
  rcases X with ⟨⟨X⟩⟩
  erw [quotientCounit_app S τ X]
  let e := quotientCompIso S τ
  let η := (adjunction S τ).unit
  let Z := (quotientFunctor S τ).obj
    ((@ObjectProperty.isoModSerre _ _ (instAbelian S τ)
      (parasitic ModuleValuedFunctor.tensorExtensionFunctor
        (@SheafOfModules.affineEvaluationBundled S τ))
      (isSerreClass S τ)).Q.obj X)
  simp only [quotientCounitIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.isoWhiskerLeft_hom, asIso_inv,
    NatIso.isIso_inv_app]
  erw [Category.id_comp]
  change (quotientFunctor S τ).map
      ((quasiInverse S τ).map (e.hom.app X) ≫
        (@ObjectProperty.isoModSerre _ _ (instAbelian S τ)
          (parasitic ModuleValuedFunctor.tensorExtensionFunctor
            (@SheafOfModules.affineEvaluationBundled S τ))
          (isSerreClass S τ)).Q.map ((adjunction S τ).counit.app X)) =
    e.hom.app ((associated S τ).obj Z) ≫ inv (η.app Z)
  apply (cancel_mono (e.hom.app X)).1
  apply (cancel_epi (η.app Z ≫ e.inv.app ((associated S τ).obj Z))).1
  simp only [CategoryTheory.Functor.map_comp, Category.assoc,
    Iso.inv_hom_id_app_assoc, IsIso.hom_inv_id_assoc]
  change η.app Z ≫ e.inv.app ((associated S τ).obj Z) ≫
      ((@ObjectProperty.isoModSerre _ _ (instAbelian S τ)
        (parasitic ModuleValuedFunctor.tensorExtensionFunctor
          (@SheafOfModules.affineEvaluationBundled S τ))
        (isSerreClass S τ)).Q ⋙ quotientFunctor S τ).map
          ((associated S τ).map (e.hom.app X)) ≫
      ((@ObjectProperty.isoModSerre _ _ (instAbelian S τ)
        (parasitic ModuleValuedFunctor.tensorExtensionFunctor
          (@SheafOfModules.affineEvaluationBundled S τ))
        (isSerreClass S τ)).Q ⋙ quotientFunctor S τ).map
          ((adjunction S τ).counit.app X) ≫ e.hom.app X = e.hom.app X
  erw [← e.inv.naturality_assoc ((associated S τ).map (e.hom.app X)),
    ← e.inv.naturality_assoc ((adjunction S τ).counit.app X),
    Iso.inv_hom_id_app, Category.comp_id, ← η.naturality_assoc (e.hom.app X)]
  simpa [η, Category.assoc] using
    congrArg (fun k ↦ e.hom.app X ≫ k) ((adjunction S τ).right_triangle_components X)

set_option backward.isDefEq.respectTransparency false in
/-- The specified quotient unit and counit satisfy the triangle identity. -/
theorem quotientEquivalence_triangle (S : Scheme.{u}) (τ : StandardTopology)
    (X : (@ObjectProperty.isoModSerre _ _ (instAbelian S τ)
      (parasitic ModuleValuedFunctor.tensorExtensionFunctor
        (@SheafOfModules.affineEvaluationBundled S τ))
      (isSerreClass S τ)).Localization) :
    (quotientFunctor S τ).map ((quotientUnitIso S τ).hom.app X) ≫
      (quotientCounitIso S τ).hom.app ((quotientFunctor S τ).obj X) =
        𝟙 ((quotientFunctor S τ).obj X) := by
  rw [← quotientFunctor_map_quotientCounit S τ X, ← CategoryTheory.Functor.map_comp]
  change (quotientFunctor S τ).map
      ((quotientUnitIso S τ).hom.app X ≫ (quotientUnitIso S τ).inv.app X) = _
  rw [Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  rfl

/-- The quotient equivalence retains association followed by the quotient as
its inverse, with the specified unit and counit. -/
noncomputable def quotientEquivalence (S : Scheme.{u}) (τ : StandardTopology) :
    (@ObjectProperty.isoModSerre _ _ (instAbelian S τ)
      (parasitic ModuleValuedFunctor.tensorExtensionFunctor
        (@SheafOfModules.affineEvaluationBundled S τ))
      (isSerreClass S τ)).Localization ≌ Scheme.QCoh S where
  functor := quotientFunctor S τ
  inverse := quasiInverse S τ
  unitIso := quotientUnitIso S τ
  counitIso := quotientCounitIso S τ
  functor_unitIso_comp := quotientEquivalence_triangle S τ

/-- The inverse in the quotient equivalence is the existing concrete functor. -/
@[simp] theorem quotientEquivalence_inverse (S : Scheme.{u}) (τ : StandardTopology) :
    (quotientEquivalence S τ).inverse = quasiInverse S τ := rfl

/-- The inverse quotient unit is the descended association--restriction counit. -/
@[simp] theorem quotientUnitIso_inv (S : Scheme.{u}) (τ : StandardTopology) :
    (quotientUnitIso S τ).inv = quotientCounit S τ := rfl

/-- Induced Zariski restriction and association followed by the quotient are
quasi-inverse, with the specified comparison isomorphisms. -/
theorem isQuasiInverse (S : Scheme.{u}) (τ : StandardTopology) :
    (quotientFunctor S τ).IsQuasiInverse (quasiInverse S τ) :=
  ⟨⟨quotientUnitIso S τ⟩, ⟨quotientCounitIso S τ⟩⟩

/-- Induced Zariski restriction is an equivalence from the parasitic Serre quotient. -/
theorem isEquivalence (S : Scheme.{u}) (τ : StandardTopology) :
    (quotientFunctor S τ).IsEquivalence :=
  (quotientEquivalence S τ).isEquivalence_functor

end Parasitic

end SheafOfModules.Adeq
