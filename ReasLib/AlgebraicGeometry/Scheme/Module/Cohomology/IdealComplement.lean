module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.Affine
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Derived.GlobalSections.Localization
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections.Open
public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.AffineBase
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.IdealPower.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.OpenImmersion

@[expose] public section

open CategoryTheory
open CategoryTheory.DerivedCategory
open CategoryTheory.Limits
open AlgebraicGeometry
open LocalCohomology
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.IdealComplement

variable {A : Type u} [CommRing A]

/-- Cohomology on the complement of the zero locus of an ideal, with scalars restricted to the
ambient affine scheme. -/
noncomputable abbrev cohomologyFunctor (I : Ideal A) (p : ℕ) :
    (idealComplementOpens I).toScheme.Modules ⥤ ModuleCat A :=
  Scheme.Hom.cohomologyFunctor (idealComplementOpens I).ι p

/-- The degree-`p` cohomology module of a module on an affine ideal complement. -/
noncomputable abbrev cohomology (I : Ideal A)
    (F : (idealComplementOpens I).toScheme.Modules) (p : ℕ) : ModuleCat A :=
  (cohomologyFunctor I p).obj F

/-- Degree-zero cohomology on an affine ideal complement is the corresponding module of global
sections with restricted scalars. -/
theorem cohomologyFunctorZero_isomorphic (I : Ideal A)
    (F : (idealComplementOpens I).toScheme.Modules) :
    IsIsomorphic (cohomology I F 0)
      ((ModuleCat.restrictScalars
          (Scheme.Hom.globalSectionsMap (idealComplementOpens I).ι)).obj
        ((RingedSpace.moduleGlobalSectionsFunctor
          (idealComplementOpens I).toScheme.toRingedSpace).obj F)) := sorry

end AlgebraicGeometry.Scheme.Modules.IdealComplement

namespace CategoryTheory.DerivedCategory.LocalCohomology

variable {A : Type u} [CommRing A]

/-- The degree-`n` local cohomology module supported on the zero locus of an ideal. -/
noncomputable abbrev supportedCohomology (I : Ideal A)
    (RΓ : DerivedCategory (ModuleCat A) ⥤ IdealPowerTorsion I)
    (M : ModuleCat A) (n : ℤ) : ModuleCat A :=
  (DerivedCategory.homologyFunctor (ModuleCat A) n).obj
    (RΓ.obj (ModuleCat.single0 M)).obj

/-- Every local cohomology module computed in the ideal-power-torsion subcategory is
power-torsion for the supporting ideal. -/
theorem supportedCohomology_isIdealPowerTorsion (I : Ideal A)
    (RΓ : DerivedCategory (ModuleCat A) ⥤ IdealPowerTorsion I)
    (M : ModuleCat A) (n : ℤ) :
    Module.IsIdealPowerTorsion I (supportedCohomology I RΓ M n) := sorry

/-- The supported local cohomology module is independent up to isomorphism of the chosen
right-adjoint presentation. -/
theorem supportedCohomology_isomorphic (I : Ideal A)
    (RΓ RΓ' : DerivedCategory (ModuleCat A) ⥤ IdealPowerTorsion I)
    (hRΓ : IdealPowerTorsion.inclusion I ⊣ RΓ)
    (hRΓ' : IdealPowerTorsion.inclusion I ⊣ RΓ')
    (M : ModuleCat A) (n : ℤ) :
    IsIsomorphic (supportedCohomology I RΓ M n)
      (supportedCohomology I RΓ' M n) := sorry

end CategoryTheory.DerivedCategory.LocalCohomology

namespace AlgebraicGeometry.Scheme.Modules.IdealComplement

variable {A : Type u} [CommRing A]

/-- A quasicoherent module on an affine ideal complement is the restriction of an affine tilde
module. -/
theorem exists_tildeRestriction (I : Ideal A) (hI : I.FG)
    (F : (idealComplementOpens I).toScheme.Modules) [F.IsQuasicoherent] :
    ∃ M : ModuleCat A,
      IsIsomorphic ((AlgebraicGeometry.tilde M).restrict (idealComplementOpens I).ι) F := sorry

/-- The supported-counit map after an explicit degree-zero single-complex comparison. -/
noncomputable def supportedCounitMap
    (I : Ideal A) (M : ModuleCat A)
    (RΓ : DerivedCategory (ModuleCat A) ⥤ IdealPowerTorsion I)
    (hRΓ : IdealPowerTorsion.inclusion I ⊣ RΓ)
    (i₀ : (DerivedCategory.homologyFunctor (ModuleCat A) 0).obj
      (ModuleCat.single0 M) ≅ M) :
    supportedCohomology I RΓ M 0 ⟶ M :=
  (DerivedCategory.homologyFunctor (ModuleCat A) 0).map
      (hRΓ.counit.app (ModuleCat.single0 M)) ≫ i₀.hom

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The exact row is the canonical localization row. Its first arrow is the supported counit
under the canonical single-complex comparison, its middle arrow is restriction along `e`, and
its last arrow is the connecting homomorphism of the same geometric localization triangle.
The support comparison intertwines the counit and forget-support maps. The degree-zero open
comparison is normalized on every section by the right-derived unit, so it cannot be rescaled.
All comparisons and the boundary are quantified in `Prop`; no data are chosen from this theorem. -/
theorem existsExactSequence_withSupportedCounit (I : Ideal A) (hI : I.FG)
    (F : (idealComplementOpens (A := A) I).toScheme.Modules) [F.IsQuasicoherent]
    (M : ModuleCat A)
    (e : (AlgebraicGeometry.tilde (R := CommRingCat.of A) M).restrict (idealComplementOpens (A := A) I).ι ≅ F)
    (RΓ : DerivedCategory (ModuleCat A) ⥤ IdealPowerTorsion I)
    (hRΓ : IdealPowerTorsion.inclusion I ⊣ RΓ) :
    ∃ (i₀ : (DerivedCategory.homologyFunctor (ModuleCat A) 0).obj
        (ModuleCat.single0 M) ≅ M)
      (b : M ⟶ cohomology I F 0)
      (c : cohomology I F 0 ⟶ supportedCohomology I RΓ M 1),
      Mono (supportedCounitMap I M RΓ hRΓ i₀) ∧
        (ComposableArrows.mk₃ (supportedCounitMap I M RΓ hRΓ i₀) b c).Exact ∧ Epi c ∧
        i₀ = (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat A) 0).app M ∧
        let a := supportedCounitMap I M RΓ hRΓ i₀
        let X := (Spec (CommRingCat.of A)).toRingedSpace
        let Z := Scheme.affineZeroLocus I
        let K := (DerivedCategory.singleFunctor X.Modules (0 : ℤ)).obj
          (AlgebraicGeometry.tilde (R := CommRingCat.of A) M)
        let S := ModuleCat.derivedRestrictionOfScalars
          (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
        let R := ModuleCat.restrictScalars (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
        let E := RingedSpace.Module.Derived.Sections.OverGlobal.functor X Z.compl
        let V := E.obj (AlgebraicGeometry.tilde (R := CommRingCat.of A) M)
        let C := (CochainComplex.singleFunctor X.Modules (0 : ℤ)).obj
          (AlgebraicGeometry.tilde (R := CommRingCat.of A) M)
        let H₀ := DerivedCategory.homologyFunctor (ModuleCat A) 0
        let H₁ := DerivedCategory.homologyFunctor (ModuleCat A) 1
        ∃ δ : RingedSpace.ClosedSubset.GlobalSectionsWithSupport.Localization.openTerm X Z ⟶
            RingedSpace.ClosedSubset.GlobalSectionsWithSupport.Localization.shifted X Z,
          RingedSpace.ClosedSubset.GlobalSectionsWithSupport.Localization.IsBoundary X Z δ ∧
          let T := (RingedSpace.ClosedSubset.GlobalSectionsWithSupport.Localization.triangleFunctor
            X Z δ).obj K
          let j : ModuleCat.single0 (R.obj V) ⟶ S.obj T.obj₃ :=
            ((R.mapDerivedCategorySingleFunctor 0).app V).inv ≫
              S.map (DerivedCategory.Q.map
                ((HomologicalComplex.singleMapHomologicalComplex E (ComplexShape.up ℤ) 0).app
                  (AlgebraicGeometry.tilde (R := CommRingCat.of A) M)).inv ≫
                (RingedSpace.Module.Derived.Sections.OverGlobal.unit X Z.compl).app C)
          ∃ (s : (RΓ.obj (ModuleCat.single0 M)).obj ≅ S.obj T.obj₁)
            (g : ModuleCat.single0 M ≅ S.obj T.obj₂)
            (q : H₀.obj (S.obj T.obj₃) ≅ cohomology I F 0),
            hRΓ.counit.app (ModuleCat.single0 M) ≫ g.hom = s.hom ≫ S.map T.mor₁ ∧
            a = supportedCounitMap I M RΓ hRΓ
              ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat A) 0).app M) ∧
            b = ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat A) 0).app M).inv ≫
              H₀.map g.hom ≫ H₀.map (S.map T.mor₂) ≫ q.hom ∧
            c = q.inv ≫ DerivedCategory.HomologySequence.δ (S.mapTriangle.obj T) 0 1 ≫
              H₁.map s.inv ∧
            (∀ z : V,
              q.hom.hom ((H₀.map j).hom
                (((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat A) 0).app
                  (R.obj V)).inv.hom z)) =
                ((RingedSpace.moduleSectionsEvaluationFunctor
                  (idealComplementOpens (A := A) I).toScheme.toRingedSpace ⊤).toRightDerivedZero.app F).hom
                  ((Scheme.Modules.globalSectionsMap e.hom).hom
                    (((AlgebraicGeometry.tilde (R := CommRingCat.of A) M).restrictAppIso (idealComplementOpens (A := A) I).ι ⊤).inv.hom
                      (((AlgebraicGeometry.tilde (R := CommRingCat.of A) M).presheaf.map
                        (eqToHom (show Opposite.op Z.compl =
                          Opposite.op ((idealComplementOpens (A := A) I).ι ''ᵁ
                            (⊤ : (idealComplementOpens (A := A) I).toScheme.Opens)) from by
                          rw [Scheme.Opens.ι_image_top]
                          rfl))).hom z)))) ∧
            ∀ m : M, b.hom m =
              ((RingedSpace.moduleSectionsEvaluationFunctor
                (idealComplementOpens (A := A) I).toScheme.toRingedSpace ⊤).toRightDerivedZero.app F).hom
                ((Scheme.Modules.globalSectionsMap e.hom).hom
                  ((Scheme.Modules.globalSectionsRestrict (idealComplementOpens (A := A) I)
                    (AlgebraicGeometry.tilde (R := CommRingCat.of A) M)).hom ((@AlgebraicGeometry.tilde.toOpen (CommRingCat.of A) M ⊤).hom m))) := sorry

/-- An affine tilde presentation gives the five-term exact sequence relating supported and
complement cohomology. See `existsExactSequence_withSupportedCounit` for the canonical maps
and the compatible localization triangle. -/
theorem existsExactSequence (I : Ideal A) (hI : I.FG)
    (F : (idealComplementOpens I).toScheme.Modules) [F.IsQuasicoherent]
    (M : ModuleCat A)
    (e : (AlgebraicGeometry.tilde M).restrict (idealComplementOpens I).ι ≅ F)
    (RΓ : DerivedCategory (ModuleCat A) ⥤ IdealPowerTorsion I)
    (hRΓ : IdealPowerTorsion.inclusion I ⊣ RΓ) :
    ∃ a : supportedCohomology I RΓ M 0 ⟶ M,
      ∃ b : M ⟶ cohomology I F 0,
        ∃ c : cohomology I F 0 ⟶ supportedCohomology I RΓ M 1,
          Mono a ∧ (ComposableArrows.mk₃ a b c).Exact ∧ Epi c := by
  obtain ⟨i₀, b, c, hmono, hexact, hepi, _⟩ :=
    existsExactSequence_withSupportedCounit I hI F M e RΓ hRΓ
  exact ⟨supportedCounitMap I M RΓ hRΓ i₀, b, c, hmono, hexact, hepi⟩

/-- In positive degree, cohomology on an affine ideal complement is the next supported local
cohomology module of any affine tilde presentation. -/
theorem higherCohomology_isomorphic (I : Ideal A) (hI : I.FG)
    (F : (idealComplementOpens I).toScheme.Modules) [F.IsQuasicoherent]
    (M : ModuleCat A)
    (e : (AlgebraicGeometry.tilde M).restrict (idealComplementOpens I).ι ≅ F)
    (RΓ : DerivedCategory (ModuleCat A) ⥤ IdealPowerTorsion I)
    (hRΓ : IdealPowerTorsion.inclusion I ⊣ RΓ)
    (p : ℕ) (hp : 0 < p) :
    IsIsomorphic (cohomology I F p)
      (supportedCohomology I RΓ M ((p + 1 : ℕ) : ℤ)) := sorry

/-- The degree-zero cohomology module gives a tilde presentation of a quasicoherent module on an
affine ideal complement. -/
theorem cohomologyZero_tildeRestriction_isomorphic (I : Ideal A) (hI : I.FG)
    (F : (idealComplementOpens I).toScheme.Modules) [F.IsQuasicoherent] :
    IsIsomorphic
      ((AlgebraicGeometry.tilde (cohomology I F 0 : ModuleCat A)).restrict
        (idealComplementOpens I).ι) F := sorry

/-- Degree-zero supported local cohomology vanishes for the canonical degree-zero presentation. -/
theorem cohomologyZero_supportedH0_isZero (I : Ideal A) (hI : I.FG)
    (F : (idealComplementOpens I).toScheme.Modules) [F.IsQuasicoherent]
    (RΓ : DerivedCategory (ModuleCat A) ⥤ IdealPowerTorsion I)
    (hRΓ : IdealPowerTorsion.inclusion I ⊣ RΓ) :
    IsZero (supportedCohomology I RΓ (cohomology I F 0) 0) := sorry

/-- Degree-one supported local cohomology vanishes for the canonical degree-zero presentation. -/
theorem cohomologyZero_supportedH1_isZero (I : Ideal A) (hI : I.FG)
    (F : (idealComplementOpens I).toScheme.Modules) [F.IsQuasicoherent]
    (RΓ : DerivedCategory (ModuleCat A) ⥤ IdealPowerTorsion I)
    (hRΓ : IdealPowerTorsion.inclusion I ⊣ RΓ) :
    IsZero (supportedCohomology I RΓ (cohomology I F 0) 1) := sorry

/-- A coherent module on an affine ideal complement over a Noetherian ring is the restriction
of the tilde module of a finite module. -/
theorem existsFiniteExtension [IsNoetherianRing A] (I : Ideal A)
    (F : (idealComplementOpens I).toScheme.Modules) [F.IsCoherent] :
    ∃ M : ModuleCat A, Module.Finite A M ∧
      IsIsomorphic ((AlgebraicGeometry.tilde M).restrict (idealComplementOpens I).ι) F := sorry

/-- A finite tilde extension of a coherent module on an affine ideal complement over a
Noetherian ring gives the five-term exact sequence relating supported and complement
cohomology. The canonical maps are specified by `existsExactSequence_withSupportedCounit`,
using `I.fg_of_isNoetherianRing`. -/
theorem existsExactSequence_of_finiteExtension [IsNoetherianRing A] (I : Ideal A)
    (F : (idealComplementOpens I).toScheme.Modules) [F.IsCoherent]
    (M : ModuleCat A) [Module.Finite A M]
    (e : (AlgebraicGeometry.tilde M).restrict (idealComplementOpens I).ι ≅ F)
    (RΓ : DerivedCategory (ModuleCat A) ⥤ IdealPowerTorsion I)
    (hRΓ : IdealPowerTorsion.inclusion I ⊣ RΓ) :
    ∃ a : supportedCohomology I RΓ M 0 ⟶ M,
      ∃ b : M ⟶ cohomology I F 0,
        ∃ c : cohomology I F 0 ⟶ supportedCohomology I RΓ M 1,
          Mono a ∧ (ComposableArrows.mk₃ a b c).Exact ∧ Epi c := by
  obtain ⟨i₀, b, c, hmono, hexact, hepi, _⟩ :=
    existsExactSequence_withSupportedCounit I I.fg_of_isNoetherianRing F M e RΓ hRΓ
  exact ⟨supportedCounitMap I M RΓ hRΓ i₀, b, c, hmono, hexact, hepi⟩

/-- Positive-degree cohomology of a coherent module on an affine ideal complement over a
Noetherian ring is the next supported local cohomology module of any finite tilde extension. -/
theorem higherCohomology_isomorphic_of_finiteExtension [IsNoetherianRing A] (I : Ideal A)
    (F : (idealComplementOpens I).toScheme.Modules) [F.IsCoherent]
    (M : ModuleCat A) [Module.Finite A M]
    (e : (AlgebraicGeometry.tilde M).restrict (idealComplementOpens I).ι ≅ F)
    (RΓ : DerivedCategory (ModuleCat A) ⥤ IdealPowerTorsion I)
    (hRΓ : IdealPowerTorsion.inclusion I ⊣ RΓ)
    (p : ℕ) (hp : 0 < p) :
    IsIsomorphic (cohomology I F p)
      (supportedCohomology I RΓ M ((p + 1 : ℕ) : ℤ)) := sorry

/-- The higher direct image of a coherent module from an affine ideal complement over a
Noetherian ring is coherent exactly when its complement cohomology module is finite. -/
theorem higherDirectImage_isCoherent_iff_cohomology_finite [IsNoetherianRing A] (I : Ideal A)
    (F : (idealComplementOpens I).toScheme.Modules) [F.IsCoherent] (p : ℕ) :
    (RingedSpace.Hom.higherDirectImageModule
      (idealComplementOpens I).ι.toShHom F p).IsCoherent ↔
      Module.Finite A (cohomology I F p) := sorry

/-- For a finite tilde extension of a coherent module on an affine ideal complement over a
Noetherian ring, finiteness of complement cohomology is equivalent to finiteness of the next
supported local cohomology module, including in degree zero. -/
theorem cohomology_finite_iff_supportedCohomology_finite [IsNoetherianRing A] (I : Ideal A)
    (F : (idealComplementOpens I).toScheme.Modules) [F.IsCoherent]
    (M : ModuleCat A) [Module.Finite A M]
    (e : (AlgebraicGeometry.tilde M).restrict (idealComplementOpens I).ι ≅ F)
    (RΓ : DerivedCategory (ModuleCat A) ⥤ IdealPowerTorsion I)
    (hRΓ : IdealPowerTorsion.inclusion I ⊣ RΓ) (p : ℕ) :
    Module.Finite A (cohomology I F p) ↔
      Module.Finite A (supportedCohomology I RΓ M ((p + 1 : ℕ) : ℤ)) := sorry

/-- Finite degree-zero cohomology gives a canonical finite tilde extension of a coherent
module on an affine ideal complement over a Noetherian ring. -/
theorem cohomologyZero_tildeRestriction_isomorphic_of_finite [IsNoetherianRing A] (I : Ideal A)
    (F : (idealComplementOpens I).toScheme.Modules) [F.IsCoherent]
    [Module.Finite A (cohomology I F 0)] :
    IsIsomorphic
      ((AlgebraicGeometry.tilde (cohomology I F 0 : ModuleCat A)).restrict
        (idealComplementOpens I).ι) F := sorry

/-- The canonical finite degree-zero extension of a coherent module on an affine ideal
complement over a Noetherian ring has vanishing degree-zero supported local cohomology. -/
theorem cohomologyZero_supportedH0_isZero_of_finite [IsNoetherianRing A] (I : Ideal A)
    (F : (idealComplementOpens I).toScheme.Modules) [F.IsCoherent]
    [Module.Finite A (cohomology I F 0)]
    (RΓ : DerivedCategory (ModuleCat A) ⥤ IdealPowerTorsion I)
    (hRΓ : IdealPowerTorsion.inclusion I ⊣ RΓ) :
    IsZero (supportedCohomology I RΓ (cohomology I F 0) 0) := sorry

/-- The canonical finite degree-zero extension of a coherent module on an affine ideal
complement over a Noetherian ring has vanishing degree-one supported local cohomology. -/
theorem cohomologyZero_supportedH1_isZero_of_finite [IsNoetherianRing A] (I : Ideal A)
    (F : (idealComplementOpens I).toScheme.Modules) [F.IsCoherent]
    [Module.Finite A (cohomology I F 0)]
    (RΓ : DerivedCategory (ModuleCat A) ⥤ IdealPowerTorsion I)
    (hRΓ : IdealPowerTorsion.inclusion I ⊣ RΓ) :
    IsZero (supportedCohomology I RΓ (cohomology I F 0) 1) := sorry

end AlgebraicGeometry.Scheme.Modules.IdealComplement
