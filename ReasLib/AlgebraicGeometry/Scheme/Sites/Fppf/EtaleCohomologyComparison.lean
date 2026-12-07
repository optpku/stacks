module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.EtaleAdjunction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.GlobalSections
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.CategoryTheory.Sites.Derived.SectionsComparison
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition
public import Mathlib.CategoryTheory.Sites.ConstantSheaf

/-!
# Fppf and étale cohomology comparison

Étale cohomology and bounded-below hypercohomology agree with fppf cohomology
after the canonical inverse image, including for constant abelian sheaves.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme
open CategoryTheory.GrothendieckTopology
open CategoryTheory.Sheaf
open scoped GrothendieckTopologyDerivedSections

-- The canonical abelian-sheaf owner is polymorphic in the universe of the site.  Prefer it when
-- elaborating public source-facing facades, so both `Etale` and `Over X` use coefficient level
-- `u + 1` consistently.
attribute [instance 2000] CategoryTheory.AbelianSheaf.hasSheafify
-- Resolve weak sheafification through this owner before searching for other adjunctions.
attribute [instance 2000] CategoryTheory.HasSheafify.isRightAdjoint

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.FppfEtale

/-- The image of the terminal small étale object is the terminal big-site object. -/
def globalEtaleOverIso (X : Scheme.{u}) :
    (Etale.SmallToBig.relocalizationFunctor (𝟙 X)).obj (Etale.globalEtale X) ≅
      Over.mk (𝟙 X) :=
  Over.isoMk (Iso.refl X) (by change 𝟙 X ≫ 𝟙 X = 𝟙 X ≫ 𝟙 X; rfl)

/-- Global sections of the direct image are global sections on the big fppf site.
Both components come from restriction of presheaves and the terminal-object identification. -/
def aPushforwardSectionsIso (X : Scheme.{u}) :
    aPushforward X ⋙ siteAbelianSectionsFunctor.{u + 1, u, u + 1} X.smallEtaleTopology
        (Etale.globalEtale X) ≅
      siteAbelianSectionsFunctor.{u + 1, u, u + 1}
        (fppfTopology.over X) (Over.mk (𝟙 X)) :=
  letI : (𝟭 (Over X)).IsContinuous (etaleTopology.over X) (fppfTopology.over X) :=
    comparisonOver_id_isContinuous
    (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) X
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (epsilonPushforward X)
      (SiteAbelianSectionsDerived.sectionsIso
        (Etale.SmallToBig.relocalizationFunctor (𝟙 X)) (Etale.globalEtale X)) ≪≫
    SiteAbelianSectionsDerived.sectionsIso (𝟭 (Over X))
      ((Etale.SmallToBig.relocalizationFunctor (𝟙 X)).obj (Etale.globalEtale X)) ≪≫
    (sheafSections (fppfTopology.over X) AddCommGrpCat.{u + 1}).mapIso
      (globalEtaleOverIso X).symm.op

/-- The canonical sections comparison is the adjunction unit followed by evaluation
of the direct image at the terminal object. -/
def aInverseSectionsMap (X : Scheme.{u}) :
    siteAbelianSectionsFunctor.{u + 1, u, u + 1}
        X.smallEtaleTopology (Etale.globalEtale X) ⟶
      aInverseAb X ⋙ siteAbelianSectionsFunctor.{u + 1, u, u + 1}
        (fppfTopology.over X)
        (Over.mk (𝟙 X)) :=
  Functor.whiskerRight (aAdjunction X).unit
      (siteAbelianSectionsFunctor.{u + 1, u, u + 1} X.smallEtaleTopology (Etale.globalEtale X)) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (aInverseAb X) (aPushforwardSectionsIso X).hom

/-- The canonical comparison of derived sections, obtained by deriving the
sections map induced by the adjunction unit. No inverse of a comparison map is used. -/
def aInverseDerivedSectionsMap (X : Scheme.{u}) :
    siteAbelianSectionsDerived.{u + 1, u, u + 1}
        X.smallEtaleTopology (Etale.globalEtale X) ⟶
      (aInverseAb X).mapDerivedCategory ⋙
        siteAbelianSectionsDerived.{u + 1, u, u + 1}
          (fppfTopology.over X) (Over.mk (𝟙 X)) := by
  letI := Functor.instIsRightDerivedFunctorTotalRightDerivedTotalRightDerivedUnit
    (Functor.RightDerived.Cochain.toDerived
      (siteAbelianSectionsFunctor.{u + 1, u, u + 1}
        X.smallEtaleTopology (Etale.globalEtale X)))
    (DerivedCategory.Q :
      CochainComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) ℤ ⥤ _)
    (HomologicalComplex.quasiIso
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ))
  exact
  (siteAbelianSectionsDerived.{u + 1, u, u + 1}
      X.smallEtaleTopology (Etale.globalEtale X)).rightDerivedDesc
    (Functor.RightDerived.Cochain.unit
      (siteAbelianSectionsFunctor.{u + 1, u, u + 1}
        X.smallEtaleTopology (Etale.globalEtale X)))
    (HomologicalComplex.quasiIso
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ))
    _
    (Functor.whiskerRight
        (NatTrans.mapHomologicalComplex (aInverseSectionsMap X) (ComplexShape.up ℤ))
        DerivedCategory.Q ≫
      Functor.RightDerived.Cochain.ExactFirst.unit (ExactFunctor.of (aInverseAb X))
        (siteAbelianSectionsFunctor.{u + 1, u, u + 1}
          (fppfTopology.over X) (Over.mk (𝟙 X))))

/-- Before localization the derived comparison is the termwise sections
comparison followed by the right-derived unit on the fppf site. This equation
specifies the comparison via the universal property of derived sections. -/
theorem aInverseDerivedSectionsMap_fac (X : Scheme.{u}) :
    Functor.RightDerived.Cochain.unit
        (siteAbelianSectionsFunctor.{u + 1, u, u + 1}
          X.smallEtaleTopology (Etale.globalEtale X)) ≫
      Functor.whiskerLeft DerivedCategory.Q (aInverseDerivedSectionsMap X) =
    Functor.whiskerRight
        (NatTrans.mapHomologicalComplex (aInverseSectionsMap X) (ComplexShape.up ℤ))
        DerivedCategory.Q ≫
      Functor.RightDerived.Cochain.ExactFirst.unit (ExactFunctor.of (aInverseAb X))
        (siteAbelianSectionsFunctor.{u + 1, u, u + 1}
          (fppfTopology.over X) (Over.mk (𝟙 X))) := by
  exact (siteAbelianSectionsDerived.{u + 1, u, u + 1}
      X.smallEtaleTopology (Etale.globalEtale X)).rightDerived_fac
    (Functor.RightDerived.Cochain.unit
      (siteAbelianSectionsFunctor.{u + 1, u, u + 1} X.smallEtaleTopology (Etale.globalEtale X)))
    (HomologicalComplex.quasiIso
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ)) _ _

/-- The exact derived inverse image agrees canonically with the small-to-big
étale inverse image followed by the fppf inverse image. -/
def aInverseDerivedObjIso (X : Scheme.{u})
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})) :
    (aInverseAb X).mapDerivedCategory.obj (DerivedCategory.Plus.ι.obj K) ≅
      DerivedCategory.Plus.ι.obj ((aInverseAbPlus X).obj K) :=
  ExactFunctor.MapDerivedCategory.compObjIso (piExact X)
    (comparisonTopologyPullbackAbExact
      (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) X) K.obj

/-- The full small-étale-to-fppf derived-sections comparison on a bounded-below
complex, with the existing composite presentation of `a_X⁻¹` as its target. -/
def plusDerivedSections_aInverseImage {X : Scheme.{u}}
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})) :
    (siteAbelianSectionsDerived.{u + 1, u, u + 1}
        X.smallEtaleTopology (Etale.globalEtale X)).obj
        (DerivedCategory.Plus.ι.obj K) ⟶
      (siteAbelianSectionsDerived.{u + 1, u, u + 1}
        (fppfTopology.over X) (Over.mk (𝟙 X))).obj
        (DerivedCategory.Plus.ι.obj ((aInverseAbPlus X).obj K)) :=
  (aInverseDerivedSectionsMap X).app K.obj ≫
    (siteAbelianSectionsDerived.{u + 1, u, u + 1}
      (fppfTopology.over X) (Over.mk (𝟙 X))).map (aInverseDerivedObjIso X K).hom

/-- Cohomological descent makes the canonical derived-sections comparison invertible
for every bounded-below small étale complex (Stacks 0DDT and 0DDU). -/
theorem plusDerivedSections_aInverseImage_isIso {X : Scheme.{u}}
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})) :
    IsIso (plusDerivedSections_aInverseImage K) := sorry

/-- The canonical comparison on hypercohomology is induced by the full
derived-sections comparison, in every integer degree. -/
def plusCohomology_aInverseImageMap {X : Scheme.{u}}
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}))
    (q : ℤ) :=
  (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).map
    (plusDerivedSections_aInverseImage K)

/-- The canonical small-étale-to-fppf hypercohomology comparison is invertible. -/
theorem plusCohomology_aInverseImageMap_isIso {X : Scheme.{u}}
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}))
    (q : ℤ) : IsIso (plusCohomology_aInverseImageMap K q) := by
  letI := plusDerivedSections_aInverseImage_isIso K
  exact Functor.map_isIso _ _

set_option backward.isDefEq.respectTransparency false in
/-- A comparison from the inverse image of an injective resolution to the chosen
injective resolution of the inverse image. The lifts use injectivity of the target
and exactness of inverse image. -/
def aInverseResolutionComparison {X : Scheme.{u}}
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    ((aInverseAb X).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (injectiveResolution F).cocomplex ⟶
      (injectiveResolution ((aInverseAb X).obj F)).cocomplex := by
  let L := aInverseAb X
  let I := injectiveResolution F
  let J := injectiveResolution (L.obj F)
  let P := (L.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let Q := J.cocomplex
  letI : PreservesLimit (parallelPair (I.cocomplex.d 0 1) 0) L :=
    ((aInverseAb_preservesFiniteLimits X).preservesFiniteLimits
      WalkingParallelPair).preservesLimit
  letI : Mono (L.map (I.ι.f 0)) :=
    mono_of_isLimit_fork (KernelFork.mapIsLimit _ I.isLimitKernelFork L)
  let f₀ : P.X 0 ⟶ Q.X 0 :=
    Injective.factorThru (J.ι.f 0) (L.map (I.ι.f 0))
  have h₀ : L.map (I.ι.f 0) ≫ f₀ = J.ι.f 0 :=
    Injective.comp_factorThru _ _
  let hE₀ := I.exact₀.map L
  have h₁ : L.map (I.ι.f 0) ≫ (f₀ ≫ Q.d 0 1) = 0 := by
    rw [← Category.assoc, h₀]
    exact J.ι_f_zero_comp_complex_d
  let f₁ : P.X 1 ⟶ Q.X 1 := hE₀.descToInjective (f₀ ≫ Q.d 0 1) h₁
  have hcomm : f₀ ≫ Q.d 0 1 = P.d 0 1 ≫ f₁ :=
    (hE₀.comp_descToInjective _ _).symm
  refine CochainComplex.mkHom P Q f₀ f₁ hcomm ?_
  intro n g
  let hE := (I.exact_succ n).map L
  have hzero : P.d n (n + 1) ≫ (g.2.1 ≫ Q.d (n + 1) (n + 2)) = 0 := by
    rw [← Category.assoc, ← g.2.2, Category.assoc, Q.d_comp_d, comp_zero]
  exact ⟨hE.descToInjective _ hzero, (hE.comp_descToInjective _ hzero).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- The resolution comparison extends the identity of the inverse-image sheaf. -/
theorem aInverseResolutionComparison_augmentation {X : Scheme.{u}}
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    (aInverseAb X).map ((injectiveResolution F).ι.f 0) ≫
        (aInverseResolutionComparison F).f 0 =
      (injectiveResolution ((aInverseAb X).obj F)).ι.f 0 := by
  dsimp [aInverseResolutionComparison]
  exact Injective.comp_factorThru _ _

/-- The canonical small-étale-to-fppf comparison on ordinary cohomology.
It is computed on injective resolutions: apply the adjunction-unit sections map
termwise, then the resolution comparison, and take homology. -/
def cohomology_aInverseImageMap {X : Scheme.{u}}
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℕ) :
    (((siteAbelianSectionsFunctor.{u + 1, u, u + 1} X.smallEtaleTopology (Etale.globalEtale X)).rightDerived q).obj F) ⟶
      (((siteAbelianSectionsFunctor.{u + 1, u, u + 1} (fppfTopology.over X)
        (Over.mk (𝟙 X))).rightDerived q).obj ((aInverseAb X).obj F)) :=
  let Γe := siteAbelianSectionsFunctor.{u + 1, u, u + 1} X.smallEtaleTopology (Etale.globalEtale X)
  let Γf := siteAbelianSectionsFunctor.{u + 1, u, u + 1} (fppfTopology.over X) (Over.mk (𝟙 X))
  let I := injectiveResolution F
  let J := injectiveResolution ((aInverseAb X).obj F)
  (I.isoRightDerivedObj Γe q).hom ≫
    (HomologicalComplex.homologyFunctor AddCommGrpCat.{u + 1} (ComplexShape.up ℕ) q).map
      ((NatTrans.mapHomologicalComplex (aInverseSectionsMap X) (ComplexShape.up ℕ)).app
        I.cocomplex ≫
        (Functor.mapHomologicalComplexCompIso
          (Iso.refl (aInverseAb X ⋙ Γf)) (ComplexShape.up ℕ)).inv.app I.cocomplex ≫
        (Γf.mapHomologicalComplex (ComplexShape.up ℕ)).map (aInverseResolutionComparison F)) ≫
    (J.isoRightDerivedObj Γf q).inv

/-- The canonical ordinary cohomology comparison is invertible (Stacks 0DDU (1)). -/
theorem cohomology_aInverseImageMap_isIso {X : Scheme.{u}}
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℕ) :
    IsIso (cohomology_aInverseImageMap F q) := sorry

/-- Étale cohomology of an abelian sheaf agrees with fppf cohomology of its
canonical inverse image. -/
theorem cohomology_aInverseImage {X : Scheme.{u}}
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℕ) :
    IsIsomorphic
      (((siteAbelianSectionsFunctor.{u + 1, u, u + 1} X.smallEtaleTopology (Etale.globalEtale X)).rightDerived q).obj F)
      (((siteAbelianSectionsFunctor.{u + 1, u, u + 1} (fppfTopology.over X)
          (Over.mk (𝟙 X))).rightDerived q).obj ((aInverseAb X).obj F)) := by
  letI := cohomology_aInverseImageMap_isIso F q
  exact ⟨asIso (cohomology_aInverseImageMap F q)⟩

/-- Étale hypercohomology of a bounded-below complex of abelian sheaves agrees
with fppf hypercohomology of its canonical inverse image. -/
theorem plusCohomology_aInverseImage {X : Scheme.{u}}
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}))
    (q : ℤ) :
    IsIsomorphic
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).obj
        ((RΓ[X.smallEtaleTopology](Etale.globalEtale X)).obj (DerivedCategory.Plus.ι.obj K)))
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).obj
        ((RΓ[fppfTopology.over X](Over.mk (𝟙 X))).obj
          (DerivedCategory.Plus.ι.obj ((aInverseAbPlus X).obj K)))) := by
  letI := plusCohomology_aInverseImageMap_isIso K q
  exact ⟨asIso (plusCohomology_aInverseImageMap K q)⟩

/-- The canonical inverse image of a constant abelian sheaf on the small étale
site is isomorphic to the constant abelian sheaf on the big fppf slice. -/
theorem aInverseAb_obj_constantSheaf {X : Scheme.{u}} (A : AddCommGrpCat.{u + 1}) :
    IsIsomorphic
      ((aInverseAb X).obj
        ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A))
      ((constantSheaf (fppfTopology.over X) AddCommGrpCat.{u + 1}).obj A) := sorry

/-- Étale and fppf cohomology of the constant sheaf of any abelian group agree. -/
theorem cohomology_constant {X : Scheme.{u}}
    (A : AddCommGrpCat.{u + 1}) (q : ℕ) :
    IsIsomorphic
      (((siteAbelianSectionsFunctor.{u + 1, u, u + 1} X.smallEtaleTopology (Etale.globalEtale X)).rightDerived q).obj
        ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A))
      (((siteAbelianSectionsFunctor.{u + 1, u, u + 1} (fppfTopology.over X)
          (Over.mk (𝟙 X))).rightDerived q).obj
        ((constantSheaf (fppfTopology.over X) AddCommGrpCat.{u + 1}).obj A)) := sorry

end AlgebraicGeometry.Scheme.FppfEtale

end

end
