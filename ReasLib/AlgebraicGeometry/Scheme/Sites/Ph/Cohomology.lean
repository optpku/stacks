module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ph.Adjunction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.GlobalSections
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.CategoryTheory.Sites.Derived.SectionsComparison
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived.ExactSquare
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Torsion

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme
open CategoryTheory.GrothendieckTopology
open CategoryTheory.Sheaf
open scoped GrothendieckTopologyDerivedSections

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PhComparison

-- Pin the Abelian-induced additive and zero-morphism structures used by the
-- ordinary and total derived functors.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms
set_option backward.isDefEq.respectTransparency false

/-- The canonical inverse image is additive since it preserves finite products. -/
instance aInverseImage_additive (X : Scheme.{u}) :
    (aInverseImage (Over.mk (𝟙 X))).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The target of the sections comparison preserves zero morphisms by additivity. -/
instance aInverseImage_sections_preservesZeroMorphisms (X : Scheme.{u}) :
    (aInverseImage (Over.mk (𝟙 X)) ⋙
      siteAbelianSectionsFunctor ((Scheme.bigPhSite X).over (Over.mk (𝟙 X)))
        (Over.mk (𝟙 (Over.mk (𝟙 X))))).PreservesZeroMorphisms := by
  letI : (aInverseImage (Over.mk (𝟙 X))).Additive := aInverseImage_additive X
  letI : (siteAbelianSectionsFunctor ((Scheme.bigPhSite X).over (Over.mk (𝟙 X)))
      (Over.mk (𝟙 (Over.mk (𝟙 X))))).Additive :=
    siteAbelianSectionsFunctor_additive _ _
  exact Functor.preservesZeroMorphisms_of_additive _

/-- The image of the terminal small étale object is the terminal big-site object. -/
def globalEtaleOverIso (X : Scheme.{u}) :
    (piSiteFunctor (Over.mk (𝟙 X))).obj (Etale.globalEtale X) ≅
      Over.mk (𝟙 (Over.mk (𝟙 X))) :=
  Over.isoMk (Over.isoMk (Iso.refl X))

/-- Global sections of the direct image are global sections on the big ph site.
Both components come from restriction of presheaves and the terminal-object identification. -/
def aPushforwardSectionsIso (X : Scheme.{u}) :
    aPushforward (Over.mk (𝟙 X)) ⋙ siteAbelianSectionsFunctor X.smallEtaleTopology
        (Etale.globalEtale X) ≅
      siteAbelianSectionsFunctor ((Scheme.bigPhSite X).over (Over.mk (𝟙 X))) (Over.mk (𝟙 (Over.mk (𝟙 X)))) :=
  letI : (𝟭 (Over (Over.mk (𝟙 X)))).IsContinuous
      ((X.overGrothendieckTopology @Etale).over (Over.mk (𝟙 X)))
      ((Scheme.bigPhSite X).over (Over.mk (𝟙 X))) :=
    comparisonOver_id_isContinuous (etale_le_ph X) (Over.mk (𝟙 X))
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (comparisonTopologyPushforwardAb (etale_le_ph X) (Over.mk (𝟙 X)))
      (SiteAbelianSectionsDerived.sectionsIso
        (piSiteFunctor (Over.mk (𝟙 X))) (Etale.globalEtale X)) ≪≫
    SiteAbelianSectionsDerived.sectionsIso (𝟭 (Over (Over.mk (𝟙 X))))
      ((piSiteFunctor (Over.mk (𝟙 X))).obj (Etale.globalEtale X)) ≪≫
    (sheafSections ((Scheme.bigPhSite X).over (Over.mk (𝟙 X))) AddCommGrpCat.{u + 1}).mapIso
      (globalEtaleOverIso X).symm.op

/-- The canonical sections comparison is the adjunction unit followed by evaluation
of the direct image at the terminal object. -/
def aInverseSectionsMap (X : Scheme.{u}) :
    siteAbelianSectionsFunctor X.smallEtaleTopology (Etale.globalEtale X) ⟶
      aInverseImage (Over.mk (𝟙 X)) ⋙ siteAbelianSectionsFunctor ((Scheme.bigPhSite X).over (Over.mk (𝟙 X)))
        (Over.mk (𝟙 (Over.mk (𝟙 X)))) :=
  Functor.whiskerRight (aAdjunction (Over.mk (𝟙 X))).unit
      (siteAbelianSectionsFunctor X.smallEtaleTopology (Etale.globalEtale X)) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (aInverseImage (Over.mk (𝟙 X))) (aPushforwardSectionsIso X).hom

/-- The canonical comparison of derived sections, obtained by deriving the
sections map induced by the adjunction unit. No inverse of a comparison map is used. -/
def aInverseDerivedSectionsMap (X : Scheme.{u}) :
    RΓ[X.smallEtaleTopology](Etale.globalEtale X) ⟶
      (aInverseImage (Over.mk (𝟙 X))).mapDerivedCategory ⋙
        RΓ[(Scheme.bigPhSite X).over (Over.mk (𝟙 X))](Over.mk (𝟙 (Over.mk (𝟙 X)))) := by
  letI := Functor.instIsRightDerivedFunctorTotalRightDerivedTotalRightDerivedUnit
    (Functor.RightDerived.Cochain.toDerived
      (siteAbelianSectionsFunctor X.smallEtaleTopology (Etale.globalEtale X)))
    (DerivedCategory.Q :
      CochainComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) ℤ ⥤ _)
    (HomologicalComplex.quasiIso
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ))
  exact
  (RΓ[X.smallEtaleTopology](Etale.globalEtale X)).rightDerivedDesc
    (Functor.RightDerived.Cochain.unit
      (siteAbelianSectionsFunctor X.smallEtaleTopology (Etale.globalEtale X)))
    (HomologicalComplex.quasiIso
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ))
    _
    (Functor.whiskerRight
        (by
          letI : (aInverseImage (Over.mk (𝟙 X)) ⋙
              siteAbelianSectionsFunctor ((Scheme.bigPhSite X).over (Over.mk (𝟙 X)))
                (Over.mk (𝟙 (Over.mk (𝟙 X))))).PreservesZeroMorphisms :=
            aInverseImage_sections_preservesZeroMorphisms X
          exact NatTrans.mapHomologicalComplex
            (G := aInverseImage (Over.mk (𝟙 X)) ⋙
              siteAbelianSectionsFunctor ((Scheme.bigPhSite X).over (Over.mk (𝟙 X)))
                (Over.mk (𝟙 (Over.mk (𝟙 X)))))
            (aInverseSectionsMap X) (ComplexShape.up ℤ))
        DerivedCategory.Q ≫
      Functor.RightDerived.Cochain.ExactFirst.unit (ExactFunctor.of (aInverseImage (Over.mk (𝟙 X))))
        (siteAbelianSectionsFunctor ((Scheme.bigPhSite X).over (Over.mk (𝟙 X))) (Over.mk (𝟙 (Over.mk (𝟙 X))))))

/-- Before localization the derived comparison is the termwise sections
comparison followed by the right-derived unit on the ph site. This equation
specifies the comparison via the universal property of derived sections. -/
theorem aInverseDerivedSectionsMap_fac (X : Scheme.{u}) :
    Functor.RightDerived.Cochain.unit
        (siteAbelianSectionsFunctor X.smallEtaleTopology (Etale.globalEtale X)) ≫
      Functor.whiskerLeft DerivedCategory.Q (aInverseDerivedSectionsMap X) =
    Functor.whiskerRight
        (by
          letI : (aInverseImage (Over.mk (𝟙 X)) ⋙
              siteAbelianSectionsFunctor ((Scheme.bigPhSite X).over (Over.mk (𝟙 X)))
                (Over.mk (𝟙 (Over.mk (𝟙 X))))).PreservesZeroMorphisms :=
            aInverseImage_sections_preservesZeroMorphisms X
          exact NatTrans.mapHomologicalComplex
            (G := aInverseImage (Over.mk (𝟙 X)) ⋙
              siteAbelianSectionsFunctor ((Scheme.bigPhSite X).over (Over.mk (𝟙 X)))
                (Over.mk (𝟙 (Over.mk (𝟙 X)))))
            (aInverseSectionsMap X) (ComplexShape.up ℤ))
        DerivedCategory.Q ≫
      Functor.RightDerived.Cochain.ExactFirst.unit (ExactFunctor.of (aInverseImage (Over.mk (𝟙 X))))
        (siteAbelianSectionsFunctor ((Scheme.bigPhSite X).over (Over.mk (𝟙 X))) (Over.mk (𝟙 (Over.mk (𝟙 X))))) := by
  exact (RΓ[X.smallEtaleTopology](Etale.globalEtale X)).rightDerived_fac
    (Functor.RightDerived.Cochain.unit
      (siteAbelianSectionsFunctor X.smallEtaleTopology (Etale.globalEtale X)))
    (HomologicalComplex.quasiIso
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ)) _ _

/-- The canonical comparison on bounded-below derived sections, obtained from
 the adjunction-unit sections comparison by the universal property above. -/
def plusDerivedSections_aInverseImage {X : Scheme.{u}}
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})) :
    (RΓ[X.smallEtaleTopology](Etale.globalEtale X)).obj K.obj ⟶
      (RΓ[(Scheme.bigPhSite X).over (Over.mk (𝟙 X))](Over.mk (𝟙 (Over.mk (𝟙 X))))).obj
        (DerivedCategory.Plus.ι.obj ((plusAInverseImage (Over.mk (𝟙 X))).obj K)) :=
  (aInverseDerivedSectionsMap X).app K.obj

/-- The canonical ph comparison is invertible for bounded-below complexes
with locally torsion cohomology (Stacks 0DE5). -/
theorem plusDerivedSections_aInverseImage_isIso {X : Scheme.{u}}
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}))
    (hK : DerivedCategory.Plus.cohomologyIn (Sheaf.torsion X.smallEtaleTopology) K) :
    IsIso (plusDerivedSections_aInverseImage K) := sorry

/-- The canonical hypercohomology comparison in every integer degree. -/
def plusCohomology_aInverseImageMap {X : Scheme.{u}}
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}))
    (q : ℤ) :=
  (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).map
    (plusDerivedSections_aInverseImage K)

/-- Torsion cohomology makes the canonical hypercohomology comparison invertible. -/
theorem plusCohomology_aInverseImageMap_isIso {X : Scheme.{u}}
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}))
    (hK : DerivedCategory.Plus.cohomologyIn (Sheaf.torsion X.smallEtaleTopology) K)
    (q : ℤ) : IsIso (plusCohomology_aInverseImageMap K q) := by
  letI := plusDerivedSections_aInverseImage_isIso K hK
  exact Functor.map_isIso _ _

/-- The ordinary cohomology comparison derives the same adjunction-unit square. -/
def cohomology_aInverseImageMap {X : Scheme.{u}}
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℕ) :
    ((siteAbelianSectionsFunctor X.smallEtaleTopology (Etale.globalEtale X)).rightDerived q).obj F ⟶
      ((siteAbelianSectionsFunctor ((Scheme.bigPhSite X).over (Over.mk (𝟙 X)))
        (Over.mk (𝟙 (Over.mk (𝟙 X))))).rightDerived q).obj
          ((aInverseImage (Over.mk (𝟙 X))).obj F) := by
  letI : (aInverseImage (Over.mk (𝟙 X))).Additive := aInverseImage_additive X
  letI : PreservesFiniteLimits (aInverseImage (Over.mk (𝟙 X))) :=
    aInverseImage_preservesFiniteLimits (Over.mk (𝟙 X))
  letI : PreservesFiniteColimits (aInverseImage (Over.mk (𝟙 X))) :=
    aInverseImage_preservesFiniteColimits (Over.mk (𝟙 X))
  exact Functor.RightDerived.exactSquareApp
    (siteAbelianSectionsFunctor X.smallEtaleTopology (Etale.globalEtale X))
    (siteAbelianSectionsFunctor ((Scheme.bigPhSite X).over (Over.mk (𝟙 X)))
      (Over.mk (𝟙 (Over.mk (𝟙 X)))))
    (aInverseImage (Over.mk (𝟙 X))) (𝟭 AddCommGrpCat.{u + 1})
    ((Functor.rightUnitor _).hom ≫ aInverseSectionsMap X) q F

/-- The canonical ordinary comparison is invertible on locally torsion sheaves. -/
theorem cohomology_aInverseImageMap_isIso {X : Scheme.{u}}
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : F.IsLocallyTorsion) (q : ℕ) :
    IsIso (cohomology_aInverseImageMap F q) := sorry

/-- Étale cohomology of a locally torsion abelian sheaf agrees with ph-cohomology
of its canonical inverse image. -/
theorem cohomology_aInverseImage {X : Scheme.{u}}
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    (hF : F.IsLocallyTorsion) (q : ℕ) :
    IsIsomorphic
      (((siteAbelianSectionsFunctor X.smallEtaleTopology (Etale.globalEtale X)).rightDerived q).obj F)
      (((siteAbelianSectionsFunctor ((Scheme.bigPhSite X).over (Over.mk (𝟙 X)))
          (Over.mk (𝟙 (Over.mk (𝟙 X))))).rightDerived q).obj
        ((aInverseImage (Over.mk (𝟙 X))).obj F)) := by
  exact ⟨@asIso _ _ _ _ (cohomology_aInverseImageMap F q)
    (cohomology_aInverseImageMap_isIso F hF q)⟩

/-- Étale hypercohomology of a bounded-below complex with locally torsion cohomology
sheaves agrees with ph-hypercohomology of its canonical inverse image. -/
theorem plusCohomology_aInverseImage {X : Scheme.{u}}
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}))
    (hK : DerivedCategory.Plus.cohomologyIn (Sheaf.torsion X.smallEtaleTopology) K)
    (q : ℤ) :
    IsIsomorphic
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).obj
        ((RΓ[X.smallEtaleTopology](Etale.globalEtale X)).obj (DerivedCategory.Plus.ι.obj K)))
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).obj
        ((RΓ[(Scheme.bigPhSite X).over (Over.mk (𝟙 X))](Over.mk (𝟙 (Over.mk (𝟙 X))))).obj
          (DerivedCategory.Plus.ι.obj ((plusAInverseImage (Over.mk (𝟙 X))).obj K)))) := by
  exact ⟨@asIso _ _ _ _ (plusCohomology_aInverseImageMap K q)
    (plusCohomology_aInverseImageMap_isIso K hK q)⟩

/-- Étale and ph-cohomology of the constant sheaf of any torsion abelian group agree. -/
theorem cohomology_constant {X : Scheme.{u}}
    (A : AddCommGrpCat.{u + 1}) (hA : AddMonoid.IsTorsion A) (q : ℕ) :
    -- Local instance justification (defeq pin): pin the canonical weak-sheafification proof from the existing named sheafification instance because global weak-sheafification search times out even with specialized direct-projection instances.
    letI : HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
      @HasSheafify.isRightAdjoint _ _ X.smallEtaleTopology AddCommGrpCat.{u + 1} _
        (smallEtale_hasSheafify_addCommGrp X)
    -- Local instance justification (defeq pin): pin the canonical weak-sheafification proof from the existing named sheafification instance because global weak-sheafification search times out even with specialized direct-projection instances.
    letI : HasWeakSheafify ((Scheme.bigPhSite X).over (Over.mk (𝟙 X)))
        AddCommGrpCat.{u + 1} :=
      @HasSheafify.isRightAdjoint _ _ ((Scheme.bigPhSite X).over (Over.mk (𝟙 X)))
        AddCommGrpCat.{u + 1} _ (phSlice_hasSheafify_addCommGrp (Over.mk (𝟙 X)))
    IsIsomorphic
      (((siteAbelianSectionsFunctor X.smallEtaleTopology (Etale.globalEtale X)).rightDerived q).obj
        ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A))
      (((siteAbelianSectionsFunctor ((Scheme.bigPhSite X).over (Over.mk (𝟙 X)))
          (Over.mk (𝟙 (Over.mk (𝟙 X))))).rightDerived q).obj
        ((constantSheaf ((Scheme.bigPhSite X).over (Over.mk (𝟙 X)))
          AddCommGrpCat.{u + 1}).obj A)) := sorry

end AlgebraicGeometry.Scheme.PhComparison

end

end
