module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Abelian.Sheafification
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Specialization.Derived
public import ReasLib.CategoryTheory.Sites.Derived.SectionsComparison
public import ReasLib.CategoryTheory.Functor.Derived.Composition.Right
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel.Composition
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Adjunction

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

/- Private implementation visibility justification: public comparison maps use private
cochain and germ constructions without exporting an implementation interface. -/
set_option backward.privateInPublic true

universe u

namespace AlgebraicGeometry.Scheme.Etale.Derived

variable {X S : Scheme.{u}}

/-- Global étale sections with the canonical sheafification evidence fixed. -/
private abbrev globalSectionsFunctor (T : Scheme.{u}) :=
  @siteAbelianSectionsFunctor.{u + 1, u, u + 1} T.Etale inferInstance
    T.smallEtaleTopology (globalEtale T) (Abelian.sectionsSheafification T)

/-- Derived global étale sections with the canonical sheafification evidence fixed. -/
private abbrev globalSectionsDerived (T : Scheme.{u}) :=
  @siteAbelianSectionsDerived.{u + 1, u, u + 1} T.Etale inferInstance
    T.smallEtaleTopology (globalEtale T) (Abelian.sectionsSheafification T) inferInstance


/-- Use the native universal witness of the actual total-derived functor, rather
than an independently admitted certificate for the same functor and unit. -/
private theorem globalSectionsIsRightDerived (T : Scheme.{u}) :
    (globalSectionsDerived T).IsRightDerivedFunctor
      (Functor.RightDerived.Cochain.unit (globalSectionsFunctor T))
      (HomologicalComplex.quasiIso
        (Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ)) :=
  Functor.instIsRightDerivedFunctorTotalRightDerivedTotalRightDerivedUnit
    (Functor.RightDerived.Cochain.toDerived (globalSectionsFunctor T))
    DerivedCategory.Q
    (HomologicalComplex.quasiIso
      (Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ))


/-- The normalized lift determines a section of the base-changed étale object. -/
private def pointedNeighborhoodSection {T : Scheme.{u}} {s : GeometricPoint S}
    {j : T ⟶ S} (neighborhood : StrictHenselianNeighborhood s j)
    (U : S.Etale) (point : s.toSmallEtalePoint.fiber.obj U) :
    globalEtale T ⟶ (smallEtalePullback j).obj U :=
  MorphismProperty.Over.homMk
    (pullback.lift (neighborhood.lift U point).left (𝟙 T)
      ((neighborhood.lift U point).w.trans (Category.id_comp j).symm))
    (pullback.lift_snd _ _ _)

/-- Restriction of a neighborhood section along its normalized lift, using the
unit of the actual sheaf inverse-image adjunction. -/
private def pointedNeighborhoodRestriction {T : Scheme.{u}} {s : GeometricPoint S}
    {j : T ⟶ S} (neighborhood : StrictHenselianNeighborhood s j)
    (U : S.Etale) (point : s.toSmallEtalePoint.fiber.obj U)
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    F.obj.obj (op U) ⟶ (globalSectionsFunctor T).obj ((Abelian.inverseImage j).obj F) :=
  ((Abelian.adjunction j).unit.app F).hom.app (op U) ≫
    ((Abelian.inverseImage j).obj F).obj.map
      (pointedNeighborhoodSection neighborhood U point).op ≫
    (sheafSectionsNatIsoEvaluation
      (J := T.smallEtaleTopology) (A := AddCommGrpCat.{u + 1})
      (X := globalEtale T)).inv.app ((Abelian.inverseImage j).obj F)

/-- Normalized neighborhood restrictions are compatible with the maps defining
geometric germs. -/
theorem pointedNeighborhoodRestriction_compatible {T : Scheme.{u}} {s : GeometricPoint S}
    {j : T ⟶ S} (neighborhood : StrictHenselianNeighborhood s j)
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1})
    {U V : S.Etale} (morphism : U ⟶ V)
    (point : s.toSmallEtalePoint.fiber.obj U) :
    F.obj.map morphism.op ≫ pointedNeighborhoodRestriction neighborhood U point F =
      pointedNeighborhoodRestriction neighborhood V
        (s.toSmallEtalePoint.fiber.map morphism point) F := by
  sorry

/-- The stalk-to-sections map is induced by the restrictions along the normalized
lifts of the neighborhoods of the specified geometric point. -/
private def stalkToPointedSectionsApp {T : Scheme.{u}} {s : GeometricPoint S}
    {j : T ⟶ S} (neighborhood : StrictHenselianNeighborhood s j)
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    s.toSmallEtalePoint.sheafFiber.obj F ⟶
      (globalSectionsFunctor T).obj ((Abelian.inverseImage j).obj F) :=
  s.toSmallEtalePoint.presheafFiberDesc
    (fun U point ↦ pointedNeighborhoodRestriction neighborhood U point F)
    (fun _ _ morphism point ↦
      pointedNeighborhoodRestriction_compatible neighborhood F morphism point)

/-- Restriction along normalized lifts is natural in the coefficient sheaf. -/
theorem stalkToPointedSections_naturality {T : Scheme.{u}} {s : GeometricPoint S}
    {j : T ⟶ S} (neighborhood : StrictHenselianNeighborhood s j)
    {F G : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}} (morphism : F ⟶ G) :
    s.toSmallEtalePoint.sheafFiber.map morphism ≫ stalkToPointedSectionsApp neighborhood G =
      stalkToPointedSectionsApp neighborhood F ≫
        (Abelian.inverseImage j ⋙ globalSectionsFunctor T).map morphism := by
  sorry

/-- Canonical restriction from a geometric stalk to sections after pullback to a
pointed strict-henselian neighborhood. -/
def stalkToPointedSections {T : Scheme.{u}} {s : GeometricPoint S} {j : T ⟶ S}
    (neighborhood : StrictHenselianNeighborhood s j) :
    s.toSmallEtalePoint.sheafFiber ⟶ Abelian.inverseImage j ⋙ globalSectionsFunctor T where
  app := stalkToPointedSectionsApp neighborhood
  naturality := fun _ _ morphism ↦ stalkToPointedSections_naturality neighborhood morphism

/-- On a neighborhood germ the comparison is the restriction along its normalized lift. -/
@[reassoc]
theorem stalkToPointedSections_germ {T : Scheme.{u}} {s : GeometricPoint S} {j : T ⟶ S}
    (neighborhood : StrictHenselianNeighborhood s j)
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1})
    (U : S.Etale) (point : s.toSmallEtalePoint.fiber.obj U) :
    s.toSmallEtalePoint.toPresheafFiber U point F.obj ≫
        (stalkToPointedSections neighborhood).app F =
      pointedNeighborhoodRestriction neighborhood U point F := by
  change s.toSmallEtalePoint.toPresheafFiber U point F.obj ≫
    s.toSmallEtalePoint.presheafFiberDesc _ _ = _
  exact s.toSmallEtalePoint.toPresheafFiber_presheafFiberDesc _ _ U point

/-- Global sections of a direct image identify with global sections on its domain. -/
private def directImageSectionsUnderivedIso (f : X ⟶ S) :
    Abelian.directImage f ⋙
        globalSectionsFunctor S ≅
      globalSectionsFunctor X :=
  @SiteAbelianSectionsDerived.sectionsIso _ _ _ _ _ _ (smallEtalePullback f)
      inferInstance (Abelian.sectionsSheafification S) (Abelian.sectionsSheafification X) (globalEtale S) ≪≫
    (sheafSections X.smallEtaleTopology AddCommGrpCat.{u + 1}).mapIso
      (globalEtalePullbackIso f).symm.op

/-- The underived comparison first restricts neighborhood germs to the pointed
base, then uses the sheaf base-change mate and the actual sections identification. -/
private def pointedDirectImageSectionsComparison {T Y : Scheme.{u}}
    (f : X ⟶ S) (p : Y ⟶ X) (f' : Y ⟶ T) (j : T ⟶ S)
    (commutes : p ≫ f = f' ≫ j) (s : GeometricPoint S)
    (neighborhood : StrictHenselianNeighborhood s j) :
    Abelian.directImage f ⋙ s.toSmallEtalePoint.sheafFiber ⟶
      Abelian.inverseImage p ⋙ globalSectionsFunctor Y :=
  let square : Abelian.inverseImage j ⋙ Abelian.inverseImage f' ≅
      Abelian.inverseImage f ⋙ Abelian.inverseImage p :=
    (Abelian.inverseImageCompIso f' j).symm ≪≫
      eqToIso (congrArg (fun a : Y ⟶ S ↦ Abelian.inverseImage a) commutes.symm) ≪≫
      Abelian.inverseImageCompIso p f
  whiskerLeft (Abelian.directImage f) (stalkToPointedSections neighborhood) ≫
    (Functor.associator _ _ _).inv ≫
    whiskerRight (DerivedBaseChange.map (Abelian.adjunction f) (Abelian.adjunction f')
      square) (globalSectionsFunctor T) ≫
    (Functor.associator _ _ _).hom ≫
    whiskerLeft (Abelian.inverseImage p) (directImageSectionsUnderivedIso f').hom

/-- The same neighborhood restrictions on complexes, followed by the derived
sections unit. -/
private def pointedDirectImageDerivedSectionsOnCochains {T Y : Scheme.{u}}
    (f : X ⟶ S) (p : Y ⟶ X) (f' : Y ⟶ T) (j : T ⟶ S)
    (commutes : p ≫ f = f' ≫ j) (s : GeometricPoint S)
    (neighborhood : StrictHenselianNeighborhood s j) :
    Functor.KInjectiveModel.ordinaryCochain
        (Abelian.directImage f ⋙ (etaleStalkExact s).obj) ⟶
      DerivedCategory.Q ⋙ (inverseImage p ⋙ globalSectionsDerived Y) := by
  letI : (s.toSmallEtalePoint.sheafFiber (A := AddCommGrpCat.{u + 1})).PreservesZeroMorphisms :=
    inferInstanceAs (etaleStalkExact s).obj.PreservesZeroMorphisms
  exact whiskerRight (NatTrans.mapHomologicalComplex
      (pointedDirectImageSectionsComparison f p f' j commutes s neighborhood)
      (ComplexShape.up ℤ)) DerivedCategory.Q ≫
    Functor.RightDerived.Cochain.ExactFirst.unit (Abelian.inverseImageExact p)
      (globalSectionsFunctor Y)

/-- The canonical stalk-to-base-change comparison is the right-derived descent
of the neighborhood restriction maps. Exact postcomposition uses the same
specified K-injective replacement, so no inverse of an admitted comparison is
selected. -/
def pointedDirectImageDerivedSections {T Y : Scheme.{u}}
    (f : X ⟶ S) (p : Y ⟶ X) (f' : Y ⟶ T) (j : T ⟶ S)
    (commutes : p ≫ f = f' ≫ j) (s : GeometricPoint S)
    (neighborhood : StrictHenselianNeighborhood s j) :
    directImage f ⋙ (etaleStalkExact s).mapDerivedCategory ⟶
      inverseImage p ⋙ globalSectionsDerived Y := by
  let modelIso : Functor.KInjectiveModel.derived (Abelian.directImage f) ≅ directImage f :=
    @Functor.KInjectiveModel.isoOfModel _ _ _ _ _ _ _ _ _
      (Abelian.directImage f) inferInstance (directImage f)
      (Functor.RightDerived.KInjective.unit (Abelian.directImage f))
      (Functor.RightDerived.KInjective.isRightDerived (Abelian.directImage f))
  let sourceIso := Functor.isoWhiskerRight modelIso.symm
    (etaleStalkExact s).mapDerivedCategory ≪≫
      Functor.KInjectiveModel.postcomposeIso (Abelian.directImage f) (etaleStalkExact s).obj
  exact sourceIso.hom ≫
    (Functor.KInjectiveModel.derived
      (Abelian.directImage f ⋙ (etaleStalkExact s).obj)).rightDerivedDesc
      (Functor.KInjectiveModel.unit (Abelian.directImage f ⋙ (etaleStalkExact s).obj))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ))
      (inverseImage p ⋙ globalSectionsDerived Y)
      (pointedDirectImageDerivedSectionsOnCochains f p f' j commutes s neighborhood)

/-- The cochain sections functor identifies with direct image followed by cochain sections. -/
private def directImageSectionsCochainIso (f : X ⟶ S)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1}]
    [HasSheafify S.smallEtaleTopology AddCommGrpCat.{u + 1}] :
    Functor.RightDerived.Cochain.toDerived
        (globalSectionsFunctor X) ≅
      (Abelian.directImage f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        Functor.RightDerived.Cochain.toDerived
          (globalSectionsFunctor S) :=
  Functor.isoWhiskerRight
      (NatIso.mapHomologicalComplex (directImageSectionsUnderivedIso f).symm
        (ComplexShape.up ℤ)) DerivedCategory.Q ≪≫
    Functor.isoWhiskerRight
      (Functor.mapHomologicalComplexCompIso (Iso.refl _) (ComplexShape.up ℤ)).symm
      DerivedCategory.Q ≪≫
    Functor.associator _ _ _

/-- The canonical comparison from derived global sections on the domain to derived global
sections of the derived direct image. -/
private def directImageSectionsComparisonConstruction (f : X ⟶ S)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1}]
    [HasSheafify S.smallEtaleTopology AddCommGrpCat.{u + 1}] :
    globalSectionsDerived X ⟶
      directImage f ⋙
        globalSectionsDerived S := by
  letI := globalSectionsIsRightDerived X
  exact (globalSectionsDerived X).rightDerivedDesc
    (Functor.RightDerived.Cochain.unit
      (globalSectionsFunctor X))
    (HomologicalComplex.quasiIso
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ)) _
    ((directImageSectionsCochainIso f).hom ≫
      Functor.RightDerived.Composition.iteratedUnit
        (Functor.RightDerived.KInjective.unit (Abelian.directImage f))
        (Functor.RightDerived.Cochain.unit
          (globalSectionsFunctor S)))

set_option backward.isDefEq.respectTransparency false in
/-- Direct image sends the specified source resolution to a K-injective complex, so
resolving that image again does not change its sections up to quasi-isomorphism. -/
private theorem directImageSections_acyclic (f : X ⟶ S)
    (K : CochainComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) ℤ) :
    QuasiIso (((globalSectionsFunctor S).mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((CochainComplex.KInjectiveResolution.Construction.augmentation (Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1})).app
        (((Abelian.directImage f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((CochainComplex.KInjectiveResolution.Construction.replacement
            (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})).obj K)))) := by
  let R := CochainComplex.KInjectiveResolution.Construction.replacement
    (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
  let I : CochainComplex (Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}) ℤ :=
    ((Abelian.directImage f).mapHomologicalComplex (ComplexShape.up ℤ)).obj (R.obj K)
  let η := CochainComplex.KInjectiveResolution.Construction.augmentation
    (Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1})
  letI : (R.obj K).IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective _ K
  letI : I.IsKInjective :=
    CochainComplex.IsKInjective.mapHomologicalComplex_of_exactLeftAdjoint
      (R.obj K) (Abelian.adjunction f) (Abelian.inverseImageExact f).property
  letI : ((CochainComplex.KInjectiveResolution.Construction.replacement
      (Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1})).obj I).IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective _ I
  let a : I ⟶ (CochainComplex.KInjectiveResolution.Construction.replacement
      (Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1})).obj I := η.app I
  obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff a).mp
    (CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso _ I)
  exact homotopyEquivalences_le_quasiIso _ _ _
    ⟨(globalSectionsFunctor S).mapHomotopyEquiv e,
      congrArg ((globalSectionsFunctor S).mapHomologicalComplex _).map he⟩

/-- Both directions are induced on the specified K-injective models. The only reversed
augmentation is a proved homotopy equivalence after direct image. -/
private def directImageSectionsConstructionIso (f : X ⟶ S) :
    globalSectionsDerived X ≅ directImage f ⋙ globalSectionsDerived S := by
  letI := globalSectionsIsRightDerived X
  let F := Abelian.directImage f
  let G := globalSectionsFunctor S
  let first : Functor.KInjectiveModel.derived F ≅ directImage f :=
    @Functor.KInjectiveModel.isoOfModel _ _ _ _ _ _ _ _ _ F inferInstance
      (directImage f) (Functor.RightDerived.KInjective.unit F)
      (Functor.RightDerived.KInjective.isRightDerived F)
  let sections := Functor.RightDerived.natIsoOfIso DerivedCategory.Q
    (HomologicalComplex.quasiIso
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ))
    (Functor.KInjectiveModel.unit (F ⋙ G))
    (Functor.RightDerived.Cochain.unit (globalSectionsFunctor X))
    (Functor.isoWhiskerRight
      (NatIso.mapHomologicalComplex (directImageSectionsUnderivedIso f)
        (ComplexShape.up ℤ)) DerivedCategory.Q)
  exact sections.symm ≪≫
    Functor.KInjectiveModel.compositionIso F G (directImageSections_acyclic f) ≪≫
    Functor.isoWhiskerRight first (Functor.KInjectiveModel.derived G) ≪≫
    Functor.isoWhiskerLeft (directImage f) (Functor.KInjectiveModel.totalRightDerivedIso G)

/-- The canonical comparison from derived global sections on the domain to derived global
sections of the derived direct image. -/
def directImageSectionsComparison (f : X ⟶ S) :
    globalSectionsDerived X ⟶ directImage f ⋙ globalSectionsDerived S :=
  @directImageSectionsComparisonConstruction X S f
    (Abelian.sectionsSheafification X) (Abelian.sectionsSheafification S)

set_option backward.isDefEq.respectTransparency false in
/-- Descent of the original underived sections comparison and the two derived units
agrees with the comparison on specified resolutions. This law is only used in
proof fields; the reverse map is supplied by the explicit model construction. -/
theorem directImageSectionsComparison_eq_construction (f : X ⟶ S) :
    directImageSectionsComparison f = (directImageSectionsConstructionIso f).hom := by
  letI := globalSectionsIsRightDerived X
  apply (globalSectionsDerived X).rightDerived_ext
    (Functor.RightDerived.Cochain.unit (globalSectionsFunctor X))
    (HomologicalComplex.quasiIso
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ))
  change _ ≫ whiskerLeft DerivedCategory.Q
    (@directImageSectionsComparisonConstruction X S f
      (Abelian.sectionsSheafification X) (Abelian.sectionsSheafification S)) = _
  rw [directImageSectionsComparisonConstruction, Functor.rightDerived_fac]
  ext K
  simp only [directImageSectionsConstructionIso, Iso.trans_hom,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.assoc]
  simp only [RightDerived.natIsoOfIso, Iso.symm_hom,
    Functor.rightDerivedNatIso_inv]
  erw [Functor.rightDerivedNatTrans_app_assoc]
  have hc := NatTrans.congr_app
    (Functor.KInjectiveModel.compositionIso_unit
      (Abelian.directImage f) (globalSectionsFunctor S) (directImageSections_acyclic f)) K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at hc
  conv_rhs =>
    erw [Category.assoc, reassoc_of% hc]
  simp [directImageSectionsCochainIso, RightDerived.Composition.iteratedUnit,
    Functor.KInjectiveModel.totalRightDerivedIso, Functor.KInjectiveModel.isoOfModel,
    Functor.rightDerivedUnique, Functor.rightDerivedNatIso, Functor.rightDerivedNatTrans,
    Category.assoc]
  erw [Category.id_comp, Category.id_comp]
  let τ := (Functor.KInjectiveModel.derived (globalSectionsFunctor S)).rightDerivedDesc
    (Functor.KInjectiveModel.unit (globalSectionsFunctor S))
    (HomologicalComplex.quasiIso
      (Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ))
    (globalSectionsDerived S) (Functor.RightDerived.Cochain.unit (globalSectionsFunctor S))
  erw [τ.naturality_assoc]
  erw [Functor.rightDerived_fac_app_assoc]
  erw [← (globalSectionsDerived S).map_comp, Functor.rightDerived_fac_app]
  rfl

/-- Derived global sections commute with the derived direct image. -/
instance directImageSectionsComparison_isIso (f : X ⟶ S) :
    IsIso (directImageSectionsComparison f) := by
  rw [directImageSectionsComparison_eq_construction]
  exact Iso.isIso_hom (directImageSectionsConstructionIso f)

/-- Derived global sections of the derived direct image identify with sections on the domain. -/
def directImageSectionsIso (f : X ⟶ S) :
    directImage f ⋙ globalSectionsDerived S ≅ globalSectionsDerived X where
  hom := (directImageSectionsConstructionIso f).inv
  inv := directImageSectionsComparison f
  hom_inv_id := by
    rw [directImageSectionsComparison_eq_construction]
    exact (directImageSectionsConstructionIso f).inv_hom_id
  inv_hom_id := by
    rw [directImageSectionsComparison_eq_construction]
    exact (directImageSectionsConstructionIso f).hom_inv_id

/-- The inverse of the sections isomorphism is the canonical comparison. -/
@[simp]
theorem directImageSectionsIso_inv (f : X ⟶ S) :
    (directImageSectionsIso f).inv = directImageSectionsComparison f := rfl

/-- Restriction of derived global sections along a scheme morphism. -/
def sectionsPullback (f : X ⟶ S) :
    globalSectionsDerived S ⟶
      inverseImage f ⋙
        globalSectionsDerived X :=
  (Functor.leftUnitor _).inv ≫
    whiskerRight (adjunction f).unit
      (globalSectionsDerived S) ≫
    (Functor.associator _ _ _).hom ≫
    whiskerLeft (inverseImage f) (directImageSectionsIso f).hom

/-- The geometric point of its own spectrum with identity structure morphism. -/
private def identityGeometricPoint (s : GeometricPoint S) :
    GeometricPoint (Spec (.of s.K)) :=
  @GeometricPoint.of _ s.K inferInstance s.isAlgClosed (𝟙 _)

/-- Sections on the spectrum of a geometric field map to the identity-point stalk by germs. -/
private def identityPointGerm (s : GeometricPoint S) :
    globalSectionsFunctor (Spec (.of s.K)) ⟶
      (etaleStalkExact (identityGeometricPoint s)).obj :=
  (sheafSectionsNatIsoEvaluation
    (J := (Spec (.of s.K)).smallEtaleTopology) (A := AddCommGrpCat.{u + 1})
    (X := globalEtale (Spec (.of s.K)))).hom ≫
    whiskerLeft (sheafToPresheaf _ AddCommGrpCat.{u + 1})
      ((identityGeometricPoint s).toSmallEtalePoint.toPresheafFiberNatTrans
        (globalEtale (Spec (.of s.K))) (Over.homMk (𝟙 _) (Category.comp_id _)))

/-- A pointed étale object over a geometric spectrum receives its specified section. -/
private def identityPointSection (s : GeometricPoint S)
    (U : (Spec (.of s.K)).Etale)
    (point : (identityGeometricPoint s).toSmallEtalePoint.fiber.obj U) :
    globalEtale (Spec (.of s.K)) ⟶ U :=
  MorphismProperty.Over.homMk point.left (Over.w point)

/-- Restriction along those sections is compatible with the stalk diagram. -/
private theorem identityPointRestriction_compatible (s : GeometricPoint S)
    (F : Sheaf (Spec (.of s.K)).smallEtaleTopology AddCommGrpCat.{u + 1})
    {U V : (Spec (.of s.K)).Etale} (morphism : U ⟶ V)
    (point : (identityGeometricPoint s).toSmallEtalePoint.fiber.obj U) :
    F.obj.map morphism.op ≫ F.obj.map (identityPointSection s U point).op =
      F.obj.map (identityPointSection s V
        ((identityGeometricPoint s).toSmallEtalePoint.fiber.map morphism point)).op := by
  rw [← F.obj.map_comp]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation at the identity object and its identity-point germ are inverse,
using restriction along the specified section of each pointed étale object. -/
private def identityPointEvaluationIso (s : GeometricPoint S)
    (F : Sheaf (Spec (.of s.K)).smallEtaleTopology AddCommGrpCat.{u + 1}) :
    F.obj.obj (op (globalEtale (Spec (.of s.K)))) ≅
      (etaleStalkExact (identityGeometricPoint s)).obj.obj F where
  hom := (identityGeometricPoint s).toSmallEtalePoint.toPresheafFiber
    (globalEtale (Spec (.of s.K))) (Over.homMk (𝟙 _) (Category.comp_id _)) F.obj
  inv := (identityGeometricPoint s).toSmallEtalePoint.presheafFiberDesc
    (fun U point ↦ F.obj.map (identityPointSection s U point).op)
    (fun _ _ morphism point ↦ identityPointRestriction_compatible s F morphism point)
  hom_inv_id := by
    rw [(identityGeometricPoint s).toSmallEtalePoint.toPresheafFiber_presheafFiberDesc
      (fun U point ↦ F.obj.map (identityPointSection s U point).op)
      (fun _ _ morphism point ↦ identityPointRestriction_compatible s F morphism point)]
    exact F.obj.map_id _
  inv_hom_id := by
    apply (identityGeometricPoint s).toSmallEtalePoint.presheafFiber_hom_ext
    intro U point
    change (identityGeometricPoint s).toSmallEtalePoint.toPresheafFiber U point F.obj ≫
      (_ ≫ _) = (identityGeometricPoint s).toSmallEtalePoint.toPresheafFiber U point F.obj ≫ 𝟙 _
    rw [← Category.assoc,
      (identityGeometricPoint s).toSmallEtalePoint.toPresheafFiber_presheafFiberDesc
        (fun U point ↦ F.obj.map (identityPointSection s U point).op)
        (fun _ _ morphism point ↦ identityPointRestriction_compatible s F morphism point),
      Category.comp_id]
    have hpoint : (identityGeometricPoint s).toSmallEtalePoint.fiber.map
        (identityPointSection s U point) (Over.homMk (𝟙 _) (Category.comp_id _)) = point := by
      apply Over.OverMorphism.ext
      exact Category.id_comp _
    simpa only [hpoint] using
      ((identityGeometricPoint s).toSmallEtalePoint.toPresheafFiber_w
        (identityPointSection s U point) (Over.homMk (𝟙 _) (Category.comp_id _)) F.obj)

/-- The germ comparison has explicit inverses, before passing to derived categories. -/
private def identityPointGermIso (s : GeometricPoint S) :
    globalSectionsFunctor (Spec (.of s.K)) ≅
      (etaleStalkExact (identityGeometricPoint s)).obj :=
  (sheafSectionsNatIsoEvaluation
    (J := (Spec (.of s.K)).smallEtaleTopology) (A := AddCommGrpCat.{u + 1})
    (X := globalEtale (Spec (.of s.K)))) ≪≫
    NatIso.ofComponents (identityPointEvaluationIso s)
      (fun morphism ↦ by
        exact ((identityGeometricPoint s).toSmallEtalePoint.toPresheafFiberNatTrans
          (globalEtale (Spec (.of s.K)))
          (Over.homMk (𝟙 _) (Category.comp_id _))).naturality morphism.hom)

/-- Derivation of the explicit germ isomorphism. The stalk is exact, so its
cochain localization is already its derived functor. -/
private def identityPointDerivedGermIso (s : GeometricPoint S)
    [HasSheafify (Spec (.of s.K)).smallEtaleTopology AddCommGrpCat.{u + 1}] :
    globalSectionsDerived (Spec (.of s.K)) ≅
      (@ExactFunctor.mapDerivedCategory _ _ (Abelian.sectionsAbelian (Spec (.of s.K))) _ _ _ _ _
        (etaleStalkExact (identityGeometricPoint s))) := by
  letI := globalSectionsIsRightDerived (Spec (.of s.K))
  exact Functor.RightDerived.natIsoOfIso DerivedCategory.Q
    (HomologicalComplex.quasiIso
      (Sheaf (Spec (.of s.K)).smallEtaleTopology AddCommGrpCat.{u + 1})
      (ComplexShape.up ℤ))
    (Functor.RightDerived.Cochain.unit (globalSectionsFunctor (Spec (.of s.K))))
    (etaleStalkExact (identityGeometricPoint s)).obj.mapDerivedCategoryFactors.inv
    (Functor.isoWhiskerRight
      (NatIso.mapHomologicalComplex (identityPointGermIso s) (ComplexShape.up ℤ))
      DerivedCategory.Q)

/-- The right-derived identity germ uses the explicit inverse before derivation. -/
private def identityPointDerivedGerm (s : GeometricPoint S)
    [HasSheafify (Spec (.of s.K)).smallEtaleTopology AddCommGrpCat.{u + 1}] :
    globalSectionsDerived (Spec (.of s.K)) ⟶
      (@ExactFunctor.mapDerivedCategory _ _ (Abelian.sectionsAbelian (Spec (.of s.K))) _ _ _ _ _
        (etaleStalkExact (identityGeometricPoint s))) :=
  (identityPointDerivedGermIso s).hom

/-- The inverse-image stalk comparison is the actual slice-adjunction comparison,
with transport along the identity composite of the geometric point. -/
private def geometricPointStalkIso (s : GeometricPoint S) :
    (Abelian.inverseImageExact s.hom).comp (etaleStalkExact (identityGeometricPoint s)) ≅
      etaleStalkExact s := by
  let geometric := identityGeometricPoint s
  have image_eq : smallEtaleInverseImage_imagePoint s.hom geometric = s := by
    change (⟨FieldValuedPoint.of s.K (𝟙 _ ≫ s.hom), s.isAlgClosed⟩ : GeometricPoint S) = s
    rw [Category.id_comp]
    rfl
  let comap := NatIso.ofComponents
    (smallEtaleInverseImage_comapStalkIsoWithCoefficients s.hom geometric AddCommGrpCat.{u + 1})
    (fun morphism ↦
      (GrothendieckTopology.Point.Hom.sheafFiber
        (A := AddCommGrpCat.{u + 1})
        ⟨smallEtaleInverseImage_comapFiberHom s.hom geometric⟩).naturality morphism)
  let transport := eqToIso (congrArg
    (fun t : GeometricPoint S ↦ t.toSmallEtalePoint.sheafFiber (A := AddCommGrpCat.{u + 1}))
    image_eq)
  exact ObjectProperty.isoMk (exactFunctor _ _)
    ((geometric.toSmallEtalePoint.sheafFiberComapIsoOfMorphismOfSites
      (J := S.smallEtaleTopology)
      (h_adj := (Abelian.adjunction s.hom).isRightAdjoint)
      (h_small := smallEtalePullback_fiber_initiallySmall s.hom s.K geometric.hom)
      (smallEtalePullback s.hom) AddCommGrpCat.{u + 1}).symm ≪≫ comap ≪≫ transport)

/-- The identity-point stalk of inverse image maps to the original geometric stalk. -/
private def geometricPointStalkComparison (s : GeometricPoint S) :
    (Abelian.inverseImageExact s.hom).comp (etaleStalkExact (identityGeometricPoint s)) ⟶
      etaleStalkExact s :=
  (geometricPointStalkIso s).hom

/-- Derived geometric sections and geometric stalks are compared using the
explicit identity germ and the slice-adjunction stalk comparison. -/
private def geometricPointSectionsConstructionIso (s : GeometricPoint S) :
    inverseImage s.hom ⋙ globalSectionsDerived (Spec (.of s.K)) ≅
      (@ExactFunctor.mapDerivedCategory _ _ (Abelian.sectionsAbelian S) _ _ _ _ _ (etaleStalkExact s)) :=
  Functor.isoWhiskerLeft (inverseImage s.hom)
      (@identityPointDerivedGermIso S s (Abelian.sectionsSheafification (Spec (.of s.K)))) ≪≫
    (@ExactFunctor.MapDerivedCategory.compFunctorIso _ _ (Abelian.sectionsAbelian S) _
      _ _ (Abelian.sectionsAbelian (Spec (.of s.K))) _ _ _ _ _
      (Abelian.inverseImageExact s.hom) (etaleStalkExact (identityGeometricPoint s))).symm ≪≫
    ExactFunctor.MapDerivedCategory.mapIso (geometricPointStalkIso s)

/-- The canonical germ map identifies sections after pullback to a geometric point with its
derived geometric stalk. -/
def geometricPointSectionsToStalk (s : GeometricPoint S) :
    inverseImage s.hom ⋙
        globalSectionsDerived (Spec (.of s.K)) ⟶
      (@ExactFunctor.mapDerivedCategory _ _ (Abelian.sectionsAbelian S) _ _ _ _ _ (etaleStalkExact s)) :=
  whiskerLeft (inverseImage s.hom) (@identityPointDerivedGerm S s (Abelian.sectionsSheafification (Spec (.of s.K)))) ≫
    (@ExactFunctor.MapDerivedCategory.compFunctorIso _ _ (Abelian.sectionsAbelian S) _
      _ _ (Abelian.sectionsAbelian (Spec (.of s.K))) _ _ _ _ _
      (Abelian.inverseImageExact s.hom) (etaleStalkExact (identityGeometricPoint s))).inv ≫
    @ExactFunctor.MapDerivedCategory.map _ _ (Abelian.sectionsAbelian S) _ _ _ _ _ _ _
      (geometricPointStalkComparison s)

/-- Sections after pullback to a geometric point identify with the geometric stalk. -/
theorem geometricPointSectionsToStalk_isIso (s : GeometricPoint S) :
    IsIso (geometricPointSectionsToStalk s) :=
  Iso.isIso_hom (geometricPointSectionsConstructionIso s)

/-- The geometric stalk identifies with derived sections after geometric-point pullback. -/
def geometricPointSectionsIso (s : GeometricPoint S) :
    (@ExactFunctor.mapDerivedCategory _ _ (Abelian.sectionsAbelian S) _ _ _ _ _ (etaleStalkExact s)) ≅
      inverseImage s.hom ⋙
        globalSectionsDerived (Spec (.of s.K)) :=
  (geometricPointSectionsConstructionIso s).symm

/-- The inverse of the geometric sections isomorphism is the germ comparison. -/
@[simp]
theorem geometricPointSectionsIso_inv (s : GeometricPoint S) :
    (geometricPointSectionsIso s).inv = geometricPointSectionsToStalk s := rfl

end AlgebraicGeometry.Scheme.Etale.Derived

end
