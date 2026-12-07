module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.CohomologyStabilization
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.Neighborhood
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Homology
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension

public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.PuncturedSpectrum

open Scheme Scheme.Modules Scheme.ModuleDerived.DerivedCompletion
  RingedSpace.Module.Derived

/-- The canonical identification of a module placed in degree zero with the
nonnegative-complex realization used by `ModuleCech.moduleToDerived`. -/
private noncomputable def singleIsoModuleToDerived
    (A : Type u) [CommRing A] [IsLocalRing A] (M : (scheme A).Modules) :
    (DerivedCategory.singleFunctor (scheme A).toRingedSpace.Modules 0).obj
        ((Scheme.Modules.toRingedSpace (scheme A)).obj M) ≅
      (ModuleCech.moduleToDerived (scheme A)).obj M :=
  let G := Scheme.Modules.toRingedSpace (scheme A)
  let e :
      ((((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          ((CochainComplex.single₀ (scheme A).Modules).obj M)).extend
            ComplexShape.embeddingUpNat) :
        CochainComplex (scheme A).toRingedSpace.Modules ℤ) ≅
        (CochainComplex.singleFunctor (scheme A).toRingedSpace.Modules 0).obj
          (G.obj M) :=
    (ComplexShape.embeddingUpNat.extendFunctor
        (scheme A).toRingedSpace.Modules).mapIso
          ((HomologicalComplex.singleMapHomologicalComplex G
            (ComplexShape.up ℕ) 0).app M) ≪≫
      HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
        (G.obj M) 0 0 rfl
  (DerivedCategory.Q.mapIso e).symm

/-- The canonical map from ordinary global sections on the punctured spectrum
to degree-zero derived global sections over `A`. -/
private noncomputable def sectionsToCohomologyZero
    (A : Type u) [CommRing A] [IsLocalRing A] (M : (scheme A).Modules) :
    ((ModuleCat.restrictScalars
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv).hom).obj
      ((ModuleCat.restrictScalars (puncturedOpen A).ι.appTop.hom).obj
        ((RingedSpace.moduleGlobalSectionsFunctor
          (scheme A).toRingedSpace).obj
            ((Scheme.Modules.toRingedSpace (scheme A)).obj M)))) ⟶
      (DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).obj
        ((Scheme.FlatPullbackSections.baseSections (puncturedOpen A).ι).obj
          ((ModuleCech.moduleToDerived (scheme A)).obj M)) :=
  let X := scheme A
  let G := RingedSpace.moduleGlobalSectionsFunctor X.toRingedSpace
  let N := (Scheme.Modules.toRingedSpace X).obj M
  let K := (CochainComplex.singleFunctor X.toRingedSpace.Modules 0).obj N
  let L := (GlobalSections.functor X.toRingedSpace).obj
    ((ModuleCech.moduleToDerived X).obj M)
  let comparison :
      (DerivedCategory.singleFunctor (ModuleCat.{u}
        (RingedSpace.globalSectionsRing X.toRingedSpace)) 0).obj (G.obj N) ⟶ L :=
    (DerivedCategory.singleFunctorIsoCompQ
        (ModuleCat.{u} (RingedSpace.globalSectionsRing X.toRingedSpace)) 0).hom.app _ ≫
      DerivedCategory.Q.map
        ((HomologicalComplex.singleMapHomologicalComplex G
          (ComplexShape.up ℤ) 0).inv.app N) ≫
      (GlobalSections.unit X.toRingedSpace).app K ≫
      (GlobalSections.functor X.toRingedSpace).map
        (singleIsoModuleToDerived A M).hom
  let comparisonZero : G.obj N ⟶
      (DerivedCategory.homologyFunctor
        (ModuleCat.{u} (RingedSpace.globalSectionsRing X.toRingedSpace)) 0).obj L :=
    (DerivedCategory.singleFunctorCompHomologyFunctorIso
        (ModuleCat.{u} (RingedSpace.globalSectionsRing X.toRingedSpace)) 0).inv.app _ ≫
      (DerivedCategory.homologyFunctor
        (ModuleCat.{u} (RingedSpace.globalSectionsRing X.toRingedSpace)) 0).map comparison
  let firstRestriction :=
    (ModuleCat.restrictScalars (puncturedOpen A).ι.appTop.hom).map comparisonZero ≫
      (ModuleCat.derivedRestrictionHomologyIso
        (puncturedOpen A).ι.appTop.hom L 0).inv
  (ModuleCat.restrictScalars
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv).hom).map firstRestriction ≫
    (ModuleCat.derivedRestrictionHomologyIso
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv).hom
      ((ModuleCat.derivedRestrictionOfScalars
        (puncturedOpen A).ι.appTop.hom).obj L) 0).inv

/-- The canonical map from ordinary sections on one neighborhood of the ideal
support to degree-zero cohomology on that neighborhood. -/
private noncomputable def neighborhoodSectionToCohomologyZero
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) (M : (scheme A).Modules)
    (V : (Scheme.CoherentCompletion.compactSupport
      ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι)).openNhdsᵒᵖ) :
    (Scheme.CoherentCompletion.neighborhoodSectionsDiagram
        ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι) M).obj V →
      directImageCohomology M V.unop.1 0 :=
  fun s ↦
    let W := V.unop.1
    let j := Scheme.Opens.ι W
    let N := (Scheme.Modules.pullback j).obj M
    let sectionAtTop :
        N.val.obj (Opposite.op (⊤ : (Scheme.Opens.toScheme W).Opens)) :=
      Eq.mp (congrArg (fun W' ↦ (N.val.obj (Opposite.op W') : Type u))
        (Scheme.Opens.ι_preimage_self W))
          ((((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M).val.app
            (Opposite.op W)).hom s)
    sectionsToCohomologyZero A ((Scheme.Modules.pushforward j).obj N) sectionAtTop

/-- The canonical map from sections on one neighborhood to the degree-zero
quotient-cohomology limit. -/
noncomputable def neighborhoodSectionToQuotientCohomologyLimit
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) (M : (scheme A).Modules)
    (V : (Scheme.CoherentCompletion.compactSupport
      ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι)).openNhdsᵒᵖ) :
    (Scheme.CoherentCompletion.neighborhoodSectionsDiagram
        ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι) M).obj V ⟶
      ((limit (quotientCohomologySystem (puncturedOpen A).ι I M 0) :
        ModuleCat.{u} A) : Type u) :=
  ↾fun s ↦ cohomologyComparison I M V.unop.1 V.unop.2 0
    (neighborhoodSectionToCohomologyZero A I M V s)

/-- The neighborhood-to-quotient-cohomology maps commute with restriction of
ordinary sections between neighborhoods. -/
theorem neighborhoodSectionToQuotientCohomologyLimit_naturality
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) (M : (scheme A).Modules)
    {V W : (Scheme.CoherentCompletion.compactSupport
      ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι)).openNhdsᵒᵖ}
    (f : V ⟶ W) :
    (Scheme.CoherentCompletion.neighborhoodSectionsDiagram
          ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι) M).map f ≫
        neighborhoodSectionToQuotientCohomologyLimit A I M W =
      neighborhoodSectionToQuotientCohomologyLimit A I M V ≫
        ((Functor.const (Scheme.CoherentCompletion.compactSupport
          ((idealSheafDataOfIdealOnSpec I).comap
            (puncturedOpen A).ι)).openNhdsᵒᵖ).obj
              ((limit (quotientCohomologySystem (puncturedOpen A).ι I M 0) :
                ModuleCat.{u} A) : Type u)).map f := sorry

/-- Sections on a neighborhood of the pullback of `V(I)`, regarded as an `A`-module
through the structural morphism from the punctured spectrum to `Spec(A)`. -/
@[expose] noncomputable def neighborhoodSectionsModule
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) (M : (scheme A).Modules)
    (V : (Scheme.CoherentCompletion.compactSupport
      ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι)).openNhdsᵒᵖ) :
    ModuleCat.{u} A :=
  Scheme.Hom.sectionsModOverSpec (puncturedOpen A).ι V.unop.1 M

/-- The carrier of `neighborhoodSectionsModule` is the ordinary section type on the
underlying neighborhood. -/
theorem neighborhoodSectionsModule_carrier
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) (M : (scheme A).Modules)
    (V : (Scheme.CoherentCompletion.compactSupport
      ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι)).openNhdsᵒᵖ) :
    (neighborhoodSectionsModule A I M V : Type u) =
      (Scheme.CoherentCompletion.neighborhoodSectionsDiagram
        ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι) M).obj V := by
  rfl

/-- Restriction of ordinary sections between neighborhoods, viewed on the carriers of
their canonical `A`-module structures. -/
@[expose] noncomputable def neighborhoodSectionRestrict
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) (M : (scheme A).Modules)
    {V W : (Scheme.CoherentCompletion.compactSupport
      ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι)).openNhdsᵒᵖ}
    (f : V ⟶ W) :
    neighborhoodSectionsModule A I M V → neighborhoodSectionsModule A I M W :=
  fun x ↦ (Scheme.CoherentCompletion.neighborhoodSectionsDiagram
    ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι) M).map f x

/-- The underlying function of `neighborhoodSectionRestrict` is restriction in the
ordinary neighborhood-section diagram. -/
theorem neighborhoodSectionRestrict_apply
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) (M : (scheme A).Modules)
    {V W : (Scheme.CoherentCompletion.compactSupport
      ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι)).openNhdsᵒᵖ}
    (f : V ⟶ W) (x : neighborhoodSectionsModule A I M V) :
    neighborhoodSectionRestrict A I M f x =
      (Scheme.CoherentCompletion.neighborhoodSectionsDiagram
        ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι) M).map f x := by
  rfl

/-- Restriction of neighborhood sections preserves addition after all section modules
are regarded as `A`-modules through `Spec(A)`. -/
theorem neighborhoodSectionsMap_add
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) (M : (scheme A).Modules)
    {V W : (Scheme.CoherentCompletion.compactSupport
      ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι)).openNhdsᵒᵖ}
    (f : V ⟶ W)
    (x y : neighborhoodSectionsModule A I M V) :
    neighborhoodSectionRestrict A I M f (x + y) =
      neighborhoodSectionRestrict A I M f x +
        neighborhoodSectionRestrict A I M f y := by
  change M.val.presheaf.map _ (x + y) = _
  exact map_add _ x y

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of neighborhood sections preserves the `A`-scalar action induced by
the structural maps from `A`. -/
theorem neighborhoodSectionsMap_smul
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) (M : (scheme A).Modules)
    {V W : (Scheme.CoherentCompletion.compactSupport
      ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι)).openNhdsᵒᵖ}
    (f : V ⟶ W) (a : A)
    (x : neighborhoodSectionsModule A I M V) :
    neighborhoodSectionRestrict A I M f (a • x) =
      a • neighborhoodSectionRestrict A I M f x := by
  let i : Opposite.op V.unop.1 ⟶ Opposite.op W.unop.1 :=
    (OrderHom.Subtype.val (Scheme.CoherentCompletion.compactSupport
      ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι)).openNhds).toFunctor.op.map f
  change M.val.presheaf.map i
      (@SMul.smul _ _ (M.val.obj (Opposite.op V.unop.1)).isModule.toSMul
        (Scheme.Hom.sectionsMap (puncturedOpen A).ι V.unop.1 a) x) =
    @SMul.smul _ _ (M.val.obj (Opposite.op W.unop.1)).isModule.toSMul
      (Scheme.Hom.sectionsMap (puncturedOpen A).ι W.unop.1 a) (M.val.presheaf.map i x)
  rw (config := { transparency := .all }) [M.val.map_smul]
  congr 1


/-- Restriction between two neighborhoods, bundled as an `A`-linear map on sections. -/
@[expose] noncomputable def neighborhoodSectionsModuleMap
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) (M : (scheme A).Modules)
    {V W : (Scheme.CoherentCompletion.compactSupport
      ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι)).openNhdsᵒᵖ}
    (f : V ⟶ W) :
    neighborhoodSectionsModule A I M V ⟶ neighborhoodSectionsModule A I M W :=
  (ConcreteCategory.ofHom
    ({ toFun := neighborhoodSectionRestrict A I M f,
        map_add' := neighborhoodSectionsMap_add A I M f,
        map_smul' := neighborhoodSectionsMap_smul A I M f } :
      neighborhoodSectionsModule A I M V →ₗ[A] neighborhoodSectionsModule A I M W) :
    neighborhoodSectionsModule A I M V ⟶ neighborhoodSectionsModule A I M W)

/-- The underlying function of `neighborhoodSectionsModuleMap` is restriction of sections. -/
theorem neighborhoodSectionsModuleMap_apply
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) (M : (scheme A).Modules)
    {V W : (Scheme.CoherentCompletion.compactSupport
      ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι)).openNhdsᵒᵖ}
    (f : V ⟶ W)
    (x : neighborhoodSectionsModule A I M V) :
    neighborhoodSectionsModuleMap A I M f x =
      neighborhoodSectionRestrict A I M f x := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Identity restriction gives the identity `A`-linear map on neighborhood sections. -/
theorem neighborhoodSectionsModuleMap_id
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) (M : (scheme A).Modules)
    (V : (Scheme.CoherentCompletion.compactSupport
      ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι)).openNhdsᵒᵖ) :
    neighborhoodSectionsModuleMap A I M (𝟙 V) =
      𝟙 (neighborhoodSectionsModule A I M V) := by
  ext x
  change (Scheme.CoherentCompletion.neighborhoodSectionsDiagram
    ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι) M).map (𝟙 V) x = x
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- Composite restriction gives the composite `A`-linear map on neighborhood sections. -/
theorem neighborhoodSectionsModuleMap_comp
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) (M : (scheme A).Modules)
    {U V W : (Scheme.CoherentCompletion.compactSupport
      ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι)).openNhdsᵒᵖ}
    (f : U ⟶ V) (g : V ⟶ W) :
    neighborhoodSectionsModuleMap A I M (f ≫ g) =
      neighborhoodSectionsModuleMap A I M f ≫
        neighborhoodSectionsModuleMap A I M g := by
  ext x
  change (Scheme.CoherentCompletion.neighborhoodSectionsDiagram
    ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι) M).map (f ≫ g) x = _
  rw [CategoryTheory.Functor.map_comp]
  rfl

/-- The canonical `ModuleCat A`-valued diagram of sections over neighborhoods of the
pullback of `V(I)`, with scalars restricted along the structural maps from `A`. -/
@[expose] noncomputable def neighborhoodSectionsModuleDiagram
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) (M : (scheme A).Modules) :
    (Scheme.CoherentCompletion.compactSupport
      ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι)).openNhdsᵒᵖ ⥤
        ModuleCat.{u} A where
  obj V := neighborhoodSectionsModule A I M V
  map f := neighborhoodSectionsModuleMap A I M f
  map_id V := neighborhoodSectionsModuleMap_id A I M V
  map_comp f g := neighborhoodSectionsModuleMap_comp A I M f g

/-- At a neighborhood `V`, the module-valued diagram is the section module obtained by
restriction of scalars from its structural `A`-algebra. -/
theorem neighborhoodSectionsModuleDiagram_obj
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) (M : (scheme A).Modules)
    (V : (Scheme.CoherentCompletion.compactSupport
      ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι)).openNhdsᵒᵖ) :
    (neighborhoodSectionsModuleDiagram A I M).obj V =
      neighborhoodSectionsModule A I M V := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The neighborhood-to-quotient-cohomology map preserves addition. -/
theorem neighborhoodSectionToQuotientCohomologyLimit_add
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) (M : (scheme A).Modules)
    (V : (Scheme.CoherentCompletion.compactSupport
      ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι)).openNhdsᵒᵖ)
    (x y : (neighborhoodSectionsModuleDiagram A I M).obj V) :
    neighborhoodSectionToQuotientCohomologyLimit A I M V (x + y) =
      neighborhoodSectionToQuotientCohomologyLimit A I M V x +
        neighborhoodSectionToQuotientCohomologyLimit A I M V y := by
  have cast_add (N : (Scheme.Opens.toScheme V.unop.1).Modules)
      (U W : (Scheme.Opens.toScheme V.unop.1).Opens) (h : U = W)
      (s t : N.val.obj (Opposite.op U)) :
      Eq.mp (congrArg (fun U' ↦ (N.val.obj (Opposite.op U') : Type u)) h) (s + t) =
        Eq.mp (congrArg (fun U' ↦ (N.val.obj (Opposite.op U') : Type u)) h) s +
          Eq.mp (congrArg (fun U' ↦ (N.val.obj (Opposite.op U') : Type u)) h) t := by
    subst W
    rfl
  simp only [neighborhoodSectionToQuotientCohomologyLimit,
    neighborhoodSectionToCohomologyZero, TypeCat.ofHom_apply, map_add]
  rw [cast_add ((Scheme.Modules.pullback (Scheme.Opens.ι V.unop.1)).obj M)
    _ _ (Scheme.Opens.ι_preimage_self V.unop.1)]
  simp only [map_add]

set_option backward.isDefEq.respectTransparency false in
/-- The neighborhood-to-quotient-cohomology map preserves the `A`-scalar action. -/
theorem neighborhoodSectionToQuotientCohomologyLimit_smul
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) (M : (scheme A).Modules)
    (V : (Scheme.CoherentCompletion.compactSupport
      ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι)).openNhdsᵒᵖ)
    (a : A) (x : (neighborhoodSectionsModuleDiagram A I M).obj V) :
    neighborhoodSectionToQuotientCohomologyLimit A I M V (a • x) =
      a • neighborhoodSectionToQuotientCohomologyLimit A I M V x := by
  let U := V.unop.1
  let j := Scheme.Opens.ι U
  let N := (Scheme.Modules.pullback j).obj M
  let h := Scheme.Opens.ι_preimage_self U
  let r := (puncturedOpen A).ι.appTop
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)
  have cast_smul (T : Scheme.{u}) (P : T.Modules) (B C : T.Opens)
      (e : B = C) (b : T.presheaf.obj (Opposite.op C))
      (s : P.val.obj (Opposite.op B)) :
      Eq.mp (congrArg (fun B' ↦ (P.val.obj (Opposite.op B') : Type u)) e)
          (T.presheaf.map (eqToHom e).op b • s) =
        b • Eq.mp (congrArg (fun B' ↦
          (P.val.obj (Opposite.op B') : Type u)) e) s := by
    subst C
    simp
  have hr : (scheme A).presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op r =
      Scheme.Hom.sectionsMap (puncturedOpen A).ι U a := by
    rfl
  have hj : j.app U
      ((scheme A).presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op r) =
      (Scheme.Opens.toScheme U).presheaf.map (eqToHom h).op (j.appTop r) := by
    exact CategoryTheory.congr_fun
      (j.naturality (homOfLE (show U ≤ ⊤ from le_top)).op) r
  have ht : Eq.mp (congrArg (fun B ↦ (N.val.obj (Opposite.op B) : Type u)) h)
      ((((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M).val.app
        (Opposite.op U)).hom
          (@SMul.smul _ _ (M.val.obj (Opposite.op U)).isModule.toSMul
            (Scheme.Hom.sectionsMap (puncturedOpen A).ι U a) x)) =
      j.appTop r • Eq.mp
        (congrArg (fun B ↦ (N.val.obj (Opposite.op B) : Type u)) h)
        ((((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M).val.app
          (Opposite.op U)).hom x) := by
    let t : N.val.obj (Opposite.op (j ⁻¹ᵁ U)) :=
      (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M).val.app
        (Opposite.op U)).hom x
    let c : N.val.obj (Opposite.op (j ⁻¹ᵁ U)) →
        N.val.obj (Opposite.op (⊤ : (Scheme.Opens.toScheme U).Opens)) :=
      Eq.mp (congrArg (fun B ↦ (N.val.obj (Opposite.op B) : Type u)) h)
    have hu := (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M).val.app
      (Opposite.op U)).hom.map_smul
        (Scheme.Hom.sectionsMap (puncturedOpen A).ι U a) x
    have hb : j.app U (Scheme.Hom.sectionsMap (puncturedOpen A).ι U a) =
        (Scheme.Opens.toScheme U).presheaf.map (eqToHom h).op (j.appTop r) :=
      (congrArg (fun b ↦ j.app U b) hr.symm).trans hj
    exact (congrArg c hu).trans
      ((congrArg (fun b : (Scheme.Opens.toScheme U).presheaf.obj
          (Opposite.op (j ⁻¹ᵁ U)) ↦ c (b • t)) hb).trans
        (cast_smul (Scheme.Opens.toScheme U) N _ _ h (j.appTop r) t))
  have hs : neighborhoodSectionToCohomologyZero A I M V (a • x) =
      a • neighborhoodSectionToCohomologyZero A I M V x := by
    exact (congrArg (sectionsToCohomologyZero A
        ((Scheme.Modules.pushforward j).obj N)).hom ht).trans
      ((sectionsToCohomologyZero A
        ((Scheme.Modules.pushforward j).obj N)).hom.map_smul a _)
  exact (congrArg (cohomologyComparison I M U V.unop.2 0).hom hs).trans
    ((cohomologyComparison I M U V.unop.2 0).hom.map_smul a _)

/-- The canonical `A`-linear map from sections on one neighborhood to the degree-zero
quotient-cohomology limit. -/
@[expose] noncomputable def neighborhoodSectionToQuotientCohomologyLimitLinear
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) (M : (scheme A).Modules)
    (V : (Scheme.CoherentCompletion.compactSupport
      ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι)).openNhdsᵒᵖ) :
    (neighborhoodSectionsModuleDiagram A I M).obj V ⟶
      limit (quotientCohomologySystem (puncturedOpen A).ι I M 0) :=
  (ConcreteCategory.ofHom
    ({ toFun := neighborhoodSectionToQuotientCohomologyLimit A I M V,
        map_add' := neighborhoodSectionToQuotientCohomologyLimit_add A I M V,
        map_smul' := neighborhoodSectionToQuotientCohomologyLimit_smul A I M V } :
      ((neighborhoodSectionsModuleDiagram A I M).obj V : Type u) →ₗ[A]
        (limit (quotientCohomologySystem (puncturedOpen A).ι I M 0) :
          ModuleCat.{u} A)) :
    (neighborhoodSectionsModuleDiagram A I M).obj V ⟶
      limit (quotientCohomologySystem (puncturedOpen A).ι I M 0))

/-- The underlying function of the linear stage map is the canonical map on sections. -/
theorem neighborhoodSectionToQuotientCohomologyLimitLinear_apply
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) (M : (scheme A).Modules)
    (V : (Scheme.CoherentCompletion.compactSupport
      ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι)).openNhdsᵒᵖ)
    (x : (neighborhoodSectionsModuleDiagram A I M).obj V) :
    neighborhoodSectionToQuotientCohomologyLimitLinear A I M V x =
      neighborhoodSectionToQuotientCohomologyLimit A I M V x := by
  rfl

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The linear stage maps commute with restriction between neighborhoods. -/
theorem neighborhoodSectionToQuotientCohomologyLimitLinear_naturality
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) (M : (scheme A).Modules)
    {V W : (Scheme.CoherentCompletion.compactSupport
      ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι)).openNhdsᵒᵖ}
    (f : V ⟶ W) :
    (neighborhoodSectionsModuleDiagram A I M).map f ≫
        neighborhoodSectionToQuotientCohomologyLimitLinear A I M W =
      neighborhoodSectionToQuotientCohomologyLimitLinear A I M V ≫
        ((Functor.const (Scheme.CoherentCompletion.compactSupport
          ((idealSheafDataOfIdealOnSpec I).comap
            (puncturedOpen A).ι)).openNhdsᵒᵖ).obj
              (limit (quotientCohomologySystem
                (puncturedOpen A).ι I M 0))).map f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change neighborhoodSectionToQuotientCohomologyLimit A I M W
      ((Scheme.CoherentCompletion.neighborhoodSectionsDiagram
        ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι) M).map f x) =
    neighborhoodSectionToQuotientCohomologyLimit A I M V x
  simpa only [types_comp_apply, Functor.const_obj_map, types_id_apply] using
    (CategoryTheory.congr_fun
      (neighborhoodSectionToQuotientCohomologyLimit_naturality A I M f) x)

/-- The canonical `A`-linear map from the colimit of sections over neighborhoods of the
pullback of `V(I)` to the degree-zero quotient-cohomology limit. -/
@[expose] noncomputable def neighborhoodQuotientCohomologyComparison
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) (M : (scheme A).Modules) :
    colimit (neighborhoodSectionsModuleDiagram A I M) ⟶
      limit (quotientCohomologySystem (puncturedOpen A).ι I M 0) :=
  let c : Cocone (neighborhoodSectionsModuleDiagram A I M) :=
    { pt := limit (quotientCohomologySystem (puncturedOpen A).ι I M 0)
      ι :=
        { app := neighborhoodSectionToQuotientCohomologyLimitLinear A I M
          naturality := fun _ _ f ↦
            neighborhoodSectionToQuotientCohomologyLimitLinear_naturality A I M f } }
  colimit.desc _ c

/-- The comparison factors every colimit inclusion through the corresponding linear
neighborhood stage map. -/
theorem neighborhoodQuotientCohomologyComparison_fac
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) (M : (scheme A).Modules)
    (V : (Scheme.CoherentCompletion.compactSupport
      ((idealSheafDataOfIdealOnSpec I).comap (puncturedOpen A).ι)).openNhdsᵒᵖ) :
    colimit.ι (neighborhoodSectionsModuleDiagram A I M) V ≫
        neighborhoodQuotientCohomologyComparison A I M =
      neighborhoodSectionToQuotientCohomologyLimitLinear A I M V := by
  exact colimit.ι_desc _ _

/-- Let `A` be a Noetherian local ring with a dualizing complex
and let `A` be `I`-adically complete. If every associated point `x` of a coherent
module on the punctured spectrum has closure dimension greater than
`Ideal.LocalCohomology.dimension I I.fg_of_isNoetherianRing + 1`, then the
canonical `A`-linear map from sections over neighborhoods of the pullback of `V(I)`
to the degree-zero quotient-cohomology limit is an isomorphism, and that same limit
is a finite `A`-module. -/
theorem neighborhoodComparison_isIso_finite
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (h_dualizing : DerivedCategory.HasCanonicalDualizingComplex A)
    (I : Ideal A) [IsAdicComplete I A]
    (F : RingedSpace.Coh (scheme A).toRingedSpace)
    (h_dimension : ∀ x : scheme A, x ∈ associatedPoints F.obj →
      ((Ideal.LocalCohomology.dimension I
          I.fg_of_isNoetherianRing + 1 : ℤ) : EInt) <
        WithBot.map (WithTop.map Int.ofNat)
          (ringKrullDim (A ⧸ x.1.asIdeal))) :
    IsIso (neighborhoodQuotientCohomologyComparison A I
        ((Scheme.Modules.fromRingedSpace (scheme A)).obj F.obj)) ∧
      Module.Finite A
        ((limit (quotientCohomologySystem (puncturedOpen A).ι I
          ((Scheme.Modules.fromRingedSpace (scheme A)).obj F.obj) 0)) :
            ModuleCat.{u} A) := sorry

end AlgebraicGeometry.PuncturedSpectrum
