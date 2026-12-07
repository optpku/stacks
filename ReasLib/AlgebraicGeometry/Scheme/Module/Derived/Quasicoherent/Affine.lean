module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.Adjunction.Additive
public import ReasLib.CategoryTheory.Adjunction.Derived.Unbounded
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Affine
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.GlobalSections.AffineComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Comparison
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Closure
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Basic
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.GlobalSections.Linear
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Pushforward.Derived

/-!
# Affine Derived Quasicoherent Modules

This module records the derived equivalences and degree-zero cohomology comparison for
quasicoherent modules on an affine scheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category

noncomputable section

universe u

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/-- Derived global sections on an affine scheme give an equivalence from derived modules with
quasicoherent homology to the derived category of modules over its coordinate ring. -/
instance affineGlobalSectionsIsEquivalence (A : CommRingCat.{u}) :
    Functor.IsEquivalence (affineGlobalSections A) := sorry

/-- Derived global sections on an affine scheme carry the canonical compatibility with shifts. -/
noncomputable instance affineGlobalSectionsCommShift (A : CommRingCat.{u}) :
    (affineGlobalSections A).CommShift ℤ := by
  change
    (((DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)).ι ⋙
      RingedSpace.moduleDerivedGlobalSections (Spec A).toRingedSpace) ⋙
      ModuleCat.derivedRestrictionOfScalars (Scheme.ΓSpecIso A).inv.hom).CommShift ℤ
  exact Functor.CommShift.comp _ _

open DerivedCategory.TStructure

/-- Homology of the specified truncation projection, with the same derived-category instance. -/
theorem affineTruncGEZeroπ_homology_isIso (A : CommRingCat.{u})
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) :
    IsIso ((DerivedCategory.homologyFunctor (Spec A).toRingedSpace.Modules 0).map
      (affineTruncGEZeroπ A E).hom) := by
  exact DerivedCategory.TruncGE.homologyMap_isIso E.obj 0 0 le_rfl

/-- The unbounded comparison follows the projection to the nonnegative truncation,
the nonnegative model comparison, then the inverse of sections of that projection. -/
noncomputable def affineGlobalSectionsHomologyZeroIso (A : CommRingCat.{u})
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) :
    (DerivedCategory.homologyFunctor (ModuleCat A) 0).obj
      ((affineGlobalSections A).obj E) ≅
    (AlgebraicGeometry.moduleSpecΓFunctor (R := A)).obj
      (RingedSpace.ModuleDerived.cohomologySheaf E.obj 0) := by
  letI := affineGlobalSections_lowerTruncation_homologyMap_isIso A E
  letI := AffineComparison.affineHomologyZeroComparison_isIso A (affineTruncGEZero A E)
  letI := affineTruncGEZeroπ_homology_isIso A E
  exact asIso ((DerivedCategory.homologyFunctor (ModuleCat A) 0).map
      ((affineGlobalSections A).map (affineTruncGEZeroπ A E))) ≪≫
    asIso (AffineComparison.affineHomologyZeroComparison A (affineTruncGEZero A E)) ≪≫
    ((AlgebraicGeometry.moduleSpecΓFunctor (R := A)).mapIso
      (asIso ((DerivedCategory.homologyFunctor (Spec A).toRingedSpace.Modules 0).map
        (affineTruncGEZeroπ A E).hom))).symm

/-- The truncation construction has the original canonical forward map, for arbitrary input. -/
@[simp]
theorem affineGlobalSectionsHomologyZeroIso_hom (A : CommRingCat.{u})
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) :
    (affineGlobalSectionsHomologyZeroIso A E).hom =
      AffineComparison.affineHomologyZeroComparison A E := by
  dsimp only [affineGlobalSectionsHomologyZeroIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_inv, asIso_hom]
  rw [← Category.assoc, affineHomologyZeroComparison_truncation_factorization]
  letI := DerivedCategory.TruncGE.homologyMap_isIso E.obj 0 0 le_rfl
  simp [affineTruncGEZeroπ]

@[reassoc]
theorem affineGlobalSectionsHomologyZeroIso_naturality (A : CommRingCat.{u})
    {E F : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)} (f : E ⟶ F) :
    (DerivedCategory.homologyFunctor (ModuleCat A) 0).map
      ((affineGlobalSections A).map f) ≫ (affineGlobalSectionsHomologyZeroIso A F).hom =
    (affineGlobalSectionsHomologyZeroIso A E).hom ≫
      (AlgebraicGeometry.moduleSpecΓFunctor (R := A)).map
        ((DerivedCategory.homologyFunctor (Spec A).toRingedSpace.Modules 0).map f.hom) := by
  simp only [affineGlobalSectionsHomologyZeroIso_hom]
  exact AffineComparison.affineHomologyZeroComparison_naturality A f

/-- In particular this agrees with the leaf comparison on every nonnegative object. -/
theorem affineGlobalSectionsHomologyZeroIso_nonnegative (A : CommRingCat.{u})
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) [E.obj.IsGE 0] :
    (affineGlobalSectionsHomologyZeroIso A E).hom =
      AffineComparison.affineHomologyZeroComparison A E :=
  affineGlobalSectionsHomologyZeroIso_hom A E

/-- The source shift comparison uses the actual `CommShift` instance. -/
noncomputable def affineGlobalSectionsHomologyShiftIso (A : CommRingCat.{u})
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) (m n : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat A) n).obj
      ((affineGlobalSections A).obj (E⟦m⟧)) ≅
    (DerivedCategory.homologyFunctor (ModuleCat A) (m + n)).obj
      ((affineGlobalSections A).obj E) :=
  (DerivedCategory.homologyFunctor (ModuleCat A) n).mapIso
    (((affineGlobalSections A).commShiftIso m).app E) ≪≫
  ((DerivedCategory.homologyFunctor (ModuleCat A) 0).shiftIso m n (m + n) rfl).app
    ((affineGlobalSections A).obj E)

/-- The sheaf shift comparison uses the inclusion's actual `CommShift` instance. -/
noncomputable def affineCohomologySectionsShiftIso (A : CommRingCat.{u})
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) (m n : ℤ) :
    (AlgebraicGeometry.moduleSpecΓFunctor (R := A)).obj
      ((DerivedCategory.homologyFunctor (Spec A).toRingedSpace.Modules n).obj (E⟦m⟧).obj) ≅
    (AlgebraicGeometry.moduleSpecΓFunctor (R := A)).obj
      ((DerivedCategory.homologyFunctor (Spec A).toRingedSpace.Modules (m + n)).obj E.obj) :=
  (AlgebraicGeometry.moduleSpecΓFunctor (R := A)).mapIso
    ((DerivedCategory.homologyFunctor (Spec A).toRingedSpace.Modules n).mapIso
      ((((DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)).ι).commShiftIso m).app E) ≪≫
      ((DerivedCategory.homologyFunctor (Spec A).toRingedSpace.Modules 0).shiftIso m n (m + n) rfl).app E.obj)

@[reassoc]
theorem affineGlobalSectionsHomologyShiftIso_naturality (A : CommRingCat.{u})
    {E F : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)}
    (f : E ⟶ F) (m n : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat A) n).map
      ((affineGlobalSections A).map (f⟦m⟧')) ≫
        (affineGlobalSectionsHomologyShiftIso A F m n).hom =
    (affineGlobalSectionsHomologyShiftIso A E m n).hom ≫
      (DerivedCategory.homologyFunctor (ModuleCat A) (m + n)).map
        ((affineGlobalSections A).map f) := by
  let e := Functor.isoWhiskerRight ((affineGlobalSections A).commShiftIso m)
      (DerivedCategory.homologyFunctor (ModuleCat A) n) ≪≫
    Functor.isoWhiskerLeft (affineGlobalSections A)
      ((DerivedCategory.homologyFunctor (ModuleCat A) 0).shiftIso m n (m + n) rfl)
  exact e.hom.naturality f

@[reassoc]
theorem affineCohomologySectionsShiftIso_naturality (A : CommRingCat.{u})
    {E F : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)}
    (f : E ⟶ F) (m n : ℤ) :
    (AlgebraicGeometry.moduleSpecΓFunctor (R := A)).map
      ((DerivedCategory.homologyFunctor (Spec A).toRingedSpace.Modules n).map
        (f⟦m⟧').hom) ≫ (affineCohomologySectionsShiftIso A F m n).hom =
    (affineCohomologySectionsShiftIso A E m n).hom ≫
      (AlgebraicGeometry.moduleSpecΓFunctor (R := A)).map
        ((DerivedCategory.homologyFunctor (Spec A).toRingedSpace.Modules (m + n)).map
          f.hom) := by
  let I := (DerivedCategory.cohomologyIn
    (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)).ι
  let e := Functor.isoWhiskerRight (I.commShiftIso m)
      (DerivedCategory.homologyFunctor (Spec A).toRingedSpace.Modules n) ≪≫
    Functor.isoWhiskerLeft I
      ((DerivedCategory.homologyFunctor (Spec A).toRingedSpace.Modules 0).shiftIso m n (m + n) rfl)
  exact (Functor.isoWhiskerRight e
    (AlgebraicGeometry.moduleSpecΓFunctor (R := A))).hom.naturality f

/-- The comparison as a natural isomorphism. Specifying the final degree in
`shiftIso` avoids transporting isomorphisms along an equality of integer indices. -/
noncomputable def affineHomologyComparisonNatIso (A : CommRingCat.{u}) (n : ℤ) :
    affineGlobalSections A ⋙ DerivedCategory.homologyFunctor (ModuleCat A) n ≅
      (DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)).ι ⋙
        DerivedCategory.homologyFunctor (Spec A).toRingedSpace.Modules n ⋙
        AlgebraicGeometry.moduleSpecΓFunctor (R := A) := by
  let I := (DerivedCategory.cohomologyIn
    (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)).ι
  let R := affineGlobalSections A
  let G := AlgebraicGeometry.moduleSpecΓFunctor (R := A)
  let c : R ⋙ DerivedCategory.homologyFunctor (ModuleCat A) 0 ≅
      I ⋙ DerivedCategory.homologyFunctor (Spec A).toRingedSpace.Modules 0 ⋙ G :=
    NatIso.ofComponents (affineGlobalSectionsHomologyZeroIso A)
      (fun f => affineGlobalSectionsHomologyZeroIso_naturality A f)
  let l := Functor.isoWhiskerRight (R.commShiftIso n)
      (DerivedCategory.homologyFunctor (ModuleCat A) 0) ≪≫
    Functor.isoWhiskerLeft R
      ((DerivedCategory.homologyFunctor (ModuleCat A) 0).shiftIso n 0 n (add_zero n))
  let r := Functor.isoWhiskerRight
    (Functor.isoWhiskerRight (I.commShiftIso n)
        (DerivedCategory.homologyFunctor (Spec A).toRingedSpace.Modules 0) ≪≫
      Functor.isoWhiskerLeft I
        ((DerivedCategory.homologyFunctor (Spec A).toRingedSpace.Modules 0).shiftIso n 0 n (add_zero n))) G
  exact l.symm ≪≫ Functor.isoWhiskerLeft (shiftFunctor _ n) c ≪≫ r

/-- All integer degrees, obtained by shifting the unbounded zero-degree comparison. -/
noncomputable def affineHomologyComparisonIso (A : CommRingCat.{u})
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) (n : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat A) n).obj
      ((affineGlobalSections A).obj E) ≅
    (AlgebraicGeometry.moduleSpecΓFunctor (R := A)).obj
      (RingedSpace.ModuleDerived.cohomologySheaf E.obj n) :=
  if h : n = 0 then h ▸ affineGlobalSectionsHomologyZeroIso A E
  else (affineHomologyComparisonNatIso A n).app E

@[reassoc]
theorem affineHomologyComparisonIso_naturality (A : CommRingCat.{u})
    {E F : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)} (f : E ⟶ F) (n : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat A) n).map
      ((affineGlobalSections A).map f) ≫ (affineHomologyComparisonIso A F n).hom =
    (affineHomologyComparisonIso A E n).hom ≫
      (AlgebraicGeometry.moduleSpecΓFunctor (R := A)).map
        ((DerivedCategory.homologyFunctor (Spec A).toRingedSpace.Modules n).map f.hom) := by
  by_cases hn : n = 0
  · subst n
    simpa [affineHomologyComparisonIso] using
      affineGlobalSectionsHomologyZeroIso_naturality A f
  · simp [affineHomologyComparisonIso, hn]
    exact (affineHomologyComparisonNatIso A n).hom.naturality f

@[simp]
theorem affineHomologyComparisonIso_zero (A : CommRingCat.{u})
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) :
    affineHomologyComparisonIso A E 0 = affineGlobalSectionsHomologyZeroIso A E := by
  simp [affineHomologyComparisonIso]

/-- Compatibility with two consecutive shifts, including the prescribed reassociation
of the homology degrees `m + n`. -/
theorem affineHomologyComparisonIso_shift (A : CommRingCat.{u})
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) (m n : ℤ) :
    affineHomologyComparisonIso A (E⟦m⟧) n ≪≫
      affineCohomologySectionsShiftIso A E m n =
    affineGlobalSectionsHomologyShiftIso A E m n ≪≫
      affineHomologyComparisonIso A E (m + n) := by
  sorry

/-- On an affine scheme, degree-zero cohomology after derived global sections is isomorphic to
the global sections of the degree-zero cohomology sheaf. -/
theorem affineGlobalSections_homologyZero (A : CommRingCat.{u})
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) :
    IsIsomorphic
      ((DerivedCategory.homologyFunctor (ModuleCat A) 0).obj
        ((affineGlobalSections A).obj E))
      ((AlgebraicGeometry.moduleSpecΓFunctor : (Spec A).Modules ⥤ ModuleCat A).obj
        (RingedSpace.ModuleDerived.cohomologySheaf E.obj 0)) :=
  ⟨affineGlobalSectionsHomologyZeroIso A E⟩

/-- Derived global sections on an affine scheme preserve distinguished triangles. -/
instance affineGlobalSectionsIsTriangulated (A : CommRingCat.{u}) :
    (affineGlobalSections A).IsTriangulated := sorry

/-- The exact affine associated-module functor in the ambient ringed-space presentation. -/
noncomputable abbrev affineAssociatedExact (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)] :
    ModuleCat A ⥤ₑ (Spec A).toRingedSpace.Modules :=
  (Equivalence.MapDerivedCategory.forwardExact
    (AlgebraicGeometry.tildeEquiv.trans (QCoh.ringedSpaceEquivalence (Spec A)))).comp
      (ExactFunctor.of
        (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace).ι)

/-- Ordinary affine global sections, with the coordinate-ring scalar structure. -/
noncomputable abbrev affineSectionsFunctor (A : CommRingCat.{u}) :
    (Spec A).toRingedSpace.Modules ⥤ ModuleCat A :=
  Scheme.Modules.fromRingedSpace (Spec A) ⋙ AlgebraicGeometry.moduleSpecΓFunctor

/-- Ordinary affine sections respect the coordinate-ring action, with its
specified conversion to global functions. -/
theorem affineSectionsFunctor_map_coordinate_smul (A : CommRingCat.{u})
    {M N : (Spec A).toRingedSpace.Modules} (r : A) (φ : M ⟶ N) :
    (affineSectionsFunctor A).map ((Scheme.ΓSpecIso A).inv r • φ) =
      r • (affineSectionsFunctor A).map φ := by
  letI : Module ((Spec A).presheaf.obj (Opposite.op ⊤))
      ((affineSectionsFunctor A).obj M) := (M.val.obj (Opposite.op ⊤)).isModule
  letI : Module ((Spec A).presheaf.obj (Opposite.op ⊤))
      (N.val.obj (Opposite.op ⊤)) := (N.val.obj (Opposite.op ⊤)).isModule
  letI : Module A (N.val.obj (Opposite.op ⊤)) :=
    Module.compHom _ (Scheme.ΓSpecIso A).inv.hom
  apply ModuleCat.hom_ext
  ext x
  change (φ.val.app (Opposite.op ⊤)).hom
      (((Spec A).presheaf.map (TopologicalSpace.Opens.leTop ⊤).op)
        ((Scheme.ΓSpecIso A).inv r) • x) =
    r • (φ.val.app (Opposite.op ⊤)).hom x
  rw [map_smul]
  rfl

/-- Exact tilde sheafification intertwines the original scalar actions. -/
theorem affineAssociatedExact_map_smul (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)]
    {M N : ModuleCat A} (r : A) (φ : M ⟶ N) :
    (affineAssociatedExact A).obj.map (r • φ) =
      (Scheme.ΓSpecIso A).inv r • (affineAssociatedExact A).obj.map φ := by
  apply (AlgebraicGeometry.tilde.adjunction.homEquiv M
    ((AlgebraicGeometry.tilde.functor A).obj N)).injective
  change (AlgebraicGeometry.tilde.toTildeΓNatIso.hom.app M) ≫
      (affineSectionsFunctor A).map ((affineAssociatedExact A).obj.map (r • φ)) =
    (AlgebraicGeometry.tilde.toTildeΓNatIso.hom.app M) ≫
      (affineSectionsFunctor A).map
        ((Scheme.ΓSpecIso A).inv r • (affineAssociatedExact A).obj.map φ)
  rw [affineSectionsFunctor_map_coordinate_smul]
  change (AlgebraicGeometry.tilde.toTildeΓNatIso.hom.app M) ≫
      ((AlgebraicGeometry.tilde.functor A ⋙ AlgebraicGeometry.moduleSpecΓFunctor).map
        (r • φ)) = _
  rw [← AlgebraicGeometry.tilde.toTildeΓNatIso.hom.naturality]
  change (r • φ) ≫ _ = _
  rw [Linear.smul_comp, Linear.comp_smul]
  congr 1
  exact AlgebraicGeometry.tilde.toTildeΓNatIso.hom.naturality φ

/-- Scalar compatibility for an exact functor descends through the specified
derived localization. This statement allows different scalar rings on the two
categories; no scalar action is transported by choosing an equivalence. -/
theorem exact_mapDerivedCategory_smul
    {R S C D : Type*} [Ring R] [Ring S]
    [Category* C] [Abelian C] [HasDerivedCategory C] [Linear R C]
    [Category* D] [Abelian D] [HasDerivedCategory D] [Linear S D]
    (F : C ⥤ D) [F.Additive] [Limits.PreservesFiniteLimits F]
    [Limits.PreservesFiniteColimits F] (r : R) (s : S)
    (hF : ∀ {X Y : C} (φ : X ⟶ Y), F.map (r • φ) = s • F.map φ)
    {K L : DerivedCategory C} (α : K ⟶ L) :
    F.mapDerivedCategory.map (r • α) = s • F.mapDerivedCategory.map α := by
  have hc (P : CochainComplex C ℤ) :
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (r • 𝟙 P) =
        s • 𝟙 ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) := by
    ext i
    change F.map (r • 𝟙 (P.X i)) = s • 𝟙 (F.obj (P.X i))
    rw [hF, CategoryTheory.Functor.map_id]
  have hq (P : CochainComplex C ℤ) :
      F.mapDerivedCategory.map (r • 𝟙 (DerivedCategory.Q.obj P)) =
        s • 𝟙 (F.mapDerivedCategory.obj (DerivedCategory.Q.obj P)) := by
    apply (cancel_mono (F.mapDerivedCategoryFactors.hom.app P)).mp
    calc
      F.mapDerivedCategory.map (r • 𝟙 (DerivedCategory.Q.obj P)) ≫
          F.mapDerivedCategoryFactors.hom.app P =
        F.mapDerivedCategory.map (DerivedCategory.Q.map (r • 𝟙 P)) ≫
          F.mapDerivedCategoryFactors.hom.app P := by
            rw [(DerivedCategory.Q (C := C)).map_smul,
              CategoryTheory.Functor.map_id]
      _ = F.mapDerivedCategoryFactors.hom.app P ≫
          DerivedCategory.Q.map
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (r • 𝟙 P)) :=
        F.mapDerivedCategoryFactors_hom_naturality _
      _ = _ := by
        rw [hc, (DerivedCategory.Q (C := D)).map_smul, CategoryTheory.Functor.map_id]
        simp
  have hk (P : DerivedCategory C) :
      F.mapDerivedCategory.map (r • 𝟙 P) = s • 𝟙 (F.mapDerivedCategory.obj P) := by
    let e := DerivedCategory.Q.objObjPreimageIso P
    have he : r • 𝟙 P = e.inv ≫ (r • 𝟙 _) ≫ e.hom := by simp
    rw [he, Functor.map_comp, Functor.map_comp, hq]
    simp only [Linear.smul_comp, Linear.comp_smul, id_comp]
    rw [← Functor.map_comp, e.inv_hom_id, CategoryTheory.Functor.map_id]
  calc
    F.mapDerivedCategory.map (r • α) =
        F.mapDerivedCategory.map ((r • 𝟙 K) ≫ α) := by simp
    _ = _ := by rw [Functor.map_comp, hk]; simp

/-- The derived exact associated-module functor uses the same coordinate
scalars as ordinary tilde sheafification. -/
theorem affineAssociatedExact_mapDerivedCategory_smul (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)]
    {K L : DerivedCategory (ModuleCat A)} (r : A) (α : K ⟶ L) :
    (affineAssociatedExact A).mapDerivedCategory.map (r • α) =
      (Scheme.ΓSpecIso A).inv r • (affineAssociatedExact A).mapDerivedCategory.map α :=
  exact_mapDerivedCategory_smul (affineAssociatedExact A).obj r
    ((Scheme.ΓSpecIso A).inv r) (affineAssociatedExact_map_smul A r) α

/-- The ordinary tilde/global-sections adjunction, transported through the explicit
identity-on-data presentation equivalence. -/
noncomputable def affineAssociatedAdjunction (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)] :
    (affineAssociatedExact A).obj ⊣ affineSectionsFunctor A :=
  (AlgebraicGeometry.tilde.adjunction (R := A)).comp
    (Scheme.Modules.ringedSpaceEquivalence (Spec A)).toAdjunction

/-- Affine global sections are additive, as the right adjoint of exact sheafification. -/
instance affineSectionsFunctor_additive (A : CommRingCat.{u}) :
    (affineSectionsFunctor A).Additive :=
  (affineAssociatedAdjunction A).right_adjoint_additive

/-- The affine comparison, retaining its specified forward functor. -/
noncomputable abbrev affineAssociatedComparison (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)] :
    DerivedCategory (ModuleCat A) ⥤ DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace) :=
  (AlgebraicGeometry.tildeEquiv.trans
    (QCoh.ringedSpaceEquivalence (Spec A))).mapDerivedCategory.functor ⋙
      DerivedCategory.CohomologyIn.Comparison.functor
        (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)

/-- Forgetting quasicoherent cohomology gives the derived exact associated-module functor. -/
noncomputable def affineAssociatedComparisonInclusionIso (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)] :
    affineAssociatedComparison A ⋙ (DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)).ι ≅
        (affineAssociatedExact A).mapDerivedCategory :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      (DerivedCategory.CohomologyIn.Comparison.compιIso _) ≪≫
    (ExactFunctor.MapDerivedCategory.compFunctorIso
      (Equivalence.MapDerivedCategory.forwardExact
        (AlgebraicGeometry.tildeEquiv.trans (QCoh.ringedSpaceEquivalence (Spec A))))
      (ExactFunctor.of
        (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace).ι)).symm

/-- Additivity of the specified comparison follows from its exact ambient
functor, through the faithful full-subcategory inclusion. -/
instance affineAssociatedComparison_additive (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)] :
    (affineAssociatedComparison A).Additive := by
  let ι := (DerivedCategory.cohomologyIn
    (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)).ι
  letI : (affineAssociatedComparison A ⋙ ι).Additive :=
    Functor.additive_of_iso (affineAssociatedComparisonInclusionIso A).symm
  exact Functor.additive_of_comp_faithful (affineAssociatedComparison A) ι

/-- The specified affine comparison respects coordinate scalars on Hom. The
global function on the sheaf side is exactly `ΓSpecIso.inv r`. -/
theorem affineAssociatedComparison_map_smul (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)]
    {K L : DerivedCategory (ModuleCat A)} (r : A) (α : K ⟶ L) :
    (affineAssociatedComparison A).map (r • α) =
      (Scheme.ΓSpecIso A).inv r • (affineAssociatedComparison A).map α := by
  apply ObjectProperty.hom_ext
  apply (cancel_mono ((affineAssociatedComparisonInclusionIso A).hom.app L)).mp
  change (affineAssociatedComparison A ⋙ (DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)).ι).map
        (r • α) ≫ _ = _
  rw [(affineAssociatedComparisonInclusionIso A).hom.naturality,
    affineAssociatedExact_mapDerivedCategory_smul]
  change (affineAssociatedComparisonInclusionIso A).hom.app K ≫
      ((Scheme.ΓSpecIso A).inv r • (affineAssociatedExact A).mapDerivedCategory.map α) =
    ((Scheme.ΓSpecIso A).inv r • ((affineAssociatedComparison A).map α).hom) ≫
      (affineAssociatedComparisonInclusionIso A).hom.app L
  rw [Linear.comp_smul, Linear.smul_comp]
  congr 1
  exact ((affineAssociatedComparisonInclusionIso A).hom.naturality α).symm

/-- Derived affine global sections: apply the canonical total right-derived functor
of ordinary affine global sections after the full-subcategory inclusion. -/
noncomputable abbrev affineAssociatedInverse (A : CommRingCat.{u}) :
    DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace) ⥤
        DerivedCategory (ModuleCat A) :=
  (DerivedCategory.cohomologyIn
    (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)).ι ⋙
      Functor.RightDerived.Homotopy.functor (affineSectionsFunctor A)

/-- The two affine derived-section functors evaluate the same K-injective
replacement, with restriction along `ΓSpecIso.inv` on the coefficient side. -/
noncomputable def affineAssociatedInverseGlobalSectionsIso (A : CommRingCat.{u}) :
    affineAssociatedInverse A ≅ affineGlobalSections A := by
  let F := RingedSpace.moduleGlobalSectionsFunctor (Spec A).toRingedSpace
  let R := ModuleCat.restrictScalars (Scheme.ΓSpecIso A).inv.hom
  let I := (DerivedCategory.cohomologyIn
    (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)).ι
  let e : Functor.RightDerived.Homotopy.functor (affineSectionsFunctor A) ≅
      Functor.RightDerived.Homotopy.functor F ⋙ R.mapDerivedCategory :=
    (Functor.RightDerived.Homotopy.kInjectiveComparisonIso (affineSectionsFunctor A)).symm ≪≫
      (Functor.KInjectiveModel.postcomposeIso F R).symm ≪≫
      Functor.isoWhiskerRight
        (Functor.RightDerived.Homotopy.kInjectiveComparisonIso F) R.mapDerivedCategory
  exact Functor.isoWhiskerLeft I e ≪≫ (Functor.associator I _ _).symm

/-- The canonical derived tilde/global-sections adjunction restricted to quasicoherent
cohomology. Its unit and counit are derived from the ordinary adjunction. -/
noncomputable def affineAssociatedDerivedAdjunction (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)] :
    affineAssociatedComparison A ⊣ affineAssociatedInverse A :=
  (Adjunction.Derived.KInjective.adjunction
    (affineAssociatedExact A) (affineSectionsFunctor A)
    (affineAssociatedAdjunction A)).restrictFullyFaithful
      (Functor.FullyFaithful.id _) (ObjectProperty.fullyFaithfulι _)
      ((Functor.leftUnitor _ ) ≪≫ (affineAssociatedComparisonInclusionIso A).symm)
      (Functor.rightUnitor _).symm

/-- The specified derived affine adjunction unit is invertible. -/
theorem affineAssociated_unit_isIso (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)] :
    IsIso (affineAssociatedDerivedAdjunction A).unit := sorry

/-- The specified derived affine adjunction counit is invertible on quasicoherent cohomology. -/
theorem affineAssociated_counit_isIso (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)] :
    IsIso (affineAssociatedDerivedAdjunction A).counit := sorry

/-- The affine derived equivalence with its explicitly specified inverse. The only
inversions are those of the canonical adjunction unit and counit. -/
noncomputable def affineExplicitEquivalence (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)] :
    DerivedCategory (ModuleCat A) ≌ DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace) := by
  letI := affineAssociated_unit_isIso A
  letI := affineAssociated_counit_isIso A
  exact
    { functor := affineAssociatedComparison A
      inverse := affineAssociatedInverse A
      unitIso := asIso (affineAssociatedDerivedAdjunction A).unit
      counitIso := asIso (affineAssociatedDerivedAdjunction A).counit
      functor_unitIso_comp := (affineAssociatedDerivedAdjunction A).left_triangle_components }

/-- An actual complex representing the derived affine sections of `E`. The preimage
is supplied by the proved essential surjectivity of the derived-category localization,
not by an existence assertion about finite-free extensions. -/
noncomputable def affineModuleComplex (A : CommRingCat.{u})
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) :
    CochainComplex (ModuleCat A) ℤ :=
  DerivedCategory.Q.objPreimage ((affineAssociatedInverse A).obj E)

/-- The localization's specified comparison for the actual affine module complex. -/
noncomputable def affineModuleComplexIsoSections (A : CommRingCat.{u})
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) :
    DerivedCategory.Q.obj (affineModuleComplex A E) ≅ (affineAssociatedInverse A).obj E :=
  DerivedCategory.Q.objObjPreimageIso ((affineAssociatedInverse A).obj E)

/-- The actual forward tilde comparison. This uses the adjunction counit
as a morphism and requires no invertibility certificate for it. -/
noncomputable def affineModuleComplexTildeMap (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)]
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) :
    DerivedCategory.Q.obj
      (((AlgebraicGeometry.tilde.functor A).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (affineModuleComplex A E)) ⟶ E.obj :=
  ((affineAssociatedExact A).obj.mapDerivedCategoryFactors.app
    (affineModuleComplex A E)).inv ≫
  (affineAssociatedExact A).mapDerivedCategory.map (affineModuleComplexIsoSections A E).hom ≫
  ((affineAssociatedComparisonInclusionIso A).app
    ((affineAssociatedInverse A).obj E)).inv ≫
  ((DerivedCategory.cohomologyIn
    (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)).ι).map
      ((affineAssociatedDerivedAdjunction A).counit.app E)

/-- The actual comparison on cohomology in every integer degree: the ordinary
tilde unit, exact homology comparison, and cohomology of the actual counit. -/
noncomputable def affineModuleComplexCohomologyMap (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)]
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) (i : ℤ) :
    (affineModuleComplex A E).homology i ⟶
      (affineSectionsFunctor A).obj
        ((DerivedCategory.homologyFunctor (Spec A).toRingedSpace.Modules i).obj E.obj) :=
  (AlgebraicGeometry.tilde.toTildeΓNatIso.app
    ((affineModuleComplex A E).homology i)).hom ≫
  (affineSectionsFunctor A).map
    ((((affineModuleComplex A E).sc i).mapHomologyIso (affineAssociatedExact A).obj).inv ≫
      ((DerivedCategory.homologyFunctorFactors (Spec A).toRingedSpace.Modules i).app
        (((affineAssociatedExact A).obj.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (affineModuleComplex A E))).inv ≫
      (DerivedCategory.homologyFunctor (Spec A).toRingedSpace.Modules i).map
        (affineModuleComplexTildeMap A E))

/-- Independent cohomology computation via derived global sections. In particular,
this construction does not use the derived affine counit or its invertibility. -/
noncomputable def affineModuleComplexCohomologySectionsIso (A : CommRingCat.{u})
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) (i : ℤ) :
    (affineModuleComplex A E).homology i ≅
      (affineSectionsFunctor A).obj
        ((DerivedCategory.homologyFunctor (Spec A).toRingedSpace.Modules i).obj E.obj) :=
  ((DerivedCategory.homologyFunctorFactors (ModuleCat A) i).app
    (affineModuleComplex A E)).symm ≪≫
    (DerivedCategory.homologyFunctor (ModuleCat A) i).mapIso
      (affineModuleComplexIsoSections A E ≪≫
        (affineAssociatedInverseGlobalSectionsIso A).app E) ≪≫
    affineHomologyComparisonIso A E i

/-- The tilde complex represents `E` through the specified affine adjunction counit.
Only that canonical counit is inverted; the complex is already constructed independently
of its invertibility certificate. -/
noncomputable def affineModuleComplexTildeIso (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)]
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) :
    DerivedCategory.Q.obj
      (((AlgebraicGeometry.tilde.functor A).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (affineModuleComplex A E)) ≅ E.obj := by
  letI := affineAssociated_counit_isIso A
  exact ((affineAssociatedExact A).obj.mapDerivedCategoryFactors.app
      (affineModuleComplex A E)).symm ≪≫
    (affineAssociatedExact A).mapDerivedCategory.mapIso (affineModuleComplexIsoSections A E) ≪≫
    ((affineAssociatedComparisonInclusionIso A).app
      ((affineAssociatedInverse A).obj E)).symm ≪≫
    ((DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)).ι).mapIso
        ((asIso (affineAssociatedDerivedAdjunction A).counit).app E)

/-- The forward comparison is the factorization map followed by the canonical affine
counit; its mathematical specification does not depend on a choice of isomorphism. -/
theorem affineModuleComplexTildeIso_hom (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)]
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) :
    (affineModuleComplexTildeIso A E).hom =
      ((affineAssociatedExact A).obj.mapDerivedCategoryFactors.app
        (affineModuleComplex A E)).inv ≫
      (affineAssociatedExact A).mapDerivedCategory.map (affineModuleComplexIsoSections A E).hom ≫
      ((affineAssociatedComparisonInclusionIso A).app
        ((affineAssociatedInverse A).obj E)).inv ≫
      ((DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)).ι).map
          ((affineAssociatedDerivedAdjunction A).counit.app E) := rfl

/-- The existing isomorphism has the independently defined actual forward map. -/
@[simp]
theorem affineModuleComplexTildeIso_hom_eq_map (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)]
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) :
    (affineModuleComplexTildeIso A E).hom = affineModuleComplexTildeMap A E := rfl

/-- Restrict the specified tilde comparison to an open of the affine scheme. -/
noncomputable def affineModuleComplexRestrictionIso (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)]
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace))
    (U : TopologicalSpace.Opens (Spec A)) :
    (RingedSpace.moduleRestrictionToOpenDerived (Spec A).toRingedSpace U).obj
      (DerivedCategory.Q.obj
        (((AlgebraicGeometry.tilde.functor A).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (affineModuleComplex A E))) ≅
      (RingedSpace.moduleRestrictionToOpenDerived (Spec A).toRingedSpace U).obj E.obj :=
  (RingedSpace.moduleRestrictionToOpenDerived (Spec A).toRingedSpace U).mapIso
    (affineModuleComplexTildeIso A E)

/-- Cohomology of the actual affine representative, compared with sections of the
cohomology sheaf. The comparison uses exact tilde sheafification, its ordinary
unit, and the specified derived adjunction counit in `affineModuleComplexTildeIso`.
In particular its scalar structure is the one through `ΓSpecIso.inv`. -/
noncomputable def affineModuleComplexCohomologyIso (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)]
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) (i : ℤ) :
    (affineModuleComplex A E).homology i ≅
      (affineSectionsFunctor A).obj
        ((DerivedCategory.homologyFunctor (Spec A).toRingedSpace.Modules i).obj E.obj) := by
  let M := affineModuleComplex A E
  let F := (affineAssociatedExact A).obj
  let e : F.obj (M.homology i) ≅
      (DerivedCategory.homologyFunctor (Spec A).toRingedSpace.Modules i).obj E.obj :=
    ((M.sc i).mapHomologyIso F).symm ≪≫
      ((DerivedCategory.homologyFunctorFactors (Spec A).toRingedSpace.Modules i).app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)).symm ≪≫
      (DerivedCategory.homologyFunctor (Spec A).toRingedSpace.Modules i).mapIso
        (affineModuleComplexTildeIso A E)
  exact (AlgebraicGeometry.tilde.toTildeΓNatIso.app (M.homology i)) ≪≫
    (affineSectionsFunctor A).mapIso e

/-- The old counit-dependent isomorphism also retains the actual forward
cohomology map. This does not assert invertibility independently of the counit. -/
@[simp]
theorem affineModuleComplexCohomologyIso_hom_eq_map (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)]
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) (i : ℤ) :
    (affineModuleComplexCohomologyIso A E i).hom =
      affineModuleComplexCohomologyMap A E i := by
  simp only [affineModuleComplexCohomologyIso, affineModuleComplexCohomologyMap,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    affineModuleComplexTildeIso_hom_eq_map]

/-- Cohomology of the specified affine inverse is the module of sections of
the cohomology sheaf in every degree, with its canonical `A`-module structure. -/
noncomputable def affineAssociatedInverseCohomologyIso (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)]
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) (i : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat A) i).obj
        ((affineAssociatedInverse A).obj E) ≅
      (affineSectionsFunctor A).obj
        ((DerivedCategory.homologyFunctor (Spec A).toRingedSpace.Modules i).obj E.obj) :=
  (DerivedCategory.homologyFunctor (ModuleCat A) i).mapIso
      (affineModuleComplexIsoSections A E).symm ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat A) i).app
      (affineModuleComplex A E) ≪≫ affineModuleComplexCohomologyIso A E i

/-- Every principal open contained in the pseudo-coherent locus gives a pseudo-coherent
localization of the actual affine representative. This holds for arbitrary families,
so in particular for finite covers, including the empty cover of the empty open.
No ambient pseudo-coherence or Noetherian hypothesis is needed. -/
theorem affineModuleComplex_localized_isPseudoCoherent (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)]
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace))
    (U : TopologicalSpace.Opens (Spec A))
    (hE : RingedSpace.ModuleDerived.IsPseudoCoherent
      ((RingedSpace.moduleRestrictionToOpenDerived (Spec A).toRingedSpace U).obj E.obj))
    {ι : Type*} (f : ι → A) (hf : ∀ i, PrimeSpectrum.basicOpen (f i) ≤ U) :
    ∀ i, CategoryTheory.CochainComplex.IsPseudoCoherent
      (((ModuleCat.localizedModuleFunctor (Submonoid.powers (f i))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (affineModuleComplex A E)) := by
  rcases hE with ⟨K, eK, hK⟩
  have hM : RingedSpace.ModuleDerived.IsPseudoCoherent
      ((RingedSpace.moduleRestrictionToOpenDerived (Spec A).toRingedSpace U).obj
        (DerivedCategory.Q.obj
          (((AlgebraicGeometry.tilde.functor A).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj (affineModuleComplex A E)))) :=
    ⟨K, affineModuleComplexRestrictionIso A E U ≪≫ eK, hK⟩
  intro i
  exact AlgebraicGeometry.tilde.isPseudoCoherent_localized_of_restriction
    A (affineModuleComplex A E) U hM (f i) (hf i)

/-- The actual affine module complex for a pseudo-coherent object on a quasi-compact
open. Its ambient object is the specified open direct image, and its representative
is supplied by the derived-category localization. -/
noncomputable def affineOpenModuleComplex (A : CommRingCat.{u})
    (U : (Spec A).Opens) [QuasiCompact U.ι]
    (E : RingedSpace.ModuleDerived U.toScheme.toRingedSpace)
    (hE : RingedSpace.ModuleDerived.IsPseudoCoherent E) :
    CochainComplex (ModuleCat A) ℤ :=
  affineModuleComplex A (openPushforwardExtension (Spec A) U
    (Scheme.ModuleDerived.PseudoCoherent.quasicoherentObject E hE))

/-- The comparison on `U` is the affine counit followed by the actual open
direct-image restriction counit. No isomorphism is supplied as input. -/
noncomputable def affineOpenModuleComplexRestrictionIso (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)]
    (U : (Spec A).Opens) [QuasiCompact U.ι]
    (E : RingedSpace.ModuleDerived U.toScheme.toRingedSpace)
    (hE : RingedSpace.ModuleDerived.IsPseudoCoherent E) :
    (RingedSpace.moduleRestrictionToOpenDerived (Spec A).toRingedSpace U).obj
      (DerivedCategory.Q.obj
        (((AlgebraicGeometry.tilde.functor A).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (affineOpenModuleComplex A U E hE))) ≅ E :=
  affineModuleComplexRestrictionIso A
    (openPushforwardExtension (Spec A) U
      (Scheme.ModuleDerived.PseudoCoherent.quasicoherentObject E hE)) U ≪≫
    (RingedSpace.OpenSubspace.Pushforward.derivedCounitIso (Spec A).toRingedSpace U).app E

/-- The forward map retains both specified counits. -/
theorem affineOpenModuleComplexRestrictionIso_hom (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)]
    (U : (Spec A).Opens) [QuasiCompact U.ι]
    (E : RingedSpace.ModuleDerived U.toScheme.toRingedSpace)
    (hE : RingedSpace.ModuleDerived.IsPseudoCoherent E) :
    (affineOpenModuleComplexRestrictionIso A U E hE).hom =
      (RingedSpace.moduleRestrictionToOpenDerived (Spec A).toRingedSpace U).map
        (((affineAssociatedExact A).obj.mapDerivedCategoryFactors.app
          (affineOpenModuleComplex A U E hE)).inv ≫
        (affineAssociatedExact A).mapDerivedCategory.map
          (affineModuleComplexIsoSections A
            (openPushforwardExtension (Spec A) U
              (Scheme.ModuleDerived.PseudoCoherent.quasicoherentObject E hE))).hom ≫
        ((affineAssociatedComparisonInclusionIso A).app
          ((affineAssociatedInverse A).obj (openPushforwardExtension (Spec A) U
            (Scheme.ModuleDerived.PseudoCoherent.quasicoherentObject E hE)))).inv ≫
        ((DerivedCategory.cohomologyIn
          (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)).ι).map
            ((affineAssociatedDerivedAdjunction A).counit.app
              (openPushforwardExtension (Spec A) U
                (Scheme.ModuleDerived.PseudoCoherent.quasicoherentObject E hE)))) ≫
        (RingedSpace.OpenSubspace.Pushforward.derivedCounit (Spec A).toRingedSpace U).app E :=
  rfl

/-- On every principal open contained in `U`, the representative of the specified
open direct image is pseudo-coherent after localization. The indexing type may be
empty; in particular this applies to every finite principal-open cover of `U`. -/
theorem affineOpenModuleComplex_localized_isPseudoCoherent (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)]
    (U : (Spec A).Opens) [QuasiCompact U.ι]
    (E : RingedSpace.ModuleDerived U.toScheme.toRingedSpace)
    (hE : RingedSpace.ModuleDerived.IsPseudoCoherent E)
    {ι : Type*} (f : ι → A) (hf : ∀ i, PrimeSpectrum.basicOpen (f i) ≤ U) :
    ∀ i, CategoryTheory.CochainComplex.IsPseudoCoherent
      (((ModuleCat.localizedModuleFunctor (Submonoid.powers (f i))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (affineOpenModuleComplex A U E hE)) := by
  apply affineModuleComplex_localized_isPseudoCoherent A
    (openPushforwardExtension (Spec A) U
      (Scheme.ModuleDerived.PseudoCoherent.quasicoherentObject E hE)) U _ f hf
  rcases hE with ⟨K, eK, hK⟩
  exact ⟨K,
    (RingedSpace.OpenSubspace.Pushforward.derivedCounitIso (Spec A).toRingedSpace U).app E
      ≪≫ eK, hK⟩


/-- The specified affine associated-module comparison preserves and reflects perfectness.
This is the affine tilde criterion applied through the exact-functor localization comparison;
it does not use compactness or the general qcqs compact/perfect theorem. -/
theorem affineAssociatedComparison_isPerfect_iff (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)]
    (K : DerivedCategory (ModuleCat A)) :
    RingedSpace.ModuleDerived.IsPerfect ((affineAssociatedComparison A).obj K).obj ↔
      DerivedCategory.IsPerfect K := by
  let M := DerivedCategory.Q.objPreimage K
  let eK : DerivedCategory.Q.obj M ≅ K := DerivedCategory.Q.objObjPreimageIso K
  let e : ((affineAssociatedComparison A).obj K).obj ≅
      DerivedCategory.Q.obj
        (((AlgebraicGeometry.tilde.functor A).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj M) :=
    (affineAssociatedComparisonInclusionIso A).app K ≪≫
      (affineAssociatedExact A).obj.mapDerivedCategory.mapIso eK.symm ≪≫
      (affineAssociatedExact A).obj.mapDerivedCategoryFactors.app M
  exact (RingedSpace.ModuleDerived.perfect.prop_iff_of_iso e).trans
    ((AlgebraicGeometry.tilde.isPerfect_iff A M).trans
      (ObjectProperty.prop_iff_of_iso
        (DerivedCategory.IsPerfect : ObjectProperty (DerivedCategory (ModuleCat A))) eK))

/-- The actual derived affine global-sections inverse detects perfectness, using the
specified derived tilde/global-sections counit. -/
theorem affineAssociatedInverse_isPerfect_iff (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)]
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) :
    DerivedCategory.IsPerfect ((affineAssociatedInverse A).obj E) ↔
      RingedSpace.ModuleDerived.IsPerfect E.obj := by
  let e := ((DerivedCategory.cohomologyIn
    (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)).ι).mapIso
      ((affineExplicitEquivalence A).counitIso.app E)
  exact (affineAssociatedComparison_isPerfect_iff A
    ((affineAssociatedInverse A).obj E)).symm.trans
      (RingedSpace.ModuleDerived.perfect.prop_iff_of_iso e)

/-- An explicit inverse to the ringed-space comparison: derived affine global
sections followed by derived tilde sheafification into quasicoherent modules. -/
noncomputable abbrev affineRingedSpaceComparisonInverse (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)] :
    DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace) ⥤
        DerivedCategory (RingedSpace.QCoh (Spec A).toRingedSpace) :=
  affineAssociatedInverse A ⋙
    (AlgebraicGeometry.tildeEquiv.trans
      (QCoh.ringedSpaceEquivalence (Spec A))).mapDerivedCategory.functor

/-- The ringed-space comparison with the explicit derived-global-sections inverse.
The forward functor is changed only by the counit of the derived module equivalence. -/
noncomputable def affineRingedSpaceExplicitEquivalence (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)] :
    DerivedCategory (RingedSpace.QCoh (Spec A).toRingedSpace) ≌
      DerivedCategory.CohomologyIn
        (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace) :=
  let e := (AlgebraicGeometry.tildeEquiv.trans
    (QCoh.ringedSpaceEquivalence (Spec A))).mapDerivedCategory
  let e' := (e.symm.trans (affineExplicitEquivalence A)).changeFunctor
    (e.invFunIdAssoc (DerivedCategory.CohomologyIn.Comparison.functor
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)))
  { e' with inverse := affineRingedSpaceComparisonInverse A }

/-- The ringed-space equivalence retains the specified inverse on objects and maps. -/
@[simp] theorem affineRingedSpaceExplicitEquivalence_inverse (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)] :
    (affineRingedSpaceExplicitEquivalence A).inverse =
      affineRingedSpaceComparisonInverse A := rfl

/-- For an affine scheme, the comparison from the ringed-space presentation of the derived
category of quasicoherent modules to derived modules with quasicoherent homology is an
equivalence. -/
instance affineRingedSpaceComparisonIsEquivalence (A : CommRingCat.{u})
    [HasDerivedCategory.{u + 1} (RingedSpace.QCoh (Spec A).toRingedSpace)] :
    Functor.IsEquivalence
      (DerivedCategory.CohomologyIn.Comparison.functor
        (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)) :=
  (affineRingedSpaceExplicitEquivalence A).isEquivalence_functor

/-- For an affine scheme, the canonical comparison from the derived category of quasicoherent
modules to derived modules with quasicoherent homology is an equivalence. -/
instance affineComparisonIsEquivalence (A : CommRingCat.{u}) :
    Functor.IsEquivalence (comparison (Spec A)) := by
  change Functor.IsEquivalence
    ((QCoh.ringedSpaceEquivalence (Spec A)).mapDerivedCategory.functor ⋙
      DerivedCategory.CohomologyIn.Comparison.functor
        (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace))
  infer_instance

/-- The affine comparison functor carries the canonical compatibility with shifts. -/
noncomputable instance affineComparisonCommShift (A : CommRingCat.{u}) :
    (comparison (Spec A)).CommShift ℤ := by
  change
    (((Equivalence.MapDerivedCategory.forwardExact
        (QCoh.ringedSpaceEquivalence (Spec A))).mapDerivedCategory) ⋙
      DerivedCategory.CohomologyIn.Comparison.functor
        (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)).CommShift ℤ
  exact Functor.CommShift.comp _ _

/-- For an affine scheme, the canonical comparison from the derived category of quasicoherent
modules to derived modules with quasicoherent homology preserves distinguished triangles. -/
instance affineComparisonIsTriangulated (A : CommRingCat.{u}) :
    (comparison (Spec A)).IsTriangulated := sorry

end AlgebraicGeometry.Scheme.DerivedQCoh

namespace AlgebraicGeometry.Scheme.QCoh.Derived

/-- On an affine scheme, the derived coherator is naturally isomorphic to derived global
sections followed by restriction of scalars and the derived associated-module functor. -/
theorem affineCoherator_isomorphic (A : CommRingCat.{u}) :
    IsIsomorphic (coherator (Spec A))
      ((Scheme.Modules.ringedSpaceEquivalence (Spec A)).mapDerivedCategory.functor ⋙
        RingedSpace.moduleDerivedGlobalSections (Spec A).toRingedSpace ⋙
        ModuleCat.derivedRestrictionOfScalars (Scheme.ΓSpecIso A).inv.hom ⋙
        (AlgebraicGeometry.tildeEquiv :
          ModuleCat A ≌ QCoh (Spec A)).mapDerivedCategory.functor) := sorry

end AlgebraicGeometry.Scheme.QCoh.Derived

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/-- On an affine scheme, the derived coherator restricted to complexes with quasicoherent
cohomology is a quasi-inverse to the canonical comparison functor. -/
theorem affineCoherator_isQuasiInverse (A : CommRingCat.{u}) :
    (comparison (Spec A)).IsQuasiInverse
      ((DerivedCategory.cohomologyIn
          (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)).ι ⋙
        (Scheme.Modules.ringedSpaceEquivalence (Spec A)).mapDerivedCategory.inverse ⋙
        QCoh.Derived.coherator (Spec A)) := sorry

end AlgebraicGeometry.Scheme.DerivedQCoh
