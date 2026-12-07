module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Filtered.Basic
public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.Derived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Identity
public import ReasLib.Algebra.Homology.HomologicalComplex.Colimit
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KInjective.Global
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

@[expose] public section

/-!
# Closed-support comparison for derived sections

This module constructs the diagram of closed-support cohomology objects and
its canonical map to the cohomology of the derived-sections functor.
-/

open CategoryTheory CategoryTheory.Limits Set TopologicalSpace

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.SupportedOn

variable {A : Type u} [CommRing A]

/-- The category of closed subsets of `Spec(A)` contained in `T`. -/
abbrev ClosedSubsets (T : Set (PrimeSpectrum A)) :=
  ObjectProperty.FullSubcategory
    (fun Z : Closeds (PrimeSpectrum A) => (Z : Set (PrimeSpectrum A)) ⊆ T)

/-- A closed support in `ClosedSubsets T` is contained in `T`. -/
theorem mem_closedSubsets {T : Set (PrimeSpectrum A)} (Z : ClosedSubsets T) :
    (Z.obj : Set (PrimeSpectrum A)) ⊆ T := Z.property

/-- Closed subsets contained in a fixed subset form a filtered category under inclusion. -/
instance closedSubsetsIsFiltered (T : Set (PrimeSpectrum A)) : IsFiltered (ClosedSubsets T) where
  nonempty := ⟨⟨⊥, Set.empty_subset T⟩⟩
  cocone_objs Z W :=
    ⟨⟨Z.obj ⊔ W.obj, Set.union_subset Z.property W.property⟩,
      ObjectProperty.homMk (homOfLE le_sup_left),
      ObjectProperty.homMk (homOfLE le_sup_right), trivial⟩
  cocone_maps {X Y} f g := ⟨_, 𝟙 _, by
    apply ObjectProperty.hom_ext
    exact Subsingleton.elim _ _⟩

/-- Containment of supports induces containment of the corresponding module properties. -/
theorem supportedOn_mono {T T' : Set (PrimeSpectrum A)} (h : T ⊆ T') :
    (ModuleCat.supportedOn T : ObjectProperty (ModuleCat.{u} A)) ≤
      ModuleCat.supportedOn T' := by
  intro M hM
  exact hM.trans h

/-- The inclusion between supported-module categories induced by `T ⊆ T'` is exact. -/
theorem changeSupport_exact {T T' : Set (PrimeSpectrum A)} (h : T ⊆ T') :
    exactFunctor (category T) (category T')
      (ObjectProperty.ιOfLE (supportedOn_mono h)) := by
  let F := ObjectProperty.ιOfLE (supportedOn_mono h)
  letI : PreservesFiniteLimits (F ⋙ inclusion T') :=
    preservesFiniteLimits_of_natIso (ObjectProperty.ιOfLECompιIso (supportedOn_mono h)).symm
  letI : PreservesFiniteColimits (F ⋙ inclusion T') :=
    preservesFiniteColimits_of_natIso (ObjectProperty.ιOfLECompιIso (supportedOn_mono h)).symm
  exact ⟨preservesFiniteLimits_of_reflects_of_preserves F (inclusion T'),
    preservesFiniteColimits_of_reflects_of_preserves F (inclusion T')⟩

/-- The exact inclusion from modules supported on `T` to modules supported on `T'`. -/
noncomputable def changeSupport {T T' : Set (PrimeSpectrum A)} (h : T ⊆ T') :
    category T ⥤ₑ category T' :=
  ⟨ObjectProperty.ιOfLE (supportedOn_mono h), changeSupport_exact h⟩

/-- The underlying functor of `changeSupport` is the full-subcategory inclusion. -/
theorem changeSupport_obj {T T' : Set (PrimeSpectrum A)} (h : T ⊆ T') :
    (changeSupport h).obj = ObjectProperty.ιOfLE (supportedOn_mono h) := rfl

/-- Changing support and then including in ambient modules is canonically the original inclusion. -/
noncomputable def changeSupportCompInclusionIso {T T' : Set (PrimeSpectrum A)}
    (h : T ⊆ T') :
    (changeSupport h).comp (exactInclusion T') ≅ exactInclusion T :=
  ObjectProperty.isoMk (exactFunctor (category T) (ModuleCat.{u} A))
    (ObjectProperty.ιOfLECompιIso (supportedOn_mono h))

/-- The exact-functor comparison is induced by the evident equality of ambient inclusions. -/
theorem changeSupportCompInclusionIso_def {T T' : Set (PrimeSpectrum A)}
    (h : T ⊆ T') :
    changeSupportCompInclusionIso h =
      ObjectProperty.isoMk (exactFunctor (category T) (ModuleCat.{u} A))
        (ObjectProperty.ιOfLECompιIso (supportedOn_mono h)) := rfl

/-- After passage to derived categories, changing support and then forgetting support agrees with
forgetting the original support. -/
noncomputable def changeSupportAmbientIso {T T' : Set (PrimeSpectrum A)} (h : T ⊆ T')
    (K : DerivedCategory (category T)) :
    (derivedInclusion T').obj ((changeSupport h).mapDerivedCategory.obj K) ≅
      (derivedInclusion T).obj K :=
  (ExactFunctor.MapDerivedCategory.compObjIso
      (changeSupport h) (exactInclusion T') K).symm ≪≫
    (ExactFunctor.MapDerivedCategory.mapIso (changeSupportCompInclusionIso h)).app K

/-- The ambient derived-support comparison is the composite of the exact-functor comparisons. -/
theorem changeSupportAmbientIso_def {T T' : Set (PrimeSpectrum A)} (h : T ⊆ T')
    (K : DerivedCategory (category T)) :
    changeSupportAmbientIso h K =
      (ExactFunctor.MapDerivedCategory.compObjIso
        (changeSupport h) (exactInclusion T') K).symm ≪≫
        (ExactFunctor.MapDerivedCategory.mapIso (changeSupportCompInclusionIso h)).app K := rfl

/-- The canonical map between ambient derived sections induced by `T ⊆ T'`. -/
noncomputable def derivedSupportMap {T T' : Set (PrimeSpectrum A)} (h : T ⊆ T')
    (K : DerivedCategory (ModuleCat.{u} A)) :
    (derivedInclusion T).obj ((derivedSections T).obj K) ⟶
      (derivedInclusion T').obj ((derivedSections T').obj K) :=
  let X := (derivedSections T).obj K
  let e := changeSupportAmbientIso h X
  e.inv ≫ (derivedInclusion T').map
    (derivedHomEquiv T' ((changeSupport h).mapDerivedCategory.obj X) K
      (e.hom ≫ (derivedAdjunction T).counit.app K))

-- The localization comparison for a reflexive support inclusion is the image
-- of the canonical comparison from the derived identity functor.
open ExactFunctor.MapDerivedCategory in
set_option backward.isDefEq.respectTransparency false in
private theorem changeSupportAmbientIso_id_hom (T : Set (PrimeSpectrum A)) :
    (compFunctorIso (changeSupport (Subset.rfl : T ⊆ T)) (exactInclusion T)).inv ≫
      (mapIso (changeSupportCompInclusionIso (Subset.rfl : T ⊆ T))).hom =
    Functor.whiskerRight (idFunctorIso (category T)).hom (derivedInclusion T) := by
  apply Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso (category T) (ComplexShape.up ℤ))
  intro X
  simp only [NatTrans.comp_app, compFunctorIso_inv_app_Q, mapIso.hom_app, map_app_Q,
    Functor.whiskerRight_app]
  dsimp [idFunctorIso, Localization.liftNatIso]
  rw [Localization.liftNatTrans_app]
  simp only [changeSupport, exactInclusion, compFactors, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, NatTrans.comp_app, Functor.associator_inv_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.whiskerLeft_app, Category.id_comp, Category.assoc,
    changeSupportCompInclusionIso, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, Iso.inv_hom_id_app_assoc,
    idFactors, ExactFunctor.of_fst, Functor.id_obj, Functor.leftUnitor_hom_app, Localization.Lifting.id_iso,
    Functor.rightUnitor_inv_app, Category.comp_id, Functor.map_comp]
  change (derivedInclusion T).map ((𝟭 (category T)).mapDerivedCategoryFactors.hom.app X) ≫
      (inclusion T).mapDerivedCategoryFactors.hom.app X ≫
      DerivedCategory.Q.map (𝟙 (((inclusion T).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)) ≫
      DerivedCategory.Q.map (𝟙 (((inclusion T).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)) ≫
      (inclusion T).mapDerivedCategoryFactors.inv.app X =
    (derivedInclusion T).map ((𝟭 (category T)).mapDerivedCategoryFactors.hom.app X) ≫
      (derivedInclusion T).map (DerivedCategory.Q.map (𝟙 X)) ≫
      (derivedInclusion T).map (𝟙 (DerivedCategory.Q.obj X))
  simp only [Functor.map_id, Category.id_comp, Category.comp_id]
  erw [Category.id_comp, Iso.hom_inv_id_app, Functor.map_id]
  rfl

open ExactFunctor.MapDerivedCategory in
set_option backward.isDefEq.respectTransparency false in
/-- The derived support map for a reflexive containment is the identity. -/
theorem derivedSupportMap_id (T : Set (PrimeSpectrum A))
    (K : DerivedCategory (ModuleCat.{u} A)) :
    derivedSupportMap (Subset.rfl : T ⊆ T) K = 𝟙 _ := by
  let X := (derivedSections T).obj K
  let d := (idFunctorIso (category T)).app X
  have he : (changeSupportAmbientIso (Subset.rfl : T ⊆ T) X).hom =
      (derivedInclusion T).map d.hom := congr_app (changeSupportAmbientIso_id_hom T) X
  have hc : (derivedAdjunction T).homEquiv X K
      ((derivedAdjunction T).counit.app K) = 𝟙 _ := by
    apply (Equiv.apply_eq_iff_eq_symm_apply _).mpr
    exact ((derivedAdjunction T).homEquiv_symm_id K).symm
  dsimp only [derivedSupportMap, derivedHomEquiv]
  erw [he, (derivedAdjunction T).homEquiv_naturality_left, hc, Category.comp_id]
  erw [← he]
  exact (changeSupportAmbientIso (Subset.rfl : T ⊆ T) X).inv_hom_id

-- Compute the ambient comparison on localization objects, then verify its
-- compatibility with successive support inclusions.
open ExactFunctor.MapDerivedCategory in
set_option backward.isDefEq.respectTransparency false in
private theorem changeSupportAmbientIso_hom_Q {T T' : Set (PrimeSpectrum A)} (h : T ⊆ T')
    (Y : CochainComplex (category T) ℤ) :
    (changeSupportAmbientIso h (DerivedCategory.Q.obj Y)).hom =
      (derivedInclusion T').map ((changeSupport h).obj.mapDerivedCategoryFactors.hom.app Y) ≫
        (inclusion T').mapDerivedCategoryFactors.hom.app
          (((changeSupport h).obj.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y) ≫
        (inclusion T).mapDerivedCategoryFactors.inv.app Y := by
  change (compFunctorIso (changeSupport h) (exactInclusion T')).inv.app (DerivedCategory.Q.obj Y) ≫
    (map (changeSupportCompInclusionIso h).hom).app (DerivedCategory.Q.obj Y) = _
  rw [compFunctorIso_inv_app_Q, map_app_Q]
  simp [compFactors, changeSupport, changeSupportCompInclusionIso,
    exactInclusion, Category.assoc]
  change (derivedInclusion T').map ((changeSupport h).obj.mapDerivedCategoryFactors.hom.app Y) ≫
      (inclusion T').mapDerivedCategoryFactors.hom.app
        (((changeSupport h).obj.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y) ≫
      DerivedCategory.Q.map (𝟙 (((inclusion T).mapHomologicalComplex (ComplexShape.up ℤ)).obj Y)) ≫
      DerivedCategory.Q.map (𝟙 (((inclusion T).mapHomologicalComplex (ComplexShape.up ℤ)).obj Y)) ≫
      (inclusion T).mapDerivedCategoryFactors.inv.app Y = _
  erw [Functor.map_id, Category.id_comp]
  erw [Category.id_comp]
  rfl

open ExactFunctor.MapDerivedCategory in
set_option backward.isDefEq.respectTransparency false in
private theorem changeSupportAmbientIso_comp_hom {T T' T'' : Set (PrimeSpectrum A)}
    (h : T ⊆ T') (h' : T' ⊆ T'') (X : DerivedCategory (category T)) :
    (derivedInclusion T'').map
        (compObjIso (changeSupport h) (changeSupport h') X).hom ≫
      (changeSupportAmbientIso h' ((changeSupport h).mapDerivedCategory.obj X)).hom ≫
      (changeSupportAmbientIso h X).hom =
      (changeSupportAmbientIso (h.trans h') X).hom := by
  let e₁ := (compFunctorIso (changeSupport h) (exactInclusion T')).symm ≪≫
    mapIso (changeSupportCompInclusionIso h)
  let e₂ := (compFunctorIso (changeSupport h') (exactInclusion T'')).symm ≪≫
    mapIso (changeSupportCompInclusionIso h')
  let e₃ := (compFunctorIso (changeSupport (h.trans h')) (exactInclusion T'')).symm ≪≫
    mapIso (changeSupportCompInclusionIso (h.trans h'))
  have hh : Functor.whiskerRight (compFunctorIso (changeSupport h) (changeSupport h')).hom
        (derivedInclusion T'') ≫
      Functor.whiskerLeft (changeSupport h).mapDerivedCategory e₂.hom ≫ e₁.hom = e₃.hom := by
    apply Localization.natTrans_ext DerivedCategory.Q
      (HomologicalComplex.quasiIso (category T) (ComplexShape.up ℤ))
    intro Y
    change (derivedInclusion T'').map
        ((compFunctorIso (changeSupport h) (changeSupport h')).hom.app (DerivedCategory.Q.obj Y)) ≫
      e₂.hom.app ((changeSupport h).mapDerivedCategory.obj (DerivedCategory.Q.obj Y)) ≫
      e₁.hom.app (DerivedCategory.Q.obj Y) = e₃.hom.app (DerivedCategory.Q.obj Y)
    erw [compFunctorIso_hom_app_Q]
    simp only [compFactors, Iso.trans_inv, NatTrans.comp_app, Functor.associator_inv_app,
      Functor.associator_hom_app, Functor.isoWhiskerRight_inv, Functor.whiskerRight_app,
      Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app, Iso.symm_inv, Functor.map_comp,
      Category.id_comp, Category.comp_id, Category.assoc]
    have hn := e₂.hom.naturality ((changeSupport h).obj.mapDerivedCategoryFactors.inv.app Y)
    dsimp only [Functor.comp_map] at hn
    erw [← Category.assoc ((derivedInclusion T'').map
      ((changeSupport h').mapDerivedCategory.map ((changeSupport h).obj.mapDerivedCategoryFactors.inv.app Y))),
      hn, Category.assoc]
    change (derivedInclusion T'').map
        (((changeSupport h).comp (changeSupport h')).obj.mapDerivedCategoryFactors.hom.app Y) ≫
      (derivedInclusion T'').map (DerivedCategory.Q.map
        ((Functor.mapHomologicalComplexCompIso (Iso.refl ((changeSupport h).obj ⋙ (changeSupport h').obj))
          (ComplexShape.up ℤ)).inv.app Y)) ≫
      (derivedInclusion T'').map ((changeSupport h').obj.mapDerivedCategoryFactors.inv.app
        (((changeSupport h).obj.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y)) ≫
      (changeSupportAmbientIso h' (DerivedCategory.Q.obj
        (((changeSupport h).obj.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y))).hom ≫
      (derivedInclusion T').map ((changeSupport h).obj.mapDerivedCategoryFactors.inv.app Y) ≫
      (changeSupportAmbientIso h (DerivedCategory.Q.obj Y)).hom =
      (changeSupportAmbientIso (h.trans h') (DerivedCategory.Q.obj Y)).hom
    erw [changeSupportAmbientIso_hom_Q, changeSupportAmbientIso_hom_Q, changeSupportAmbientIso_hom_Q]
    simp only [Category.assoc]
    erw [Iso.map_inv_hom_id_assoc
      ((changeSupport h').obj.mapDerivedCategoryFactors.app
        (((changeSupport h).obj.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y))
      (derivedInclusion T'')]
    erw [Iso.map_inv_hom_id_assoc
      ((changeSupport h).obj.mapDerivedCategoryFactors.app Y) (derivedInclusion T')]
    erw [Iso.inv_hom_id_app_assoc]
    change (derivedInclusion T'').map
        ((changeSupport (h.trans h')).obj.mapDerivedCategoryFactors.hom.app Y) ≫
      (derivedInclusion T'').map (DerivedCategory.Q.map
        (𝟙 (((changeSupport (h.trans h')).obj.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y))) ≫
      (inclusion T'').mapDerivedCategoryFactors.hom.app
        (((changeSupport (h.trans h')).obj.mapHomologicalComplex (ComplexShape.up ℤ)).obj Y) ≫
      (inclusion T).mapDerivedCategoryFactors.inv.app Y = _
    erw [Functor.map_id, Functor.map_id, Category.id_comp]
  exact congr_app hh X

open ExactFunctor.MapDerivedCategory in
set_option backward.isDefEq.respectTransparency false in
/-- Derived support maps compose according to transitivity of support containment. -/
theorem derivedSupportMap_comp {T T' T'' : Set (PrimeSpectrum A)}
    (h : T ⊆ T') (h' : T' ⊆ T'') (K : DerivedCategory (ModuleCat.{u} A)) :
    derivedSupportMap (h.trans h') K =
      derivedSupportMap h K ≫ derivedSupportMap h' K := by
  let X := (derivedSections T).obj K
  let X' := (derivedSections T').obj K
  let d := compObjIso (changeSupport h) (changeSupport h') X
  let e := changeSupportAmbientIso h X
  let e' := changeSupportAmbientIso h' X'
  let e₀ := changeSupportAmbientIso h' ((changeSupport h).mapDerivedCategory.obj X)
  let e'' := changeSupportAmbientIso (h.trans h') X
  let a := derivedHomEquiv T' ((changeSupport h).mapDerivedCategory.obj X) K
    (e.hom ≫ (derivedAdjunction T).counit.app K)
  let b := derivedHomEquiv T'' ((changeSupport h').mapDerivedCategory.obj X') K
    (e'.hom ≫ (derivedAdjunction T').counit.app K)
  have ha : (derivedInclusion T').map a ≫ (derivedAdjunction T').counit.app K =
      e.hom ≫ (derivedAdjunction T).counit.app K := by
    exact ((derivedAdjunction T').homEquiv _ _).symm_apply_apply _
  have hb : (derivedInclusion T'').map b ≫ (derivedAdjunction T'').counit.app K =
      e'.hom ≫ (derivedAdjunction T').counit.app K := by
    exact ((derivedAdjunction T'').homEquiv _ _).symm_apply_apply _
  let E := (compFunctorIso (changeSupport h') (exactInclusion T'')).symm ≪≫
    mapIso (changeSupportCompInclusionIso h')
  have hn := E.hom.naturality a
  have hi := E.inv.naturality a
  dsimp only [Functor.comp_map] at hn hi
  have hd₀ : (derivedInclusion T'').map d.hom ≫ e₀.hom ≫ e.hom = e''.hom :=
    changeSupportAmbientIso_comp_hom h h' X
  have hc : derivedHomEquiv T'' ((changeSupport (h.trans h')).mapDerivedCategory.obj X) K
        (e''.hom ≫ (derivedAdjunction T).counit.app K) =
      d.hom ≫ (changeSupport h').mapDerivedCategory.map a ≫ b := by
    apply ((derivedAdjunction T'').homEquiv_apply_eq _ _).mpr
    rw [Adjunction.homEquiv_symm_apply]
    have hn' : (derivedInclusion T'').map ((changeSupport h').mapDerivedCategory.map a) ≫ e'.hom =
        e₀.hom ≫ (derivedInclusion T').map a := hn
    calc
      e''.hom ≫ (derivedAdjunction T).counit.app K =
          ((derivedInclusion T'').map d.hom ≫ e₀.hom ≫ e.hom) ≫
            (derivedAdjunction T).counit.app K := by rw [hd₀]
      _ = (derivedInclusion T'').map d.hom ≫ e₀.hom ≫
          (derivedInclusion T').map a ≫ (derivedAdjunction T').counit.app K := by
        simp only [Category.assoc, ha]
      _ = (derivedInclusion T'').map d.hom ≫
          (derivedInclusion T'').map ((changeSupport h').mapDerivedCategory.map a) ≫
          e'.hom ≫ (derivedAdjunction T').counit.app K := by
        rw [← Category.assoc _ e'.hom, hn']
        simp only [Category.assoc]
      _ = (derivedInclusion T'').map
          (d.hom ≫ (changeSupport h').mapDerivedCategory.map a ≫ b) ≫
          (derivedAdjunction T'').counit.app K := by
        simp only [Functor.map_comp, Category.assoc, hb]
  have hd : e''.inv ≫ (derivedInclusion T'').map d.hom = e.inv ≫ e₀.inv := by
    apply (cancel_mono (e₀.hom ≫ e.hom)).mp
    simp only [Category.assoc]
    rw [hd₀, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  change e''.inv ≫ (derivedInclusion T'').map
      (derivedHomEquiv T'' ((changeSupport (h.trans h')).mapDerivedCategory.obj X) K
        (e''.hom ≫ (derivedAdjunction T).counit.app K)) =
    (e.inv ≫ (derivedInclusion T').map a) ≫ (e'.inv ≫ (derivedInclusion T'').map b)
  rw [hc, Functor.map_comp, Functor.map_comp]
  rw [← Category.assoc, hd]
  simp only [Category.assoc]
  have hi' : e₀.inv ≫ (derivedInclusion T'').map ((changeSupport h').mapDerivedCategory.map a) =
      (derivedInclusion T').map a ≫ e'.inv := hi.symm
  rw [← Category.assoc e₀.inv, hi', Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical derived support map is natural in the ambient derived object. -/
theorem ClosedSupportComparison.derivedSupportMap_naturality {T T' : Set (PrimeSpectrum A)} (h : T ⊆ T')
    {K L : DerivedCategory (ModuleCat.{u} A)} (g : K ⟶ L) :
    (derivedInclusion T).map ((derivedSections T).map g) ≫ derivedSupportMap h L =
      derivedSupportMap h K ≫ (derivedInclusion T').map ((derivedSections T').map g) := by
  let X := (derivedSections T).obj K
  let Y := (derivedSections T).obj L
  let a := derivedHomEquiv T' ((changeSupport h).mapDerivedCategory.obj X) K
    ((changeSupportAmbientIso h X).hom ≫ (derivedAdjunction T).counit.app K)
  let b := derivedHomEquiv T' ((changeSupport h).mapDerivedCategory.obj Y) L
    ((changeSupportAmbientIso h Y).hom ≫ (derivedAdjunction T).counit.app L)
  let e := (ExactFunctor.MapDerivedCategory.compFunctorIso (changeSupport h) (exactInclusion T')).symm ≪≫
    ExactFunctor.MapDerivedCategory.mapIso (changeSupportCompInclusionIso h)
  have hn : (derivedInclusion T').map
      ((changeSupport h).mapDerivedCategory.map ((derivedSections T).map g)) ≫
        (changeSupportAmbientIso h Y).hom =
      (changeSupportAmbientIso h X).hom ≫ (derivedInclusion T).map ((derivedSections T).map g) :=
    e.hom.naturality ((derivedSections T).map g)
  have hi : (derivedInclusion T).map ((derivedSections T).map g) ≫
      (changeSupportAmbientIso h Y).inv =
    (changeSupportAmbientIso h X).inv ≫ (derivedInclusion T').map
      ((changeSupport h).mapDerivedCategory.map ((derivedSections T).map g)) :=
    e.inv.naturality ((derivedSections T).map g)
  have hab : (changeSupport h).mapDerivedCategory.map ((derivedSections T).map g) ≫ b =
      a ≫ (derivedSections T').map g := by
    apply ((derivedAdjunction T').homEquiv _ _).symm.injective
    simp only [Adjunction.homEquiv_symm_apply, Functor.map_comp, Category.assoc]
    erw [show (derivedInclusion T').map b ≫ (derivedAdjunction T').counit.app L =
      (changeSupportAmbientIso h Y).hom ≫ (derivedAdjunction T).counit.app L from
      ((derivedAdjunction T').homEquiv _ _).symm_apply_apply _]
    erw [← Category.assoc _ (changeSupportAmbientIso h Y).hom, hn, Category.assoc,
      (derivedAdjunction T).counit.naturality]
    erw [(derivedAdjunction T').counit.naturality,
      ← Category.assoc ((derivedInclusion T').map a)]
    erw [show (derivedInclusion T').map a ≫ (derivedAdjunction T').counit.app K =
      (changeSupportAmbientIso h X).hom ≫ (derivedAdjunction T).counit.app K from
      ((derivedAdjunction T').homEquiv _ _).symm_apply_apply _]
    simp only [Category.assoc]
  change (derivedInclusion T).map ((derivedSections T).map g) ≫
      (changeSupportAmbientIso h Y).inv ≫ (derivedInclusion T').map b =
    ((changeSupportAmbientIso h X).inv ≫ (derivedInclusion T').map a) ≫
      (derivedInclusion T').map ((derivedSections T').map g)
  erw [← Category.assoc, hi, Category.assoc, ← Functor.map_comp, hab,
    Functor.map_comp, Category.assoc]
  simp only [changeSupportAmbientIso, Iso.trans_inv, Category.assoc]

/-- Cohomology in degree `i` of the established derived-sections object with support in `T`. -/
noncomputable abbrev cohomology (T : Set (PrimeSpectrum A))
    (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) : ModuleCat.{u} A :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj
    ((derivedInclusion T).obj ((derivedSections T).obj K))

/-- Changing between equal supports acts on cohomology by equality transport. -/
theorem cohomology_supportMap_of_eq {T T' : Set (PrimeSpectrum A)}
    (h : T ⊆ T') (e : T = T') (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map
        (derivedSupportMap h K) =
      eqToHom (congrArg (fun S => cohomology S K i) e) := by
  subst T'
  rw [derivedSupportMap_id, Functor.map_id]
  rfl

/-- Supported cohomology is homology after `derivedSections`, followed by the supported-category
inclusion. -/
theorem cohomology_def (T : Set (PrimeSpectrum A))
    (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :
    cohomology T K i =
      (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj
        ((derivedInclusion T).obj ((derivedSections T).obj K)) := rfl

/-- The cohomology map associated to an inclusion of two closed supports. -/
noncomputable def closedMap {T : Set (PrimeSpectrum A)}
    (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) {Z W : ClosedSubsets T} (f : Z ⟶ W) :
    cohomology (Z.obj : Set (PrimeSpectrum A)) K i ⟶
      cohomology (W.obj : Set (PrimeSpectrum A)) K i :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map
    (derivedSupportMap (leOfHom f.hom) K)

/-- The closed-support cohomology map preserves identities. -/
theorem closedMap_id {T : Set (PrimeSpectrum A)}
    (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) (Z : ClosedSubsets T) :
    closedMap K i (𝟙 Z) = 𝟙 _ := by
  change (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map
    (derivedSupportMap (Subset.rfl : (Z.obj : Set (PrimeSpectrum A)) ⊆ _) K) = _
  rw [derivedSupportMap_id, Functor.map_id]

/-- The closed-support cohomology map preserves composition. -/
theorem closedMap_comp {T : Set (PrimeSpectrum A)}
    (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) {Z W V : ClosedSubsets T}
    (f : Z ⟶ W) (g : W ⟶ V) :
    closedMap K i (f ≫ g) = closedMap K i f ≫ closedMap K i g := by
  change (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map
    (derivedSupportMap ((leOfHom f.hom).trans (leOfHom g.hom)) K) = _
  rw [derivedSupportMap_comp, Functor.map_comp]
  rfl

/-- The diagram of cohomology objects indexed by closed subsets of `T`. -/
noncomputable def closedDiagram (T : Set (PrimeSpectrum A))
    (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) : ClosedSubsets T ⥤ ModuleCat.{u} A where
  obj Z := cohomology (Z.obj : Set (PrimeSpectrum A)) K i
  map f := closedMap K i f
  map_id Z := closedMap_id K i Z
  map_comp f g := closedMap_comp K i f g

/-- The closed-support diagram has the expected value at each closed subset. -/
theorem closedDiagram_obj (T : Set (PrimeSpectrum A))
    (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) (Z : ClosedSubsets T) :
    (closedDiagram T K i).obj Z = cohomology (Z.obj : Set (PrimeSpectrum A)) K i := rfl

/-- The closed-support diagram acts through the canonical derived support map. -/
theorem closedDiagram_map {T : Set (PrimeSpectrum A)}
    (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) {Z W : ClosedSubsets T} (f : Z ⟶ W) :
    (closedDiagram T K i).map f = closedMap K i f := rfl

/-- The map from a closed-support cohomology stage to cohomology supported on `T`. -/
noncomputable def stageMap (T : Set (PrimeSpectrum A))
    (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) (Z : ClosedSubsets T) :
    (closedDiagram T K i).obj Z ⟶ cohomology T K i :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map
    (derivedSupportMap Z.property K)

/-- The closed-stage maps form a cocone over the closed-support diagram. -/
theorem stageMap_naturality (T : Set (PrimeSpectrum A))
    (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ)
    {Z W : ClosedSubsets T} (f : Z ⟶ W) :
    (closedDiagram T K i).map f ≫ stageMap T K i W =
      stageMap T K i Z ≫ 𝟙 (cohomology T K i) := by
  change (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map
      (derivedSupportMap (leOfHom f.hom) K) ≫
    (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map
      (derivedSupportMap W.property K) = _
  rw [← Functor.map_comp, ← derivedSupportMap_comp, Category.comp_id]
  rfl

/-- The canonical cocone from closed-support stages to support on `T`. -/
noncomputable def cocone (T : Set (PrimeSpectrum A))
    (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) : Cocone (closedDiagram T K i) :=
  Cocone.mk (cohomology T K i)
    { app := stageMap T K i
      naturality := fun {_ _} f ↦ stageMap_naturality T K i f }

/-- A leg of the canonical cocone is the corresponding closed-stage map. -/
theorem cocone_ι_app (T : Set (PrimeSpectrum A))
    (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) (Z : ClosedSubsets T) :
    (cocone T K i).ι.app Z = stageMap T K i Z := rfl

/-- The canonical map from the colimit of closed-support cohomology to support on `T`. -/
noncomputable def comparison (T : Set (PrimeSpectrum A))
    (hT : StableUnderSpecialization T) (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :
    colimit (closedDiagram T K i) ⟶ cohomology T K i :=
  colimit.desc (closedDiagram T K i) (cocone T K i)

/-- The comparison map restricts to the canonical map on every closed stage. -/
theorem ι_comp_comparison (T : Set (PrimeSpectrum A))
    (hT : StableUnderSpecialization T) (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ)
    (Z : ClosedSubsets T) :
    colimit.ι (closedDiagram T K i) Z ≫ comparison T hT K i = stageMap T K i Z := by
  exact colimit.ι_desc (cocone T K i) Z

/- The proof of Stacks 0EF1 uses one K-injective representative for all supports.
The maps below compare its actual supported subcomplexes with the established derived
support maps; exactness of filtered colimits then supplies the cohomology comparison. -/
namespace ClosedSupportComparison

variable {A : Type u} [CommRing A]
set_option backward.isDefEq.respectTransparency false

/-- The degreewise subcomplex of sections supported on `T`. -/
def sectionsComplex (T : Set (PrimeSpectrum A)) (J : CochainComplex (ModuleCat.{u} A) ℤ) :
    CochainComplex (ModuleCat.{u} A) ℤ :=
  ((inclusion T).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (((coreflector T).mapHomologicalComplex (ComplexShape.up ℤ)).obj J)

/-- Inclusion of supported subcomplexes, with the larger support as codomain category. -/
def supportedComplexMap {T T' : Set (PrimeSpectrum A)} (h : T ⊆ T')
    (J : CochainComplex (ModuleCat.{u} A) ℤ) :
    ((changeSupport h).obj.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((coreflector T).mapHomologicalComplex (ComplexShape.up ℤ)).obj J) ⟶
      ((coreflector T').mapHomologicalComplex (ComplexShape.up ℤ)).obj J where
  f n := ObjectProperty.homMk (ModuleCat.ofHom
    (Submodule.inclusion (show Module.sectionsWithSupport T (J.X n) ≤
        Module.sectionsWithSupport T' (J.X n) from fun _ hx ↦ hx.trans h)))
  comm' n m hnm := by
    apply ObjectProperty.hom_ext
    ext x
    rfl

/-- The ambient cochain map induced by inclusion of supports. -/
def sectionsComplexMap {T T' : Set (PrimeSpectrum A)} (h : T ⊆ T')
    (J : CochainComplex (ModuleCat.{u} A) ℤ) : sectionsComplex T J ⟶ sectionsComplex T' J :=
  ((inclusion T').mapHomologicalComplex (ComplexShape.up ℤ)).map (supportedComplexMap h J)

/-- The diagram of actual closed-supported subcomplexes of a fixed complex. -/
def diagram (T : Set (PrimeSpectrum A)) (J : CochainComplex (ModuleCat.{u} A) ℤ) :
    ClosedSubsets T ⥤ CochainComplex (ModuleCat.{u} A) ℤ where
  obj Z := sectionsComplex (Z.obj : Set (PrimeSpectrum A)) J
  map f := sectionsComplexMap (leOfHom f.hom) J
  map_id Z := by ext n x; rfl
  map_comp f g := by ext n x; rfl

/-- The inclusions of closed-supported subcomplexes into the `T`-supported subcomplex. -/
def sectionsCocone (T : Set (PrimeSpectrum A))
    (J : CochainComplex (ModuleCat.{u} A) ℤ) : Cocone (diagram T J) where
  pt := sectionsComplex T J
  ι :=
    { app := fun Z ↦ sectionsComplexMap Z.property J
      naturality := by intros; ext n x; rfl }

/-- Every supported element occurs at the closed stage given by its element support. -/
def sectionsCoconeIsColimit (T : Set (PrimeSpectrum A))
    (J : CochainComplex (ModuleCat.{u} A) ℤ) : IsColimit (sectionsCocone T J) := by
  apply HomologicalComplex.isColimitOfEval
  intro n
  apply isColimitOfReflects (forget (ModuleCat.{u} A))
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    change Module.sectionsWithSupport T (J.X n) at x
    let Z : ClosedSubsets T := ⟨⟨Module.elementSupport A (x : J.X n),
      PrimeSpectrum.isClosed_zeroLocus _⟩, x.property⟩
    refine ⟨Z, ⟨x, Set.Subset.rfl⟩, ?_⟩
    rfl
  · intro Z x y hxy
    refine ⟨Z, 𝟙 Z, ?_⟩
    change x = y
    apply Subtype.ext
    exact congrArg (fun z : Module.sectionsWithSupport T (J.X n) ↦ (z : J.X n)) hxy

/-- The derived counit recovers the degreewise inclusion of supported sections. -/
theorem counit_fac (T : Set (PrimeSpectrum A))
    (J : CochainComplex (ModuleCat.{u} A) ℤ) :
    (derivedInclusion T).map ((Functor.RightDerived.KInjective.unit (coreflector T)).app J) ≫
        (derivedAdjunction T).counit.app (DerivedCategory.Q.obj J) =
      (inclusion T).mapDerivedCategoryFactors.hom.app
          (((coreflector T).mapHomologicalComplex (ComplexShape.up ℤ)).obj J) ≫
        DerivedCategory.Q.map
          ((Adjunction.mapHomologicalComplexAdjunction (adjunction T)
            (ComplexShape.up ℤ)).counit.app J) := by
  exact (Adjunction.mapHomologicalComplexAdjunction (adjunction T) (ComplexShape.up ℤ)).derivedε_fac_app
    (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ))
    (Adjunction.Derived.KInjective.leftFactor (exactInclusion T))
    (Adjunction.Derived.KInjective.rightUnit (coreflector T)) J

/-- The cochain unit, followed by exact inclusion into the ambient derived category. -/
def toDerived (T : Set (PrimeSpectrum A))
    (J : CochainComplex (ModuleCat.{u} A) ℤ) :
    DerivedCategory.Q.obj (sectionsComplex T J) ⟶
      (derivedInclusion T).obj ((derivedSections T).obj (DerivedCategory.Q.obj J)) :=
  (inclusion T).mapDerivedCategoryFactors.inv.app
      (((coreflector T).mapHomologicalComplex (ComplexShape.up ℤ)).obj J) ≫
    (derivedInclusion T).map ((Functor.RightDerived.KInjective.unit (coreflector T)).app J)

/-- A K-injective input computes the total derived supported sections. -/
instance toDerived_isIso (T : Set (PrimeSpectrum A))
    (J : CochainComplex (ModuleCat.{u} A) ℤ) [J.IsKInjective] : IsIso (toDerived T J) := by
  letI := Functor.RightDerived.Homotopy.cochainUnit_isIso (coreflector T) J
  dsimp only [toDerived]
  infer_instance

/-- The cochain unit respects the adjunction mate defining the derived support map. -/
theorem supported_unit_naturality {T T' : Set (PrimeSpectrum A)} (h : T ⊆ T')
    (J : CochainComplex (ModuleCat.{u} A) ℤ) :
    (changeSupport h).mapDerivedCategory.map
        ((Functor.RightDerived.KInjective.unit (coreflector T)).app J) ≫
      derivedHomEquiv T'
        ((changeSupport h).mapDerivedCategory.obj ((derivedSections T).obj (DerivedCategory.Q.obj J)))
        (DerivedCategory.Q.obj J)
        ((changeSupportAmbientIso h ((derivedSections T).obj (DerivedCategory.Q.obj J))).hom ≫
          (derivedAdjunction T).counit.app (DerivedCategory.Q.obj J)) =
      (changeSupport h).obj.mapDerivedCategoryFactors.hom.app
          (((coreflector T).mapHomologicalComplex (ComplexShape.up ℤ)).obj J) ≫
        DerivedCategory.Q.map (supportedComplexMap h J) ≫
          (Functor.RightDerived.KInjective.unit (coreflector T')).app J := by
  let C := ((coreflector T).mapHomologicalComplex (ComplexShape.up ℤ)).obj J
  let C' := ((coreflector T').mapHomologicalComplex (ComplexShape.up ℤ)).obj J
  let u := (Functor.RightDerived.KInjective.unit (coreflector T)).app J
  let u' := (Functor.RightDerived.KInjective.unit (coreflector T')).app J
  let e := (ExactFunctor.MapDerivedCategory.compFunctorIso (changeSupport h) (exactInclusion T')).symm ≪≫
    ExactFunctor.MapDerivedCategory.mapIso (changeSupportCompInclusionIso h)
  have hn : (derivedInclusion T').map ((changeSupport h).mapDerivedCategory.map u) ≫
      (changeSupportAmbientIso h ((derivedSections T).obj (DerivedCategory.Q.obj J))).hom =
    (changeSupportAmbientIso h (DerivedCategory.Q.obj C)).hom ≫ (derivedInclusion T).map u :=
    e.hom.naturality u
  have hε : sectionsComplexMap h J ≫
      (Adjunction.mapHomologicalComplexAdjunction (adjunction T') (ComplexShape.up ℤ)).counit.app J =
      (Adjunction.mapHomologicalComplexAdjunction (adjunction T) (ComplexShape.up ℤ)).counit.app J := by
    ext n x
    rfl
  apply ((derivedAdjunction T').homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_symm_apply, Functor.map_comp, Category.assoc]
  erw [show (derivedInclusion T').map
      (derivedHomEquiv T' _ _ ((changeSupportAmbientIso h _).hom ≫
        (derivedAdjunction T).counit.app (DerivedCategory.Q.obj J))) ≫
        (derivedAdjunction T').counit.app (DerivedCategory.Q.obj J) =
      (changeSupportAmbientIso h _).hom ≫
        (derivedAdjunction T).counit.app (DerivedCategory.Q.obj J) from
      ((derivedAdjunction T').homEquiv _ _).symm_apply_apply _]
  erw [← Category.assoc _ (changeSupportAmbientIso h _).hom, hn, Category.assoc,
    counit_fac, counit_fac]
  erw [changeSupportAmbientIso_hom_Q]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id_app_assoc]
  erw [← Category.assoc ((derivedInclusion T').map (DerivedCategory.Q.map (supportedComplexMap h J))),
    (inclusion T').mapDerivedCategoryFactors.hom.naturality]
  simp only [Functor.comp_map, Category.assoc, ← Functor.map_comp]
  erw [hε]

/-- The cochain comparison intertwines the actual inclusions and derived support maps. -/
theorem toDerived_naturality {T T' : Set (PrimeSpectrum A)} (h : T ⊆ T')
    (J : CochainComplex (ModuleCat.{u} A) ℤ) :
    toDerived T J ≫ derivedSupportMap h (DerivedCategory.Q.obj J) =
      DerivedCategory.Q.map (sectionsComplexMap h J) ≫ toDerived T' J := by
  let C := ((coreflector T).mapHomologicalComplex (ComplexShape.up ℤ)).obj J
  let u := (Functor.RightDerived.KInjective.unit (coreflector T)).app J
  let e := (ExactFunctor.MapDerivedCategory.compFunctorIso (changeSupport h) (exactInclusion T')).symm ≪≫
    ExactFunctor.MapDerivedCategory.mapIso (changeSupportCompInclusionIso h)
  have hn : (derivedInclusion T).map u ≫
      (changeSupportAmbientIso h ((derivedSections T).obj (DerivedCategory.Q.obj J))).inv =
    (changeSupportAmbientIso h (DerivedCategory.Q.obj C)).inv ≫
      (derivedInclusion T').map ((changeSupport h).mapDerivedCategory.map u) :=
    e.inv.naturality u
  dsimp only [toDerived, derivedSupportMap]
  simp only [Category.assoc]
  erw [← Category.assoc ((derivedInclusion T).map u), hn]
  simp only [Category.assoc, ← Functor.map_comp]
  erw [supported_unit_naturality]
  simp only [Functor.map_comp]
  have he :
      (inclusion T).mapDerivedCategoryFactors.inv.app C ≫
        (changeSupportAmbientIso h (DerivedCategory.Q.obj C)).inv ≫
        (derivedInclusion T').map ((changeSupport h).obj.mapDerivedCategoryFactors.hom.app C) =
      (inclusion T').mapDerivedCategoryFactors.inv.app
        (((changeSupport h).obj.mapHomologicalComplex (ComplexShape.up ℤ)).obj C) := by
    apply (cancel_mono
      ((inclusion T').mapDerivedCategoryFactors.hom.app
        (((changeSupport h).obj.mapHomologicalComplex (ComplexShape.up ℤ)).obj C))).mp
    simp only [Category.assoc, Iso.inv_hom_id_app]
    apply (cancel_mono ((inclusion T).mapDerivedCategoryFactors.inv.app C)).mp
    simp only [Category.assoc]
    erw [← changeSupportAmbientIso_hom_Q, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  erw [reassoc_of% he]
  erw [← (inclusion T').mapDerivedCategoryFactors.inv.naturality_assoc]
  rfl

/-- Compute supported cohomology using one common K-injective complex. -/
def cohomologyIso (T : Set (PrimeSpectrum A))
    (J : CochainComplex (ModuleCat.{u} A) ℤ) [J.IsKInjective] (i : ℤ) :
    (sectionsComplex T J).homology i ≅ cohomology T (DerivedCategory.Q.obj J) i :=
  ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) i).app
      (sectionsComplex T J)).symm ≪≫
    (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).mapIso (asIso (toDerived T J))

/-- The cohomology computation respects support inclusions. -/
theorem cohomologyIso_naturality {T T' : Set (PrimeSpectrum A)} (h : T ⊆ T')
    (J : CochainComplex (ModuleCat.{u} A) ℤ) [J.IsKInjective] (i : ℤ) :
    HomologicalComplex.homologyMap (sectionsComplexMap h J) i ≫
        (cohomologyIso T' J i).hom =
      (cohomologyIso T J i).hom ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map
          (derivedSupportMap h (DerivedCategory.Q.obj J)) := by
  simp only [cohomologyIso, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom, asIso_hom]
  erw [← Category.assoc,
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) i).inv.naturality]
  simp only [Functor.comp_map, Category.assoc]
  erw [← Functor.map_comp, ← toDerived_naturality, Functor.map_comp]

/-- Compute the entire closed-support cohomology diagram using the same K-injective. -/
def diagramIso (T : Set (PrimeSpectrum A))
    (J : CochainComplex (ModuleCat.{u} A) ℤ) [J.IsKInjective] (i : ℤ) :
    diagram T J ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (ComplexShape.up ℤ) i ≅
      closedDiagram T (DerivedCategory.Q.obj J) i :=
  NatIso.ofComponents (fun Z ↦ cohomologyIso (Z.obj : Set (PrimeSpectrum A)) J i)
    (fun f ↦ cohomologyIso_naturality (leOfHom f.hom) J i)

/-- Filtered colimits are exact, so the computed cohomology cocone is colimiting. -/
def coconeIsColimit_kInjective (T : Set (PrimeSpectrum A))
    (J : CochainComplex (ModuleCat.{u} A) ℤ) [J.IsKInjective] (i : ℤ) :
    IsColimit (cocone T (DerivedCategory.Q.obj J) i) := by
  apply (IsColimit.precomposeHomEquiv (diagramIso T J i) _).toFun
  refine IsColimit.ofIsoColimit
    (isColimitOfPreserves
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (ComplexShape.up ℤ) i)
      (sectionsCoconeIsColimit T J)) ?_
  refine Cocone.ext (cohomologyIso T J i) ?_
  intro Z
  exact cohomologyIso_naturality Z.property J i

/-- Supported cohomology as a functor of the ambient derived object. -/
abbrev cohomologyFunctor (T : Set (PrimeSpectrum A)) (i : ℤ) :
    DerivedCategory (ModuleCat.{u} A) ⥤ ModuleCat.{u} A :=
  derivedSections T ⋙ derivedInclusion T ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} A) i

/-- Naturality of support enlargement after taking cohomology. -/
theorem cohomology_naturality {T T' : Set (PrimeSpectrum A)} (h : T ⊆ T')
    {K L : DerivedCategory (ModuleCat.{u} A)} (g : K ⟶ L) (i : ℤ) :
    (cohomologyFunctor T i).map g ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map (derivedSupportMap h L) =
      (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map (derivedSupportMap h K) ≫
        (cohomologyFunctor T' i).map g := by
  simpa only [cohomologyFunctor, Functor.comp_map, Functor.map_comp] using
    congrArg ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map)
      (derivedSupportMap_naturality h g)

/-- An isomorphism of ambient derived objects transports the closed-support diagram. -/
def diagramIsoOfIso (T : Set (PrimeSpectrum A))
    {K L : DerivedCategory (ModuleCat.{u} A)} (e : K ≅ L) (i : ℤ) :
    closedDiagram T K i ≅ closedDiagram T L i :=
  NatIso.ofComponents (fun Z ↦ (cohomologyFunctor (Z.obj : Set (PrimeSpectrum A)) i).mapIso e)
    (fun f ↦ (cohomology_naturality (leOfHom f.hom) e.hom i).symm)

/-- The canonical closed-support cohomology cocone is colimiting on every derived object. -/
theorem coconeIsColimit (T : Set (PrimeSpectrum A))
    (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) : Nonempty (IsColimit (cocone T K i)) := by
  let X := (DerivedCategory.Q (C := ModuleCat.{u} A)).objPreimage K
  let J := (CochainComplex.KInjectiveResolution.Construction.replacement (ModuleCat.{u} A)).obj X
  letI : J.IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective (ModuleCat.{u} A) X
  let e : DerivedCategory.Q.obj J ≅ K :=
    (Functor.KInjectiveModel.inputAugmentationIso X).symm ≪≫
      (DerivedCategory.Q (C := ModuleCat.{u} A)).objObjPreimageIso K
  refine ⟨?_⟩
  apply (IsColimit.precomposeHomEquiv (diagramIsoOfIso T e i) _).toFun
  refine IsColimit.ofIsoColimit (coconeIsColimit_kInjective T J i) ?_
  refine Cocone.ext ((cohomologyFunctor T i).mapIso e) ?_
  intro Z
  exact (cohomology_naturality Z.property e.hom i).symm

end ClosedSupportComparison

/-- For a Noetherian ring and specialization-stable support, the closed-support comparison is an isomorphism. -/
theorem comparisonIsIso {A : Type u} [CommRing A] [IsNoetherianRing A]
    (T : Set (PrimeSpectrum A)) (hT : StableUnderSpecialization T)
    (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :
    IsIso (comparison T hT K i) := by
  exact (colimit.isColimit (closedDiagram T K i)).nonempty_isColimit_iff_isIso_desc.mp
    (ClosedSupportComparison.coconeIsColimit T K i)

end CategoryTheory.ModuleCat.SupportedOn
