module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.DerivedPageNaturality
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Pages
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

/-!
# Naturality of derived Cartan--Eilenberg pages

The initial-page comparisons with right-derived functors are natural in maps of
Cartan--Eilenberg resolutions.  Consequently, maps with the same bundled source map induce the
same morphisms on the derived pages, so downstream constructions do not depend on a chosen lift.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CochainComplex.CartanEilenbergResolution.Map

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasInjectiveResolutions A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable {K L : CochainComplex.Plus A}
variable {I : CartanEilenbergResolution K} {J : CartanEilenbergResolution L}

omit [HasInjectiveResolutions A] in
set_option backward.isDefEq.respectTransparency false in
/-- Restrict a specified augmentation-compatible integer-indexed map to the native resolutions.
No comparison map is chosen. -/
private noncomputable def resolutionHomOfAugmentation
    {X Y : A} (R : CategoryTheory.InjectiveResolution X)
    (S : CategoryTheory.InjectiveResolution Y) (a : X ⟶ Y)
    (c : R.cochainComplex ⟶ S.cochainComplex)
    (hc : R.ι' ≫ c = (CochainComplex.singleFunctor A 0).map a ≫ S.ι') :
    InjectiveResolution.Hom R S a :=
  { hom := (InjectiveResolution.Restriction.iso R).inv ≫
      HomologicalComplex.restrictionMap c embeddingUpNat ≫
        (InjectiveResolution.Restriction.iso S).hom
    ι_f_zero_comp_hom_f_zero := by
      have h₀ := congrArg (fun φ => φ.f 0 ≫
        (S.cochainComplexXIso 0 0 rfl).hom) hc
      simpa [InjectiveResolution.ι'_f_zero, InjectiveResolution.Restriction.iso,
        InjectiveResolution.Restriction.componentIso, HomologicalComplex.restrictionXIso,
        embeddingUpNat, Embedding.mk', HomologicalComplex.restriction,
        CochainComplex.singleFunctor, CochainComplex.singleFunctors,
        CochainComplex.single₀, HomologicalComplex.single, HomologicalComplex.singleObjXSelf,
        HomologicalComplex.singleObjXIsoOfEq, Category.assoc] using h₀ }

omit [HasInjectiveResolutions A] in
set_option backward.isDefEq.respectTransparency false in
private theorem resolutionHomOfAugmentation_hom'
    {X Y : A} (R : CategoryTheory.InjectiveResolution X)
    (S : CategoryTheory.InjectiveResolution Y) (a : X ⟶ Y)
    (c : R.cochainComplex ⟶ S.cochainComplex)
    (hc : R.ι' ≫ c = (CochainComplex.singleFunctor A 0).map a ≫ S.ι') :
    (resolutionHomOfAugmentation R S a c hc).hom' = c := by
  ext n
  by_cases hn : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [InjectiveResolution.Hom.hom'_f _ _ m rfl]
    simp [resolutionHomOfAugmentation, InjectiveResolution.Restriction.iso,
      InjectiveResolution.Restriction.componentIso, HomologicalComplex.restrictionXIso,
      embeddingUpNat, Embedding.mk', HomologicalComplex.restriction, Category.assoc]
  · exact (R.cochainComplex.isZero_of_isStrictlyGE 0 n (by omega)).eq_of_src _ _

/-- An augmentation-compatible map of specified resolutions computes the right-derived map. -/
private theorem homologyIso_naturality_of_augmentation
    {X Y : A} (R : CategoryTheory.InjectiveResolution X)
    (S : CategoryTheory.InjectiveResolution Y) (a : X ⟶ Y)
    (c : R.cochainComplex ⟶ S.cochainComplex)
    (hc : R.ι' ≫ c = (CochainComplex.singleFunctor A 0).map a ≫ S.ι')
    (F : A ⥤ B) [F.Additive] (q : ℕ) :
    HomologicalComplex.homologyMap ((F.mapHomologicalComplex (up ℤ)).map c)
        (Int.ofNat q) ≫ (InjectiveResolution.RightDerived.homologyIso S F q).hom =
      (InjectiveResolution.RightDerived.homologyIso R F q).hom ≫
        (F.rightDerived q).map a := by
  rw [← resolutionHomOfAugmentation_hom' R S a c hc]
  exact InjectiveResolution.RightDerived.homologyIso_hom_naturality R F
    (resolutionHomOfAugmentation R S a c hc) q

omit [HasInjectiveResolutions A] in
/-- Lift independence uses only the two specified resolutions, rather than a global choice of
injective resolutions. -/
private theorem homologyMap_eq_of_resolution_augmentation
    {X Y : A} (R : CategoryTheory.InjectiveResolution X)
    (S : CategoryTheory.InjectiveResolution Y)
    {U V : CochainComplex A ℤ} (eR : R.cochainComplex ≅ U)
    (eS : S.cochainComplex ≅ V) (a : X ⟶ Y) (c d : U ⟶ V)
    (hc : (R.ι' ≫ eR.hom) ≫ c =
      (CochainComplex.singleFunctor A 0).map a ≫ (S.ι' ≫ eS.hom))
    (hd : (R.ι' ≫ eR.hom) ≫ d =
      (CochainComplex.singleFunctor A 0).map a ≫ (S.ι' ≫ eS.hom))
    (F : A ⥤ B) [F.Additive] (n : ℤ) :
    HomologicalComplex.homologyMap ((F.mapHomologicalComplex (up ℤ)).map c) n =
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex (up ℤ)).map d) n := by
  have hc' : R.ι' ≫ (eR.hom ≫ c ≫ eS.inv) =
      (CochainComplex.singleFunctor A 0).map a ≫ S.ι' := by
    simpa [Category.assoc] using congrArg (fun φ => φ ≫ eS.inv) hc
  have hd' : R.ι' ≫ (eR.hom ≫ d ≫ eS.inv) =
      (CochainComplex.singleFunctor A 0).map a ≫ S.ι' := by
    simpa [Category.assoc] using congrArg (fun φ => φ ≫ eS.inv) hd
  let g := resolutionHomOfAugmentation R S a (eR.hom ≫ c ≫ eS.inv) hc'
  let h := resolutionHomOfAugmentation R S a (eR.hom ≫ d ≫ eS.inv) hd'
  have hhom : Homotopy (eR.hom ≫ c ≫ eS.inv) (eR.hom ≫ d ≫ eS.inv) := by
    rw [← resolutionHomOfAugmentation_hom' R S a _ hc',
      ← resolutionHomOfAugmentation_hom' R S a _ hd']
    exact (CategoryTheory.InjectiveResolution.descHomotopy a g.hom h.hom
      g.ι_comp_hom h.ι_comp_hom).extend embeddingUpNat
  have hcd : Homotopy c d := by
    simpa [Category.assoc] using (hhom.compLeft eR.inv).compRight eS.hom
  exact (F.mapHomotopy hcd).homologyMap_eq n

omit [HasInjectiveResolutions A] in
set_option backward.isDefEq.respectTransparency false in
private theorem column_augmentation_naturality (f : Map I J) (p : ℤ) :
    Column.Augmentation.map I p ≫ column f p =
      (CochainComplex.singleFunctor A 0).map (f.base.hom.f p) ≫
        Column.Augmentation.map J p := by
  apply HomologicalComplex.from_single_hom_ext
  change ((I.columnResolution p).ι' ≫ (I.columnIso p).hom).f 0 ≫
      (f.hom.f p).f 0 =
    ((CochainComplex.singleFunctor A 0).map (f.base.hom.f p)).f 0 ≫
      ((J.columnResolution p).ι' ≫ (J.columnIso p).hom).f 0
  rw [I.columnAugmentation_f_zero, J.columnAugmentation_f_zero]
  simpa [CochainComplex.singleFunctor, CochainComplex.singleFunctors,
    HomologicalComplex.single, HomologicalComplex.singleObjXSelf,
    HomologicalComplex.singleObjXIsoOfEq, bicomplex, HomologicalComplex₂.flip] using
    congrArg (fun φ => φ.f p) f.augmentation_naturality

namespace First.Derived

set_option backward.isDefEq.respectTransparency false in
/-- The first page-one comparison with right-derived functors is natural in maps of
Cartan--Eilenberg resolutions. -/
@[stacks 015J "naturality of the first Cartan-Eilenberg derived page", reassoc]
theorem pageOneIso_naturality
    (f : Map I J) (F : A ⥤ B) [F.Additive] (p : ℤ) (q : ℕ) :
    (First.pageOne f F (Int.ofNat q)).f p ≫
        (CartanEilenbergResolution.First.PageOne.rightDerivedIso J F p q).hom =
      (CartanEilenbergResolution.First.PageOne.rightDerivedIso I F p q).hom ≫
        (F.rightDerived q).map (f.base.hom.f p) := by
  let c := (Column.resolutionIso I p).hom ≫ column f p ≫
    (Column.resolutionIso J p).inv
  have hc : (I.columnResolution p).ι' ≫ c =
      (CochainComplex.singleFunctor A 0).map (f.base.hom.f p) ≫
        (J.columnResolution p).ι' := by
    apply (cancel_mono (Column.resolutionIso J p).hom).1
    simpa [c, Category.assoc] using column_augmentation_naturality f p
  have h := homologyIso_naturality_of_augmentation
    (I.columnResolution p) (J.columnResolution p) (f.base.hom.f p) c hc F q
  let H := F.mapHomologicalComplex (up ℤ) ⋙
    HomologicalComplex.homologyFunctor B (up ℤ) (Int.ofNat q)
  change H.map (column f p) ≫
      (H.map (Column.resolutionIso J p).inv ≫
        (InjectiveResolution.RightDerived.homologyIso (J.columnResolution p) F q).hom) =
    (H.map (Column.resolutionIso I p).inv ≫
      (InjectiveResolution.RightDerived.homologyIso (I.columnResolution p) F q).hom) ≫
        (F.rightDerived q).map (f.base.hom.f p)
  rw [Category.assoc, ← Category.assoc, ← H.map_comp]
  have he : column f p ≫ (Column.resolutionIso J p).inv =
      (Column.resolutionIso I p).inv ≫ c := by
    simp [c]
  rw [he, H.map_comp, Category.assoc]
  exact congrArg (fun φ => H.map (Column.resolutionIso I p).inv ≫ φ) h

/-- Inverse naturality of the first Cartan-Eilenberg derived page-one comparison. -/
@[stacks 015J "inverse naturality of the first Cartan-Eilenberg derived page", reassoc]
theorem pageOneIso_inv_naturality
    (f : Map I J) (F : A ⥤ B) [F.Additive] (p : ℤ) (q : ℕ) :
    (F.rightDerived q).map (f.base.hom.f p) ≫
        (CartanEilenbergResolution.First.PageOne.rightDerivedIso J F p q).inv =
      (CartanEilenbergResolution.First.PageOne.rightDerivedIso I F p q).inv ≫
        (First.pageOne f F (Int.ofNat q)).f p := by
  exact (CommSq.vert_inv
    (g := CartanEilenbergResolution.First.PageOne.rightDerivedIso I F p q)
    (h := CartanEilenbergResolution.First.PageOne.rightDerivedIso J F p q)
    ⟨pageOneIso_naturality f F p q⟩).w

/-- Conjugating the target map by the first Cartan-Eilenberg page-one comparison recovers the
pointwise page map. -/
@[stacks 015J "computation of the first Cartan-Eilenberg derived page", reassoc]
theorem pageOneIso_naturality_inv
    (f : Map I J) (F : A ⥤ B) [F.Additive] (p : ℤ) (q : ℕ) :
    (CartanEilenbergResolution.First.PageOne.rightDerivedIso I F p q).hom ≫
        (F.rightDerived q).map (f.base.hom.f p) ≫
        (CartanEilenbergResolution.First.PageOne.rightDerivedIso J F p q).inv =
      (First.pageOne f F (Int.ofNat q)).f p := by
  rw [← pageOneIso_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- Conjugating the pointwise first derived page-one map by the inverse comparison recovers the
right-derived map on the source component. -/
@[reassoc, stacks 015J "target-map computation of the pointwise first derived page-one comparison"]
theorem pageOneIso_target_map
    (f : Map I J) (F : A ⥤ B) [F.Additive] (p : ℤ) (q : ℕ) :
    (CartanEilenbergResolution.First.PageOne.rightDerivedIso I F p q).inv ≫
        (First.pageOne f F (Int.ofNat q)).f p ≫
      (CartanEilenbergResolution.First.PageOne.rightDerivedIso J F p q).hom =
      (F.rightDerived q).map (f.base.hom.f p) := by
  rw [pageOneIso_naturality, Iso.inv_hom_id_assoc]

omit [HasInjectiveResolutions A] in
/-- Two lifts of the same source map induce the same first page-one map. -/
@[stacks 015J "independence of the first Cartan-Eilenberg derived page from a lift"]
theorem pageOne_eq_of_base_eq
    (f g : Map I J) (F : A ⥤ B) [F.Additive] (q : ℕ)
    (hbase : f.base = g.base) :
    First.pageOne f F (Int.ofNat q) = First.pageOne g F (Int.ofNat q) := by
  ext p
  exact homologyMap_eq_of_resolution_augmentation
    (I.columnResolution p) (J.columnResolution p)
    (Column.resolutionIso I p) (Column.resolutionIso J p)
    (f.base.hom.f p) (column f p) (column g p)
    (column_augmentation_naturality f p)
    (by simpa only [hbase] using column_augmentation_naturality g p) F (Int.ofNat q)

/-- The first page-two comparison with the homology of the termwise right-derived source
complex is natural in maps of Cartan--Eilenberg resolutions. -/
@[stacks 015J "naturality of the first Cartan-Eilenberg second page", reassoc]
theorem pageTwoIso_naturality
    (f : Map I J) (F : A ⥤ B) [F.Additive] (p : ℤ) (q : ℕ) :
    First.pageTwo f F p (Int.ofNat q) ≫
        (CartanEilenbergResolution.First.PageTwo.rightDerivedHomologyIso J F p q).hom =
      (CartanEilenbergResolution.First.PageTwo.rightDerivedHomologyIso I F p q).hom ≫
        HomologicalComplex.homologyMap
          (((F.rightDerived q).mapHomologicalComplex (up ℤ)).map f.base.hom) p := by
  have h : First.pageOne f F (Int.ofNat q) ≫
        (CartanEilenbergResolution.First.PageOne.complexIso J F q).hom =
      (CartanEilenbergResolution.First.PageOne.complexIso I F q).hom ≫
        ((F.rightDerived q).mapHomologicalComplex (up ℤ)).map f.base.hom := by
    ext r
    exact pageOneIso_naturality f F r q
  change HomologicalComplex.homologyMap (First.pageOne f F (Int.ofNat q)) p ≫
      HomologicalComplex.homologyMap
        (CartanEilenbergResolution.First.PageOne.complexIso J F q).hom p =
    HomologicalComplex.homologyMap
        (CartanEilenbergResolution.First.PageOne.complexIso I F q).hom p ≫
      HomologicalComplex.homologyMap
        (((F.rightDerived q).mapHomologicalComplex (up ℤ)).map f.base.hom) p
  simpa only [HomologicalComplex.homologyMap_comp] using
    congrArg (fun φ => HomologicalComplex.homologyMap φ p) h

/-- Inverse naturality of the first Cartan-Eilenberg derived page-two comparison. -/
@[stacks 015J "inverse naturality of the first Cartan-Eilenberg derived page", reassoc]
theorem pageTwoIso_inv_naturality
    (f : Map I J) (F : A ⥤ B) [F.Additive] (p : ℤ) (q : ℕ) :
    HomologicalComplex.homologyMap
          (((F.rightDerived q).mapHomologicalComplex (up ℤ)).map f.base.hom) p ≫
        (CartanEilenbergResolution.First.PageTwo.rightDerivedHomologyIso J F p q).inv =
      (CartanEilenbergResolution.First.PageTwo.rightDerivedHomologyIso I F p q).inv ≫
        First.pageTwo f F p (Int.ofNat q) := by
  exact (CommSq.vert_inv
    (g := CartanEilenbergResolution.First.PageTwo.rightDerivedHomologyIso I F p q)
    (h := CartanEilenbergResolution.First.PageTwo.rightDerivedHomologyIso J F p q)
    ⟨pageTwoIso_naturality f F p q⟩).w

/-- Conjugating the target map by the first Cartan-Eilenberg page-two comparison recovers the
pointwise page map. -/
@[stacks 015J "computation of the first Cartan-Eilenberg derived page", reassoc]
theorem pageTwoIso_naturality_inv
    (f : Map I J) (F : A ⥤ B) [F.Additive] (p : ℤ) (q : ℕ) :
    (CartanEilenbergResolution.First.PageTwo.rightDerivedHomologyIso I F p q).hom ≫
        HomologicalComplex.homologyMap
          (((F.rightDerived q).mapHomologicalComplex (up ℤ)).map f.base.hom) p ≫
        (CartanEilenbergResolution.First.PageTwo.rightDerivedHomologyIso J F p q).inv =
      First.pageTwo f F p (Int.ofNat q) := by
  rw [← pageTwoIso_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- Conjugating the pointwise first derived page-two map by the inverse comparison recovers the
right-derived homology map. -/
@[reassoc, stacks 015J "target-map computation of the pointwise first derived page-two comparison"]
theorem pageTwoIso_target_map
    (f : Map I J) (F : A ⥤ B) [F.Additive] (p : ℤ) (q : ℕ) :
    (CartanEilenbergResolution.First.PageTwo.rightDerivedHomologyIso I F p q).inv ≫
        First.pageTwo f F p (Int.ofNat q) ≫
      (CartanEilenbergResolution.First.PageTwo.rightDerivedHomologyIso J F p q).hom =
      HomologicalComplex.homologyMap
        (((F.rightDerived q).mapHomologicalComplex (up ℤ)).map f.base.hom) p := by
  rw [pageTwoIso_naturality, Iso.inv_hom_id_assoc]

omit [HasInjectiveResolutions A] in
/-- Two lifts of the same source map induce the same first page-two map. -/
@[stacks 015J "independence of the first Cartan-Eilenberg second page from a lift"]
theorem pageTwo_eq_of_base_eq
    (f g : Map I J) (F : A ⥤ B) [F.Additive] (p : ℤ) (q : ℕ)
    (hbase : f.base = g.base) :
    First.pageTwo f F p (Int.ofNat q) = First.pageTwo g F p (Int.ofNat q) := by
  exact congrArg (fun φ => HomologicalComplex.homologyMap φ p)
    (pageOne_eq_of_base_eq f g F q hbase)

end First.Derived

omit [HasInjectiveResolutions A] in
set_option backward.isDefEq.respectTransparency false in
private theorem homology_row_comparison (f : Map I J) (q n : ℤ) :
    HomologicalComplex.homologyMap (row f n) q ≫
        (J.bicomplex.rowHomologyIso q n).hom =
      (I.bicomplex.rowHomologyIso q n).hom ≫ (homologyColumn f q).f n := by
  exact CategoryTheory.ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor (CochainComplex A ℤ) (up ℤ) q).map f.hom)
    (HomologicalComplex.eval A (up ℤ) n)

omit [HasInjectiveResolutions A] in
set_option backward.isDefEq.respectTransparency false in
private theorem homology_augmentation_naturality (f : Map I J) (q : ℤ) :
    Homology.Augmentation.map I q ≫ homologyColumn f q =
    (CochainComplex.singleFunctor A 0).map
        (HomologicalComplex.homologyMap f.base.hom q) ≫
      Homology.Augmentation.map J q := by
  apply HomologicalComplex.from_single_hom_ext
  change ((I.homologyResolution q).ι' ≫ (I.homologyIso q).hom).f 0 ≫
      (homologyColumn f q).f 0 =
    ((CochainComplex.singleFunctor A 0).map
      (HomologicalComplex.homologyMap f.base.hom q)).f 0 ≫
      ((J.homologyResolution q).ι' ≫ (J.homologyIso q).hom).f 0
  rw [I.homologyAugmentation_f_zero, J.homologyAugmentation_f_zero]
  change (HomologicalComplex.homologyMap I.augmentation q ≫
      (I.bicomplex.rowHomologyIso q 0).hom) ≫ (homologyColumn f q).f 0 = _
  rw [Category.assoc, ← homology_row_comparison f q, ← Category.assoc,
    ← HomologicalComplex.homologyMap_comp, f.augmentation_naturality,
    HomologicalComplex.homologyMap_comp]
  simp [HomologicalComplex.rowHomologyMap, Category.assoc,
    CochainComplex.singleFunctor, CochainComplex.singleFunctors,
    HomologicalComplex.single]

omit [HasInjectiveResolutions A] in
set_option backward.isDefEq.respectTransparency false in
private theorem second_columnIso_naturality (f : Map I J)
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] (q : ℤ) :
    Second.pageOne f F q ≫
        (CartanEilenbergResolution.Second.PageOne.columnIso J F q).hom =
      (CartanEilenbergResolution.Second.PageOne.columnIso I F q).hom ≫
        (F.mapHomologicalComplex (up ℤ)).map (homologyColumn f q) := by
  let H := F.mapHomologicalComplex (up ℤ)
  let T := CategoryTheory.CochainComplex.rescaleDifferential.functor
    (C := B) (q.negOnePow : ℤ)
  let v := ((HomologicalComplex.homologyFunctor B (up ℤ) q).mapHomologicalComplex
      (up ℤ)).map
    ((HomologicalComplex₂.flipFunctor B (up ℤ) (up ℤ)).map (mapped f F))
  let u := H.map (homologyColumn f q)
  have hb : v ≫ (HomologicalComplex₂.Map.Row.Homology.complexIso J.bicomplex F q).hom =
      (HomologicalComplex₂.Map.Row.Homology.complexIso I.bicomplex F q).hom ≫ u := by
    ext n
    change HomologicalComplex.homologyMap (H.map (row f n)) q ≫
        ((J.row n).mapHomologyIso F q).hom ≫
          F.map (J.bicomplex.rowHomologyIso q n).hom =
      (((I.row n).mapHomologyIso F q).hom ≫
        F.map (I.bicomplex.rowHomologyIso q n).hom) ≫
          F.map ((homologyColumn f q).f n)
    rw [← Category.assoc, HomologicalComplex.mapHomologyIso_hom_naturality,
      Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp, homology_row_comparison f q]
  change T.map v ≫
      (T.map (HomologicalComplex₂.Map.Row.Homology.complexIso J.bicomplex F q).hom ≫
        (CategoryTheory.CochainComplex.rescaleDifferential.iso
          (H.obj (J.homologyColumn q)) q.negOnePow).hom) =
    (T.map (HomologicalComplex₂.Map.Row.Homology.complexIso I.bicomplex F q).hom ≫
      (CategoryTheory.CochainComplex.rescaleDifferential.iso
        (H.obj (I.homologyColumn q)) q.negOnePow).hom) ≫ u
  rw [← Category.assoc, ← T.map_comp, hb, T.map_comp, Category.assoc]
  simpa only [Category.assoc,
    ← CategoryTheory.CochainComplex.rescaleDifferential.functor_map] using
    congrArg (fun φ =>
      T.map (HomologicalComplex₂.Map.Row.Homology.complexIso I.bicomplex F q).hom ≫ φ)
    (CategoryTheory.CochainComplex.rescaleDifferential.iso_hom_naturality q.negOnePow u)

namespace Second.Derived

set_option backward.isDefEq.respectTransparency false in
/-- The second page-two comparison with right-derived functors of source homology is natural in
maps of Cartan--Eilenberg resolutions. -/
@[stacks 015J "naturality of the second Cartan-Eilenberg derived page", reassoc]
theorem pageTwoIso_naturality
    (f : Map I J) (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    (p : ℕ) (q : ℤ) :
    Second.pageTwo f F (Int.ofNat p) q ≫
        (CartanEilenbergResolution.Second.PageTwo.rightDerivedIso J F p q).hom =
      (CartanEilenbergResolution.Second.PageTwo.rightDerivedIso I F p q).hom ≫
        (F.rightDerived p).map (HomologicalComplex.homologyMap f.base.hom q) := by
  let c := (Homology.resolutionIso I q).hom ≫ homologyColumn f q ≫
    (Homology.resolutionIso J q).inv
  have hc : (I.homologyResolution q).ι' ≫ c =
      (CochainComplex.singleFunctor A 0).map
          (HomologicalComplex.homologyMap f.base.hom q) ≫
        (J.homologyResolution q).ι' := by
    apply (cancel_mono (Homology.resolutionIso J q).hom).1
    simpa [c, Category.assoc] using homology_augmentation_naturality f q
  let H := F.mapHomologicalComplex (up ℤ)
  have he : (Homology.resolutionIso I q).inv ≫ c =
      homologyColumn f q ≫ (Homology.resolutionIso J q).inv := by
    simp [c]
  have hr : Second.pageOne f F q ≫
        (CartanEilenbergResolution.Second.PageOne.resolutionIso J F q).hom =
      (CartanEilenbergResolution.Second.PageOne.resolutionIso I F q).hom ≫ H.map c := by
    change Second.pageOne f F q ≫
        ((CartanEilenbergResolution.Second.PageOne.columnIso J F q).hom ≫
          H.map (Homology.resolutionIso J q).inv) =
      ((CartanEilenbergResolution.Second.PageOne.columnIso I F q).hom ≫
        H.map (Homology.resolutionIso I q).inv) ≫ H.map c
    rw [← Category.assoc, second_columnIso_naturality f F q]
    dsimp only [H]
    simp only [Category.assoc, ← Functor.map_comp, he]
  have hr₂ : Second.pageTwo f F (Int.ofNat p) q ≫
        (CartanEilenbergResolution.Second.PageTwo.resolutionHomologyIso J F
          (Int.ofNat p) q).hom =
      (CartanEilenbergResolution.Second.PageTwo.resolutionHomologyIso I F
        (Int.ofNat p) q).hom ≫
          HomologicalComplex.homologyMap (H.map c) (Int.ofNat p) := by
    simpa only [Second.pageTwo_eq,
      CartanEilenbergResolution.Second.PageTwo.resolutionHomologyIso_hom_homologyMap,
      HomologicalComplex.homologyMap_comp] using
      congrArg (fun φ => HomologicalComplex.homologyMap φ (Int.ofNat p)) hr
  change Second.pageTwo f F (Int.ofNat p) q ≫
      ((CartanEilenbergResolution.Second.PageTwo.resolutionHomologyIso J F
        (Int.ofNat p) q).hom ≫
          (InjectiveResolution.RightDerived.homologyIso (J.homologyResolution q) F p).hom) =
    ((CartanEilenbergResolution.Second.PageTwo.resolutionHomologyIso I F
      (Int.ofNat p) q).hom ≫
        (InjectiveResolution.RightDerived.homologyIso (I.homologyResolution q) F p).hom) ≫
          (F.rightDerived p).map (HomologicalComplex.homologyMap f.base.hom q)
  rw [← Category.assoc, hr₂, Category.assoc, Category.assoc]
  exact congrArg (fun φ =>
    (CartanEilenbergResolution.Second.PageTwo.resolutionHomologyIso I F
      (Int.ofNat p) q).hom ≫ φ)
    (homologyIso_naturality_of_augmentation (I.homologyResolution q)
      (J.homologyResolution q) (HomologicalComplex.homologyMap f.base.hom q) c hc F p)

/-- Inverse naturality of the second Cartan-Eilenberg derived page-two comparison. -/
@[stacks 015J "inverse naturality of the second Cartan-Eilenberg derived page", reassoc]
theorem pageTwoIso_inv_naturality
    (f : Map I J) (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    (p : ℕ) (q : ℤ) :
    (F.rightDerived p).map (HomologicalComplex.homologyMap f.base.hom q) ≫
        (CartanEilenbergResolution.Second.PageTwo.rightDerivedIso J F p q).inv =
      (CartanEilenbergResolution.Second.PageTwo.rightDerivedIso I F p q).inv ≫
        Second.pageTwo f F (Int.ofNat p) q := by
  exact (CommSq.vert_inv
    (g := CartanEilenbergResolution.Second.PageTwo.rightDerivedIso I F p q)
    (h := CartanEilenbergResolution.Second.PageTwo.rightDerivedIso J F p q)
    ⟨pageTwoIso_naturality f F p q⟩).w

/-- Conjugating the target map by the second Cartan-Eilenberg page-two comparison recovers the
pointwise page map. -/
@[stacks 015J "computation of the second Cartan-Eilenberg derived page", reassoc]
theorem pageTwoIso_naturality_inv
    (f : Map I J) (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    (p : ℕ) (q : ℤ) :
    (CartanEilenbergResolution.Second.PageTwo.rightDerivedIso I F p q).hom ≫
        (F.rightDerived p).map (HomologicalComplex.homologyMap f.base.hom q) ≫
        (CartanEilenbergResolution.Second.PageTwo.rightDerivedIso J F p q).inv =
      Second.pageTwo f F (Int.ofNat p) q := by
  rw [← pageTwoIso_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- Conjugating the pointwise second derived page-two map by the inverse comparison recovers the
right-derived map on source homology. -/
@[reassoc, stacks 015J "target-map computation of the pointwise second derived page-two comparison"]
theorem pageTwoIso_target_map
    (f : Map I J) (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    (p : ℕ) (q : ℤ) :
    (CartanEilenbergResolution.Second.PageTwo.rightDerivedIso I F p q).inv ≫
        Second.pageTwo f F (Int.ofNat p) q ≫
      (CartanEilenbergResolution.Second.PageTwo.rightDerivedIso J F p q).hom =
      (F.rightDerived p).map (HomologicalComplex.homologyMap f.base.hom q) := by
  rw [pageTwoIso_naturality, Iso.inv_hom_id_assoc]

omit [HasInjectiveResolutions A] in
/-- Two lifts of the same source map induce the same second page-two map. -/
@[stacks 015J "independence of the second Cartan-Eilenberg derived page from a lift"]
theorem pageTwo_eq_of_base_eq
    (f g : Map I J) (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    (p : ℕ) (q : ℤ) (hbase : f.base = g.base) :
    Second.pageTwo f F (Int.ofNat p) q = Second.pageTwo g F (Int.ofNat p) q := by
  apply (cancel_mono (HomologicalComplex.homologyMap
    (CartanEilenbergResolution.Second.PageOne.columnIso J F q).hom (Int.ofNat p))).1
  have hf := congrArg (fun φ => HomologicalComplex.homologyMap φ (Int.ofNat p))
    (second_columnIso_naturality f F q)
  have hg := congrArg (fun φ => HomologicalComplex.homologyMap φ (Int.ofNat p))
    (second_columnIso_naturality g F q)
  simp only [HomologicalComplex.homologyMap_comp] at hf hg
  rw [Second.pageTwo_eq, Second.pageTwo_eq, hf, hg]
  exact congrArg (fun φ => HomologicalComplex.homologyMap
    (CartanEilenbergResolution.Second.PageOne.columnIso I F q).hom (Int.ofNat p) ≫ φ)
    (homologyMap_eq_of_resolution_augmentation
      (I.homologyResolution q) (J.homologyResolution q)
      (Homology.resolutionIso I q) (Homology.resolutionIso J q)
      (HomologicalComplex.homologyMap f.base.hom q) (homologyColumn f q) (homologyColumn g q)
      (homology_augmentation_naturality f q)
      (by simpa only [hbase] using homology_augmentation_naturality g q) F (Int.ofNat p))

end Second.Derived

end CochainComplex.CartanEilenbergResolution.Map
