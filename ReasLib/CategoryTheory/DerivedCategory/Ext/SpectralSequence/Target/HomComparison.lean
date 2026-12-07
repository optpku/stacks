module

public import ReasLib.CategoryTheory.Filtration.Complex.Hom
public import ReasLib.CategoryTheory.Filtration.Complex.KInjective.Functoriality
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Cohomology
public import ReasLib.CategoryTheory.DerivedCategory.Ext.Resolution.Computation
public import ReasLib.CategoryTheory.DerivedCategory.Ext.SpectralSequence.Functor.Filtered

/-!
# Canonical Hom-to-Ext comparisons for target filtrations

All isomorphisms here come from a supplied chain-level Hom model and localization of
the supplied resolution.  No existence theorem is used to select a comparison.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.CochainComplex
open scoped DerivedExt

noncomputable section

universe v u

namespace CategoryTheory.DerivedCategory.Ext.Target.HomComparison

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{v} A]

/-- The canonical comparison sends a Hom cohomology class to its localized shifted
morphism.  K-injectivity proves bijectivity before its inverse is taken. -/
def homologyExtIso (N I : CochainComplex A ℤ) [I.IsKInjective] (n : ℤ) :
    (CochainComplex.HomComplex N I).homology n ≅
      ShiftedHom.addCommGrp (DerivedCategory.Q.obj N) (DerivedCategory.Q.obj I) n := by
  letI : (I⟦n⟧).IsKInjective :=
    (CochainComplex.isKInjective_shift_iff I n).2 inferInstance
  exact ((CochainComplex.HomComplex.homologyHomAddEquiv N I n).trans
    ((CochainComplex.IsKInjective.homAddEquiv
      ((HomotopyCategory.quotient A (.up ℤ)).obj N) (I⟦n⟧)).trans
      (Iso.homCongrAddEquiv ((DerivedCategory.quotientCompQhIso A).app N)
        (((DerivedCategory.quotientCompQhIso A).app (I⟦n⟧)) ≪≫
          (DerivedCategory.Q.commShiftIso n).app I)))).toAddCommGrpIso

/-- Change the displayed source and target through specified derived isomorphisms. -/
def transportIso {X X' Y Y' : DerivedCategory A}
    (e : X ≅ X') (c : Y ≅ Y') (n : ℤ) :
    ShiftedHom.addCommGrp X Y n ≅ ShiftedHom.addCommGrp X' Y' n :=
  (Iso.homCongrAddEquiv e ((shiftFunctor (DerivedCategory A) n).mapIso c)).toAddCommGrpIso

set_option backward.isDefEq.respectTransparency false in
/-- Localization of a map between K-injective targets commutes with Hom cohomology. -/
theorem homologyExtIso_naturality {N I J : CochainComplex A ℤ}
    [I.IsKInjective] [J.IsKInjective] (g : I ⟶ J) (n : ℤ) :
    HomologicalComplex.homologyMap (homComplexPostcomp (N := N) g) n ≫
        (homologyExtIso N J n).hom =
      (homologyExtIso N I n).hom ≫
        ShiftedHom.postcomp (DerivedCategory.Q.obj N) (DerivedCategory.Q.map g) n := by
  ext x
  have h := CochainComplex.HomComplex.homologyHomLinearEquiv_naturality_right
    ℤ g n x
  change CochainComplex.HomComplex.homologyHomAddEquiv N J n
      (HomologicalComplex.homologyMap (homComplexPostcomp g) n x) =
    CochainComplex.HomComplex.homologyHomAddEquiv N I n x ≫
      (HomotopyCategory.quotient A (.up ℤ)).map (g⟦n⟧') at h
  simp only [homologyExtIso, Iso.homCongrAddEquiv_eq_old, AddEquiv.trans_apply]
  change (DerivedCategory.quotientCompQhIso A).inv.app N ≫
      DerivedCategory.Qh.map
        (CochainComplex.HomComplex.homologyHomAddEquiv N J n
          (HomologicalComplex.homologyMap (homComplexPostcomp g) n x)) ≫
      (DerivedCategory.quotientCompQhIso A).hom.app (J⟦n⟧) ≫
      (DerivedCategory.Q.commShiftIso n).hom.app J =
    ((DerivedCategory.quotientCompQhIso A).inv.app N ≫
      DerivedCategory.Qh.map (CochainComplex.HomComplex.homologyHomAddEquiv N I n x) ≫
      (DerivedCategory.quotientCompQhIso A).hom.app (I⟦n⟧) ≫
      (DerivedCategory.Q.commShiftIso n).hom.app I) ≫
        (shiftFunctor (DerivedCategory A) n).map (DerivedCategory.Q.map g)
  rw [h, Functor.map_comp]
  simp only [Category.assoc, DerivedCategory.quotientCompQhIso_hom_naturality_assoc]
  exact congrArg
    (fun k => (DerivedCategory.quotientCompQhIso A).inv.app N ≫
      DerivedCategory.Qh.map (CochainComplex.HomComplex.homologyHomAddEquiv N I n x) ≫
      (DerivedCategory.quotientCompQhIso A).hom.app (I⟦n⟧) ≫ k)
    ((DerivedCategory.Q.commShiftIso n).hom.naturality g)

/-- Explicit source and target transport respects a commuting target square. -/
theorem transportIso_naturality {X X' Y Y' Z Z' : DerivedCategory A}
    (e : X ≅ X') (c : Y ≅ Y') (c' : Z ≅ Z')
    (g : Y ⟶ Z) (f : Y' ⟶ Z') (h : g ≫ c'.hom = c.hom ≫ f) (n : ℤ) :
    ShiftedHom.postcomp X g n ≫ (transportIso e c' n).hom =
      (transportIso e c n).hom ≫ ShiftedHom.postcomp X' f n := by
  ext x
  simp only [transportIso, Iso.homCongrAddEquiv_eq_old]
  change e.inv ≫ (x ≫ (shiftFunctor _ n).map g) ≫ (shiftFunctor _ n).map c'.hom =
    (e.inv ≫ x ≫ (shiftFunctor _ n).map c.hom) ≫ (shiftFunctor _ n).map f
  simp only [Category.assoc, ← Functor.map_comp, h]

/-- Hom cohomology computes Ext through a specified quasi-isomorphism to a K-injective
target, with a specified representative of the source. -/
def resolutionIso {M : DerivedCategory A} (N : CochainComplex A ℤ)
    (e : DerivedCategory.Q.obj N ≅ M) {K I : CochainComplex A ℤ}
    (ι : K ⟶ I) [QuasiIso ι] [I.IsKInjective] (n : ℤ) :
    (CochainComplex.HomComplex N I).homology n ≅
      ShiftedHom.addCommGrp M (DerivedCategory.Q.obj K) n :=
  homologyExtIso N I n ≪≫ transportIso e (asIso (DerivedCategory.Q.map ι)).symm n

/-- Naturality of the resolution comparison uses the actual resolution square. -/
theorem resolutionIso_naturality {M : DerivedCategory A} (N : CochainComplex A ℤ)
    (e : DerivedCategory.Q.obj N ≅ M) {K I L J : CochainComplex A ℤ}
    (ι : K ⟶ I) (ι' : L ⟶ J) [QuasiIso ι] [QuasiIso ι']
    [I.IsKInjective] [J.IsKInjective] (f : K ⟶ L) (g : I ⟶ J)
    (h : ι ≫ g = f ≫ ι') (n : ℤ) :
    HomologicalComplex.homologyMap (homComplexPostcomp (N := N) g) n ≫
        (resolutionIso N e ι' n).hom =
      (resolutionIso N e ι n).hom ≫ ShiftedHom.postcomp M (DerivedCategory.Q.map f) n := by
  have hh : DerivedCategory.Q.map g ≫ inv (DerivedCategory.Q.map ι') =
      inv (DerivedCategory.Q.map ι) ≫ DerivedCategory.Q.map f := by
    apply (cancel_epi (DerivedCategory.Q.map ι)).1
    rw [← Category.assoc, ← Functor.map_comp, h, Functor.map_comp]
    simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id,
      IsIso.hom_inv_id_assoc]
  change _ ≫ (homologyExtIso N J n).hom ≫
      (transportIso e (asIso (DerivedCategory.Q.map ι')).symm n).hom =
    ((homologyExtIso N I n).hom ≫
      (transportIso e (asIso (DerivedCategory.Q.map ι)).symm n).hom) ≫ _
  rw [← Category.assoc, homologyExtIso_naturality, Category.assoc,
    transportIso_naturality e (asIso (DerivedCategory.Q.map ι)).symm
      (asIso (DerivedCategory.Q.map ι')).symm
      (DerivedCategory.Q.map g) (DerivedCategory.Q.map f) hh]
  simp only [Category.assoc]

/-- The comparison for the whole filtered Hom complex. -/
def targetIso {M : DerivedCategory A} {K : FilteredComplex A}
    (N : CochainComplex A ℤ) (e : DerivedCategory.Q.obj N ≅ M)
    (R : FilteredComplex.KInjectiveResolution K)
    {F : FilteredComplex AddCommGrpCat.{v}}
    (H : FilteredComplex.HomModel N R.complex F) (n : ℤ) :
    F.underlying.homology n ≅
      ShiftedHom.addCommGrp M (DerivedCategory.Q.obj K.underlying) n := by
  letI := R.kInjective
  letI := R.quasiIso
  exact HomologicalComplex.homologyMapIso H.underlyingIso n ≪≫
    resolutionIso N e (FilteredComplex.underlyingMap R.ι) n

/-- Localize the successor-subquotient comparison and transport its explicit inverse to
the actual graded pieces.  In particular we do not select an inverse using the separate
`IsQuasiIso.gradedPiece` theorem. -/
def gradedResolutionIso {K : FilteredComplex A}
    (R : FilteredComplex.KInjectiveResolution K) (p : ℤ) :
    DerivedCategory.Q.obj (K.gradedPiece p) ≅
      DerivedCategory.Q.obj (R.complex.gradedPiece p) := by
  letI := R.quasiIso
  let hp : p ≤ p + 1 := by omega
  -- The same canonical subquotient map, with a proved naturality square.
  let f := cokernel.map (K.stageComparison hp) (R.complex.stageComparison hp)
    (FilteredComplex.stageMap R.ι (p + 1)) (FilteredComplex.stageMap R.ι p)
    ((NatTrans.mapHomologicalComplex
      (DecreasingFilteredObject.Stage.mapOfLE hp) (ComplexShape.up ℤ)).naturality R.ι).symm
  letI : QuasiIso f :=
    FilteredComplex.IsQuasiIso.subquotient (f := R.ι) (show p ≤ p + 1 by omega)
  letI : IsIso (DerivedCategory.Q.map f) := by
    exact Localization.inverts (DerivedCategory.Q (C := A))
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) _
      (inferInstanceAs (QuasiIso f))
  exact (DerivedCategory.Q.mapIso
      (FilteredComplex.successorSubquotientIsoGradedPiece K p)).symm ≪≫
    asIso (DerivedCategory.Q.map f) ≪≫
    DerivedCategory.Q.mapIso
      (FilteredComplex.successorSubquotientIsoGradedPiece R.complex p)

/-- The explicit graded resolution comparison has the canonical localized graded map
as its forward morphism.  This equality is not used to select its inverse. -/
theorem gradedResolutionIso_hom {K : FilteredComplex A}
    (R : FilteredComplex.KInjectiveResolution K) (p : ℤ) :
    (gradedResolutionIso R p).hom =
      DerivedCategory.Q.map (FilteredComplex.gradedPieceMap R.ι p) := by
  letI := R.quasiIso
  apply (cancel_epi (DerivedCategory.Q.mapIso
    (FilteredComplex.successorSubquotientIsoGradedPiece K p)).hom).1
  change DerivedCategory.Q.map (FilteredComplex.successorSubquotientIsoGradedPiece K p).hom ≫
      DerivedCategory.Q.map (FilteredComplex.successorSubquotientIsoGradedPiece K p).inv ≫
      DerivedCategory.Q.map
        (FilteredComplex.subquotientMap R.ι (show p ≤ p + 1 by omega)) ≫
      DerivedCategory.Q.map
        (FilteredComplex.successorSubquotientIsoGradedPiece R.complex p).hom =
    DerivedCategory.Q.map (FilteredComplex.successorSubquotientIsoGradedPiece K p).hom ≫
      DerivedCategory.Q.map (FilteredComplex.gradedPieceMap R.ι p)
  rw [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, Functor.map_id,
    Category.id_comp, ← Functor.map_comp,
    FilteredComplex.successorSubquotientIsoGradedPiece_naturality, Functor.map_comp]

/-- The graded comparison used after the first-page comparison of an association. -/
def gradedIso {M : DerivedCategory A} {K : FilteredComplex A}
    (N : CochainComplex A ℤ) (e : DerivedCategory.Q.obj N ≅ M)
    (R : FilteredComplex.KInjectiveResolution K)
    {F : FilteredComplex AddCommGrpCat.{v}}
    (H : FilteredComplex.HomModel N R.complex F) (p n : ℤ) :
    (F.gradedPiece p).homology n ≅
      ShiftedHom.addCommGrp M (DerivedCategory.Q.obj (K.gradedPiece p)) n := by
  letI := R.kInjective
  letI := FilteredComplex.IsKInjective.gradedPiece R.complex p
  exact HomologicalComplex.homologyMapIso (H.gradedIso p) n ≪≫
    homologyExtIso N (R.complex.gradedPiece p) n ≪≫
    transportIso e (gradedResolutionIso R p).symm n

/-- Naturality of the whole-complex comparison for a map of resolutions represented on
the Hom models.  The hypotheses are chain-level squares, not Ext naturality assumptions. -/
theorem targetIso_naturality
    {M : DerivedCategory A} {K L : FilteredComplex A} {f : K ⟶ L}
    (N : CochainComplex A ℤ) (e : DerivedCategory.Q.obj N ≅ M)
    {R : FilteredComplex.KInjectiveResolution K}
    {S : FilteredComplex.KInjectiveResolution L}
    (m : FilteredComplex.KInjectiveResolution.Map f R S)
    {F G : FilteredComplex AddCommGrpCat.{v}}
    (H : FilteredComplex.HomModel N R.complex F)
    (H' : FilteredComplex.HomModel N S.complex G) (φ : F ⟶ G)
    (hφ : FilteredComplex.HomModel.IsCompatible H H' φ m.hom) (n : ℤ) :
    HomologicalComplex.homologyMap (FilteredComplex.underlyingMap φ) n ≫
        (targetIso N e S H' n).hom =
      (targetIso N e R H n).hom ≫ (Target.filteredFunctor M n).map f := by
  letI := R.kInjective
  letI := R.quasiIso
  letI := S.kInjective
  letI := S.quasiIso
  have hm := congrArg FilteredComplex.underlyingMap m.ι_naturality
  simp only [FilteredComplex.underlyingMap_comp] at hm
  change HomologicalComplex.homologyMap (FilteredComplex.underlyingMap φ) n ≫
      HomologicalComplex.homologyMap H'.underlyingIso.hom n ≫
      (resolutionIso N e (FilteredComplex.underlyingMap S.ι) n).hom =
    (HomologicalComplex.homologyMap H.underlyingIso.hom n ≫
      (resolutionIso N e (FilteredComplex.underlyingMap R.ι) n).hom) ≫ _
  rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp, hφ.underlying_hom,
    HomologicalComplex.homologyMap_comp, Category.assoc,
    resolutionIso_naturality N e _ _ _ _ hm]
  simp only [Category.assoc, Target.filteredFunctor_map]

/-- Naturality of the graded comparison follows from the projection-compatible Hom models
and the resolution square. -/
theorem gradedIso_naturality
    {M : DerivedCategory A} {K L : FilteredComplex A} {f : K ⟶ L}
    (N : CochainComplex A ℤ) (e : DerivedCategory.Q.obj N ≅ M)
    {R : FilteredComplex.KInjectiveResolution K}
    {S : FilteredComplex.KInjectiveResolution L}
    (m : FilteredComplex.KInjectiveResolution.Map f R S)
    {F G : FilteredComplex AddCommGrpCat.{v}}
    (H : FilteredComplex.HomModel N R.complex F)
    (H' : FilteredComplex.HomModel N S.complex G) (φ : F ⟶ G)
    (hφ : FilteredComplex.HomModel.IsCompatible H H' φ m.hom) (p n : ℤ) :
    HomologicalComplex.homologyMap (FilteredComplex.gradedPieceMap φ p) n ≫
        (gradedIso N e S H' p n).hom =
      (gradedIso N e R H p n).hom ≫ (Target.gradedFunctor M p n).map f := by
  letI := R.kInjective
  letI := S.kInjective
  letI := FilteredComplex.IsKInjective.gradedPiece R.complex p
  letI := FilteredComplex.IsKInjective.gradedPiece S.complex p
  have hm := congrArg (fun k => FilteredComplex.gradedPieceMap k p) m.ι_naturality
  simp only [FilteredComplex.gradedPieceMap, Functor.map_comp] at hm
  have hh : DerivedCategory.Q.map (FilteredComplex.gradedPieceMap m.hom p) ≫
        (gradedResolutionIso S p).inv =
      (gradedResolutionIso R p).inv ≫
        DerivedCategory.Q.map (FilteredComplex.gradedPieceMap f p) := by
    apply (cancel_epi (gradedResolutionIso R p).hom).1
    rw [← Category.assoc, gradedResolutionIso_hom R p, ← Functor.map_comp, hm,
      Functor.map_comp, ← gradedResolutionIso_hom S p, ← gradedResolutionIso_hom R p]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  have hc :
      HomologicalComplex.homologyMap
          (homComplexPostcomp (N := N) (FilteredComplex.gradedPieceMap m.hom p)) n ≫
        (homologyExtIso N (S.complex.gradedPiece p) n).hom ≫
        (transportIso e (gradedResolutionIso S p).symm n).hom =
      (homologyExtIso N (R.complex.gradedPiece p) n).hom ≫
        (transportIso e (gradedResolutionIso R p).symm n).hom ≫
        ShiftedHom.postcomp M
          (DerivedCategory.Q.map (FilteredComplex.gradedPieceMap f p)) n := by
    rw [← Category.assoc, homologyExtIso_naturality, Category.assoc,
      transportIso_naturality e (gradedResolutionIso R p).symm
        (gradedResolutionIso S p).symm _ _ hh]
  change HomologicalComplex.homologyMap (FilteredComplex.gradedPieceMap φ p) n ≫
      HomologicalComplex.homologyMap (H'.gradedIso p).hom n ≫
      (homologyExtIso N (S.complex.gradedPiece p) n).hom ≫
      (transportIso e (gradedResolutionIso S p).symm n).hom =
    (HomologicalComplex.homologyMap (H.gradedIso p).hom n ≫
      (homologyExtIso N (R.complex.gradedPiece p) n).hom ≫
      (transportIso e (gradedResolutionIso R p).symm n).hom) ≫ _
  rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp, hφ.graded_hom,
    HomologicalComplex.homologyMap_comp, Category.assoc, hc]
  simp only [Category.assoc, Target.gradedFunctor_map]

end CategoryTheory.DerivedCategory.Ext.Target.HomComparison
