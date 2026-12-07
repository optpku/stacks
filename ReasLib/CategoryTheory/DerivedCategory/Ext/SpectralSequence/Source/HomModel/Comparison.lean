module

public import ReasLib.CategoryTheory.DerivedCategory.Ext.SpectralSequence.Source.HomModel
public import ReasLib.CategoryTheory.Filtration.Complex.Quotient
public import ReasLib.CategoryTheory.DerivedCategory.Ext.Resolution.Computation
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Cohomology
public import ReasLib.CategoryTheory.Shift.ShiftedHom.AddCommGrp

/-!
# Comparisons for the source Hom model

The cohomology-to-Ext map is the canonical passage through cohomology classes,
the homotopy category, localization, and the specified representation of the target.
An explicit graded-complex comparison must agree with restriction of cochains.
In particular, an unrelated automorphism of a graded Ext group is not admissible.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ShiftedHom
open CategoryTheory.CochainComplex CochainComplex.HomComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe t v u

namespace CategoryTheory.DerivedCategory.Ext.Source.HomModel

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Explicit graded Hom comparisons, including their inverses. Compatibility with
restriction is the separate proposition `Comparison.IsCompatible`. -/
structure Comparison (M : FilteredComplex A) (I : CochainComplex A ℤ) where
  /-- The graded-complex comparison. -/
  gradedIso : ∀ p : ℤ, (filtered M I).gradedPiece p ≅
    CochainComplex.HomComplex (M.gradedPiece (-p)) I

/-- A graded comparison agrees with restriction along `F⁻ᵖM → M` and the projection
`F⁻ᵖM → gr⁻ᵖM`. This is a property of the explicit data, not an existence assertion. -/
def Comparison.IsCompatible {M : FilteredComplex A} {I : CochainComplex A ℤ}
    (c : Comparison M I) : Prop :=
  ∀ p : ℤ,
    FilteredComplex.stageToGradedPiece (filtered M I) p ≫ (c.gradedIso p).hom ≫
        homComplexPrecomp (I := I) (FilteredComplex.stageToGradedPiece M (-p)) =
      (filtered M I).stageInclusion p ≫ (underlyingIso M I).hom ≫
        homComplexPrecomp (I := I) (M.stageInclusion (-p))

section Derived

variable [HasDerivedCategory.{t} A]

/-- The canonical additive comparison from Hom cohomology to derived Ext.
Only K-injectivity of the specified target complex is needed for this comparison. -/
def homologyExtEquiv (I : CochainComplex A ℤ) [I.IsKInjective]
    {K : DerivedCategory A} (e : DerivedCategory.Q.obj I ≅ K)
    (N : CochainComplex A ℤ) (n : ℤ) :
    (CochainComplex.HomComplex N I).homology n ≃+
      ShiftedHom (DerivedCategory.Q.obj N) K n := by
  letI : (I⟦n⟧).IsKInjective := (CochainComplex.isKInjective_shift_iff I n).2 inferInstance
  exact (CochainComplex.HomComplex.homologyHomAddEquiv N I n).trans
    ((CochainComplex.IsKInjective.homAddEquiv
        ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj N) (I⟦n⟧)).trans
      ((Iso.homCongrAddEquiv
          ((DerivedCategory.quotientCompQhIso A).app N)
          ((DerivedCategory.quotientCompQhIso A).app (I⟦n⟧))).trans
        (Iso.homCongrAddEquiv (Iso.refl _)
          (((DerivedCategory.Q.commShiftIso n).app I) ≪≫
            (shiftFunctor (DerivedCategory A) n).mapIso e))))

/-- The comparison sends a Hom-cohomology class to its localized shifted morphism,
followed by the specified representation of the target. -/
theorem homologyExtEquiv_apply (I : CochainComplex A ℤ) [I.IsKInjective]
    {K : DerivedCategory A} (e : DerivedCategory.Q.obj I ≅ K)
    (N : CochainComplex A ℤ) (n : ℤ)
    (x : (CochainComplex.HomComplex N I).homology n) :
    homologyExtEquiv I e N n x =
      ((DerivedCategory.quotientCompQhIso A).app N).inv ≫
        DerivedCategory.Qh.map (CochainComplex.HomComplex.homologyHomAddEquiv N I n x) ≫
        ((DerivedCategory.quotientCompQhIso A).app (I⟦n⟧)).hom ≫
        (DerivedCategory.Q.commShiftIso n).hom.app I ≫
        (shiftFunctor (DerivedCategory A) n).map e.hom := by
  simp [homologyExtEquiv, Iso.homCongrAddEquiv, Iso.homCongr, Category.assoc]

end Derived

section SameUniverse

variable [HasDerivedCategory.{v} A]

/-- The bundled Hom-cohomology comparison when the Hom complex and Ext use the same universe. -/
def homologyExtIso (I : CochainComplex A ℤ) [I.IsKInjective]
    {K : DerivedCategory A} (e : DerivedCategory.Q.obj I ≅ K)
    (N : CochainComplex A ℤ) (n : ℤ) :
    (CochainComplex.HomComplex N I).homology n ≅
      addCommGrp (DerivedCategory.Q.obj N) K n :=
  (homologyExtEquiv I e N n).toAddCommGrpIso

/-- The source-Hom comparison commutes with precomposition. -/
@[reassoc]
theorem homologyExtIso_naturality (I : CochainComplex A ℤ) [I.IsKInjective]
    {K : DerivedCategory A} (e : DerivedCategory.Q.obj I ≅ K)
    {N N' : CochainComplex A ℤ} (f : N ⟶ N') (n : ℤ) :
    HomologicalComplex.homologyMap (homComplexPrecomp (I := I) f) n ≫
        (homologyExtIso I e N n).hom =
      (homologyExtIso I e N' n).hom ≫
        ShiftedHom.precomp (DerivedCategory.Q.map f) K n := by
  ext x
  have h := ConcreteCategory.congr_hom
    (CochainComplex.HomComplex.homologyHomEquiv_naturality_left (I := I) f n).w x
  change CochainComplex.HomComplex.homologyHomAddEquiv N I n
      (HomologicalComplex.homologyMap (homComplexPrecomp (I := I) f) n x) =
    (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map f ≫
      CochainComplex.HomComplex.homologyHomAddEquiv N' I n x at h
  change homologyExtEquiv I e N n
      (HomologicalComplex.homologyMap (homComplexPrecomp (I := I) f) n x) =
    DerivedCategory.Q.map f ≫ homologyExtEquiv I e N' n x
  rw [homologyExtEquiv_apply, homologyExtEquiv_apply, h, Functor.map_comp]
  have hq := (DerivedCategory.quotientCompQhIso A).inv.naturality f
  simpa only [ShiftedHom, Iso.app_inv, Iso.app_hom, Functor.comp_map, Category.assoc] using
    congrArg (fun k => k ≫
      DerivedCategory.Qh.map (CochainComplex.HomComplex.homologyHomAddEquiv N' I n x) ≫
      ((DerivedCategory.quotientCompQhIso A).app (I⟦n⟧)).hom ≫
      (DerivedCategory.Q.commShiftIso n).hom.app I ≫
      (shiftFunctor (DerivedCategory A) n).map e.hom) hq.symm

end SameUniverse

/-- Precomposition by a termwise epimorphism is a monomorphism of Hom complexes. -/
theorem precomp_mono {L N I : CochainComplex A ℤ} (f : L ⟶ N)
    (hf : ∀ i : ℤ, Epi (f.f i)) : Mono (homComplexPrecomp (I := I) f) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply ConcreteCategory.mono_of_injective
  intro x y hxy
  change (Cochain.ofHom f).comp x (zero_add n) =
    (Cochain.ofHom f).comp y (zero_add n) at hxy
  apply Cochain.ext
  intro i j hij
  letI := hf i
  apply (cancel_epi (f.f i)).1
  simpa only [Cochain.zero_cochain_comp_v, Cochain.ofHom_v] using
    Cochain.congr_v hxy i j hij

/-- Any filtered map whose underlying map is Hom precomposition commutes with the
specified graded comparisons: their restriction condition fixes the forward maps. -/
@[reassoc]
theorem Comparison.naturality
    {M N : FilteredComplex A} {I : CochainComplex A ℤ}
    (cM : Comparison M I) (cN : Comparison N I)
    (hcM : cM.IsCompatible) (hcN : cN.IsCompatible) (f : M ⟶ N)
    (g : filtered N I ⟶ filtered M I)
    (hg : FilteredComplex.underlyingMap g ≫ (underlyingIso M I).hom =
      (underlyingIso N I).hom ≫ homComplexPrecomp (I := I) (FilteredComplex.underlyingMap f))
    (p : ℤ) :
    FilteredComplex.gradedPieceMap g p ≫ (cM.gradedIso p).hom =
      (cN.gradedIso p).hom ≫
        homComplexPrecomp (I := I) (FilteredComplex.gradedPieceMap f (-p)) := by
  letI : Epi (FilteredComplex.stageToGradedPiece (filtered N I) p) :=
    HomologicalComplex.epi_of_epi_f _ (fun n => by
      change Epi (cokernel.π (((filtered N I).X n).succInclusion p))
      infer_instance)
  letI : Mono (homComplexPrecomp (I := I) (FilteredComplex.stageToGradedPiece M (-p))) :=
    precomp_mono _ (fun n => by
      change Epi (cokernel.π ((M.X n).succInclusion (-p)))
      infer_instance)
  have rM := hcM p
  have rN := hcN p
  simp only [underlyingIso, Iso.refl_hom, Category.comp_id, Category.id_comp] at hg rM rN
  apply (cancel_epi (FilteredComplex.stageToGradedPiece (filtered N I) p)).1
  apply (cancel_mono
    (homComplexPrecomp (I := I) (FilteredComplex.stageToGradedPiece M (-p)))).1
  simp only [Category.assoc]
  rw [← FilteredComplex.stageToGradedPiece_naturality_assoc,
    rM, FilteredComplex.stageMap_comp_stageInclusion_assoc, hg]
  have hi := congrArg (fun k => homComplexPrecomp (I := I) k)
    (FilteredComplex.stageMap_comp_stageInclusion f (-p))
  have hp := congrArg (fun k => homComplexPrecomp (I := I) k)
    (FilteredComplex.stageToGradedPiece_naturality f (-p))
  simp only [homComplexPrecomp_comp] at hi hp
  rw [← hi, ← hp]
  simpa only [Category.assoc] using
    congrArg (fun k => k ≫
      homComplexPrecomp (I := I) (FilteredComplex.stageMap f (-p))) rN.symm

/-- The restriction equation determines all the graded comparison data uniquely. -/
theorem Comparison.eq {M : FilteredComplex A} {I : CochainComplex A ℤ}
    (c d : Comparison M I) (hc : c.IsCompatible) (hd : d.IsCompatible) : c = d := by
  have hgraded : c.gradedIso = d.gradedIso := by
    funext p
    apply Iso.ext
    have h := Comparison.naturality c d hc hd (𝟙 M) (𝟙 (filtered M I))
      (by simp [underlyingIso]) p
    simpa [FilteredComplex.gradedPieceMap] using h
  cases c
  cases d
  cases hgraded
  rfl

end CategoryTheory.DerivedCategory.Ext.Source.HomModel
