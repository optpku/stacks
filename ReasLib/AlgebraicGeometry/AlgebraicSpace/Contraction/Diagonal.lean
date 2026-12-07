module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Contraction.DiagonalEqualizer
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Contraction.Functor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Contraction.Solution
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints.LocallyNoetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Open.ComplementInclusion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Slice
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Reduction.Construction

/-!
# Diagonal fibres of contraction triples

Open comparison, the contraction over the test scheme, and representation of
agreement by a solution of that contraction (Stacks, Tag 0GHD).
-/
@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
open CategoryTheory.ObjectProperty TopologicalSpace TypeCat
open AlgebraicGeometry.AlgebraicSpace AlgebraicGeometry.Scheme.Over
open AlgebraicGeometry.AlgebraicSpace.SchemeRealization

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ContractionSituation

variable {S : Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian S]

namespace DiagonalEqualizer

variable {σ : ContractionSituation S} {V : Over S}
  [AlgebraicGeometry.IsLocallyNoetherian V.left]

/-- The restriction of `ξ1.u'` to `V \ (Z_1 ∪ Z_2)`. -/
def leftOpen (ξ1 ξ2 : Triple σ V) :
    openComplementAlong (ofOver V) (ξ1.Z ⊔ ξ2.Z) ⟶ σ.openComplement :=
  openComplementAlong.mapOfLe le_sup_left ≫ ξ1.u'

/-- The restriction of `ξ2.u'` to `V \ (Z_1 ∪ Z_2)`. -/
def rightOpen (ξ1 ξ2 : Triple σ V) :
    openComplementAlong (ofOver V) (ξ1.Z ⊔ ξ2.Z) ⟶ σ.openComplement :=
  openComplementAlong.mapOfLe le_sup_right ≫ ξ2.u'

private theorem mapsInto_fieldPoint {S : Scheme.{u}} {X : AlgebraicSpace S}
    (p : FieldValuedPoint X) (T : Set (Points X)) :
    mapsInto T p.elem ↔ Points.mk p ∈ T := by
  let q : FieldValuedPoint (ofOver p.overObj) :=
    FieldValuedPoint.of p.K p.structureHom (𝟙 _)
  let t := (ofOver.pointsEquiv p.overObj).symm (Points.mk q)
  have ht : Points.mapOfOver p.hom t = Points.mk p := by
    change Points.map p.hom (ofOver.pointsEquiv p.overObj
      ((ofOver.pointsEquiv p.overObj).symm (Points.mk q))) = Points.mk p
    rw [Equiv.apply_symm_apply]
    rfl
  change Set.range (Points.mapOfOver (yonedaEquiv.symm p.elem)) ⊆ T ↔ _
  rw [FieldValuedPoint.elem_spec]
  haveI : Subsingleton p.overObj.left := by
    change Subsingleton (PrimeSpectrum p.K)
    infer_instance
  constructor
  · intro h
    exact h ⟨t, ht⟩
  · intro h
    rintro _ ⟨a, rfl⟩
    rw [Subsingleton.elim a t, ht]
    exact h

private theorem witness_open_eq {S : Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian S]
    {σ : ContractionSituation S} {V : Over S}
    [AlgebraicGeometry.IsLocallyNoetherian V.left]
    {ξ : Triple σ V} (w : CompatibilityWitness σ V ξ.Z ξ.u' ξ.hatx)
    {Y : AlgebraicSpace S} (f : Y ⟶ w.V')
    (u : Y ⟶ openComplementAlong (ofOver V) ξ.Z)
    (h : f ≫ w.toV = u ≫ AlgebraicSpace.openComplementι (ofOver V) ξ.Z) :
    f = u ≫ w.openToV' := by
  let pb := openInverseImage_isPullback w.toV
    (AlgebraicSpace.openComplementι (ofOver V) ξ.Z)
  let s := pb.lift w.openToV' (𝟙 _) (by simpa using w.openToV'_comp_toV)
  let t := pb.lift f u h
  letI : IsIso (openInverseImageTo w.toV
      (AlgebraicSpace.openComplementι (ofOver V) ξ.Z)) := w.isoOverOpen_toV
  have hts : t = u ≫ s := by
    apply (cancel_mono (openInverseImageTo w.toV
      (AlgebraicSpace.openComplementι (ofOver V) ξ.Z))).mp
    simp only [t, s, Category.assoc, IsPullback.lift_snd, Category.comp_id]
  calc
    f = t ≫ openInverseImageι w.toV
        (AlgebraicSpace.openComplementι (ofOver V) ξ.Z) := (pb.lift_fst _ _ h).symm
    _ = u ≫ w.openToV' := by
      rw [hts, Category.assoc]
      exact congrArg (fun k ↦ u ≫ k) (pb.lift_fst _ _ _)

private theorem witness_preimage {S : Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian S]
    {σ : ContractionSituation S} {V : Over S}
    [AlgebraicGeometry.IsLocallyNoetherian V.left]
    {ξ : Triple σ V} (w : CompatibilityWitness σ V ξ.Z ξ.u' ξ.hatx)
    (p : FieldValuedPoint w.V') :
    Points.mk (p.map w.toV) ∈ ξ.Z ↔ Points.mk (p.map w.x') ∈ σ.T' := by
  constructor
  · intro hz
    have hc : mapsInto (ξ.Z.preimage (Points.continuous_map w.toV) : Set _) p.elem := by
      change mapsInto (Points.map w.toV ⁻¹' (ξ.Z : Set (Points (ofOver V)))) p.elem
      apply (mapsInto_comp_iff w.toV (ξ.Z : Set _) p.elem).mp
      exact (mapsInto_fieldPoint (p.map w.toV) (ξ.Z : Set _)).mpr hz
    let c : (completionAlong w.V' (ξ.Z.preimage (Points.continuous_map w.toV))).obj
        (op p.overObj) := ⟨p.elem, hc⟩
    have heq := congrArg (fun k ↦ k.app (op p.overObj) c) w.restricts_hatx
    have ht := (w.hatx'.app (op p.overObj) c).2
    change mapsInto (σ.T' : Set _) ((w.hatx'.app (op p.overObj) c).1) at ht
    change (w.hatx'.app (op p.overObj) c).1 = w.x'.app (op p.overObj) p.elem at heq
    rw [heq] at ht
    exact (mapsInto_fieldPoint (p.map w.x') _).mp ht
  · intro ht
    by_contra hz
    have hu : mapsInto ((ξ.Z : Set _)ᶜ) (p.map w.toV).elem :=
      (mapsInto_fieldPoint (p.map w.toV) _).mpr hz
    let u : (openComplementAlong (ofOver V) ξ.Z).functorOfPoints.obj (op p.overObj) :=
      ⟨(p.map w.toV).elem,
        (OpenSubspace.Construction.mem_subfunctor_iff_mapOfOver
          (ofOver V) ξ.Z.compl (op p.overObj) (p.map w.toV).elem).mpr hu⟩
    let uh : ofOver p.overObj ⟶ openComplementAlong (ofOver V) ξ.Z :=
      yonedaEquiv.symm u
    have hucomp : p.hom ≫ w.toV = uh ≫ AlgebraicSpace.openComplementι (ofOver V) ξ.Z := by
      apply yonedaEquiv.injective
      simp only [yonedaEquiv_comp, uh, Equiv.apply_symm_apply]
      rfl
    have hfac : p.hom = uh ≫ w.openToV' := witness_open_eq w p.hom uh hucomp
    let q : FieldValuedPoint (ofOver p.overObj) :=
      FieldValuedPoint.of p.K p.structureHom (𝟙 _)
    have hxr : Points.mk (p.map w.x') ∈ Set.range (Points.map σ.openComplementι) := by
      refine ⟨Points.map (uh ≫ ξ.u') (Points.mk q), ?_⟩
      rw [← Points.map_comp, Category.assoc, ← w.restricts_u', ← Category.assoc, ← hfac]
      rfl
    rw [σ.openComplement_pointsSet] at hxr
    exact hxr ht

set_option backward.isDefEq.respectTransparency false in
/-- The image of the interpolating equalizer meets the union of the two closed subsets only in their intersection. -/
theorem _root_.AlgebraicGeometry.AlgebraicSpace.ContractionSituation.image_inter_subset (ξ1 ξ2 : Triple σ V)
    (w1 : CompatibilityWitness σ V ξ1.Z ξ1.u' ξ1.hatx)
    (w2 : CompatibilityWitness σ V ξ2.Z ξ2.u' ξ2.hatx) :
    Set.range (Points.map (DiagonalEqualizer.of ξ1 ξ2 w1 w2).toV) ∩
        (ξ1.Z ∪ ξ2.Z) ⊆
      (ξ1.Z ⊓ ξ2.Z : Set _) := by
  let D := DiagonalEqualizer.of ξ1 ξ2 w1 w2
  let e1 : D.space ⟶ w1.V' :=
    pullback.fst (C := AlgebraicSpace S) (DiagonalEqualizer.pairHom ξ1 ξ2 w1 w2) (DiagonalEqualizer.diagHom σ) ≫
      pullback.fst (C := AlgebraicSpace S) w1.toV w2.toV
  let e2 : D.space ⟶ w2.V' :=
    pullback.fst (C := AlgebraicSpace S) (DiagonalEqualizer.pairHom ξ1 ξ2 w1 w2) (DiagonalEqualizer.diagHom σ) ≫
      pullback.snd (C := AlgebraicSpace S) w1.toV w2.toV
  have hv : e1 ≫ w1.toV = e2 ≫ w2.toV := by
    change pullback.fst (C := AlgebraicSpace S) _ _ ≫
      (pullback.fst (C := AlgebraicSpace S) w1.toV w2.toV ≫ w1.toV) =
      pullback.fst (C := AlgebraicSpace S) _ _ ≫
        (pullback.snd (C := AlgebraicSpace S) w1.toV w2.toV ≫ w2.toV)
    rw [pullback.condition]
  have h1 : e1 ≫ w1.x' =
      pullback.snd (C := AlgebraicSpace S) (DiagonalEqualizer.pairHom ξ1 ξ2 w1 w2)
        (DiagonalEqualizer.diagHom σ) := by
    have hp : DiagonalEqualizer.pairHom ξ1 ξ2 w1 w2 ≫
        prod.fst (C := AlgebraicSpace S) = DiagonalEqualizer.leftHom ξ1 ξ2 w1 w2 :=
      prod.lift_fst _ _
    have hd : DiagonalEqualizer.diagHom σ ≫ prod.fst (C := AlgebraicSpace S) = 𝟙 σ.X' :=
      prod.lift_fst _ _
    have h := congrArg (fun k : D.space ⟶ σ.X' ⨯ σ.X' ↦
        (k ≫ prod.fst (C := AlgebraicSpace S) : D.space ⟶ σ.X'))
      (pullback.condition (C := AlgebraicSpace S)
        (f := DiagonalEqualizer.pairHom ξ1 ξ2 w1 w2) (g := DiagonalEqualizer.diagHom σ))
    exact (congrArg (fun k : DiagonalEqualizer.interpPullback ξ1 ξ2 w1 w2 ⟶ σ.X' ↦
      (pullback.fst (C := AlgebraicSpace S) (DiagonalEqualizer.pairHom ξ1 ξ2 w1 w2)
        (DiagonalEqualizer.diagHom σ) ≫ k : D.space ⟶ σ.X')) hp).symm.trans
      (h.trans ((congrArg (fun k : σ.X' ⟶ σ.X' ↦
        (pullback.snd (C := AlgebraicSpace S) (DiagonalEqualizer.pairHom ξ1 ξ2 w1 w2)
          (DiagonalEqualizer.diagHom σ) ≫ k : D.space ⟶ σ.X')) hd).trans (Category.comp_id _)))
  have h2 : e2 ≫ w2.x' =
      pullback.snd (C := AlgebraicSpace S) (DiagonalEqualizer.pairHom ξ1 ξ2 w1 w2)
        (DiagonalEqualizer.diagHom σ) := by
    have hp : DiagonalEqualizer.pairHom ξ1 ξ2 w1 w2 ≫
        prod.snd (C := AlgebraicSpace S) = DiagonalEqualizer.rightHom ξ1 ξ2 w1 w2 :=
      prod.lift_snd _ _
    have hd : DiagonalEqualizer.diagHom σ ≫ prod.snd (C := AlgebraicSpace S) = 𝟙 σ.X' :=
      prod.lift_snd _ _
    have h := congrArg (fun k : D.space ⟶ σ.X' ⨯ σ.X' ↦
        (k ≫ prod.snd (C := AlgebraicSpace S) : D.space ⟶ σ.X'))
      (pullback.condition (C := AlgebraicSpace S)
        (f := DiagonalEqualizer.pairHom ξ1 ξ2 w1 w2) (g := DiagonalEqualizer.diagHom σ))
    exact (congrArg (fun k : DiagonalEqualizer.interpPullback ξ1 ξ2 w1 w2 ⟶ σ.X' ↦
      (pullback.fst (C := AlgebraicSpace S) (DiagonalEqualizer.pairHom ξ1 ξ2 w1 w2)
        (DiagonalEqualizer.diagHom σ) ≫ k : D.space ⟶ σ.X')) hp).symm.trans
      (h.trans ((congrArg (fun k : σ.X' ⟶ σ.X' ↦
        (pullback.snd (C := AlgebraicSpace S) (DiagonalEqualizer.pairHom ξ1 ξ2 w1 w2)
          (DiagonalEqualizer.diagHom σ) ≫ k : D.space ⟶ σ.X')) hd).trans (Category.comp_id _)))
  have hx := h1.trans h2.symm
  rintro y ⟨⟨q, rfl⟩, hy⟩
  revert hy
  refine Quotient.inductionOn q ?_
  intro p hy
  have hvp : Points.mk ((p.map e2).map w2.toV) = Points.map D.toV (Points.mk p) := by
    change Points.map (e2 ≫ w2.toV) (Points.mk p) =
      Points.map (e1 ≫ w1.toV) (Points.mk p)
    rw [hv]
  have hxp : Points.mk ((p.map e2).map w2.x') = Points.mk ((p.map e1).map w1.x') := by
    change Points.map (e2 ≫ w2.x') (Points.mk p) =
      Points.map (e1 ≫ w1.x') (Points.mk p)
    rw [hx]
  have hp1 := witness_preimage w1 (p.map e1)
  have hp2 := witness_preimage w2 (p.map e2)
  rw [hvp, hxp] at hp2
  have hiff := hp1.trans hp2.symm
  rcases hy with hy | hy
  · exact ⟨hy, hiff.mp hy⟩
  · exact ⟨hiff.mpr hy, hy⟩

/-- The underlying `V`-section of `E' ×_V (V \ Z)` lands in
`V \ (Z_1 ∪ Z_2)`. -/
theorem openRestrict_spec (ξ1 ξ2 : Triple σ V)
    (w1 : CompatibilityWitness σ V ξ1.Z ξ1.u' ξ1.hatx)
    (w2 : CompatibilityWitness σ V ξ2.Z ξ2.u' ξ2.hatx)
    {U : (Over S)ᵒᵖ}
    (x : (openPullback (of ξ1 ξ2 w1 w2)).functorOfPoints.obj U) :
    Set.range
        (Points.map (X := ofOver U.unop) (Y := ofOver V)
          (yonedaEquiv.symm
            ((openPullbackSnd (of ξ1 ξ2 w1 w2)).app U x).1 :
              ofOver U.unop ⟶ ofOver V)) ⊆
      (ξ1.Z ⊔ ξ2.Z : Set (Points (ofOver V)))ᶜ := by
  let D := of ξ1 ξ2 w1 w2
  let y := (openPullbackSnd D).app U x
  have heq : D.toV.app U
      ((pullback.fst D.toV (AlgebraicSpace.openComplementι (ofOver V) D.closed)).app U x) =
      y.1 :=
    congrArg (fun k : openPullback D ⟶ ofOver V ↦ k.app U x)
      (pullback.condition (f := D.toV)
        (g := AlgebraicSpace.openComplementι (ofOver V) D.closed))
  rintro p ⟨q, rfl⟩ hp
  have hprange : Points.map (yonedaEquiv.symm y.1) q ∈ Set.range (Points.map D.toV) := by
    refine ⟨Points.map (yonedaEquiv.symm
      ((pullback.fst D.toV (AlgebraicSpace.openComplementι (ofOver V) D.closed)).app U x)) q, ?_⟩
    rw [← Points.map_comp]
    exact congrArg (fun k ↦ Points.map k q)
      ((yonedaEquiv_symm_naturality_right U.unop D.toV _).trans
        (congrArg yonedaEquiv.symm heq))
  exact y.2 ⟨q, rfl⟩ (image_inter_subset ξ1 ξ2 w1 w2 ⟨hprange, hp⟩)

/-- The induced morphism `E' ×_V (V \ Z) ⟶ V \ (Z_1 ∪ Z_2)`. -/
def openRestrict (ξ1 ξ2 : Triple σ V)
    (w1 : CompatibilityWitness σ V ξ1.Z ξ1.u' ξ1.hatx)
    (w2 : CompatibilityWitness σ V ξ2.Z ξ2.u' ξ2.hatx) :
    openPullback (of ξ1 ξ2 w1 w2) ⟶
      openComplementAlong (ofOver V) (ξ1.Z ⊔ ξ2.Z) where
  app U := ofHom fun x ↦
    ⟨(openPullbackSnd (of ξ1 ξ2 w1 w2)).app U x |>.1,
      openRestrict_spec ξ1 ξ2 w1 w2 x⟩
  naturality := by
    intro U U' φ
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    change ((openPullbackSnd (of ξ1 ξ2 w1 w2)).app U'
        ((openPullback (of ξ1 ξ2 w1 w2)).functorOfPoints.map φ x)).1 =
      (ofOver V).functorOfPoints.map φ
        ((openPullbackSnd (of ξ1 ξ2 w1 w2)).app U x).1
    exact congrArg (fun y :
      (openComplementAlong (ofOver V) (of ξ1 ξ2 w1 w2).closed).functorOfPoints.obj U' ↦ y.1)
      (ConcreteCategory.congr_hom ((openPullbackSnd (of ξ1 ξ2 w1 w2)).naturality φ) x)

/-- Postcomposing `openRestrict` with the inclusion of
`V \ (Z_1 ∪ Z_2)` into `V \ Z` recovers the projection to `V \ Z`. -/
theorem openRestrict_comp_mapOfLe (ξ1 ξ2 : Triple σ V)
    (w1 : CompatibilityWitness σ V ξ1.Z ξ1.u' ξ1.hatx)
    (w2 : CompatibilityWitness σ V ξ2.Z ξ2.u' ξ2.hatx) :
    openRestrict ξ1 ξ2 w1 w2 ≫
        openComplementAlong.mapOfLe
          (inf_le_sup : ξ1.Z ⊓ ξ2.Z ≤ ξ1.Z ⊔ ξ2.Z) =
      openPullbackSnd (of ξ1 ξ2 w1 w2) := by
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  rfl

/-- The algebraic space over `V` whose `T`-points are maps into `E'` over `V`. -/
def sliceSpace (ξ1 ξ2 : Triple σ V)
    (w1 : CompatibilityWitness σ V ξ1.Z ξ1.u' ξ1.hatx)
    (w2 : CompatibilityWitness σ V ξ2.Z ξ2.u' ξ2.hatx) :
    AlgebraicSpace V.left :=
  AlgebraicSpace.sliceSpace (of ξ1 ξ2 w1 w2).space (of ξ1 ξ2 w1 w2).toV

/-- `E'` over `V` is locally of finite type. -/
theorem instLocallyOfFiniteType_sliceSpace (ξ1 ξ2 : Triple σ V)
    (w1 : CompatibilityWitness σ V ξ1.Z ξ1.u' ξ1.hatx)
    (w2 : CompatibilityWitness σ V ξ2.Z ξ2.u' ξ2.hatx) :
    LocallyOfFiniteType (toBase (sliceSpace ξ1 ξ2 w1 w2)) :=
  sorry

/-- `E'` over `V` is locally Noetherian. -/
theorem instIsLocallyNoetherian_sliceSpace (ξ1 ξ2 : Triple σ V)
    (w1 : CompatibilityWitness σ V ξ1.Z ξ1.u' ξ1.hatx)
    (w2 : CompatibilityWitness σ V ξ2.Z ξ2.u' ξ2.hatx) :
    IsLocallyNoetherian (sliceSpace ξ1 ξ2 w1 w2) := by
  rcases (sliceSpace ξ1 ξ2 w1 w2).atlas with ⟨U, p, hp, hsurj⟩
  have hfin : AlgebraicGeometry.LocallyOfFiniteType U.hom :=
    (instLocallyOfFiniteType_sliceSpace ξ1 ξ2 w1 w2).of_etale
      p (𝟙 _) (Over.homMk U.hom) hp
      (ofOver_id_presheaf_etale (Over.mk (𝟙 V.left))) (by
        apply NatTrans.ext
        funext T
        apply ConcreteCategory.hom_ext
        intro x
        apply Over.OverMorphism.ext
        exact x.w.symm)
  letI := hfin
  letI : AlgebraicGeometry.IsLocallyNoetherian U.left :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian U.hom
  exact ⟨⟨U, p, hp, hsurj, inferInstance⟩⟩

/-- The inverse image `(E' ⟶ V)⁻¹ Z` as a closed subset of `E'` over `V`. -/
def sliceClosed (ξ1 ξ2 : Triple σ V)
    (w1 : CompatibilityWitness σ V ξ1.Z ξ1.u' ξ1.hatx)
    (w2 : CompatibilityWitness σ V ξ2.Z ξ2.u' ξ2.hatx) :
    Closeds (Points (sliceSpace ξ1 ξ2 w1 w2)) :=
  ((of ξ1 ξ2 w1 w2).closed.preimage
      (Points.continuous_map (of ξ1 ξ2 w1 w2).toV)).preimage
    (continuous_pointsSlice (of ξ1 ξ2 w1 w2).space (of ξ1 ξ2 w1 w2).toV)

/-- The fibre of `E_W` over `V`. -/
def sliceFormal (ξ1 ξ2 : Triple σ V)
    (w1 : CompatibilityWitness σ V ξ1.Z ξ1.u' ξ1.hatx)
    (w2 : CompatibilityWitness σ V ξ2.Z ξ2.u' ξ2.hatx) :
    (Over V.left)ᵒᵖ ⥤ Type u :=
  Scheme.Over.fiberFunctor (toOver (of ξ1 ξ2 w1 w2))
    (yonedaEquiv (𝟙 (ofOver V)))

/-- The fibre of `E_W` over `V` is a formal algebraic space. -/
theorem instIsFormal_sliceFormal (ξ1 ξ2 : Triple σ V)
    (w1 : CompatibilityWitness σ V ξ1.Z ξ1.u' ξ1.hatx)
    (w2 : CompatibilityWitness σ V ξ2.Z ξ2.u' ξ2.hatx) :
    FormalAlgebraicSpace.IsFormalAlgebraicSpace (sliceFormal ξ1 ξ2 w1 w2) :=
  sorry

/-- The fibre of `E_W` over `V` is locally Noetherian. -/
theorem instIsLocallyNoetherian_sliceFormal (ξ1 ξ2 : Triple σ V)
    (w1 : CompatibilityWitness σ V ξ1.Z ξ1.u' ξ1.hatx)
    (w2 : CompatibilityWitness σ V ξ2.Z ξ2.u' ξ2.hatx) :
    @FormalAlgebraicSpace.IsLocallyNoetherian _ (sliceFormal ξ1 ξ2 w1 w2)
      (instIsFormal_sliceFormal ξ1 ξ2 w1 w2) :=
  sorry

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the base of a slice section commutes with its map on scheme points. -/
private theorem pointsSlice_mapOfOver {S : Scheme.{u}} {V : Over S}
    {X : AlgebraicSpace S} (f : X ⟶ ofOver V) {U : Over V.left}
    (x : (AlgebraicSpace.sliceSpace X f).functorOfPoints.obj (op U)) (p : U.left) :
    pointsSlice X f (Points.mapOfOver (yonedaEquiv.symm x) p) =
      Points.mapOfOver ((yonedaEquiv (C := Over S)).symm (x.1 : X.functorOfPoints.obj (op ((Over.map V.hom).obj U)))) p := by
  let r := Scheme.FieldValuedPoint.residuePoint p
  let aV : Over.mk (r.hom ≫ U.hom) ⟶ U := Over.homMk r.hom rfl
  let aS : Over.mk (r.hom ≫ ((Over.map V.hom).obj U).hom) ⟶
      (Over.map V.hom).obj U := Over.homMk r.hom rfl
  let bS : (Over.map V.hom).obj (Over.mk (r.hom ≫ U.hom)) ⟶
      Over.mk (r.hom ≫ ((Over.map V.hom).obj U).hom) :=
    Over.homMk (𝟙 _) (by simp [Category.assoc])
  let ps := fieldValuedPoint_sliceSpace f
    ((FieldValuedPoint.ofScheme r).map (yonedaEquiv.symm x))
  let pa : FieldValuedPoint X :=
    (FieldValuedPoint.ofScheme (X := (Over.map V.hom).obj U) r).map
      ((yonedaEquiv (C := Over S)).symm (x.1 : X.functorOfPoints.obj (op ((Over.map V.hom).obj U))))
  change Points.mk ps = Points.mk pa
  apply (Points.mk_eq_mk_iff ps pa).mpr
  refine ⟨⟨ps, FieldValuedPoint.Factorization.refl ps, ?_⟩⟩
  refine { schemeHom := 𝟙 _, fac_structure := ?_, fac_hom := ?_ }
  · change 𝟙 _ ≫ (r.hom ≫ (U.hom ≫ V.hom)) =
      (r.hom ≫ U.hom) ≫ V.hom
    simp [Category.assoc]
  · change yoneda.map bS ≫
        (yoneda.map aS ≫ (yonedaEquiv (C := Over S) (F := X.functorOfPoints)).symm x.1) =
      (yonedaEquiv (C := Over S) (F := X.functorOfPoints)).symm
        ((yonedaEquiv (yoneda.map aV ≫ yonedaEquiv.symm x)).1)
    rw [← yonedaEquiv_naturality, Equiv.apply_symm_apply]
    change yoneda.map bS ≫
        (yoneda.map aS ≫ (yonedaEquiv (C := Over S) (F := X.functorOfPoints)).symm x.1) =
      (yonedaEquiv (C := Over S) (F := X.functorOfPoints)).symm
        (X.functorOfPoints.map ((Over.map V.hom).map aV).op x.1)
    rw [yonedaEquiv_symm_map, ← Category.assoc, ← yoneda.map_comp]
    apply congrArg (fun k ↦ k ≫ (yonedaEquiv (C := Over S) (F := X.functorOfPoints)).symm x.1)
    apply congrArg yoneda.map
    ext
    simp [bS, aV, aS]

/-- Completing a slice section along `(E' ⟶ V)⁻¹ Z` yields a completion of
`E'` along the inverse image of `Z`. -/
private theorem sliceFactor_mapsInto (ξ1 ξ2 : Triple σ V)
    (w1 : CompatibilityWitness σ V ξ1.Z ξ1.u' ξ1.hatx)
    (w2 : CompatibilityWitness σ V ξ2.Z ξ2.u' ξ2.hatx)
    {U : (Over V.left)ᵒᵖ}
    (x : (completionAlong (sliceSpace ξ1 ξ2 w1 w2)
      (sliceClosed ξ1 ξ2 w1 w2)).obj U) :
    mapsInto
      (((of ξ1 ξ2 w1 w2).closed.preimage
          (Points.continuous_map (of ξ1 ξ2 w1 w2).toV) : Closeds _) : Set _)
      (x.1).1 := by
  rintro p ⟨q, rfl⟩
  exact (congrArg (fun y ↦ y ∈
    (((of ξ1 ξ2 w1 w2).closed.preimage
      (Points.continuous_map (of ξ1 ξ2 w1 w2).toV) : Closeds _) : Set _))
    (pointsSlice_mapOfOver (of ξ1 ξ2 w1 w2).toV x.1 q)).mp (x.2 ⟨q, rfl⟩)

/-- The image of `sliceFactor` in `E_W` lies over the structure morphism of
`T`. -/
private theorem sliceFactor_liesOver (ξ1 ξ2 : Triple σ V)
    (w1 : CompatibilityWitness σ V ξ1.Z ξ1.u' ξ1.hatx)
    (w2 : CompatibilityWitness σ V ξ2.Z ξ2.u' ξ2.hatx)
    {U : (Over V.left)ᵒᵖ}
    (x : (completionAlong (sliceSpace ξ1 ξ2 w1 w2)
      (sliceClosed ξ1 ξ2 w1 w2)).obj U) :
    (toOver (of ξ1 ξ2 w1 w2)).app (op ((Over.map V.hom).obj U.unop))
        ((of ξ1 ξ2 w1 w2).factor.app (op ((Over.map V.hom).obj U.unop))
          ⟨(x.1).1, sliceFactor_mapsInto ξ1 ξ2 w1 w2 x⟩) =
      yonedaEquiv (ofOverMap (Scheme.Over.fromOver U.unop)) := by
  have h := congrArg
    (fun k ↦ ((completionAlong.ι (ofOver V) (of ξ1 ξ2 w1 w2).closed).app
      (op ((Over.map V.hom).obj U.unop)))
        (k.app (op ((Over.map V.hom).obj U.unop))
          ⟨(x.1).1, sliceFactor_mapsInto ξ1 ξ2 w1 w2 x⟩))
    (factor_comp_ι (ξ1 := ξ1) (ξ2 := ξ2) (w1 := w1) (w2 := w2))
  change (toOver (of ξ1 ξ2 w1 w2)).app (op ((Over.map V.hom).obj U.unop))
      ((of ξ1 ξ2 w1 w2).factor.app (op ((Over.map V.hom).obj U.unop))
        ⟨(x.1).1, sliceFactor_mapsInto ξ1 ξ2 w1 w2 x⟩) =
    (of ξ1 ξ2 w1 w2).toV.app (op ((Over.map V.hom).obj U.unop)) (x.1).1 at h
  rw [h]
  exact (x.1).2.trans (by
    change Scheme.Over.fromOver U.unop ≫ 𝟙 V =
      𝟙 ((Over.map V.hom).obj U.unop) ≫ Scheme.Over.fromOver U.unop
    simp)

/-- The restriction of `E'_{/Z} ⟶ E_W` to schemes over `V`. -/
def sliceFactor (ξ1 ξ2 : Triple σ V)
    (w1 : CompatibilityWitness σ V ξ1.Z ξ1.u' ξ1.hatx)
    (w2 : CompatibilityWitness σ V ξ2.Z ξ2.u' ξ2.hatx) :
    completionAlong (sliceSpace ξ1 ξ2 w1 w2) (sliceClosed ξ1 ξ2 w1 w2) ⟶
      sliceFormal ξ1 ξ2 w1 w2 where
  app U := ofHom fun x ↦
    ⟨(of ξ1 ξ2 w1 w2).factor.app (op ((Over.map V.hom).obj U.unop))
        ⟨(x.1).1, by exact sliceFactor_mapsInto ξ1 ξ2 w1 w2 x⟩,
      by exact sliceFactor_liesOver ξ1 ξ2 w1 w2 x⟩
  naturality := by
    intro U U' φ
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom
      ((of ξ1 ξ2 w1 w2).factor.naturality ((Over.map V.hom).op.map φ))
      ⟨(x.1).1, sliceFactor_mapsInto ξ1 ξ2 w1 w2 x⟩

/-- The reduction of the fibre of `E_W` is locally of finite type over `V`. -/
theorem instLocallyOfFiniteType_sliceReduction (ξ1 ξ2 : Triple σ V)
    (w1 : CompatibilityWitness σ V ξ1.Z ξ1.u' ξ1.hatx)
    (w2 : CompatibilityWitness σ V ξ2.Z ξ2.u' ξ2.hatx) :
    LocallyOfFiniteType
      (toBase (@FormalAlgebraicSpace.reductionSpace V.left (sliceFormal ξ1 ξ2 w1 w2)
        (instIsFormal_sliceFormal ξ1 ξ2 w1 w2)
        (instIsLocallyNoetherian_sliceFormal ξ1 ξ2 w1 w2))) :=
  sorry

/-- The comparison over `V` is locally of finite type. -/
theorem instLocallyOfFiniteType_sliceFactor (ξ1 ξ2 : Triple σ V)
    (w1 : CompatibilityWitness σ V ξ1.Z ξ1.u' ξ1.hatx)
    (w2 : CompatibilityWitness σ V ξ2.Z ξ2.u' ξ2.hatx) :
    FormalAlgebraicSpace.LocallyOfFiniteType (sliceFactor ξ1 ξ2 w1 w2) :=
  sorry

/-- The comparison over `V` is a formal modification. -/
theorem instFormalModification_sliceFactor (ξ1 ξ2 : Triple σ V)
    (w1 : CompatibilityWitness σ V ξ1.Z ξ1.u' ξ1.hatx)
    (w2 : CompatibilityWitness σ V ξ2.Z ξ2.u' ξ2.hatx) :
    @FormalAlgebraicSpace.FormalModification V.left
      (completionAlong (sliceSpace ξ1 ξ2 w1 w2) (sliceClosed ξ1 ξ2 w1 w2)) (sliceFormal ξ1 ξ2 w1 w2)
      (sliceFactor ξ1 ξ2 w1 w2)
      (instIsFormalAlgebraicSpace_completionAlong (sliceSpace ξ1 ξ2 w1 w2) (sliceClosed ξ1 ξ2 w1 w2))
      (instIsFormal_sliceFormal ξ1 ξ2 w1 w2)
      (@instIsLocallyNoetherian_completionAlong V.left (sliceSpace ξ1 ξ2 w1 w2)
        (instIsLocallyNoetherian_sliceSpace ξ1 ξ2 w1 w2) (sliceClosed ξ1 ξ2 w1 w2))
      (instIsLocallyNoetherian_sliceFormal ξ1 ξ2 w1 w2) (instLocallyOfFiniteType_sliceFactor ξ1 ξ2 w1 w2) :=
  sorry

/-- The contraction situation over `V` with algebraic space `E'` over `V`,
closed subset `(E' ⟶ V)⁻¹ Z`, formal algebraic space the fibre of `E_W`, and
comparison the restriction of `factor`. -/
def toSituation (ξ1 ξ2 : Triple σ V)
    (w1 : CompatibilityWitness σ V ξ1.Z ξ1.u' ξ1.hatx)
    (w2 : CompatibilityWitness σ V ξ2.Z ξ2.u' ξ2.hatx) :
    ContractionSituation V.left where
  X' := sliceSpace ξ1 ξ2 w1 w2
  locallyOfFiniteType_X' := instLocallyOfFiniteType_sliceSpace ξ1 ξ2 w1 w2
  isLocallyNoetherian_X' := instIsLocallyNoetherian_sliceSpace ξ1 ξ2 w1 w2
  T' := sliceClosed ξ1 ξ2 w1 w2
  W := sliceFormal ξ1 ξ2 w1 w2
  isFormal_W := instIsFormal_sliceFormal ξ1 ξ2 w1 w2
  isLocallyNoetherian_W := instIsLocallyNoetherian_sliceFormal ξ1 ξ2 w1 w2
  reductionData_W := @FormalAlgebraicSpace.reductionData V.left
    (sliceFormal ξ1 ξ2 w1 w2) (instIsFormal_sliceFormal ξ1 ξ2 w1 w2)
    (instIsLocallyNoetherian_sliceFormal ξ1 ξ2 w1 w2)
  locallyOfFiniteType_red := instLocallyOfFiniteType_sliceReduction ξ1 ξ2 w1 w2
  g := sliceFactor ξ1 ξ2 w1 w2
  locallyOfFiniteType_g := instLocallyOfFiniteType_sliceFactor ξ1 ξ2 w1 w2
  isFormalModification := instFormalModification_sliceFactor ξ1 ξ2 w1 w2

/-- The algebraic space of `toSituation` is `E'` viewed over `V`. -/
theorem toSituation_X' (ξ1 ξ2 : Triple σ V)
    (w1 : CompatibilityWitness σ V ξ1.Z ξ1.u' ξ1.hatx)
    (w2 : CompatibilityWitness σ V ξ2.Z ξ2.u' ξ2.hatx) :
    (toSituation ξ1 ξ2 w1 w2).X' = sliceSpace ξ1 ξ2 w1 w2 :=
  rfl

/-- The closed subset of `toSituation` is `(E' ⟶ V)⁻¹ Z`. -/
theorem toSituation_T' (ξ1 ξ2 : Triple σ V)
    (w1 : CompatibilityWitness σ V ξ1.Z ξ1.u' ξ1.hatx)
    (w2 : CompatibilityWitness σ V ξ2.Z ξ2.u' ξ2.hatx) :
    (toSituation ξ1 ξ2 w1 w2).T' = sliceClosed ξ1 ξ2 w1 w2 :=
  rfl

/-- The formal algebraic space of `toSituation` is the fibre of `E_W` over
`V`. -/
theorem toSituation_W (ξ1 ξ2 : Triple σ V)
    (w1 : CompatibilityWitness σ V ξ1.Z ξ1.u' ξ1.hatx)
    (w2 : CompatibilityWitness σ V ξ2.Z ξ2.u' ξ2.hatx) :
    (toSituation ξ1 ξ2 w1 w2).W = sliceFormal ξ1 ξ2 w1 w2 :=
  rfl

/-- The comparison of `toSituation` is the restriction of `factor`. -/
theorem toSituation_g (ξ1 ξ2 : Triple σ V)
    (w1 : CompatibilityWitness σ V ξ1.Z ξ1.u' ξ1.hatx)
    (w2 : CompatibilityWitness σ V ξ2.Z ξ2.u' ξ2.hatx) :
    (toSituation ξ1 ξ2 w1 w2).g = sliceFactor ξ1 ξ2 w1 w2 :=
  rfl

/-- The two triples restrict to the same element of `F(A)` along `φ : A ⟶ V`. -/
def agrees (ξ1 ξ2 : Triple σ V) {A : Over S}
    [locallyNoetherian_A : AlgebraicGeometry.IsLocallyNoetherian A.left] (φ : A ⟶ V) : Prop :=
  Triple.map φ ξ1 = Triple.map φ ξ2

/-- Agreement of the two triples is stable under precomposition over `V`. -/
theorem agrees_restrict (ξ1 ξ2 : Triple σ V) {A B : Over V.left}
    [AlgebraicGeometry.IsLocallyNoetherian A.left]
    [AlgebraicGeometry.IsLocallyNoetherian B.left]
    (φ : B ⟶ A) (h : agrees ξ1 ξ2 (locallyNoetherian_A := ‹AlgebraicGeometry.IsLocallyNoetherian A.left›)
      (Scheme.Over.fromOver A)) :
    agrees ξ1 ξ2 (locallyNoetherian_A := ‹AlgebraicGeometry.IsLocallyNoetherian B.left›)
      (Scheme.Over.fromOver B) := by
  letI : AlgebraicGeometry.IsLocallyNoetherian ((Over.map V.hom).obj A).left :=
    ‹AlgebraicGeometry.IsLocallyNoetherian A.left›
  letI : AlgebraicGeometry.IsLocallyNoetherian ((Over.map V.hom).obj B).left :=
    ‹AlgebraicGeometry.IsLocallyNoetherian B.left›
  have hφ : (Over.map V.hom).map φ ≫ Scheme.Over.fromOver A =
      Scheme.Over.fromOver B := by
    ext
    exact φ.w
  change Triple.map (Scheme.Over.fromOver A) ξ1 =
    Triple.map (Scheme.Over.fromOver A) ξ2 at h
  change Triple.map (Scheme.Over.fromOver B) ξ1 =
    Triple.map (Scheme.Over.fromOver B) ξ2
  rw [← hφ, Triple.map_comp, Triple.map_comp, h]

/-- The functor on locally Noetherian schemes over `V` sending `φ` to the
proposition `Triple.map φ ξ1 = Triple.map φ ξ2`. -/
def agreesFunctor (ξ1 ξ2 : Triple σ V) :
    (locallyNoetherian V.left).FullSubcategoryᵒᵖ ⥤ Type (u + 1) where
  obj A := ULift.{u + 1} (PLift (agrees ξ1 ξ2 (A := (Over.map V.hom).obj A.unop.obj)
      (locallyNoetherian_A := A.unop.property)
      (Scheme.Over.fromOver A.unop.obj)))
  map φ := ofHom fun x ↦
    ⟨⟨agrees_restrict ξ1 ξ2 φ.unop.hom x.down.down⟩⟩
  map_id := by
    intro A
    ext x
    apply Subsingleton.elim
  map_comp := by
    intro A B C φ ψ
    ext x
    apply Subsingleton.elim

/-- Components of `agreesFunctor` are `PLift` of agreement of the restricted
triples. -/
theorem agreesFunctor_obj (ξ1 ξ2 : Triple σ V)
    (A : (locallyNoetherian V.left).FullSubcategory) :
    (agreesFunctor ξ1 ξ2).obj (op A) =
      ULift.{u + 1} (PLift (agrees ξ1 ξ2 (A := (Over.map V.hom).obj A.obj)
      (locallyNoetherian_A := A.property)
      (Scheme.Over.fromOver A.obj))) :=
  rfl

end DiagonalEqualizer

variable {σ : ContractionSituation S} {V : Over S}
  [AlgebraicGeometry.IsLocallyNoetherian V.left]
variable (ξ1 ξ2 : Triple σ V)
variable (w1 : CompatibilityWitness σ V ξ1.Z ξ1.u' ξ1.hatx)
variable (w2 : CompatibilityWitness σ V ξ2.Z ξ2.u' ξ2.hatx)

/-- The open restriction of the interpolating equalizer is a monomorphism and equalizes the two open maps universally. -/
theorem openRestrict_mono :
    Mono (DiagonalEqualizer.openPullbackSnd (DiagonalEqualizer.of ξ1 ξ2 w1 w2)) ∧
      DiagonalEqualizer.openRestrict ξ1 ξ2 w1 w2 ≫
          openComplementAlong.mapOfLe
            (inf_le_sup : ξ1.Z ⊓ ξ2.Z ≤ ξ1.Z ⊔ ξ2.Z) =
        DiagonalEqualizer.openPullbackSnd
          (DiagonalEqualizer.of ξ1 ξ2 w1 w2) ∧
      IsPullback
        (DiagonalEqualizer.openRestrict ξ1 ξ2 w1 w2 ≫
          DiagonalEqualizer.leftOpen ξ1 ξ2)
        (DiagonalEqualizer.openRestrict ξ1 ξ2 w1 w2)
        (prod.lift (𝟙 σ.openComplement) (𝟙 σ.openComplement))
        (prod.lift (DiagonalEqualizer.leftOpen ξ1 ξ2)
          (DiagonalEqualizer.rightOpen ξ1 ξ2)) :=
  sorry

/-- Two compatible triples agree after restriction if and only if their open and completed structure maps factor through the corresponding equalizers. -/
theorem restricts_iff_factors {A : Over S}
    [AlgebraicGeometry.IsLocallyNoetherian A.left] (φ : A ⟶ V) :
    DiagonalEqualizer.agrees ξ1 ξ2 φ ↔
      (∃ h : openComplementAlong (ofOver A)
            ((DiagonalEqualizer.of ξ1 ξ2 w1 w2).closed.preimage
              (Points.continuous_map (ofOverMap φ))) ⟶
          DiagonalEqualizer.openPullback (DiagonalEqualizer.of ξ1 ξ2 w1 w2),
        h ≫ DiagonalEqualizer.openPullbackSnd
            (DiagonalEqualizer.of ξ1 ξ2 w1 w2) =
          openComplementAlong.map (ofOverMap φ)
            (DiagonalEqualizer.of ξ1 ξ2 w1 w2).closed) ∧
      (∃ k : completionAlong (ofOver A)
            ((DiagonalEqualizer.of ξ1 ξ2 w1 w2).closed.preimage
              (Points.continuous_map (ofOverMap φ))) ⟶
          (DiagonalEqualizer.of ξ1 ξ2 w1 w2).formal,
        k ≫ (DiagonalEqualizer.of ξ1 ξ2 w1 w2).toFormal =
          completionAlong.map (ofOverMap φ)
            (DiagonalEqualizer.of ξ1 ξ2 w1 w2).closed) :=
  sorry

/-- A morphism into a solution over `V` forces the two triples to agree. -/
theorem agrees_of_solutionHom (E : AlgebraicSpace V.left)
    [LocallyOfFiniteType (toBase E)]
    (sol : SolutionFor (DiagonalEqualizer.toSituation ξ1 ξ2 w1 w2) E)
    {A : (locallyNoetherian V.left).FullSubcategory}
    (f : ofOver A.obj ⟶ E) :
    DiagonalEqualizer.agrees ξ1 ξ2 (A := (Over.map V.hom).obj A.obj)
      (locallyNoetherian_A := A.property)
      (Scheme.Over.fromOver A.obj) :=
  sorry

/-- The comparison from morphisms into a solution to agreement of the two
triples, on locally Noetherian schemes over `V`. -/
def diagonalFiberHom (E : AlgebraicSpace V.left)
    [LocallyOfFiniteType (toBase E)]
    (sol : SolutionFor (DiagonalEqualizer.toSituation ξ1 ξ2 w1 w2) E) :
    homOnLocallyNoetherian E ⟶ DiagonalEqualizer.agreesFunctor ξ1 ξ2 where
  app A := ofHom fun f ↦ ⟨⟨agrees_of_solutionHom ξ1 ξ2 w1 w2 E sol f⟩⟩
  naturality := by intros; rfl

/-- A solution of the equalizer contraction situation represents the diagonal fiber of the contraction functor on locally Noetherian schemes. -/
@[stacks 0GHD]
theorem represents_diagonalFiber (E : AlgebraicSpace V.left)
    [LocallyOfFiniteType (toBase E)]
    (sol : SolutionFor (DiagonalEqualizer.toSituation ξ1 ξ2 w1 w2) E) :
    IsIso (diagonalFiberHom ξ1 ξ2 w1 w2 E sol) :=
  sorry

end AlgebraicGeometry.AlgebraicSpace.ContractionSituation
