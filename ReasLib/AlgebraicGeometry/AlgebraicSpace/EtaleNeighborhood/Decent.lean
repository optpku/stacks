module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ResidueField
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AffineEtaleZariskiCover
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Stratification
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Factorization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Factorization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact.AffineEtale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Open.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.OpenImmersion

/-!
# Elementary étale neighbourhoods of decent algebraic spaces

Every point of a decent algebraic space has an affine elementary étale
neighbourhood with a singleton fibre. Elementary neighbourhoods can be
characterized by isomorphisms of the canonical residue spectra.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood

set_option backward.isDefEq.respectTransparency false in
/-- A factorization between monomorphic field-valued representatives is an
isomorphism. Its inverse is the unique reverse factorization, rather than an
unspecified isomorphism of the two residue spectra. -/
theorem isIso_fieldSpectrumMap_of_mono {S : Scheme.{u}} {X : AlgebraicSpace S}
    {p q : FieldValuedPoint X} (hp : Mono p.hom) (hq : Mono q.hom)
    (φ : p.Factorization q) : IsIso φ.schemeHom := by
  letI := hp
  letI := hq
  have hpq : Points.mk p = Points.mk q :=
    Quotient.sound ⟨FieldValuedPoint.CommonExtension.of p
      (FieldValuedPoint.Factorization.refl p) φ⟩
  obtain ⟨ψ⟩ := (FieldValuedPoint.unique_factorization_of_mono hp hpq.symm).1
  let f : p.overObj ⟶ q.overObj := Over.homMk φ.schemeHom φ.fac_structure
  let g : q.overObj ⟶ p.overObj := Over.homMk ψ.schemeHom ψ.fac_structure
  have hf : (ofOverFunctor S).map f ≫ q.hom = p.hom := φ.fac_hom
  have hg : (ofOverFunctor S).map g ≫ p.hom = q.hom := ψ.fac_hom
  have hfg : f ≫ g = 𝟙 p.overObj := by
    apply yoneda.map_injective
    change (ofOverFunctor S).map (f ≫ g) = (ofOverFunctor S).map (𝟙 p.overObj)
    apply (cancel_mono p.hom).mp
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.assoc, hg, hf]
  have hgf : g ≫ f = 𝟙 q.overObj := by
    apply yoneda.map_injective
    change (ofOverFunctor S).map (g ≫ f) = (ofOverFunctor S).map (𝟙 q.overObj)
    apply (cancel_mono q.hom).mp
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.assoc, hf, hg]
  let e : p.overObj ≅ q.overObj := ⟨f, g, hfg, hgf⟩
  letI : IsIso f := e.isIso_hom
  exact inferInstanceAs (IsIso ((Over.forget S).map f))

set_option backward.isDefEq.respectTransparency false in
theorem decent_mono_residuePoint_map_of_mono_lift {S : Scheme.{u}} {X : AlgebraicSpace S}
    {T : Over S} (a : ofOver T ⟶ X) (p : Scheme.FieldValuedPoint T.left)
    (hp : Mono ((FieldValuedPoint.ofScheme p).map a).hom) :
    Mono ((FieldValuedPoint.ofScheme
      (Scheme.FieldValuedPoint.residuePoint p.image)).map a).hom := by
  let q := FieldValuedPoint.ofScheme p
  let r := FieldValuedPoint.ofScheme (Scheme.FieldValuedPoint.residuePoint p.image)
  letI : Mono (q.hom ≫ a) := hp
  letI : Mono q.hom := by
    refine ⟨fun f g hfg ↦ ?_⟩
    apply (cancel_mono (q.hom ≫ a)).mp
    simpa only [Category.assoc] using congrArg (fun k ↦ k ≫ a) hfg
  letI : Mono r.hom := by
    let m : r.overObj ⟶ T :=
      Over.homMk (T.left.fromSpecResidueField p.image) rfl
    haveI : Mono m := inferInstance
    haveI : Mono (yoneda.map m) := inferInstance
    exact ⟨fun f g hfg ↦ (cancel_mono (yoneda.map m)).mp hfg⟩
  have hqr : Points.mk q = Points.mk r := by
    apply (ofOver.pointsEquiv T).symm.injective
    rw [ofOver.pointsEquiv_symm_apply, ofOver.pointsEquiv_symm_apply]
    change (FieldValuedPoint.toScheme (FieldValuedPoint.ofScheme p)).image =
      (FieldValuedPoint.toScheme (FieldValuedPoint.ofScheme
        (Scheme.FieldValuedPoint.residuePoint p.image))).image
    rw [ofOver.fieldValuedPointEquiv_left_inv T p,
      ofOver.fieldValuedPointEquiv_left_inv T _, Scheme.FieldValuedPoint.image_residuePoint]
  obtain ⟨φ⟩ := (FieldValuedPoint.unique_factorization_of_mono
    (p := r) (q := q) inferInstance hqr.symm).1
  letI : IsIso φ.schemeHom := isIso_fieldSpectrumMap_of_mono
    (inferInstance : Mono r.hom) (inferInstance : Mono q.hom) φ
  let i : r.overObj ⟶ q.overObj := Over.homMk φ.schemeHom φ.fac_structure
  letI : IsIso ((Over.forget S).map i) := inferInstanceAs (IsIso φ.schemeHom)
  letI : IsIso i := isIso_of_reflects_iso i (Over.forget S)
  change Mono (r.hom ≫ a)
  have hi : yoneda.map i ≫ (q.hom ≫ a) = r.hom ≫ a := by
    rw [← Category.assoc]
    exact congrArg (fun k ↦ k ≫ a) φ.fac_hom
  rw [← hi]
  change Mono ((ofOverFunctor S).map i ≫ (q.hom ≫ a))
  exact mono_comp' (inferInstance : Mono ((ofOverFunctor S).map i)) hp

set_option backward.isDefEq.respectTransparency false in
theorem decent_mono_residuePoint_map_of_over_lift {S : Scheme.{u}} {X : AlgebraicSpace S}
    {T : Over S} (a : ofOver T ⟶ X) (p : FieldValuedPoint X) (hp : Mono p.hom)
    (l : p.overObj ⟶ T) (hl : ofOverMap l ≫ a = p.hom) :
    Mono ((FieldValuedPoint.ofScheme (Scheme.FieldValuedPoint.residuePoint
      (Scheme.FieldValuedPoint.of p.K l.left).image)).map a).hom := by
  let t : Scheme.FieldValuedPoint T.left := Scheme.FieldValuedPoint.of p.K l.left
  let e : (FieldValuedPoint.ofScheme t).overObj ≅ p.overObj :=
    Over.isoMk (Iso.refl _) (by
      change (𝟙 _) ≫ p.overObj.hom = l.left ≫ T.hom
      exact (Category.id_comp _).trans (Over.w l).symm)
  let l' : (FieldValuedPoint.ofScheme t).overObj ⟶ T := Over.homMk l.left rfl
  have hl' : l' = e.hom ≫ l := by
    apply Over.OverMorphism.ext
    change l.left = (𝟙 _) ≫ l.left
    exact (Category.id_comp _).symm
  have heq : ((FieldValuedPoint.ofScheme t).map a).hom =
      ofOverMap e.hom ≫ p.hom := by
    change yoneda.map l' ≫ a = yoneda.map e.hom ≫ p.hom
    rw [hl', Functor.map_comp, Category.assoc]
    exact congrArg (fun k ↦ yoneda.map e.hom ≫ k) hl
  apply decent_mono_residuePoint_map_of_mono_lift a t
  rw [heq]
  change Mono ((ofOverFunctor S).map e.hom ≫ p.hom)
  exact mono_comp' (inferInstance : Mono ((ofOverFunctor S).map e.hom)) hp

set_option backward.isDefEq.respectTransparency false in
theorem decent_exists_affine_refinement {S : Scheme.{u}} {X : AlgebraicSpace S}
    {x : Points X} (U : EtaleNeighborhood.Elementary X x) :
    ∃ W : EtaleNeighborhood.Elementary X x, IsAffine W.obj.scheme ∧
      ∃ i : EtaleNeighborhood.Elementary.Hom W U,
        AlgebraicGeometry.IsOpenImmersion i.schemeHom := by
  classical
  obtain ⟨R, f, hf, v, hv⟩ := Scheme.exists_Spec_apply_eq U.obj.point
  letI : AlgebraicGeometry.IsOpenImmersion f := hf
  let V : Over S := Over.mk (f ≫ U.obj.toOver.hom)
  let b : V ⟶ U.obj.toOver := Over.homMk f rfl
  letI : AlgebraicGeometry.Etale b.left := by
    change AlgebraicGeometry.Etale f
    infer_instance
  let a : ofOver V ⟶ X := ofOverMap b ≫ U.obj.hom
  let A : smallEtaleSite X := smallEtaleSite.mk a
    (smallEtaleSite.etale_precomp b U.obj.hom)
  let p := residuePoint U.obj
  have hrange : Set.range (U.obj.scheme.fromSpecResidueField U.obj.point) ⊆
      Set.range f := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.fromSpecResidueField_apply]
    exact ⟨v, hv⟩
  let l := AlgebraicGeometry.IsOpenImmersion.lift f
    (U.obj.scheme.fromSpecResidueField U.obj.point) hrange
  have hl : l ≫ f = U.obj.scheme.fromSpecResidueField U.obj.point :=
    AlgebraicGeometry.IsOpenImmersion.lift_fac f _ hrange
  let j : p.overObj ⟶ U.obj.toOver :=
    Over.homMk (U.obj.scheme.fromSpecResidueField U.obj.point) rfl
  let m : p.overObj ⟶ V := Over.homMk l (by
    change l ≫ (f ≫ U.obj.toOver.hom) =
      U.obj.scheme.fromSpecResidueField U.obj.point ≫ U.obj.toOver.hom
    rw [← Category.assoc, hl])
  have hmb : m ≫ b = j := by
    apply Over.OverMorphism.ext
    exact hl
  let t : Scheme.FieldValuedPoint V.left := Scheme.FieldValuedPoint.of p.K m.left
  have hb : b.left t.image = U.obj.point := by
    change f (l (IsLocalRing.closedPoint p.K)) = U.obj.point
    rw [← Scheme.Hom.comp_apply, hl]
    exact Scheme.fromSpecResidueField_apply U.obj.point _
  have ht : Points.mapOfOver a t.image = x := by
    change Points.map (ofOverMap b ≫ U.obj.hom)
      (ofOver.pointsEquiv V t.image) = x
    rw [Points.map_comp, ← ofOver.pointsEquiv_naturality b, hb]
    exact U.obj.2.2
  let N : EtaleNeighborhood X x := EtaleNeighborhood.of A t.image ht
  have hfac : ofOverMap m ≫ a = p.hom := by
    change yoneda.map m ≫ (yoneda.map b ≫ U.obj.hom) = yoneda.map j ≫ U.obj.hom
    rw [← Category.assoc, ← Functor.map_comp, hmb]
  have hN : N.IsElementary :=
    decent_mono_residuePoint_map_of_over_lift a p U.property m hfac
  let W : EtaleNeighborhood.Elementary X x :=
    EtaleNeighborhood.Elementary.of N hN
  let i : EtaleNeighborhood.Elementary.Hom W U :=
    EtaleNeighborhood.Elementary.Hom.of (EtaleNeighborhood.Hom.of
      (MorphismProperty.CostructuredArrow.homMk b trivial rfl) hb)
  exact ⟨W, inferInstanceAs (IsAffine (Spec R)), i, by
    change AlgebraicGeometry.IsOpenImmersion f
    infer_instance⟩

set_option backward.isDefEq.respectTransparency false in
theorem exists_affine_elementary {S : Scheme.{u}} (X : AlgebraicSpace S) [IsDecent X]
    (x : Points X) :
    ∃ U : EtaleNeighborhood X x,
      IsAffine U.scheme ∧ Points.mapOfOver U.hom ⁻¹' {x} = {U.point} ∧
        U.IsElementary := by
  obtain ⟨p, hpqc, hpmono, hpx⟩ := IsDecent.exists_quasiCompact_mono (X := X) x
  letI : QuasiCompact p.hom := hpqc
  letI : Mono p.hom := hpmono
  obtain ⟨𝒞⟩ := exists_affineEtaleZariskiCover X
  let O := 𝒞.cover.pullbackOpenCover p.hom
  let i := O.idx (IsLocalRing.closedPoint p.K)
  let h := (𝒞.cover.isOpenImmersion i).presheaf.rep
  let V := h.pullback p.hom
  obtain ⟨y, hy⟩ := O.covers (IsLocalRing.closedPoint p.K)
  have hy' : (h.snd p.hom).left y = IsLocalRing.closedPoint p.K := by
    have hy0 : O.f i y = IsLocalRing.closedPoint p.K := hy
    have hO : O.f i = (h.snd p.hom).left := by
      dsimp [O, h]
      exact ZariskiCover.pullbackOpenCover_f 𝒞.cover p.hom i
    rw [hO] at hy0
    exact hy0
  let q_i : ofOver V ⟶ 𝒞.cover.X i := h.fst p.hom
  have hcomp : q_i ≫ 𝒞.cover.f i = ofOverMap (h.snd p.hom) ≫ p.hom := by
    change h.fst p.hom ≫ 𝒞.cover.f i =
      yoneda.map (h.snd p.hom) ≫ p.hom
    exact (h.isPullback p.hom).w
  let Xi : OpenSubspace X :=
    ⟨𝒞.cover.X i, 𝒞.cover.f i, 𝒞.cover.isOpenImmersion i⟩
  letI : IsOpenImmersion Xi.ι := Xi.isOpenImmersion
  letI : Subsingleton p.overObj.left :=
    inferInstanceAs (Subsingleton (Spec (.of p.K)))
  letI : Subsingleton (Points (ofOver p.overObj)) :=
    ⟨fun a b => (ofOver.pointsEquiv p.overObj).symm.injective
      (Subsingleton.elim ((ofOver.pointsEquiv p.overObj).symm a)
        ((ofOver.pointsEquiv p.overObj).symm b))⟩
  have hpclosed :
      Points.map p.hom (ofOver.pointsEquiv p.overObj
        (IsLocalRing.closedPoint p.K)) = Points.mk p := by
    rw [ofOver.pointsEquiv_apply, Points.map_mk]
    apply Quotient.sound
    let q := @Scheme.FieldValuedPoint.residuePoint p.overObj.left
      (IsLocalRing.closedPoint p.K)
    exact ⟨{
      point := (FieldValuedPoint.ofScheme q).map p.hom
      left := FieldValuedPoint.Factorization.refl _
      right := {
        schemeHom := q.hom
        fac_structure := rfl
        fac_hom := by rfl } }⟩
  have hqi : Points.map Xi.ι (Points.map q_i (ofOver.pointsEquiv V y)) = x := by
    change Points.map (q_i ≫ Xi.ι) (ofOver.pointsEquiv V y) = x
    rw [hcomp, Points.map_comp, ← ofOver.pointsEquiv_naturality (h.snd p.hom), hy']
    rw [hpclosed, hpx]
  have hxin : x ∈ Xi.pointsSet := by
    rw [OpenSubspace.mem_pointsSet]
    refine ⟨Points.map q_i (ofOver.pointsEquiv V y), hqi⟩
  obtain ⟨l, hl⟩ := (OpenSubspace.exists_lift_iff_range_subset Xi p.hom).mpr (by
    intro z hz
    rcases hz with ⟨z, rfl⟩
    have hz : z = ofOver.pointsEquiv p.overObj (IsLocalRing.closedPoint p.K) :=
      Subsingleton.elim _ _
    rw [hz, hpclosed, hpx]
    exact hxin)
  let pXi : FieldValuedPoint Xi.X := FieldValuedPoint.of p.K p.structureHom l
  have hlp : pXi.hom ≫ Xi.ι = p.hom := hl
  let I := openInverseImage p.hom Xi.ι
  let s : ofOver p.overObj ⟶ I :=
    (openInverseImage_isPullback p.hom Xi.ι).lift (𝟙 _) l hl.symm
  have hs1 : s ≫ openInverseImageι p.hom Xi.ι = 𝟙 _ :=
    (openInverseImage_isPullback p.hom Xi.ι).lift_fst _ _ hl.symm
  have hs2 : s ≫ openInverseImageTo p.hom Xi.ι = l :=
    (openInverseImage_isPullback p.hom Xi.ι).lift_snd _ _ hl.symm
  have hinvl : openInverseImageι p.hom Xi.ι ≫ l = openInverseImageTo p.hom Xi.ι := by
    apply (cancel_mono Xi.ι).mp
    calc
      openInverseImageι p.hom Xi.ι ≫ l ≫ Xi.ι =
          openInverseImageι p.hom Xi.ι ≫ p.hom := by rw [hl]
      _ = openInverseImageTo p.hom Xi.ι ≫ Xi.ι := openInverseImage_condition _ _
  let e : ofOver p.overObj ≅ I :=
    { hom := s
      inv := openInverseImageι p.hom Xi.ι
      hom_inv_id := hs1
      inv_hom_id := by
        apply (openInverseImage_isPullback p.hom Xi.ι).hom_ext
        · simp [Category.assoc, hs1]
        · simp [Category.assoc, hs2, hinvl] }
  letI : IsIso s := e.isIso_hom
  have hqcTo : QuasiCompact (openInverseImageTo p.hom Xi.ι) :=
    QuasiCompact.of_isPullback
      (openInverseImage_isPullback p.hom Xi.ι) hpqc
  have hlqc : QuasiCompact l := by
    rw [← hs2]
    infer_instance
  letI : QuasiCompact pXi.hom := hlqc
  letI : IsAffine (𝒞.affine i).left := 𝒞.isAffine i
  letI : IsQuasiCompact Xi.X := by
    exact isQuasiCompact_of_affineEtale (𝒞.atlas i) (𝒞.etale i)
      (𝒞.locallySurjective i)
  obtain ⟨F⟩ := exists_schemeStratumFiltration Xi.X
  obtain ⟨n, hn⟩ := F.quasiCompactFieldPoint_mem_stratum pXi hlqc
  letI : Subsingleton pXi.overObj.left :=
    inferInstanceAs (Subsingleton (Spec (.of pXi.K)))
  letI : AlgebraicGeometry.IsReduced pXi.overObj.left := by
    change AlgebraicGeometry.IsReduced (Spec (.of pXi.K))
    infer_instance
  letI : Subsingleton (Points (ofOver pXi.overObj)) :=
    ⟨fun a b => (ofOver.pointsEquiv pXi.overObj).symm.injective
      (Subsingleton.elim ((ofOver.pointsEquiv pXi.overObj).symm a)
        ((ofOver.pointsEquiv pXi.overObj).symm b))⟩
  letI : IsReduced (ofOver pXi.overObj) := by infer_instance
  have hmk (r : pXi.overObj.left) :
      Points.map pXi.hom (ofOver.pointsEquiv pXi.overObj r) = Points.mk pXi := by
    rw [ofOver.pointsEquiv_apply, Points.map_mk]
    let q := @Scheme.FieldValuedPoint.residuePoint pXi.overObj.left r
    exact Quotient.sound ⟨{
      point := (FieldValuedPoint.ofScheme q).map pXi.hom
      left := FieldValuedPoint.Factorization.refl _
      right := {
        schemeHom := q.hom
        fac_structure := rfl
        fac_hom := by rfl } }⟩
  have hstage_range : Set.range (Points.map pXi.hom) ⊆
      (F.openStage n).pointsSet := by
    intro z hz
    rcases hz with ⟨z, rfl⟩
    have hz0 : z = ofOver.pointsEquiv pXi.overObj
        (IsLocalRing.closedPoint pXi.K) := Subsingleton.elim _ _
    rw [hz0, hmk]
    exact hn.1
  obtain ⟨stage, hstage⟩ :=
    (OpenSubspace.exists_lift_iff_range_subset (F.openStage n) pXi.hom).mpr hstage_range
  let T := reducedStratum F.openStage n
  have hstageT_range : Set.range (Points.map stage) ⊆ T.pointsSet := by
    intro z hz
    rcases hz with ⟨z, rfl⟩
    rw [reducedStratum_pointsSet]
    change Points.map ((F.openStage n).ι) (Points.map stage z) ∈
      stratumPoints F.openStage n
    rw [← Points.map_comp, hstage]
    have hz0 : z = ofOver.pointsEquiv pXi.overObj
        (IsLocalRing.closedPoint pXi.K) := Subsingleton.elim _ _
    rw [hz0, hmk]
    exact hn
  obtain ⟨stageT, hstageT⟩ :=
    (ClosedSubspace.exists_lift_iff_range_subset T stage).mpr (by
      simpa [ClosedSubspace.pointsSet_eq] using hstageT_range)
  letI := F.isIso_cover_stratum n
  letI : Etale (F.cover n) := F.etale_cover n
  letI : IsOpenImmersion (F.openStage n).ι := (F.openStage n).isOpenImmersion
  let P : AlgebraicSpace S :=
    Limits.pullback (C := AlgebraicSpace S) (F.cover n) T.ι
  let q : ofOver pXi.overObj ⟶ P :=
    stageT ≫ inv (Limits.pullback.snd (C := AlgebraicSpace S) (F.cover n) T.ι)
  have hqT : q ≫ Limits.pullback.snd (C := AlgebraicSpace S) (F.cover n) T.ι = stageT := by
    dsimp [q]
    simp
  let lV : pXi.overObj ⟶ F.schemeStage n :=
    Yoneda.fullyFaithful.preimage
      (q ≫ Limits.pullback.fst (C := AlgebraicSpace S) (F.cover n) T.ι :
        yoneda.obj pXi.overObj ⟶ yoneda.obj (F.schemeStage n))
  have hlV_map : ofOverMap lV =
      q ≫ Limits.pullback.fst (C := AlgebraicSpace S) (F.cover n) T.ι :=
    Yoneda.fullyFaithful.map_preimage _
  have hlV : ofOverMap lV ≫ F.cover n = stage := by
    rw [hlV_map]
    calc
      q ≫ Limits.pullback.fst (C := AlgebraicSpace S) (F.cover n) T.ι ≫ F.cover n =
          q ≫ (Limits.pullback.fst (C := AlgebraicSpace S) (F.cover n) T.ι ≫ F.cover n) := by simp
      _ = q ≫ (Limits.pullback.snd (C := AlgebraicSpace S) (F.cover n) T.ι ≫ T.ι) := by
        rw [Limits.pullback.condition]
      _ = (q ≫ Limits.pullback.snd (C := AlgebraicSpace S) (F.cover n) T.ι) ≫ T.ι := by simp
      _ = stageT ≫ T.ι := by rw [hqT]
      _ = stage := hstageT
  let a : ofOver (F.schemeStage n) ⟶ Xi.X :=
    F.cover n ≫ (F.openStage n).ι
  have ha : Etale a := by
    change Etale (F.cover n ≫ (F.openStage n).ι)
    infer_instance
  let aX : ofOver (F.schemeStage n) ⟶ X := a ≫ Xi.ι
  have haX : Etale aX := by
    change Etale ((F.cover n ≫ (F.openStage n).ι) ≫ Xi.ι)
    infer_instance
  have hfac : ofOverMap lV ≫ a = pXi.hom := by
    change (ofOverMap lV ≫ F.cover n) ≫ (F.openStage n).ι = pXi.hom
    rw [hlV, hstage]
  have hfacX : ofOverMap lV ≫ aX = p.hom := by
    change (ofOverMap lV ≫ a) ≫ Xi.ι = p.hom
    rw [hfac]
    exact hlp
  let r0 : Scheme.FieldValuedPoint pXi.overObj.left :=
    Scheme.FieldValuedPoint.of pXi.K (𝟙 _)
  have hmp (r : p.overObj.left) :
      Points.map p.hom (ofOver.pointsEquiv p.overObj r) = Points.mk p := by
    rw [ofOver.pointsEquiv_apply, Points.map_mk]
    let q := @Scheme.FieldValuedPoint.residuePoint p.overObj.left r
    exact Quotient.sound ⟨{
      point := (FieldValuedPoint.ofScheme q).map p.hom
      left := FieldValuedPoint.Factorization.refl _
      right := {
        schemeHom := q.hom
        fac_structure := rfl
        fac_hom := by rfl } }⟩
  have hmapXi : Points.map Xi.ι (Points.mk pXi) = x := by
    calc
      Points.map Xi.ι (Points.mk pXi) =
          Points.map Xi.ι (Points.map pXi.hom
            (ofOver.pointsEquiv pXi.overObj r0.image)) := by rw [hmk]
      _ = Points.map p.hom (ofOver.pointsEquiv p.overObj r0.image) := by
        rw [← Points.map_comp, hlp]
        change Points.map p.hom (ofOver.pointsEquiv p.overObj r0.image) =
          Points.map p.hom (ofOver.pointsEquiv p.overObj r0.image)
        rfl
      _ = x := by rw [hmp, hpx]
  let t : Scheme.FieldValuedPoint (F.schemeStage n).left :=
    Scheme.FieldValuedPoint.of pXi.K lV.left
  have ht : t.image = lV.left r0.image := by
    have hr0 : r0.hom (IsLocalRing.closedPoint r0.K) =
        IsLocalRing.closedPoint pXi.K := by
      exact Subsingleton.elim _ _
    change lV.left (IsLocalRing.closedPoint pXi.K) =
      lV.left (r0.hom (IsLocalRing.closedPoint r0.K))
    rw [hr0]
  have htX : Points.mapOfOver aX t.image = x := by
    change Points.map aX (ofOver.pointsEquiv (F.schemeStage n) t.image) = x
    change Points.map (a ≫ Xi.ι) (ofOver.pointsEquiv (F.schemeStage n) t.image) = x
    rw [Points.map_comp, ht]
    have hpoint :
        Points.map a (ofOver.pointsEquiv (F.schemeStage n) (lV.left r0.image)) =
          Points.map (ofOverMap lV ≫ a) (ofOver.pointsEquiv pXi.overObj r0.image) := by
      rw [ofOver.pointsEquiv_naturality lV r0.image, ← Points.map_comp]
    rw [hpoint, hfac, hmk, hmapXi]
  let A : smallEtaleSite X := smallEtaleSite.mk aX haX
  let N : EtaleNeighborhood X x := EtaleNeighborhood.of A t.image htX
  have hN : N.IsElementary :=
    decent_mono_residuePoint_map_of_over_lift aX p hpmono lV hfacX
  have hNfiber : Points.mapOfOver N.hom ⁻¹' {x} = {N.point} := by
    ext z
    constructor
    · intro hz
      have hzX : Points.map aX (ofOver.pointsEquiv (F.schemeStage n) z) = x := by
        have hz0 := Set.mem_singleton_iff.mp hz
        change Points.map aX (ofOver.pointsEquiv (F.schemeStage n) z) = x at hz0
        exact hz0
      have hpointXi : Points.map a (ofOver.pointsEquiv (F.schemeStage n) z) =
          Points.mk pXi := by
        apply (Points.map_injective_of_mono Xi.ι)
        rw [← Points.map_comp]
        change Points.map aX (ofOver.pointsEquiv (F.schemeStage n) z) =
          Points.map Xi.ι (Points.mk pXi)
        rw [hzX, hmapXi]
      have hpointC : Points.map (F.cover n)
          (ofOver.pointsEquiv (F.schemeStage n) z) ∈ T.pointsSet := by
        rw [reducedStratum_pointsSet]
        change Points.map ((F.openStage n).ι)
            (Points.map (F.cover n) (ofOver.pointsEquiv (F.schemeStage n) z)) ∈
          stratumPoints F.openStage n
        rw [← Points.map_comp]
        change Points.map a (ofOver.pointsEquiv (F.schemeStage n) z) ∈
          stratumPoints F.openStage n
        exact hpointXi ▸ hn
      obtain ⟨u, hu⟩ := (ClosedSubspace.mem_pointsSet T).mp hpointC
      letI : IsClosedImmersion T.ι := T.isClosedImmersion
      have hpointC_eq : Points.map (F.cover n)
          (ofOver.pointsEquiv (F.schemeStage n) z) =
          Points.map stage (ofOver.pointsEquiv pXi.overObj r0.image) := by
        apply (Points.map_injective_of_mono (F.openStage n).ι)
        calc
          Points.map ((F.openStage n).ι)
              (Points.map (F.cover n) (ofOver.pointsEquiv (F.schemeStage n) z)) =
              Points.map a (ofOver.pointsEquiv (F.schemeStage n) z) := by
                rw [← Points.map_comp]
          _ = Points.mk pXi := hpointXi
          _ = Points.map pXi.hom (ofOver.pointsEquiv pXi.overObj r0.image) :=
            (hmk _).symm
          _ = Points.map (stage ≫ (F.openStage n).ι)
              (ofOver.pointsEquiv pXi.overObj r0.image) := by
                rw [hstage]
          _ = Points.map ((F.openStage n).ι)
              (Points.map stage (ofOver.pointsEquiv pXi.overObj r0.image)) := by
                rw [Points.map_comp]
      have hu_stageT : u = Points.map stageT
          (ofOver.pointsEquiv pXi.overObj r0.image) := by
        apply (Points.map_injective_of_mono T.ι)
        calc
          Points.map T.ι u = Points.map (F.cover n)
              (ofOver.pointsEquiv (F.schemeStage n) z) := hu
          _ = Points.map stage (ofOver.pointsEquiv pXi.overObj r0.image) := hpointC_eq
          _ = Points.map T.ι (Points.map stageT
              (ofOver.pointsEquiv pXi.overObj r0.image)) := by
                rw [← Points.map_comp, hstageT]
      have hP : IsPullback
          (Limits.pullback.fst (C := AlgebraicSpace S) (F.cover n) T.ι)
          (Limits.pullback.snd (C := AlgebraicSpace S) (F.cover n) T.ι)
          (F.cover n) T.ι := IsPullback.of_hasPullback _ _
      obtain ⟨w, hwfst, hwsnd⟩ :=
        AlgebraicGeometry.AlgebraicSpace.Points.exists_of_map_eq hP
          (ofOver.pointsEquiv (F.schemeStage n) z) u hu.symm
      have hw_eq : w = Points.map q
          (ofOver.pointsEquiv pXi.overObj r0.image) := by
        apply (Points.map_injective_of_mono
          (Limits.pullback.snd (C := AlgebraicSpace S) (F.cover n) T.ι))
        calc
          Points.map (Limits.pullback.snd (C := AlgebraicSpace S) (F.cover n) T.ι) w = u := hwsnd
          _ = Points.map stageT (ofOver.pointsEquiv pXi.overObj r0.image) := hu_stageT
          _ = Points.map (Limits.pullback.snd (C := AlgebraicSpace S) (F.cover n) T.ι)
              (Points.map q (ofOver.pointsEquiv pXi.overObj r0.image)) := by
                rw [← Points.map_comp, hqT]
      have hzpt : ofOver.pointsEquiv (F.schemeStage n) z =
          ofOver.pointsEquiv (F.schemeStage n) t.image := by
        calc
          ofOver.pointsEquiv (F.schemeStage n) z =
              Points.map (Limits.pullback.fst (C := AlgebraicSpace S) (F.cover n) T.ι) w :=
            hwfst.symm
          _ = Points.map (Limits.pullback.fst (C := AlgebraicSpace S) (F.cover n) T.ι)
              (Points.map q (ofOver.pointsEquiv pXi.overObj r0.image)) := by rw [hw_eq]
          _ = Points.map (q ≫ Limits.pullback.fst (C := AlgebraicSpace S)
              (F.cover n) T.ι) (ofOver.pointsEquiv pXi.overObj r0.image) := by
                rw [← Points.map_comp]
          _ = Points.map (ofOverMap lV)
              (ofOver.pointsEquiv pXi.overObj r0.image) := by rw [hlV_map]
          _ = ofOver.pointsEquiv (F.schemeStage n) (lV.left r0.image) :=
            (ofOver.pointsEquiv_naturality lV r0.image).symm
          _ = ofOver.pointsEquiv (F.schemeStage n) t.image := by rw [ht]
      have hz' : z = t.image := (ofOver.pointsEquiv (F.schemeStage n)).injective hzpt
      simpa [N] using hz'
    · intro hz
      have hz' : z = N.point := Set.mem_singleton_iff.mp hz
      subst z
      change Points.map aX (ofOver.pointsEquiv (F.schemeStage n) t.image) = x
      exact htX
  let E : EtaleNeighborhood.Elementary X x :=
    EtaleNeighborhood.Elementary.of N hN
  obtain ⟨W, hWA, i, hi⟩ := decent_exists_affine_refinement E
  refine ⟨W.obj, hWA, ?_, W.isElementary⟩
  ext z
  constructor
  · intro hz
    have hmap_i (y : W.obj.scheme) :
        Points.mapOfOver E.obj.hom (i.schemeHom y) =
          Points.mapOfOver W.obj.hom y := by
      change Points.map E.obj.hom (ofOver.pointsEquiv E.obj.toOver
          (i.overHom.left y)) =
        Points.map W.obj.hom (ofOver.pointsEquiv W.obj.toOver y)
      calc
        Points.map E.obj.hom (ofOver.pointsEquiv E.obj.toOver (i.overHom.left y)) =
            Points.map E.obj.hom (Points.map (ofOverMap i.overHom)
              (ofOver.pointsEquiv W.obj.toOver y)) := by
                rw [ofOver.pointsEquiv_naturality i.overHom y]
        _ = Points.map (ofOverMap i.overHom ≫ E.obj.hom)
              (ofOver.pointsEquiv W.obj.toOver y) := by rw [Points.map_comp]
        _ = Points.map W.obj.hom (ofOver.pointsEquiv W.obj.toOver y) := by
              rw [i.over_fac]
    have hzN : Points.mapOfOver E.obj.hom (i.schemeHom z) = x := by
      rw [hmap_i]
      exact (Set.mem_singleton_iff.mp hz)
    have hzN' : i.schemeHom z = E.obj.point := by
      have hzmem : i.schemeHom z ∈ Points.mapOfOver E.obj.hom ⁻¹' {x} :=
        (Set.mem_preimage).2 (Set.mem_singleton_iff.mpr hzN)
      have hNfiberE : Points.mapOfOver E.obj.hom ⁻¹' {x} = {E.obj.point} := by
        dsimp [E]
        exact hNfiber
      rw [hNfiberE] at hzmem
      exact Set.mem_singleton_iff.mp hzmem
    have hi_point : i.schemeHom W.obj.point = E.obj.point := i.map_point
    letI : AlgebraicGeometry.IsOpenImmersion i.schemeHom := hi
    have hz' : z = W.obj.point :=
      i.schemeHom.isOpenEmbedding.injective (hzN'.trans hi_point.symm)
    simpa using hz'
  · intro hz
    have hz' : z = W.obj.point := Set.mem_singleton_iff.mp hz
    subst z
    exact (Set.mem_preimage).2 (Set.mem_singleton_iff.mpr W.obj.map_point)


/-- A decent algebraic space has a nonempty category of elementary étale
neighbourhoods at every point. -/
theorem nonempty_elementary {S : Scheme.{u}} (X : AlgebraicSpace S) [IsDecent X]
    (x : Points X) : Nonempty (Elementary X x) := by
  obtain ⟨U, _, _, hU⟩ := exists_affine_elementary X x
  exact ⟨Elementary.of U hU⟩

set_option backward.isDefEq.respectTransparency false in
/-- An étale neighbourhood of a point of a decent algebraic space is elementary
if and only if a factorization of `Spec(κ(u)) ⟶ X` through `Spec(κ(x)) ⟶ X`
is an isomorphism of source spectra, equivalently if `κ(x) ⟶ κ(u)` is an
isomorphism. -/
theorem isElementary_iff_isIso_residueFactor {S : Scheme.{u}} {X : AlgebraicSpace S}
    [IsDecent X] {x : Points X} (U : EtaleNeighborhood X x)
    (φ : FieldValuedPoint.Factorization (residuePoint U)
      (FieldValuedPoint.residuePoint x)) :
    U.IsElementary ↔ IsIso φ.schemeHom := by
  letI : Mono (FieldValuedPoint.residuePoint x).hom :=
    (FieldValuedPoint.residuePoint_spec x).2.1
  constructor
  · intro hU
    letI : Mono (residuePoint U).hom := hU
    exact isIso_fieldSpectrumMap_of_mono hU
      (FieldValuedPoint.residuePoint_spec x).2.1 φ
  · intro hφ
    letI := hφ
    let f : (residuePoint U).overObj ⟶ (FieldValuedPoint.residuePoint x).overObj :=
      Over.homMk φ.schemeHom φ.fac_structure
    letI : IsIso ((Over.forget S).map f) := hφ
    letI : IsIso f := isIso_of_reflects_iso f (Over.forget S)
    change Mono (residuePoint U).hom
    rw [← φ.fac_hom]
    change Mono ((ofOverFunctor S).map f ≫ (FieldValuedPoint.residuePoint x).hom)
    letI : IsIso ((ofOverFunctor S).map f) := by infer_instance
    letI : Mono ((ofOverFunctor S).map f) := by infer_instance
    exact mono_comp' (inferInstance : Mono ((ofOverFunctor S).map f))
      (FieldValuedPoint.residuePoint_spec x).2.1

end AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood
