module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Category.ULift
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleFromScheme
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood.Decent

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

@[expose] public section

namespace AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood.Elementary

set_option backward.isDefEq.respectTransparency false in
/-- A monomorphic field-valued lift makes the residue-field point of its image
monomorphic as well. The image is the actual image of the supplied scheme map. -/
theorem mono_residuePoint_map_of_mono_lift {S : Scheme.{u}} {X : AlgebraicSpace S}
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
/-- An actual lift of a monomorphic field-valued point through a scheme gives
an elementary residue-field point at the image of the lift. -/
theorem mono_residuePoint_map_of_over_lift {S : Scheme.{u}} {X : AlgebraicSpace S}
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
  apply mono_residuePoint_map_of_mono_lift a t
  rw [heq]
  change Mono ((ofOverFunctor S).map e.hom ≫ p.hom)
  exact mono_comp' (inferInstance : Mono ((ofOverFunctor S).map e.hom)) hp

set_option backward.isDefEq.respectTransparency false in
/-- An elementary neighbourhood has an affine elementary refinement, obtained
by lifting its residue-field point into an affine open containing its selected point. -/
theorem exists_affine_refinement {S : Scheme.{u}} {X : AlgebraicSpace S}
    {x : Points X} (U : Elementary X x) :
    ∃ W : Elementary X x, IsAffine W.obj.scheme ∧ Nonempty (W ⟶ U) := by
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
    change Points.map (ofOverMap b ≫ U.obj.hom) (ofOver.pointsEquiv V t.image) = x
    rw [Points.map_comp, ← ofOver.pointsEquiv_naturality b, hb]
    exact U.obj.2.2
  let N : EtaleNeighborhood X x := EtaleNeighborhood.of A t.image ht
  have hfac : ofOverMap m ≫ a = p.hom := by
    change yoneda.map m ≫ (yoneda.map b ≫ U.obj.hom) = yoneda.map j ≫ U.obj.hom
    rw [← Category.assoc, ← Functor.map_comp, hmb]
  have hN : N.IsElementary := mono_residuePoint_map_of_over_lift a p U.property m hfac
  let W : Elementary X x := Elementary.of N hN
  exact ⟨W, inferInstanceAs (IsAffine (Spec R)),
    ⟨Hom.of (EtaleNeighborhood.Hom.of
      (MorphismProperty.CostructuredArrow.homMk b trivial rfl) hb)⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Two elementary neighbourhoods have a common refinement. Its selected point
comes from the factorization of their monomorphic residue-field representatives,
so both projections preserve the specified points. No decency assumption is
needed once the two elementary neighbourhoods have been supplied. -/
theorem exists_common_refinement {S : Scheme.{u}} {X : AlgebraicSpace S}
    {x : Points X} (U V : Elementary X x) :
    ∃ W : Elementary X x, Nonempty (W ⟶ U) ∧ Nonempty (W ⟶ V) := by
  classical
  have hV : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf V.obj.hom := by
    have h := V.obj.toSite.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale V.obj.toOver)
    simpa only [Category.id_comp] using h
  let h := hV.rep
  let R := h.pullback U.obj.hom
  let b : R ⟶ U.obj.toOver := h.snd U.obj.hom
  let c : R ⟶ V.obj.toOver := h.fst' U.obj.hom
  letI : AlgebraicGeometry.Etale b.left := hV.property_snd U.obj.hom
  let a : ofOver R ⟶ X := ofOverMap b ≫ U.obj.hom
  let A : smallEtaleSite X := smallEtaleSite.mk a
    (smallEtaleSite.etale_precomp b U.obj.hom)
  let p := residuePoint U.obj
  let q := residuePoint V.obj
  obtain ⟨φ⟩ := (FieldValuedPoint.unique_factorization_of_mono
    (p := p) (q := q) V.property
    ((residuePoint_mk U.obj).trans (residuePoint_mk V.obj).symm)).1
  let j : p.overObj ⟶ U.obj.toOver :=
    Over.homMk (U.obj.scheme.fromSpecResidueField U.obj.point) rfl
  let k : q.overObj ⟶ V.obj.toOver :=
    Over.homMk (V.obj.scheme.fromSpecResidueField V.obj.point) rfl
  let i : p.overObj ⟶ V.obj.toOver :=
    Over.homMk φ.schemeHom φ.fac_structure ≫ k
  have hij : yoneda.map i ≫ V.obj.hom = yoneda.map j ≫ U.obj.hom := by
    change yoneda.map (Over.homMk φ.schemeHom φ.fac_structure ≫ k) ≫ V.obj.hom = p.hom
    rw [Functor.map_comp, Category.assoc]
    exact φ.fac_hom
  let l : p.overObj ⟶ R := h.lift' i j hij
  let t : Scheme.FieldValuedPoint R.left := Scheme.FieldValuedPoint.of p.K l.left
  have hlb : l ≫ b = j := h.lift'_snd i j hij
  have hlc : l ≫ c = i := h.lift'_fst i j hij
  have hb : b.left t.image = U.obj.point := by
    change b.left (l.left (IsLocalRing.closedPoint p.K)) = U.obj.point
    rw [← Scheme.Hom.comp_apply]
    change (l ≫ b).left _ = _
    rw [hlb]
    exact Scheme.fromSpecResidueField_apply U.obj.point _
  have hc : c.left t.image = V.obj.point := by
    change c.left (l.left (IsLocalRing.closedPoint p.K)) = V.obj.point
    rw [← Scheme.Hom.comp_apply]
    change (l ≫ c).left _ = _
    rw [hlc]
    change k.left (φ.schemeHom _) = V.obj.point
    exact Scheme.fromSpecResidueField_apply V.obj.point _
  have ht : Points.mapOfOver a t.image = x := by
    change Points.map (ofOverMap b ≫ U.obj.hom) (ofOver.pointsEquiv R t.image) = x
    rw [Points.map_comp]
    rw [← ofOver.pointsEquiv_naturality b, hb]
    exact U.obj.2.2
  let N : EtaleNeighborhood X x := EtaleNeighborhood.of A t.image ht
  have hfac : ofOverMap l ≫ a = p.hom := by
    change (yoneda.map l ≫ (yoneda.map b ≫ U.obj.hom)) = yoneda.map j ≫ U.obj.hom
    rw [← Category.assoc, ← Functor.map_comp, hlb]
  have hN : N.IsElementary := mono_residuePoint_map_of_over_lift a p U.property l hfac
  let W : Elementary X x := Elementary.of N hN
  have cw : ofOverMap c ≫ V.obj.hom = a := (h.isPullback' U.obj.hom).w
  refine ⟨W, ⟨Hom.of (EtaleNeighborhood.Hom.of
    (MorphismProperty.CostructuredArrow.homMk b trivial rfl) hb)⟩,
    ⟨Hom.of (EtaleNeighborhood.Hom.of
      (MorphismProperty.CostructuredArrow.homMk c trivial cw) hc)⟩⟩

/-- Two elementary neighbourhoods have an affine elementary common refinement. -/
theorem exists_affine_common_refinement {S : Scheme.{u}} {X : AlgebraicSpace S}
    {x : Points X} (U V : Elementary X x) :
    ∃ W : Elementary X x, IsAffine W.obj.scheme ∧
      Nonempty (W ⟶ U) ∧ Nonempty (W ⟶ V) := by
  obtain ⟨W, ⟨f⟩, ⟨g⟩⟩ := exists_common_refinement U V
  obtain ⟨A, hA, ⟨i⟩⟩ := exists_affine_refinement W
  exact ⟨A, hA, ⟨i ≫ f⟩, ⟨i ≫ g⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Parallel pointed maps agree on the residue-field spectrum of their source.
The elementary condition on the target is essential here. -/
theorem residue_precomp_eq {S : Scheme.{u}} {X : AlgebraicSpace S}
    {x : Points X} {U V : Elementary X x} (f g : U ⟶ V) :
    U.obj.scheme.fromSpecResidueField U.obj.point ≫ (Hom.schemeHom f) =
      U.obj.scheme.fromSpecResidueField U.obj.point ≫ (Hom.schemeHom g) := by
  let p := residuePoint U.obj
  let q := residuePoint V.obj
  let j : p.overObj ⟶ U.obj.toOver :=
    Over.homMk (U.obj.scheme.fromSpecResidueField U.obj.point) rfl
  let k : q.overObj ⟶ V.obj.toOver :=
    Over.homMk (V.obj.scheme.fromSpecResidueField V.obj.point) rfl
  have factor (a : U ⟶ V) :
      ∃ l : p.overObj ⟶ q.overObj, l ≫ k = j ≫ (Hom.overHom a) := by
    let r := Spec.map ((Hom.schemeHom a).residueFieldMap U.obj.point) ≫
      Spec.map (V.obj.scheme.residueFieldCongr (Hom.map_point a).symm).hom
    have hr : r ≫ V.obj.scheme.fromSpecResidueField V.obj.point =
        U.obj.scheme.fromSpecResidueField U.obj.point ≫ (Hom.schemeHom a) := by
      dsimp [r]
      rw [Category.assoc, Scheme.residueFieldCongr_fromSpecResidueField,
        Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    refine ⟨Over.homMk r ?_, ?_⟩
    · change r ≫ (V.obj.scheme.fromSpecResidueField V.obj.point ≫
          V.obj.toOver.hom) = U.obj.scheme.fromSpecResidueField U.obj.point ≫
          U.obj.toOver.hom
      rw [← Category.assoc, hr, Category.assoc]
      exact congrArg (fun t ↦ U.obj.scheme.fromSpecResidueField U.obj.point ≫ t)
        (Over.w (Hom.overHom a))
    · apply Over.OverMorphism.ext
      exact hr
  obtain ⟨lf, hlf⟩ := factor f
  obtain ⟨lg, hlg⟩ := factor g
  have fac (a : U ⟶ V) (l : p.overObj ⟶ q.overObj)
      (hl : l ≫ k = j ≫ (Hom.overHom a)) : ofOverMap l ≫ q.hom = p.hom := by
    change yoneda.map l ≫ (yoneda.map k ≫ V.obj.hom) =
      yoneda.map j ≫ U.obj.hom
    rw [← Category.assoc, ← Functor.map_comp, hl, Functor.map_comp, Category.assoc]
    apply congrArg (fun t ↦ yoneda.map j ≫ t)
    change ofOverMap (Hom.overHom a) ≫ V.obj.hom = U.obj.hom
    exact Hom.over_fac a
  letI : Mono q.hom := V.property
  have he : lf = lg := by
    apply yoneda.map_injective
    change ofOverMap lf = ofOverMap lg
    apply (cancel_mono q.hom).mp
    exact (fac f lf hlf).trans (fac g lg hlg).symm
  have h : j ≫ (Hom.overHom f) = j ≫ (Hom.overHom g) := by rw [← hlf, ← hlg, he]
  exact congrArg (fun t ↦ t.left) h

set_option backward.isDefEq.respectTransparency false in
/-- Parallel maps of elementary neighbourhoods admit an elementary equalizing
refinement. We pull back the two graph sections of the representable étale
base change; the residue-field spectrum lifts because the sections agree there. -/
theorem exists_equalizing_refinement {S : Scheme.{u}} {X : AlgebraicSpace S}
    {x : Points X} {U V : Elementary X x} (f g : U ⟶ V) :
    ∃ (W : Elementary X x) (i : W ⟶ U), i ≫ f = i ≫ g := by
  have hV : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf V.obj.hom := by
    have h := V.obj.toSite.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale V.obj.toOver)
    simpa only [Category.id_comp] using h
  let h := hV.rep
  let R := h.pullback U.obj.hom
  let b : R ⟶ U.obj.toOver := h.snd U.obj.hom
  let c : R ⟶ V.obj.toOver := h.fst' U.obj.hom
  let sf : U.obj.toOver ⟶ R := h.lift' (Hom.overHom f) (𝟙 _) (by
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    change ofOverMap (Hom.overHom f) ≫ V.obj.hom = U.obj.hom
    exact Hom.over_fac f)
  let sg : U.obj.toOver ⟶ R := h.lift' (Hom.overHom g) (𝟙 _) (by
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    change ofOverMap (Hom.overHom g) ≫ V.obj.hom = U.obj.hom
    exact Hom.over_fac g)
  have hfb : sf ≫ b = 𝟙 _ := h.lift'_snd _ _ _
  have hgb : sg ≫ b = 𝟙 _ := h.lift'_snd _ _ _
  have hfc : sf ≫ c = (Hom.overHom f) := h.lift'_fst _ _ _
  have hgc : sg ≫ c = (Hom.overHom g) := h.lift'_fst _ _ _
  letI : AlgebraicGeometry.Etale b.left := hV.property_snd U.obj.hom
  letI : AlgebraicGeometry.Etale (sf.left ≫ b.left) := by
    change AlgebraicGeometry.Etale (sf ≫ b).left
    rw [hfb]
    infer_instance
  letI : AlgebraicGeometry.Etale sf.left := AlgebraicGeometry.Etale.of_comp sf.left b.left
  let E := Limits.pullback sf sg
  let e : E ⟶ U.obj.toOver := Limits.pullback.snd sf sg
  letI : AlgebraicGeometry.Etale e.left :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale)
      ((IsPullback.of_hasPullback sf sg).map (Over.forget S))
      (inferInstance : AlgebraicGeometry.Etale sf.left)
  have hef : Limits.pullback.fst sf sg = e := by
    have he := congrArg (fun t ↦ t ≫ b) (Limits.pullback.condition (f := sf) (g := sg))
    simpa only [Category.assoc, hfb, hgb, Category.comp_id] using he
  have heq : e ≫ (Hom.overHom f) = e ≫ (Hom.overHom g) := by
    rw [← hfc, ← hgc, ← Category.assoc, ← Category.assoc, ← hef]
    rw [Limits.pullback.condition, hef]
  let p := residuePoint U.obj
  let j : p.overObj ⟶ U.obj.toOver :=
    Over.homMk (U.obj.scheme.fromSpecResidueField U.obj.point) rfl
  have hj : j ≫ sf = j ≫ sg := by
    apply h.hom_ext'
    · change j ≫ sf ≫ c = j ≫ sg ≫ c
      rw [hfc, hgc]
      apply Over.OverMorphism.ext
      exact residue_precomp_eq f g
    · change j ≫ sf ≫ b = j ≫ sg ≫ b
      rw [hfb, hgb]
  let l : p.overObj ⟶ E := Limits.pullback.lift j j hj
  have hle : l ≫ e = j := Limits.pullback.lift_snd _ _ _
  let t : Scheme.FieldValuedPoint E.left := Scheme.FieldValuedPoint.of p.K l.left
  have ht : e.left t.image = U.obj.point := by
    change e.left (l.left (IsLocalRing.closedPoint p.K)) = U.obj.point
    rw [← Scheme.Hom.comp_apply]
    change (l ≫ e).left _ = _
    rw [hle]
    exact Scheme.fromSpecResidueField_apply U.obj.point _
  let a : ofOver E ⟶ X := ofOverMap e ≫ U.obj.hom
  let A : smallEtaleSite X := smallEtaleSite.mk a (smallEtaleSite.etale_precomp e U.obj.hom)
  have htx : Points.mapOfOver a t.image = x := by
    change Points.map (ofOverMap e ≫ U.obj.hom) (ofOver.pointsEquiv E t.image) = x
    rw [Points.map_comp, ← ofOver.pointsEquiv_naturality e, ht]
    exact U.obj.2.2
  let N := EtaleNeighborhood.of A t.image htx
  have hfac : ofOverMap l ≫ a = p.hom := by
    change yoneda.map l ≫ (yoneda.map e ≫ U.obj.hom) = yoneda.map j ≫ U.obj.hom
    rw [← Category.assoc, ← Functor.map_comp, hle]
  let W := Elementary.of N (mono_residuePoint_map_of_over_lift a p U.property l hfac)
  let i : W ⟶ U := Hom.of (EtaleNeighborhood.Hom.of
    (MorphismProperty.CostructuredArrow.homMk e trivial rfl) ht)
  refine ⟨W, i, ?_⟩
  apply ObjectProperty.hom_ext
  apply Subtype.ext
  apply MorphismProperty.CostructuredArrow.Hom.ext
  exact heq

/-- Elementary neighbourhoods satisfy the two refinement axioms without a
nonemptiness or decency assumption. -/
instance instIsCofilteredOrEmpty {S : Scheme.{u}} {X : AlgebraicSpace S} (x : Points X) :
    IsCofilteredOrEmpty (Elementary X x) where
  cone_objs U V := by
    obtain ⟨W, ⟨f⟩, ⟨g⟩⟩ := exists_common_refinement U V
    exact ⟨W, f, g, trivial⟩
  cone_maps {U V} f g := exists_equalizing_refinement f g

/-- The category of elementary étale neighbourhoods of a point of a decent algebraic space is
cofiltered. -/
instance instIsCofiltered {S : Scheme.{u}} {X : AlgebraicSpace S} [IsDecent X] (x : Points X) :
    IsCofiltered (Elementary X x) where
  toIsCofilteredOrEmpty := instIsCofilteredOrEmpty x
  nonempty := nonempty_elementary X x


set_option backward.isDefEq.respectTransparency false in
/-- For a map to an elementary neighbourhood, elementarity of the composite
is precisely invertibility of its actual residue-field map. -/
theorem residue_mono_iff_isIso {S : Scheme.{u}} {X : AlgebraicSpace S}
    {x : Points X} (U : Elementary X x) {T : Over S} (a : T ⟶ U.obj.toOver)
    (t : T.left) (ht : a.left t = U.obj.point) :
    Mono ((FieldValuedPoint.ofScheme (Scheme.FieldValuedPoint.residuePoint t)).map
      (ofOverMap a ≫ U.obj.hom)).hom ↔ IsIso (a.left.residueFieldMap t) := by
  let p := (FieldValuedPoint.ofScheme (Scheme.FieldValuedPoint.residuePoint t)).map
    (ofOverMap a ≫ U.obj.hom)
  let q := (FieldValuedPoint.ofScheme
    (Scheme.FieldValuedPoint.residuePoint (a.left t))).map U.obj.hom
  have hq : Mono q.hom := by
    let M : U.obj.scheme → Prop := fun z ↦ Mono ((FieldValuedPoint.ofScheme
      (Scheme.FieldValuedPoint.residuePoint z)).map U.obj.hom).hom
    exact (congrArg M ht).mpr U.property
  let r := Spec.map (a.left.residueFieldMap t)
  let j : p.overObj ⟶ T := Over.homMk (T.left.fromSpecResidueField t) rfl
  let k : q.overObj ⟶ U.obj.toOver :=
    Over.homMk (U.obj.scheme.fromSpecResidueField (a.left t)) rfl
  have hr : r ≫ U.obj.scheme.fromSpecResidueField (a.left t) =
      T.left.fromSpecResidueField t ≫ a.left :=
    a.left.SpecMap_residueFieldMap_fromSpecResidueField t
  let l : p.overObj ⟶ q.overObj := Over.homMk r (by
    change r ≫ (U.obj.scheme.fromSpecResidueField (a.left t) ≫ U.obj.toOver.hom) =
      T.left.fromSpecResidueField t ≫ T.hom
    rw [← Category.assoc, hr, Category.assoc, Over.w a])
  have hl : l ≫ k = j ≫ a := Over.OverMorphism.ext hr
  have hfac : ofOverMap l ≫ q.hom = p.hom := by
    change yoneda.map l ≫ (yoneda.map k ≫ U.obj.hom) =
      yoneda.map j ≫ (yoneda.map a ≫ U.obj.hom)
    rw [← Category.assoc, ← Functor.map_comp, hl, Functor.map_comp, Category.assoc]
  constructor
  · intro hp
    let φ : p.Factorization q := ⟨r, Over.w l, hfac⟩
    letI : IsIso r := isIso_fieldSpectrumMap_of_mono hp hq φ
    letI : IsIso (Scheme.Spec.map (a.left.residueFieldMap t).op) :=
      inferInstanceAs (IsIso r)
    letI : IsIso (a.left.residueFieldMap t).op :=
      isIso_of_reflects_iso _ Scheme.Spec
    exact isIso_of_op _
  · intro hκ
    letI := hκ
    letI : IsIso ((Over.forget S).map l) := inferInstanceAs (IsIso r)
    letI : IsIso l := isIso_of_reflects_iso l (Over.forget S)
    change Mono p.hom
    rw [← hfac]
    exact mono_comp' (inferInstance : Mono ((ofOverFunctor S).map l)) hq

variable {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}

set_option backward.isDefEq.respectTransparency false in
/-- Compose a scheme elementary neighbourhood of `(U,u)` with `U ⟶ X`,
retaining its scheme and selected point, and its canonical arrow to `U`. -/
def fixedSchemeOverObj (U : Elementary X x)
    (V : Scheme.EtaleNeighborhood.Elementary U.obj.scheme U.obj.point) : Over U := by
  let T : Over S := Over.mk (V.obj.toEtale.hom ≫ U.obj.toOver.hom)
  let a : T ⟶ U.obj.toOver := Over.homMk V.obj.toEtale.hom rfl
  letI : AlgebraicGeometry.Etale a.left := V.obj.toEtale.prop
  let b : ofOver T ⟶ X := ofOverMap a ≫ U.obj.hom
  let A := smallEtaleSite.mk b (smallEtaleSite.etale_precomp a U.obj.hom)
  have ht : Points.mapOfOver b V.obj.point = x := by
    change Points.map (ofOverMap a ≫ U.obj.hom) (ofOver.pointsEquiv T V.obj.point) = x
    rw [Points.map_comp, ← ofOver.pointsEquiv_naturality a]
    change Points.map U.obj.hom (ofOver.pointsEquiv U.obj.toOver
      (V.obj.toEtale.hom V.obj.point)) = x
    rw [Scheme.EtaleNeighborhood.map_point V.obj]
    exact U.obj.2.2
  let N := EtaleNeighborhood.of A V.obj.point ht
  let E := Elementary.of N ((residue_mono_iff_isIso U a V.obj.point
    (Scheme.EtaleNeighborhood.map_point V.obj)).mpr V.property)
  exact Over.mk (Hom.of (EtaleNeighborhood.Hom.of
    (MorphismProperty.CostructuredArrow.homMk a trivial rfl)
    (Scheme.EtaleNeighborhood.map_point V.obj)) : E ⟶ U)

set_option backward.isDefEq.respectTransparency false in
/-- The pointed scheme composition, valued in the slice over the fixed neighbourhood. -/
def fixedSchemeToOver (U : Elementary X x) :
    Scheme.EtaleNeighborhood.Elementary U.obj.scheme U.obj.point ⥤ Over U where
  obj := fixedSchemeOverObj U
  map {V W} f := by
    let a := f.hom.val.left
    have ha : a ≫ W.obj.toEtale.hom = V.obj.toEtale.hom := f.hom.val.w
    let T : Over S := Over.mk (V.obj.toEtale.hom ≫ U.obj.toOver.hom)
    let T' : Over S := Over.mk (W.obj.toEtale.hom ≫ U.obj.toOver.hom)
    let av : T ⟶ U.obj.toOver := Over.homMk V.obj.toEtale.hom rfl
    let aw : T' ⟶ U.obj.toOver := Over.homMk W.obj.toEtale.hom rfl
    let m : T ⟶ T' := Over.homMk a (by
      change a ≫ (W.obj.toEtale.hom ≫ U.obj.toOver.hom) =
        V.obj.toEtale.hom ≫ U.obj.toOver.hom
      rw [← Category.assoc, ha])
    have hm : m ≫ aw = av := Over.OverMorphism.ext ha
    let b : (fixedSchemeOverObj U V).left ⟶ (fixedSchemeOverObj U W).left :=
      Hom.of (EtaleNeighborhood.Hom.of
        (MorphismProperty.CostructuredArrow.homMk m trivial (by
          change yoneda.map m ≫ (yoneda.map aw ≫ U.obj.hom) = yoneda.map av ≫ U.obj.hom
          rw [← Category.assoc, ← Functor.map_comp, hm]))
        (Scheme.EtaleNeighborhood.Hom.map_point f.hom))
    exact Over.homMk b (by
      apply ObjectProperty.hom_ext
      apply Subtype.ext
      apply MorphismProperty.CostructuredArrow.Hom.ext
      exact hm)
  map_id V := by
    apply Over.OverMorphism.ext
    apply ObjectProperty.hom_ext
    apply Subtype.ext
    apply MorphismProperty.CostructuredArrow.Hom.ext
    exact Over.OverMorphism.ext rfl
  map_comp f g := by
    apply Over.OverMorphism.ext
    apply ObjectProperty.hom_ext
    apply Subtype.ext
    apply MorphismProperty.CostructuredArrow.Hom.ext
    exact Over.OverMorphism.ext rfl

/-- The fixed-neighbourhood composition functor, from the existing scheme
category of elementary neighbourhoods to that of the algebraic space. -/
def fixedSchemeComposition (U : Elementary X x) :
    Scheme.EtaleNeighborhood.Elementary U.obj.scheme U.obj.point ⥤ Elementary X x :=
  fixedSchemeToOver U ⋙ Over.forget U

@[simp] theorem fixedSchemeComposition_scheme (U : Elementary X x)
    (V : Scheme.EtaleNeighborhood.Elementary U.obj.scheme U.obj.point) :
    ((fixedSchemeComposition U).obj V).obj.scheme = V.obj.toEtale.left := rfl

/-- The structure map of the image neighbourhood is the specified composite. -/
@[simp] theorem fixedSchemeComposition_hom (U : Elementary X x)
    (V : Scheme.EtaleNeighborhood.Elementary U.obj.scheme U.obj.point) :
    ((fixedSchemeComposition U).obj V).obj.hom =
      ofOverMap (Over.homMk V.obj.toEtale.hom rfl :
        Over.mk (V.obj.toEtale.hom ≫ U.obj.toOver.hom) ⟶ U.obj.toOver) ≫ U.obj.hom := rfl

@[simp] theorem fixedSchemeComposition_point (U : Elementary X x)
    (V : Scheme.EtaleNeighborhood.Elementary U.obj.scheme U.obj.point) :
    ((fixedSchemeComposition U).obj V).obj.point = V.obj.point := rfl

@[simp] theorem fixedSchemeComposition_map (U : Elementary X x)
    {V W : Scheme.EtaleNeighborhood.Elementary U.obj.scheme U.obj.point} (f : V ⟶ W) :
    Hom.schemeHom ((fixedSchemeComposition U).map f) = f.hom.val.left := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Full faithfulness includes the requirement that a refinement commute with
its specified map to the fixed neighbourhood. -/
def fixedSchemeToOverFullyFaithful (U : Elementary X x) :
    (fixedSchemeToOver U).FullyFaithful where
  preimage {V W} f := ObjectProperty.homMk (Scheme.EtaleNeighborhood.Hom.of
    (MorphismProperty.Over.homMk (Hom.schemeHom f.left) (by
      exact congrArg (fun t ↦ Hom.schemeHom t) f.w))
    (Hom.map_point f.left))
  map_preimage f := by
    apply Over.OverMorphism.ext
    apply ObjectProperty.hom_ext
    apply Subtype.ext
    apply MorphismProperty.CostructuredArrow.Hom.ext
    exact Over.OverMorphism.ext rfl
  preimage_map f := by
    apply ObjectProperty.hom_ext
    apply Subtype.ext
    exact MorphismProperty.Over.Hom.ext rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every arrow to the fixed elementary neighbourhood is étale on schemes. -/
theorem etale_schemeHom {U V : Elementary X x} (f : U ⟶ V) :
    AlgebraicGeometry.Etale (Hom.schemeHom f) := by
  have hrep (W : Elementary X x) :
      (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf W.obj.hom := by
    have h := W.obj.toSite.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale W.obj.toOver)
    simpa only [Category.id_comp] using h
  exact etale_of_comp U.obj.hom V.obj.hom (Hom.overHom f) (hrep U) (hrep V)
    (Hom.over_fac f).symm

set_option backward.isDefEq.respectTransparency false in
/-- Recover the actual scheme neighbourhood from a specified arrow to `U`.
Its residue-field map is invertible because both residue points are monomorphic. -/
def fixedSchemeFromOverObj (U : Elementary X x) (V : Over U) :
    Scheme.EtaleNeighborhood.Elementary U.obj.scheme U.obj.point := by
  letI : AlgebraicGeometry.Etale (Hom.schemeHom V.hom) := etale_schemeHom V.hom
  let N := Scheme.EtaleNeighborhood.of (Scheme.Etale.mk (Hom.schemeHom V.hom))
    V.left.obj.point (Hom.map_point V.hom)
  refine Scheme.EtaleNeighborhood.Elementary.of N ?_
  apply (residue_mono_iff_isIso U (Hom.overHom V.hom) V.left.obj.point
    (Hom.map_point V.hom)).mp
  rw [Hom.over_fac V.hom]
  exact V.left.property

set_option backward.isDefEq.respectTransparency false in
/-- The scheme/slice comparison is essentially surjective by the explicit
scheme neighbourhood of each supplied arrow; no neighbourhood is selected. -/
theorem fixedSchemeToOver_essSurj (U : Elementary X x) :
    (fixedSchemeToOver U).EssSurj := by
  constructor
  intro V
  let a : V.left.obj.scheme ⟶ U.obj.scheme := Hom.schemeHom V.hom
  let W := fixedSchemeFromOverObj U V
  let e₀ : ((fixedSchemeToOver U).obj W).left.obj.toOver ≅ V.left.obj.toOver :=
    Over.isoMk (Iso.refl _) (by
      change (𝟙 _) ≫ V.left.obj.toOver.hom =
        a ≫ U.obj.toOver.hom
      simpa only [Category.id_comp] using (Over.w (Hom.overHom V.hom)).symm)
  let e₁ : ((fixedSchemeToOver U).obj W).left.obj.toSite ≅ V.left.obj.toSite :=
    MorphismProperty.CostructuredArrow.isoMk e₀ trivial trivial (by
      change yoneda.map e₀.hom ≫ V.left.obj.hom =
        yoneda.map (Over.homMk a rfl :
          ((fixedSchemeToOver U).obj W).left.obj.toOver ⟶ U.obj.toOver) ≫ U.obj.hom
      have hw : yoneda.map (Hom.overHom V.hom) ≫ U.obj.hom = V.left.obj.hom := by
        change ofOverMap (Hom.overHom V.hom) ≫ U.obj.hom = V.left.obj.hom
        exact Hom.over_fac V.hom
      rw [← hw, ← Category.assoc, ← Functor.map_comp]
      apply congrArg (fun t : ((fixedSchemeToOver U).obj W).left.obj.toOver ⟶ U.obj.toOver ↦
        yoneda.map t ≫ U.obj.hom)
      apply Over.OverMorphism.ext
      exact Category.id_comp _)
  let e₂ : ((fixedSchemeToOver U).obj W).left ≅ V.left :=
    ObjectProperty.isoMk _ (CategoryOfElements.isoMk _ _ e₁ (Subtype.ext (by rfl)))
  refine ⟨W, ⟨Over.isoMk e₂ ?_⟩⟩
  apply ObjectProperty.hom_ext
  apply Subtype.ext
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply Over.OverMorphism.ext
  change (𝟙 _) ≫ a = a
  exact Category.id_comp _

/-- Scheme elementary neighbourhoods of a fixed elementary neighbourhood form
an initial category in the elementary neighbourhoods of the algebraic space. -/
theorem fixedSchemeComposition_initial (U : Elementary X x) :
    (fixedSchemeComposition U).Initial := by
  letI := (fixedSchemeToOverFullyFaithful U).full
  letI := (fixedSchemeToOverFullyFaithful U).faithful
  letI := fixedSchemeToOver_essSurj U
  letI : (fixedSchemeToOver U).IsEquivalence := { }
  unfold fixedSchemeComposition
  infer_instance

/-- Opposite fixed-neighbourhood composition is final, the direction required
for colimits of section rings (and of any other contravariant diagram). -/
theorem fixedSchemeComposition_op_final (U : Elementary X x) :
    (fixedSchemeComposition U).op.Final := by
  letI := fixedSchemeComposition_initial U
  infer_instance

/-- The opposite comparison with hom universes lifted exactly as in the
section-ring colimit diagrams. -/
def fixedSchemeSectionsIndex (U : Elementary X x) :
    ULiftHom.{u + 1} ((Scheme.EtaleNeighborhood.Elementary U.obj.scheme U.obj.point)ᵒᵖ) ⥤
      ULiftHom.{u + 1} ((Elementary X x)ᵒᵖ) :=
  ULiftHom.down ⋙ (fixedSchemeComposition U).op ⋙ ULiftHom.up

/-- The lifted comparison is final, so it can reindex the defining colimit
of global sections without any additional cofinality input. -/
theorem fixedSchemeSectionsIndex_final (U : Elementary X x) :
    (fixedSchemeSectionsIndex U).Final := by
  letI := fixedSchemeComposition_op_final U
  letI : (ULiftHom.down : ULiftHom.{u + 1}
      ((Scheme.EtaleNeighborhood.Elementary U.obj.scheme U.obj.point)ᵒᵖ) ⥤ _).IsEquivalence :=
    ULiftHom.equiv.isEquivalence_inverse
  letI : (ULiftHom.up : (Elementary X x)ᵒᵖ ⥤
      ULiftHom.{u + 1} ((Elementary X x)ᵒᵖ)).IsEquivalence :=
    ULiftHom.equiv.isEquivalence_functor
  unfold fixedSchemeSectionsIndex
  infer_instance

end AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood.Elementary
