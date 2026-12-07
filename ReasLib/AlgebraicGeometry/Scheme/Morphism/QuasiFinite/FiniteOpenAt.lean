module

public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import ReasLib.AlgebraicGeometry.Scheme.Pullback.SelectedResidue
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.AffineFiniteOpen

/-!
# A selected finite open after an elementary étale neighbourhood

The fibre assertion in this module concerns ordinary underlying points.
The residue equivalence records the inverse of the actual first projection.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.QuasiFinite.FiniteOpenAt

variable {X S : Scheme.{u}}

/-- Selected finite-open data at one point, with the canonical residue inverse. -/
structure Data (f : X ⟶ S) (x : X) where
  N : EtaleNeighborhood.Elementary S (f x)
  V : (pullback f N.obj.toEtale.hom).Opens
  v : V
  finite : IsFinite (V.ι ≫ pullback.snd _ _)
  p_point : (V.ι ≫ pullback.snd _ _) v = N.obj.point
  q_point : (V.ι ≫ pullback.fst _ _) v = x
  singleton : ∀ w : V, (V.ι ≫ pullback.snd _ _) w = N.obj.point ↔ w = v
  residueEquiv : V.toScheme.residueField v ≃+* X.residueField x
  residueEquiv_symm : CommRingCat.ofHom residueEquiv.symm.toRingHom =
    (X.residueFieldCongr q_point).inv ≫ (V.ι ≫ pullback.fst _ _).residueFieldMap v

namespace Data

/-- The finite morphism to the chosen neighbourhood. -/
abbrev p {f : X ⟶ S} {x : X} (D : Data f x) :=
  D.V.ι ≫ pullback.snd f D.N.obj.toEtale.hom

/-- The morphism to the original source. -/
abbrev q {f : X ⟶ S} {x : X} (D : Data f x) :=
  D.V.ι ≫ pullback.fst f D.N.obj.toEtale.hom

end Data

/-- The action extracted from the actual morphism by `Spec.preimage` is finite type.
This is a scoped lemma, rather than a new algebra structure or a global instance. -/
theorem finiteType_preimage {R A : CommRingCat.{u}} (h : Spec A ⟶ Spec R)
    [LocallyOfFiniteType h] :
    @Algebra.FiniteType R A _ _ (AlgebraicGeometry.Spec.preimage h).hom.toAlgebra := by
  change (AlgebraicGeometry.Spec.preimage h).hom.FiniteType
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
    (φ := AlgebraicGeometry.Spec.preimage h)).mp
  simpa only [AlgebraicGeometry.Spec.map_preimage] using
    (inferInstance : LocallyOfFiniteType h)

/-- The same exact action is quasi-finite, by the native affine criterion. -/
theorem quasiFinite_preimage {R A : CommRingCat.{u}} (h : Spec A ⟶ Spec R)
    [LocallyQuasiFinite h] :
    @Algebra.QuasiFinite R A _ _ (AlgebraicGeometry.Spec.preimage h).hom.toAlgebra := by
  change (AlgebraicGeometry.Spec.preimage h).hom.QuasiFinite
  apply (HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)
    (φ := AlgebraicGeometry.Spec.preimage h)).mp
  simpa only [AlgebraicGeometry.Spec.map_preimage] using
    (inferInstance : LocallyQuasiFinite h)

/-- The pointwise native affine criterion, for the exact action extracted by `Spec.preimage`.
Only quasi-finiteness at the specified prime is needed. -/
theorem quasiFiniteAt_preimage {R A : CommRingCat.{u}} (h : Spec A ⟶ Spec R)
    (q : Spec A) (hq : h.QuasiFiniteAt q) :
    @Algebra.QuasiFiniteAt R A _ _ (AlgebraicGeometry.Spec.preimage h).hom.toAlgebra
      q.asIdeal q.isPrime := by
  let φ := AlgebraicGeometry.Spec.preimage h
  letI : q.asIdeal.IsPrime := q.isPrime
  letI : Algebra R A := φ.hom.toAlgebra
  have hx : (AlgebraicGeometry.Spec.map φ).QuasiFiniteAt q := by
    change (AlgebraicGeometry.Spec.map (AlgebraicGeometry.Spec.preimage h)).QuasiFiniteAt q
    rw [AlgebraicGeometry.Spec.map_preimage]
    exact hq
  let := Localization.AtPrime.algebraOfLiesOver (q.asIdeal.under R) q.asIdeal
  have H : Algebra.QuasiFinite (Localization.AtPrime (q.asIdeal.under R))
      (Localization.AtPrime q.asIdeal) := by
    rw [← RingHom.quasiFinite_algebraMap]
    exact (RingHom.QuasiFinite.respectsIso.arrow_mk_iso_iff
      (Scheme.arrowStalkMapSpecIso φ q)).mp hx
  letI := H
  exact Algebra.QuasiFinite.trans R
    (Localization.AtPrime (q.asIdeal.under R)) (Localization.AtPrime q.asIdeal)

/-- The compatible residue homomorphism for an actual open chart of the base. -/
def chartResidueHom {U : Scheme.{u}} (f : X ⟶ S) (x : X) (j : U ⟶ S)
    [IsOpenImmersion j] (p : U) (hp : j p = f x) :
    U.residueField p →+* X.residueField x :=
  ((asIso (j.residueFieldMap p)).inv ≫ (S.residueFieldCongr hp).hom ≫
    f.residueFieldMap x).hom

/-- The residue homomorphism of the base chart gives its actual compatible Spec square. -/
theorem chartResidueHom_square {U : Scheme.{u}} (f : X ⟶ S) (x : X) (j : U ⟶ S)
    [IsOpenImmersion j] (p : U) (hp : j p = f x) :
    (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (chartResidueHom f x j p hp)) ≫
      U.fromSpecResidueField p) ≫ j = X.fromSpecResidueField x ≫ f := by
  have hj : AlgebraicGeometry.Spec.map (asIso (j.residueFieldMap p)).inv ≫
      U.fromSpecResidueField p ≫ j = S.fromSpecResidueField (j p) := by
    rw [← j.SpecMap_residueFieldMap_fromSpecResidueField p,
      ← AlgebraicGeometry.Spec.map_comp_assoc]
    simp
  change (AlgebraicGeometry.Spec.map
      ((asIso (j.residueFieldMap p)).inv ≫ (S.residueFieldCongr hp).hom ≫
        f.residueFieldMap x) ≫ U.fromSpecResidueField p) ≫ j = _
  simp only [AlgebraicGeometry.Spec.map_comp, Category.assoc]
  rw [hj, Scheme.residueFieldCongr_fromSpecResidueField]
  exact f.SpecMap_residueFieldMap_fromSpecResidueField x

set_option backward.isDefEq.respectTransparency false in
/-- Construct selected finite-open data from the native covers and the accepted
affine finite-open construction. Every chosen object below comes from those providers. -/
def build (f : X ⟶ S) [LocallyOfFiniteType f] (x : X)
    (h_isolated : IsOpen ({f.asFiber x} : Set (f.fiber (f x)))) : Data f x := by
  classical
  -- The actual base chart and its actual point, selected from the native cover.
  let C := S.affineOpenCover
  let i := C.idx (f x)
  let R : CommRingCat.{u} := C.X i
  let jR : Spec R ⟶ S := C.f i
  letI : IsOpenImmersion jR := C.map_prop i
  let p : Spec R := Classical.choose
    (show ∃ p : Spec R, jR p = f x from C.covers (f x))
  have hp : jR p = f x := Classical.choose_spec
    (show ∃ p : Spec R, jR p = f x from C.covers (f x))
  letI : p.asIdeal.IsPrime := p.isPrime
  let η : (Spec R).residueField p →+* X.residueField x :=
    chartResidueHom f x jR p hp
  have square :
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom η) ≫
        (Spec R).fromSpecResidueField p) ≫ jR = X.fromSpecResidueField x ≫ f :=
    chartResidueHom_square f x jR p hp
  let P0 : Scheme.{u} := pullback f jR
  let r : P0 := SelectedResidue.point f jR x p η square
  -- The first projection is the base change of the open base chart. Its native
  -- residue-map inverse avoids the general selected-residue inverse-law debt.
  let selectedEquiv : P0.residueField r ≃+* X.residueField x :=
    ((asIso ((pullback.fst f jR).residueFieldMap r)).symm ≪≫
      X.residueFieldCongr (SelectedResidue.point_fst f jR x p η square)).commRingCatIsoToRingEquiv

  -- Select a source chart through r itself, not a point chosen independently of r.
  let D := P0.affineOpenCover
  let a := D.idx r
  let A : CommRingCat.{u} := D.X a
  let jX : Spec A ⟶ P0 := D.f a
  letI : IsOpenImmersion jX := D.map_prop a
  let q : Spec A := Classical.choose
    (show ∃ q : Spec A, jX q = r from D.covers r)
  have hq : jX q = r := Classical.choose_spec
    (show ∃ q : Spec A, jX q = r from D.covers r)
  letI : q.asIdeal.IsPrime := q.isPrime
  let h : Spec A ⟶ Spec R := jX ≫ pullback.snd f jR
  let φ : R ⟶ A := AlgebraicGeometry.Spec.preimage h
  -- This is the sole R-action on A used by the affine builder.
  letI : Algebra R A := φ.hom.toAlgebra
  have hφ : AffineFiniteOpen.baseMap (R := R) (S := A) = h := by
    change AlgebraicGeometry.Spec.map φ = h
    exact AlgebraicGeometry.Spec.map_preimage h
  letI : LocallyOfFiniteType h := inferInstance
  letI : Algebra.FiniteType R A := finiteType_preimage h
  have hx : f.QuasiFiniteAt x :=
    Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr h_isolated
  have hr : (pullback.snd f jR).QuasiFiniteAt r :=
    (RingHom.QuasiFinite.respectsIso.arrow_mk_iso_iff
      (Scheme.stalkMapIsoOfIsPullback (.of_hasPullback f jR) r x
        (SelectedResidue.point_fst f jR x p η square))).mp hx
  have hqf : h.QuasiFiniteAt q := by
    apply Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion.mpr
    rw [hq]
    exact hr
  letI : Algebra.QuasiFiniteAt R q.asIdeal := quasiFiniteAt_preimage h q hqf
  have hqp : AffineFiniteOpen.baseMap (R := R) (S := A) q = p := by
    calc
      AffineFiniteOpen.baseMap (R := R) (S := A) q = h q :=
        congrArg (fun t : Spec A ⟶ Spec R ↦ t q) hφ
      _ = pullback.snd f jR (jX q) := rfl
      _ = pullback.snd f jR r := congrArg (pullback.snd f jR) hq
      _ = p := SelectedResidue.point_snd f jR x p η square
  letI : q.asIdeal.LiesOver p.asIdeal :=
    ⟨(congrArg PrimeSpectrum.asIdeal hqp).symm⟩
  let L : AffineFiniteOpen.Data p q := AffineFiniteOpen.build p q
  let ℓ := L.N.obj.toEtale.hom
  let localp := L.V.ι ≫ pullback.snd (AffineFiniteOpen.baseMap (R := R) (S := A)) ℓ
  let localq := L.V.ι ≫ pullback.fst (AffineFiniteOpen.baseMap (R := R) (S := A)) ℓ
  letI : IsFinite localp := L.finite

  -- Compose the actual affine neighbourhood with the actual open base chart.
  letI : AlgebraicGeometry.Etale ℓ := L.N.obj.toEtale.prop
  letI : AlgebraicGeometry.Etale jR :=
    @AlgebraicGeometry.Etale.instOfIsOpenImmersion _ _ jR (C.map_prop i)
  let g := ℓ ≫ jR
  letI : AlgebraicGeometry.Etale g := AlgebraicGeometry.Etale.etale_comp ℓ jR
  have hgpoint : g L.N.obj.point = f x := by
    change jR (ℓ L.N.obj.point) = f x
    rw [L.N.obj.map_point]
    exact hp
  let E : EtaleNeighborhood S (f x) :=
    EtaleNeighborhood.of (Scheme.Etale.mk g) L.N.obj.point hgpoint
  have hjRResidue : IsIso (jR.residueFieldMap (ℓ L.N.obj.point)) :=
    @Scheme.instIsIsoCommRingCatResidueFieldMapOfIsOpenImmersion
      _ _ jR (C.map_prop i) (ℓ L.N.obj.point)
  have hℓResidue : IsIso (ℓ.residueFieldMap L.N.obj.point) := L.N.property
  let elementaryResidueIso : S.residueField (g L.N.obj.point) ≅
      L.N.obj.toEtale.left.residueField L.N.obj.point :=
    (@asIso _ _ _ _ (jR.residueFieldMap (ℓ L.N.obj.point)) hjRResidue) ≪≫
      (@asIso _ _ _ _ (ℓ.residueFieldMap L.N.obj.point) hℓResidue)
  have elementaryResidueIso_hom :
      elementaryResidueIso.hom = g.residueFieldMap L.N.obj.point := by
    change jR.residueFieldMap (ℓ L.N.obj.point) ≫
      ℓ.residueFieldMap L.N.obj.point = (ℓ ≫ jR).residueFieldMap L.N.obj.point
    exact (Scheme.residueFieldMap_comp ℓ jR L.N.obj.point).symm
  have elementary : E.IsElementary := by
    change IsIso (g.residueFieldMap L.N.obj.point)
    rw [← elementaryResidueIso_hom]
    infer_instance
  let N : EtaleNeighborhood.Elementary S (f x) :=
    EtaleNeighborhood.Elementary.of E elementary

  -- Both factor maps are actual open immersions and jR is a native monomorphism.
  let iX : Spec A ⟶ X := jX ≫ pullback.fst f jR
  letI : IsOpenImmersion iX := inferInstance
  have e₁ : AffineFiniteOpen.baseMap (R := R) (S := A) ≫ jR = iX ≫ f := by
    rw [hφ]
    dsimp only [h, iX]
    simp only [Category.assoc, pullback.condition]
  have e₂ : ℓ ≫ jR = (𝟙 L.N.obj.toEtale.left) ≫ g := by
    simp only [g, Category.id_comp]
  let k : pullback (AffineFiniteOpen.baseMap (R := R) (S := A)) ℓ ⟶ pullback f g :=
    pullback.map (AffineFiniteOpen.baseMap (R := R) (S := A)) ℓ f g
      iX (𝟙 _) jR e₁ e₂
  letI : IsOpenImmersion k := inferInstance
  let V : (pullback f g).Opens := k ''ᵁ L.V
  let imageIso : L.V.toScheme ≅ V.toScheme := k.isoImage L.V
  let v : V := imageIso.hom L.v
  let pV : V.toScheme ⟶ L.N.obj.toEtale.left := V.ι ≫ pullback.snd f g
  let qV : V.toScheme ⟶ X := V.ι ≫ pullback.fst f g
  have image_hom_p : imageIso.hom ≫ pV = localp := by
    dsimp only [pV, localp]
    rw [← Category.assoc, Scheme.Hom.isoImage_hom_ι, Category.assoc]
    dsimp only [k, pullback.map]
    rw [pullback.lift_snd, Category.comp_id]
  have image_hom_q : imageIso.hom ≫ qV = localq ≫ iX := by
    dsimp only [qV, localq]
    rw [← Category.assoc, Scheme.Hom.isoImage_hom_ι, Category.assoc]
    dsimp only [k, pullback.map]
    rw [pullback.lift_fst, Category.assoc]
  have finite_arrow : pV = imageIso.inv ≫ localp := by
    rw [← image_hom_p]
    simp
  have finite_pV : IsFinite pV := by
    rw [finite_arrow]
    exact @AlgebraicGeometry.IsFinite.instCompScheme _ _ imageIso.inv _ localp
      (@AlgebraicGeometry.IsFinite.instOfIsIsoScheme _ _ imageIso.inv imageIso.isIso_inv)
      L.finite
  have p_point : pV v = N.obj.point := by
    change pV (imageIso.hom L.v) = L.N.obj.point
    exact (congrArg (fun t : L.V.toScheme ⟶ L.N.obj.toEtale.left ↦ t L.v)
      image_hom_p).trans L.pV_point
  have q_point : qV v = x := by
    calc
      qV v = iX (localq L.v) :=
        congrArg (fun t : L.V.toScheme ⟶ X ↦ t L.v) image_hom_q
      _ = iX q := congrArg iX L.qV_point
      _ = pullback.fst f jR (jX q) := rfl
      _ = pullback.fst f jR r := congrArg (pullback.fst f jR) hq
      _ = x := SelectedResidue.point_fst f jR x p η square
  have singleton : ∀ w : V, pV w = N.obj.point ↔ w = v := by
    intro w
    constructor
    · intro hw
      have hw' : localp (imageIso.inv w) = L.N.obj.point :=
        (congrArg (fun t : V.toScheme ⟶ L.N.obj.toEtale.left ↦ t w)
          finite_arrow.symm).trans hw
      have hwv : imageIso.inv w = L.v := (L.singleton (imageIso.inv w)).1 hw'
      change w = imageIso.hom L.v
      have hwback : imageIso.hom (imageIso.inv w) = w :=
        (Scheme.homeoOfIso imageIso).apply_symm_apply w
      exact hwback.symm.trans (congrArg imageIso.hom hwv)
    · rintro rfl
      exact p_point

  -- Every residue inverse in this chain is native or an accepted actual inverse.
  let imageResidueIso : V.toScheme.residueField v ≅ L.V.toScheme.residueField L.v :=
    asIso (imageIso.hom.residueFieldMap L.v)
  let sourceResidueIso : CommRingCat.of q.asIdeal.ResidueField ≅ P0.residueField r :=
    (Scheme.Spec.residueFieldIso A q).symm ≪≫
      (asIso (jX.residueFieldMap q)).symm ≪≫ P0.residueFieldCongr hq
  let residueEquiv : V.toScheme.residueField v ≃+* X.residueField x :=
    ((imageResidueIso.commRingCatIsoToRingEquiv.trans L.residueEquiv).trans
      sourceResidueIso.commRingCatIsoToRingEquiv).trans selectedEquiv
  have residue_naturality : CommRingCat.ofHom residueEquiv.symm.toRingHom =
      (X.residueFieldCongr q_point).inv ≫ qV.residueFieldMap v := by
    have hiq : iX q = x := by
      change pullback.fst f jR (jX q) = x
      rw [hq]
      exact SelectedResidue.point_fst f jR x p η square
    have hlq : (localq ≫ iX) L.v = x := by
      change iX (localq L.v) = x
      rw [L.qV_point]
      exact hiq
    have hL : CommRingCat.ofHom L.residueEquiv.symm.toRingHom =
        (Scheme.Spec.residueFieldIso A q).inv ≫
          ((Spec A).residueFieldCongr L.qV_point).inv ≫ localq.residueFieldMap L.v := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      exact L.residueEquiv_symm_apply a
    have hs := AffineFiniteOpen.residueFieldMap_comp_transport jX (pullback.fst f jR)
      iX rfl q r x hq (SelectedResidue.point_fst f jR x p η square) hiq
    have hl := AffineFiniteOpen.residueFieldMap_comp_transport localq iX
      (localq ≫ iX) rfl L.v q x L.qV_point hiq hlq
    have hm := AffineFiniteOpen.residueFieldMap_comp_transport imageIso.hom qV
      (localq ≫ iX) image_hom_q L.v v x rfl q_point hlq
    apply (cancel_mono (imageIso.hom.residueFieldMap L.v)).mp
    have hchain : CommRingCat.ofHom residueEquiv.symm.toRingHom ≫
        imageIso.hom.residueFieldMap L.v =
        (X.residueFieldCongr hiq).inv ≫ iX.residueFieldMap q ≫
          ((Spec A).residueFieldCongr L.qV_point).inv ≫ localq.residueFieldMap L.v := by
      change (((CommRingCat.ofHom selectedEquiv.symm.toRingHom ≫ sourceResidueIso.inv) ≫
        CommRingCat.ofHom L.residueEquiv.symm.toRingHom) ≫ imageResidueIso.inv) ≫
        imageResidueIso.hom = _
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, hL]
      rw [← Category.assoc (X.residueFieldCongr hiq).inv (iX.residueFieldMap q), hs]
      simp only [Category.assoc]
      change _ =
        (X.residueFieldCongr (SelectedResidue.point_fst f jR x p η square)).inv ≫
          (pullback.fst f jR).residueFieldMap r ≫
          (P0.residueFieldCongr hq).inv ≫ jX.residueFieldMap q ≫
          ((Spec A).residueFieldCongr L.qV_point).inv ≫ localq.residueFieldMap L.v
      simp only [sourceResidueIso, Iso.trans_inv, Iso.symm_inv, Category.assoc,
        Iso.hom_inv_id_assoc]
      rfl
    rw [hchain, ← hl]
    simpa only [v, Scheme.residueFieldCongr_refl, Iso.refl_inv, Category.assoc,
      Category.id_comp] using hm

  exact
    { N := N
      V := V
      v := v
      finite := finite_pV
      p_point := p_point
      q_point := q_point
      singleton := singleton
      residueEquiv := residueEquiv
      residueEquiv_symm := residue_naturality }

set_option backward.isDefEq.respectTransparency false in
/-- Surjectivity on stalks preserves residue fields at each source point. -/
theorem residueFieldMap_isIso_of_surjectiveOnStalks {Y Z : Scheme.{u}}
    (h : Y ⟶ Z) [SurjectiveOnStalks h] (y : Y) : IsIso (h.residueFieldMap y) := by
  apply (ConcreteCategory.isIso_iff_bijective (h.residueFieldMap y)).mpr
  refine ⟨(h.residueFieldMap y).hom.injective, ?_⟩
  have H : Function.Surjective (Z.residue (h y) ≫ h.residueFieldMap y) := by
    rw [Scheme.residue_residueFieldMap]
    exact (Y.residue_surjective y).comp (h.stalkMap_surjective y)
  intro t
  obtain ⟨r, hr⟩ := H t
  exact ⟨Z.residue (h y) r, hr⟩

/-- A surjective map of fields is a purely inseparable extension of degree one. -/
theorem purelyInseparable_of_surjective {K L : Type u} [Field K] [Field L]
    (r : K →+* L) (hr : Function.Surjective r) : r.IsPurelyInseparable := by
  letI := r.toAlgebra
  letI : Module.Finite K L := RingHom.Finite.of_surjective r hr
  exact ⟨inferInstance, fun a _ ↦ hr a⟩

set_option backward.isDefEq.respectTransparency false in
/-- Transport finite purely inseparable residue extensions through a commutative
square whose horizontal residue maps are isomorphisms. All maps are the actual
induced residue maps, with the four point equations recorded explicitly. -/
theorem residueFieldMap_finite_purelyInseparable_of_square
    {A B C D : Scheme.{u}} (q : A ⟶ B) (r : A ⟶ C) (p : B ⟶ D) (g : C ⟶ D)
    (square : q ≫ p = r ≫ g) (a : A) (b : B) (c : C) (d : D)
    (hq : q a = b) (hr : r a = c) (hp : p b = d) (hg : g c = d)
    [IsIso ((B.residueFieldCongr hq).inv ≫ q.residueFieldMap a)]
    [IsIso ((D.residueFieldCongr hg).inv ≫ g.residueFieldMap c)]
    (hfinite : ((D.residueFieldCongr hp).inv ≫ p.residueFieldMap b).hom.Finite)
    (hpure : ((D.residueFieldCongr hp).inv ≫ p.residueFieldMap b).hom.IsPurelyInseparable) :
    ((C.residueFieldCongr hr).inv ≫ r.residueFieldMap a).hom.Finite ∧
      ((C.residueFieldCongr hr).inv ≫ r.residueFieldMap a).hom.IsPurelyInseparable := by
  let qκ := (B.residueFieldCongr hq).inv ≫ q.residueFieldMap a
  let rκ := (C.residueFieldCongr hr).inv ≫ r.residueFieldMap a
  let pκ := (D.residueFieldCongr hp).inv ≫ p.residueFieldMap b
  let gκ := (D.residueFieldCongr hg).inv ≫ g.residueFieldMap c
  have hta : (r ≫ g) a = d := (congrArg g hr).trans hg
  have hleft := AffineFiniteOpen.residueFieldMap_comp_transport q p (r ≫ g)
    square a b d hq hp hta
  have hright := AffineFiniteOpen.residueFieldMap_comp_transport r g (r ≫ g)
    rfl a c d hr hg hta
  have heq : gκ ≫ rκ = pκ ≫ qκ := hright.symm.trans hleft
  have formula : rκ = (asIso gκ).inv ≫ pκ ≫ qκ := by
    rw [← heq]
    simp
  have hqsurj : Function.Surjective qκ.hom :=
    (ConcreteCategory.bijective_of_isIso qκ).surjective
  have hgsurj : Function.Surjective (asIso gκ).inv.hom :=
    (ConcreteCategory.bijective_of_isIso (asIso gκ).inv).surjective
  change rκ.hom.Finite ∧ rκ.hom.IsPurelyInseparable
  rw [formula]
  exact ⟨(RingHom.Finite.of_surjective qκ.hom hqsurj).comp
      (hfinite.comp (RingHom.Finite.of_surjective _ hgsurj)),
    (purelyInseparable_of_surjective _ hgsurj).comp hpure |>.comp
      (purelyInseparable_of_surjective _ hqsurj)⟩

/-- The canonical map between the two fibres in a cartesian square. -/
def fiberMap {P Y Z T : Scheme.{u}} {a : P ⟶ Y} {b : P ⟶ Z}
    {h : Y ⟶ T} {g : Z ⟶ T} (sq : IsPullback a b h g) (z : Z) :
    b.fiber z ⟶ h.fiber (g z) :=
  pullback.map _ _ _ _ a (AlgebraicGeometry.Spec.map (g.residueFieldMap z)) g
    sq.w.symm (by simp)

/-- Fibre comparison is an isomorphism when the actual base residue map is one. -/
theorem fiberMap_isIso {P Y Z T : Scheme.{u}} {a : P ⟶ Y} {b : P ⟶ Z}
    {h : Y ⟶ T} {g : Z ⟶ T} (sq : IsPullback a b h g) (z : Z)
    [IsIso (g.residueFieldMap z)] : IsIso (fiberMap sq z) :=
  (isPullback_fiberToSpecResidueField_of_isPullback sq z).isIso_fst_of_isIso

/-- The fibre comparison commutes with the inclusions in the source schemes. -/
@[reassoc]
theorem fiberMap_fiberι {P Y Z T : Scheme.{u}} {a : P ⟶ Y} {b : P ⟶ Z}
    {h : Y ⟶ T} {g : Z ⟶ T} (sq : IsPullback a b h g) (z : Z) :
    fiberMap sq z ≫ h.fiberι (g z) = b.fiberι z ≫ a :=
  pullback.lift_fst _ _ _

/-- The compatible point obtained by inverting the actual fibre comparison. -/
def liftPoint {P Y Z T : Scheme.{u}} {a : P ⟶ Y} {b : P ⟶ Z}
    {h : Y ⟶ T} {g : Z ⟶ T} (sq : IsPullback a b h g) (z : Z)
    [IsIso (g.residueFieldMap z)] (y : Y) (hy : h y = g z) : P :=
  letI := fiberMap_isIso sq z
  b.fiberι z ((asIso (fiberMap sq z)).inv ((h.fiberHomeo (g z)).symm ⟨y, hy⟩))

/-- The second coordinate of the canonical compatible point. -/
@[simp]
theorem liftPoint_snd {P Y Z T : Scheme.{u}} {a : P ⟶ Y} {b : P ⟶ Z}
    {h : Y ⟶ T} {g : Z ⟶ T} (sq : IsPullback a b h g) (z : Z)
    [IsIso (g.residueFieldMap z)] (y : Y) (hy : h y = g z) :
    b (liftPoint sq z y hy) = z := by
  letI := fiberMap_isIso sq z
  exact ((b.fiberHomeo z) ((asIso (fiberMap sq z)).inv
    ((h.fiberHomeo (g z)).symm ⟨y, hy⟩))).property

/-- The first coordinate of the canonical compatible point. -/
@[simp]
theorem liftPoint_fst {P Y Z T : Scheme.{u}} {a : P ⟶ Y} {b : P ⟶ Z}
    {h : Y ⟶ T} {g : Z ⟶ T} (sq : IsPullback a b h g) (z : Z)
    [IsIso (g.residueFieldMap z)] (y : Y) (hy : h y = g z) :
    a (liftPoint sq z y hy) = y := by
  letI := fiberMap_isIso sq z
  let t := (h.fiberHomeo (g z)).symm ⟨y, hy⟩
  change (b.fiberι z ≫ a) ((asIso (fiberMap sq z)).inv t) = y
  rw [← fiberMap_fiberι]
  change h.fiberι (g z) (fiberMap sq z ((asIso (fiberMap sq z)).inv t)) = y
  have H : fiberMap sq z ((asIso (fiberMap sq z)).inv t) = t :=
    (Scheme.homeoOfIso (asIso (fiberMap sq z))).apply_symm_apply t
  rw [H]
  exact h.fiberι_fiberHomeo_symm (g z) ⟨y, hy⟩

/-- Compatible points have at most one lift when the base residue map is an isomorphism. -/
theorem point_ext_of_residueFieldMap_isIso {P Y Z T : Scheme.{u}}
    {a : P ⟶ Y} {b : P ⟶ Z} {h : Y ⟶ T} {g : Z ⟶ T}
    (sq : IsPullback a b h g) (z : Z) [IsIso (g.residueFieldMap z)]
    (w w' : P) (hw : b w = z) (hw' : b w' = z) (he : a w = a w') : w = w' := by
  letI := fiberMap_isIso sq z
  let t := (b.fiberHomeo z).symm ⟨w, hw⟩
  let t' := (b.fiberHomeo z).symm ⟨w', hw'⟩
  have ht : b.fiberι z t = w := b.fiberι_fiberHomeo_symm z ⟨w, hw⟩
  have ht' : b.fiberι z t' = w' := b.fiberι_fiberHomeo_symm z ⟨w', hw'⟩
  have H : fiberMap sq z t = fiberMap sq z t' := by
    apply (h.fiberι (g z)).isEmbedding.injective
    change (fiberMap sq z ≫ h.fiberι (g z)) t =
      (fiberMap sq z ≫ h.fiberι (g z)) t'
    rw [fiberMap_fiberι]
    simpa only [Scheme.Hom.comp_apply, ht, ht'] using he
  have tt : t = t' := (Scheme.homeoOfIso (asIso (fiberMap sq z))).injective H
  exact ht.symm.trans ((congrArg (b.fiberι z) tt).trans ht')

set_option backward.isDefEq.respectTransparency false in
/-- A cartesian first projection preserves the actual residue field above an elementary point. -/
theorem projection_residueFieldMap_isIso {P Y Z T : Scheme.{u}}
    {a : P ⟶ Y} {b : P ⟶ Z} {h : Y ⟶ T} {g : Z ⟶ T}
    (sq : IsPullback a b h g) (w : P) [IsIso (g.residueFieldMap (b w))] :
    IsIso (a.residueFieldMap w) := by
  let z := b w
  letI := fiberMap_isIso sq z
  let t := b.asFiber w
  have ht : b.fiberι z t = w := b.fiberι_asFiber w
  letI : IsIso ((fiberMap sq z).residueFieldMap t) := inferInstance
  letI := residueFieldMap_isIso_of_surjectiveOnStalks (b.fiberι z) t
  letI := residueFieldMap_isIso_of_surjectiveOnStalks (h.fiberι (g z)) (fiberMap sq z t)
  haveI : IsIso ((b.fiberι z ≫ a).residueFieldMap t) := by
    rw [← fiberMap_fiberι sq z, Scheme.residueFieldMap_comp]
    infer_instance
  haveI : IsIso (a.residueFieldMap (b.fiberι z t) ≫ (b.fiberι z).residueFieldMap t) := by
    rw [← Scheme.residueFieldMap_comp]
    infer_instance
  have H : IsIso (a.residueFieldMap (b.fiberι z t)) :=
    IsIso.of_isIso_comp_right _ ((b.fiberι z).residueFieldMap t)
  change IsIso (a.residueFieldMap ((b.fiberι (b w)) (b.asFiber w))) at H
  rw [b.fiberι_asFiber w] at H
  exact H

/-- The comparison from a base change along a composite to the original pullback. -/
def comparison {U U' : Scheme.{u}} (f : X ⟶ S) (φ : U ⟶ S) (g : U' ⟶ U)
    (φ' : U' ⟶ S) (hc : φ' = g ≫ φ) : pullback f φ' ⟶ pullback f φ :=
  pullback.map f φ' f φ (𝟙 X) g (𝟙 S) (by simp) (by simpa using hc)

set_option backward.isDefEq.respectTransparency false in
/-- The pullback comparison is itself the base change along `g`. -/
theorem comparison_isPullback {U U' : Scheme.{u}} (f : X ⟶ S) (φ : U ⟶ S)
    (g : U' ⟶ U) (φ' : U' ⟶ S) (hc : φ' = g ≫ φ) :
    IsPullback (comparison f φ g φ' hc) (pullback.snd f φ') (pullback.snd f φ) g := by
  refine IsPullback.of_right (h₁₂ := pullback.fst f φ) ?_ ?_
    (IsPullback.of_hasPullback f φ)
  · have H : comparison f φ g φ' hc ≫ pullback.fst f φ = pullback.fst f φ' := by
      dsimp only [comparison, pullback.map]
      rw [pullback.lift_fst, Category.comp_id]
    rw [H, ← hc]
    exact IsPullback.of_hasPullback f φ'
  · dsimp only [comparison, pullback.map]
    rw [pullback.lift_snd]

/-- Pulling back an open part of a cartesian square gives the cartesian square of open parts. -/
theorem open_isPullback {P Y Z T : Scheme.{u}}
    {a : P ⟶ Y} {b : P ⟶ Z} {h : Y ⟶ T} {g : Z ⟶ T}
    (sq : IsPullback a b h g) (V : Y.Opens) :
    IsPullback (a ∣_ V) ((a ⁻¹ᵁ V).ι ≫ b) (V.ι ≫ h) g :=
  ((isPullback_morphismRestrict a V).flip.paste_horiz sq.flip).flip

set_option backward.isDefEq.respectTransparency false in
/-- A finite open with a singleton distinguished fibre and unchanged residue field retains
these properties after a base change with unchanged residue field at the base point. -/
theorem baseChange_finiteOpen {U U' : Scheme.{u}} (f : X ⟶ S) (φ : U ⟶ S)
    (g : U' ⟶ U) (φ' : U' ⟶ S) (hc : φ' = g ≫ φ)
    (u : U) (u' : U') (hu : g u' = u) [IsIso (g.residueFieldMap u')]
    (x : X) (V : (pullback f φ).Opens) (v : V)
    (hf : IsFinite (V.ι ≫ pullback.snd f φ))
    (hv : ∀ w : V, (V.ι ≫ pullback.snd f φ) w = u ↔ w = v)
    (hx : (V.ι ≫ pullback.fst f φ) v = x)
    (hr : IsIso ((X.residueFieldCongr hx).inv ≫
      (V.ι ≫ pullback.fst f φ).residueFieldMap v)) :
    let k := comparison f φ g φ' hc
    let V' := k ⁻¹ᵁ V
    ∃ (v' : V'),
      ∃ (_ : IsFinite (V'.ι ≫ pullback.snd f φ'))
        (_ : ∀ w' : V', (V'.ι ≫ pullback.snd f φ') w' = u' ↔ w' = v')
        (hx' : (V'.ι ≫ pullback.fst f φ') v' = x),
        IsIso ((X.residueFieldCongr hx').inv ≫
          (V'.ι ≫ pullback.fst f φ').residueFieldMap v') := by
  let k := comparison f φ g φ' hc
  let V' := k ⁻¹ᵁ V
  let a : V'.toScheme ⟶ V.toScheme := k ∣_ V
  let p := V.ι ≫ pullback.snd f φ
  let p' := V'.ι ≫ pullback.snd f φ'
  let q := V.ι ≫ pullback.fst f φ
  let q' := V'.ι ≫ pullback.fst f φ'
  have sq : IsPullback a p' p g := open_isPullback (comparison_isPullback f φ g φ' hc) V
  have hk : k ≫ pullback.fst f φ = pullback.fst f φ' := by
    dsimp only [k, comparison, pullback.map]
    rw [pullback.lift_fst, Category.comp_id]
  have hqp : a ≫ q = q' := by
    dsimp only [a, q, q']
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hk]
  have hpv : p v = u := (hv v).mpr rfl
  let v' := liftPoint sq u' v (hpv.trans hu.symm)
  have hav : a v' = v := liftPoint_fst sq u' v (hpv.trans hu.symm)
  have hpv' : p' v' = u' := liftPoint_snd sq u' v (hpv.trans hu.symm)
  have hf' : IsFinite p' := MorphismProperty.of_isPullback sq hf
  have unique : ∀ w' : V', p' w' = u' ↔ w' = v' := by
    intro w'
    constructor
    · intro hw
      have hpw : p (a w') = u := by
        calc
          p (a w') = g (p' w') :=
            congrArg (fun t : V'.toScheme ⟶ U ↦ t w') sq.w
          _ = u := by rw [hw, hu]
      have haw : a w' = v := (hv (a w')).mp hpw
      exact point_ext_of_residueFieldMap_isIso sq u' w' v' hw hpv' (haw.trans hav.symm)
    · rintro rfl
      exact hpv'
  have hx' : q' v' = x := by
    calc
      q' v' = q (a v') := congrArg (fun t : V'.toScheme ⟶ X ↦ t v') hqp.symm
      _ = x := by rw [hav]; exact hx
  haveI : IsIso (g.residueFieldMap (p' v')) := by rw [hpv']; infer_instance
  haveI : IsIso (a.residueFieldMap v') := projection_residueFieldMap_isIso sq v'
  letI := hr
  letI : IsIso (q.residueFieldMap v) :=
    IsIso.of_isIso_comp_left (X.residueFieldCongr hx).inv (q.residueFieldMap v)
  have hr' : IsIso ((X.residueFieldCongr hx').inv ≫ q'.residueFieldMap v') := by
    rw [AffineFiniteOpen.residueFieldMap_comp_transport a q q' hqp v' v x hav hx hx']
    infer_instance
  exact ⟨v', hf', unique, hx', hr'⟩

/-- The distinguished point of a pulled back open, constructed from the canonical fibre map. -/
def openPoint {U U' : Scheme.{u}} (f : X ⟶ S) (φ : U ⟶ S)
    (g : U' ⟶ U) (φ' : U' ⟶ S) (hc : φ' = g ≫ φ)
    (u : U) (u' : U') (hu : g u' = u) [IsIso (g.residueFieldMap u')]
    (V : (pullback f φ).Opens) (v : V) (hp : (V.ι ≫ pullback.snd f φ) v = u) :
    comparison f φ g φ' hc ⁻¹ᵁ V :=
  liftPoint (open_isPullback (comparison_isPullback f φ g φ' hc) V) u' v
    (hp.trans hu.symm)

set_option backward.isDefEq.respectTransparency false in
/-- The finite-open base-change conclusions for the explicitly constructed point. -/
theorem baseChange_finiteOpen_properties {U U' : Scheme.{u}} (f : X ⟶ S) (φ : U ⟶ S)
    (g : U' ⟶ U) (φ' : U' ⟶ S) (hc : φ' = g ≫ φ)
    (u : U) (u' : U') (hu : g u' = u) [IsIso (g.residueFieldMap u')]
    (x : X) (V : (pullback f φ).Opens) (v : V)
    (hf : IsFinite (V.ι ≫ pullback.snd f φ))
    (hv : ∀ w : V, (V.ι ≫ pullback.snd f φ) w = u ↔ w = v)
    (hx : (V.ι ≫ pullback.fst f φ) v = x)
    (hr : IsIso ((X.residueFieldCongr hx).inv ≫
      (V.ι ≫ pullback.fst f φ).residueFieldMap v)) :
    let V' := comparison f φ g φ' hc ⁻¹ᵁ V
    let v' := openPoint f φ g φ' hc u u' hu V v ((hv v).mpr rfl)
    ∃ (_ : IsFinite (V'.ι ≫ pullback.snd f φ'))
      (_ : ∀ w' : V', (V'.ι ≫ pullback.snd f φ') w' = u' ↔ w' = v')
      (hx' : (V'.ι ≫ pullback.fst f φ') v' = x),
      IsIso ((X.residueFieldCongr hx').inv ≫
        (V'.ι ≫ pullback.fst f φ').residueFieldMap v') := by
  obtain ⟨w, hwf, hwu, hwx, hwr⟩ :=
    baseChange_finiteOpen f φ g φ' hc u u' hu x V v hf hv hx hr
  let v' := openPoint f φ g φ' hc u u' hu V v ((hv v).mpr rfl)
  have hp : (((comparison f φ g φ' hc) ⁻¹ᵁ V).ι ≫ pullback.snd f φ') v' = u' :=
    liftPoint_snd _ _ _ _
  have H : v' = w := (hwu v').mp hp
  subst w
  exact ⟨hwf, hwu, hwx, hwr⟩

end AlgebraicGeometry.Scheme.QuasiFinite.FiniteOpenAt
