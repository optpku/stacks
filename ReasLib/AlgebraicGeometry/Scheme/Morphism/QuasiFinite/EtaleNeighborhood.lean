module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood
public import ReasLib.AlgebraicGeometry.Scheme.Pullback.Opens
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.FiniteOpenAt
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.ResidueField
import Mathlib.RingTheory.Etale.QuasiFinite

/-!
# Elementary étale neighbourhoods of isolated fibre points
-/

@[expose] public section

open CategoryTheory Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

set_option backward.isDefEq.respectTransparency false in
/-- An isolated point in a fibre of a locally finite type morphism has an elementary étale
neighbourhood on which an open part of the base change is finite, has a unique point above the
distinguished point with the same residue field, and retains these properties after every further
elementary étale neighbourhood. -/
@[stacks 02LK]
theorem exists_finiteOpen_etaleNeighborhood {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (x : X)
    (h_isolated : IsOpen ({f.asFiber x} : Set (f.fiber (f x)))) :
    ∃ U : EtaleNeighborhood.Elementary S (f x),
      let E := U.obj
      ∃ (V : (pullback f E.toEtale.hom).Opens) (v : V),
      let p := V.ι ≫ pullback.snd f E.toEtale.hom
      let q := V.ι ≫ pullback.fst f E.toEtale.hom
      ∃ (_ : IsFinite p)
        (_ : ∀ w : V, p w = E.point ↔ w = v)
        (hvX : q v = x)
        (_ : IsIso ((X.residueFieldCongr hvX).inv ≫ q.residueFieldMap v)),
        ∀ U' : EtaleNeighborhood.Elementary E.toEtale.left E.point,
          let E' := U'.obj
          let g := E'.toEtale.hom
          let φ' := g ≫ E.toEtale.hom
          let k := pullback.map f φ' f E.toEtale.hom
            (𝟙 X) g (𝟙 S)
            ((Category.comp_id f).trans (Category.id_comp f).symm)
            (Category.comp_id φ')
          let V' := k ⁻¹ᵁ V
          ∃ (v' : V'),
            let p' := V'.ι ≫ pullback.snd f φ'
            let q' := V'.ι ≫ pullback.fst f φ'
            ∃ (_ : IsFinite p')
              (_ : ∀ w' : V', p' w' = E'.point ↔ w' = v')
              (hvX' : q' v' = x),
              IsIso ((X.residueFieldCongr hvX').inv ≫ q'.residueFieldMap v') := by
  let D := QuasiFinite.FiniteOpenAt.build f x h_isolated
  have hr : IsIso ((X.residueFieldCongr D.q_point).inv ≫
      (D.V.ι ≫ pullback.fst f D.N.obj.toEtale.hom).residueFieldMap D.v) := by
    rw [← D.residueEquiv_symm]
    exact D.residueEquiv.symm.toCommRingCatIso.isIso_hom
  refine ⟨D.N, D.V, D.v, D.finite, D.singleton, D.q_point, hr, ?_⟩
  intro U'
  letI : IsIso (U'.obj.toEtale.hom.residueFieldMap U'.obj.point) := U'.property
  exact QuasiFinite.FiniteOpenAt.baseChange_finiteOpen f D.N.obj.toEtale.hom
    U'.obj.toEtale.hom (U'.obj.toEtale.hom ≫ D.N.obj.toEtale.hom) rfl
    D.N.obj.point U'.obj.point U'.obj.map_point x D.V D.v D.finite D.singleton D.q_point hr

set_option backward.isDefEq.respectTransparency false in
/-- A finite family of isolated points in one fibre of a locally finite type morphism admits a
common elementary étale neighbourhood with finite open pullbacks, unique points over the
distinguished point, and isomorphisms on residue fields. -/
noncomputable def finiteOpenEtaleNeighborhoods {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (s : S) (n : ℕ) (x : Fin n → X)
    (h_image : ∀ i, f (x i) = s)
    (h_isolated : ∀ i, IsOpen ({f.asFiber (x i)} : Set (f.fiber (f (x i))))) :
    Σ U : EtaleNeighborhood.Elementary S s,
      let E := U.obj
      Σ V : Fin n → (pullback f E.toEtale.hom).Opens,
      {v : ∀ i, V i //
      ∀ i,
        let p := (V i).ι ≫ pullback.snd f E.toEtale.hom
        let q := (V i).ι ≫ pullback.fst f E.toEtale.hom
        ∃ (_ : IsFinite p)
          (_ : ∀ w : V i, p w = E.point ↔ w = v i)
          (hvX : q (v i) = x i),
          IsIso ((X.residueFieldCongr hvX).inv ≫ q.residueFieldMap (v i))} := by
  classical
  induction n with
  | zero =>
    let E : EtaleNeighborhood S s := EtaleNeighborhood.of (Scheme.Etale.mk (𝟙 S)) s rfl
    have he : E.IsElementary := by
      change IsIso ((𝟙 S : S ⟶ S).residueFieldMap s)
      rw [Scheme.residueFieldMap_id]
      exact (Iso.refl (S.residueField s)).isIso_hom
    refine ⟨EtaleNeighborhood.Elementary.of E he, Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    intro i
    exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨U, V, v, hV⟩ := ih (fun i ↦ x i.succ)
      (fun i ↦ h_image i.succ) (fun i ↦ h_isolated i.succ)
    let D := QuasiFinite.FiniteOpenAt.build f (x 0) (h_isolated 0)
    let initial : Σ W : EtaleNeighborhood.Elementary S (f (x 0)),
        Σ V₀ : (pullback f W.obj.toEtale.hom).Opens,
        {v₀ : V₀ // ∃ (_ : IsFinite (V₀.ι ≫ pullback.snd f W.obj.toEtale.hom))
          (_ : ∀ w : V₀, (V₀.ι ≫ pullback.snd f W.obj.toEtale.hom) w = W.obj.point ↔ w = v₀)
          (hx : (V₀.ι ≫ pullback.fst f W.obj.toEtale.hom) v₀ = x 0),
          IsIso ((X.residueFieldCongr hx).inv ≫
            (V₀.ι ≫ pullback.fst f W.obj.toEtale.hom).residueFieldMap v₀)} :=
      ⟨D.N, D.V, D.v, D.finite, D.singleton, D.q_point, by
        rw [← D.residueEquiv_symm]
        exact D.residueEquiv.symm.toCommRingCatIso.isIso_hom⟩
    rw [h_image 0] at initial
    obtain ⟨W, V₀, v₀, h₀⟩ := initial
    have hf₀ := h₀.choose
    have hu₀ := h₀.choose_spec.choose
    have hx₀ := h₀.choose_spec.choose_spec.choose
    have hr₀ := h₀.choose_spec.choose_spec.choose_spec
    let φ := U.obj.toEtale.hom
    let ψ := W.obj.toEtale.hom
    letI : AlgebraicGeometry.Etale φ := U.obj.toEtale.prop
    letI : AlgebraicGeometry.Etale ψ := W.obj.toEtale.prop
    letI : IsIso (φ.residueFieldMap U.obj.point) := U.property
    letI : IsIso (ψ.residueFieldMap W.obj.point) := W.property
    let sq := IsPullback.of_hasPullback φ ψ
    let c : (pullback φ ψ : Scheme) :=
      QuasiFinite.FiniteOpenAt.liftPoint sq W.obj.point U.obj.point
        (U.obj.map_point.trans W.obj.map_point.symm)
    have hc₁ : pullback.fst φ ψ c = U.obj.point :=
      QuasiFinite.FiniteOpenAt.liftPoint_fst sq W.obj.point U.obj.point _
    have hc₂ : pullback.snd φ ψ c = W.obj.point :=
      QuasiFinite.FiniteOpenAt.liftPoint_snd sq W.obj.point U.obj.point _
    haveI : IsIso (ψ.residueFieldMap (pullback.snd φ ψ c)) := by
      rw [hc₂]
      infer_instance
    haveI : IsIso (φ.residueFieldMap (pullback.fst φ ψ c)) := by
      rw [hc₁]
      infer_instance
    letI : IsIso ((pullback.fst φ ψ).residueFieldMap c) :=
      QuasiFinite.FiniteOpenAt.projection_residueFieldMap_isIso sq c
    letI : IsIso ((pullback.snd φ ψ).residueFieldMap c) :=
      QuasiFinite.FiniteOpenAt.projection_residueFieldMap_isIso sq.flip c
    let τ := pullback.fst φ ψ ≫ φ
    letI : AlgebraicGeometry.Etale τ := AlgebraicGeometry.Etale.etale_comp _ _
    have hc : τ c = s := by
      change φ (pullback.fst φ ψ c) = s
      rw [hc₁]
      exact U.obj.map_point
    haveI : IsIso (τ.residueFieldMap c) := by
      rw [Scheme.residueFieldMap_comp]
      infer_instance
    let E : EtaleNeighborhood S s := EtaleNeighborhood.of (Scheme.Etale.mk τ) c hc
    have he : E.IsElementary := by
      change IsIso (τ.residueFieldMap c)
      infer_instance
    let N : EtaleNeighborhood.Elementary S s := EtaleNeighborhood.Elementary.of E he
    have hp (i : Fin n) : ((V i).ι ≫ pullback.snd f φ) (v i) = U.obj.point := by
      obtain ⟨_, hu, _, _⟩ := hV i
      exact (hu (v i)).mpr rfl
    let k := QuasiFinite.FiniteOpenAt.comparison f φ (pullback.fst φ ψ) τ rfl
    let V' (i : Fin n) := k ⁻¹ᵁ V i
    let v' (i : Fin n) : V' i := QuasiFinite.FiniteOpenAt.openPoint f φ
      (pullback.fst φ ψ) τ rfl U.obj.point c hc₁ (V i) (v i) (hp i)
    have hV' (i : Fin n) :
        ∃ (_ : IsFinite ((V' i).ι ≫ pullback.snd f τ))
          (_ : ∀ w : V' i, ((V' i).ι ≫ pullback.snd f τ) w = c ↔ w = v' i)
          (hx : ((V' i).ι ≫ pullback.fst f τ) (v' i) = x i.succ),
          IsIso ((X.residueFieldCongr hx).inv ≫
            ((V' i).ι ≫ pullback.fst f τ).residueFieldMap (v' i)) := by
      obtain ⟨hf, hu, hx, hr⟩ := hV i
      exact QuasiFinite.FiniteOpenAt.baseChange_finiteOpen_properties f φ
        (pullback.fst φ ψ) τ rfl U.obj.point c hc₁ (x i.succ)
        (V i) (v i) hf hu hx hr
    have ht : τ = pullback.snd φ ψ ≫ ψ := pullback.condition
    let k₀ := QuasiFinite.FiniteOpenAt.comparison f ψ (pullback.snd φ ψ) τ ht
    let V₀' := k₀ ⁻¹ᵁ V₀
    let v₀' : V₀' := QuasiFinite.FiniteOpenAt.openPoint f ψ (pullback.snd φ ψ)
      τ ht W.obj.point c hc₂ V₀ v₀ ((hu₀ v₀).mpr rfl)
    have h₀ :
        ∃ (_ : IsFinite (V₀'.ι ≫ pullback.snd f τ))
          (_ : ∀ w : V₀', (V₀'.ι ≫ pullback.snd f τ) w = c ↔ w = v₀')
          (hx : (V₀'.ι ≫ pullback.fst f τ) v₀' = x 0),
          IsIso ((X.residueFieldCongr hx).inv ≫
            (V₀'.ι ≫ pullback.fst f τ).residueFieldMap v₀') :=
      QuasiFinite.FiniteOpenAt.baseChange_finiteOpen_properties f ψ
        (pullback.snd φ ψ) τ ht W.obj.point c hc₂ (x 0) V₀ v₀ hf₀ hu₀ hx₀ hr₀
    refine ⟨N, Fin.cases V₀' V', Fin.cases v₀' v', ?_⟩
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact h₀
    · exact hV' j


/-- The existence form of the explicit finite-open construction. -/
@[stacks 02LL]
theorem exists_finiteOpen_etaleNeighborhoods {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (s : S) (n : ℕ) (x : Fin n → X)
    (h_image : ∀ i, f (x i) = s)
    (h_isolated : ∀ i, IsOpen ({f.asFiber (x i)} : Set (f.fiber (f (x i))))) :
    ∃ U : EtaleNeighborhood.Elementary S s,
      let E := U.obj
      ∃ (V : Fin n → (pullback f E.toEtale.hom).Opens) (v : ∀ i, V i),
      ∀ i,
        let p := (V i).ι ≫ pullback.snd f E.toEtale.hom
        let q := (V i).ι ≫ pullback.fst f E.toEtale.hom
        ∃ (_ : IsFinite p)
          (_ : ∀ w : V i, p w = E.point ↔ w = v i)
          (hvX : q (v i) = x i),
          IsIso ((X.residueFieldCongr hvX).inv ≫ q.residueFieldMap (v i)) := by
  let D := finiteOpenEtaleNeighborhoods f s n x h_image h_isolated
  exact ⟨D.1, D.2.1, D.2.2.1, D.2.2.2⟩

set_option backward.isDefEq.respectTransparency false in
/-- The finite-family form of 02LL, independent of a choice of numbering. -/
noncomputable def finiteOpenEtaleNeighborhoodsFinite {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (s : S) {ι : Type*} [Finite ι] (x : ι → X)
    (h_image : ∀ i, f (x i) = s)
    (h_isolated : ∀ i, IsOpen ({f.asFiber (x i)} : Set (f.fiber (f (x i))))) :
    Σ U : EtaleNeighborhood.Elementary S s,
      Σ V : ι → (pullback f U.obj.toEtale.hom).Opens,
      {v : ∀ i, V i //
      ∀ i,
        ∃ (_ : IsFinite ((V i).ι ≫ pullback.snd f U.obj.toEtale.hom))
          (_ : ∀ w : V i, ((V i).ι ≫ pullback.snd f U.obj.toEtale.hom) w =
            U.obj.point ↔ w = v i)
          (hx : ((V i).ι ≫ pullback.fst f U.obj.toEtale.hom) (v i) = x i),
          IsIso ((X.residueFieldCongr hx).inv ≫
            ((V i).ι ≫ pullback.fst f U.obj.toEtale.hom).residueFieldMap (v i))} := by
  classical
  letI := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  obtain ⟨U, V, v, hV⟩ := finiteOpenEtaleNeighborhoods f s (Fintype.card ι)
    (fun j ↦ x (e.symm j)) (fun j ↦ h_image _) (fun j ↦ h_isolated _)
  refine ⟨U, fun i ↦ V (e i), fun i ↦ v (e i), ?_⟩
  intro i
  obtain ⟨hf, hu, hx, hr⟩ := hV (e i)
  letI := hr
  haveI : IsIso (((V (e i)).ι ≫ pullback.fst f U.obj.toEtale.hom).residueFieldMap
      (v (e i))) := IsIso.of_isIso_comp_left (X.residueFieldCongr hx).inv _
  exact ⟨hf, hu, hx.trans (congrArg x (e.symm_apply_apply i)), inferInstance⟩

/-- The existence form of the explicit finite-open construction. -/
theorem exists_finiteOpen_etaleNeighborhoods_finite {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (s : S) {ι : Type*} [Finite ι] (x : ι → X)
    (h_image : ∀ i, f (x i) = s)
    (h_isolated : ∀ i, IsOpen ({f.asFiber (x i)} : Set (f.fiber (f (x i))))) :
    ∃ U : EtaleNeighborhood.Elementary S s,
      ∃ (V : ι → (pullback f U.obj.toEtale.hom).Opens) (v : ∀ i, V i),
      ∀ i,
        ∃ (_ : IsFinite ((V i).ι ≫ pullback.snd f U.obj.toEtale.hom))
          (_ : ∀ w : V i, ((V i).ι ≫ pullback.snd f U.obj.toEtale.hom) w =
            U.obj.point ↔ w = v i)
          (hx : ((V i).ι ≫ pullback.fst f U.obj.toEtale.hom) (v i) = x i),
          IsIso ((X.residueFieldCongr hx).inv ≫
            ((V i).ι ≫ pullback.fst f U.obj.toEtale.hom).residueFieldMap (v i)) := by
  let D := finiteOpenEtaleNeighborhoodsFinite f s x h_image h_isolated
  exact ⟨D.1, D.2.1, D.2.2.1, D.2.2.2⟩

set_option backward.isDefEq.respectTransparency false in
/-- Finitely many distinct isolated points in one fibre of a locally finite type morphism have,
after an étale base neighbourhood, finite open neighbourhoods whose unique selected fibre points
exhaust the points above each original point and induce finite purely inseparable residue-field
extensions. -/
noncomputable def finiteOpenEtaleNeighborhoodsPurelyInseparable
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (s : S) (n : ℕ) (x : Fin n → X) (h_image : ∀ i, f (x i) = s)
    (h_injective : Function.Injective x)
    (h_isolated : ∀ i, IsOpen ({f.asFiber (x i)} : Set (f.fiber (f (x i))))) :
    Σ U : EtaleNeighborhood S s, Σ m : Fin n → ℕ,
      Σ V : ∀ i, Fin (m i) → (pullback f U.toEtale.hom).Opens,
      {v : ∀ i j, V i j //
      let P := pullback f U.toEtale.hom
      let p := pullback.snd f U.toEtale.hom
      let q := pullback.fst f U.toEtale.hom
      let pV := fun i j ↦ (V i j).ι ≫ p
      ∃ (h_finite : ∀ i j, IsFinite (pV i j))
        (h_point : ∀ i j, pV i j (v i j) = U.point)
        (h_unique : ∀ i j (w : V i j), pV i j w = U.point → w = v i j)
        (h_residue_finite : ∀ i j,
          ((Scheme.residueFieldCongr (h_point i j)).inv ≫
            (pV i j).residueFieldMap (v i j)).hom.Finite)
        (h_residue_purelyInseparable : ∀ i j,
          ((Scheme.residueFieldCongr (h_point i j)).inv ≫
            (pV i j).residueFieldMap (v i j)).hom.IsPurelyInseparable)
        (h_distinct : Function.Injective (fun a : Σ i, Fin (m i) ↦
          (V a.1 a.2).ι (v a.1 a.2)))
        (h_mapsTo : ∀ i j, q ((V i j).ι (v i j)) = x i),
        ∀ i (w : P), p w = U.point → q w = x i →
          ∃ j, w = (V i j).ι (v i j)} := by
  classical
  let C := S.affineOpenCover
  let ci := C.idx s
  letI : IsOpenImmersion (C.f ci) := C.map_prop ci
  let e := (C.f ci).isOpenEmbedding.isEmbedding.toHomeomorph
  let ap := e.symm ⟨s, C.covers s⟩
  have hap : C.f ci ap = s := congrArg Subtype.val (e.apply_symm_apply ⟨s, C.covers s⟩)
  have hq (i : Fin n) : f.QuasiFiniteAt (x i) :=
    Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (h_isolated i)
  let N := QuasiFiniteAt.FiniteResidueFamily.neighborhood f s x h_image C ci ⟨ap, hap⟩ hq
  let m := QuasiFiniteAt.FiniteResidueFamily.neighborhoodBranchCount
    f s x h_image C ci ⟨ap, hap⟩ hq
  let T := Σ i, Fin (m i)
  let φ := N.toEtale.hom
  let P := pullback f φ
  let p := pullback.snd f φ
  let q := pullback.fst f φ
  let y : T → P := fun a ↦ QuasiFiniteAt.FiniteResidueFamily.indexedNeighborhoodBranchPoint
    f s x h_image C ci ⟨ap, hap⟩ hq a.1 a.2
  have hyp (a : T) : p (y a) = N.point :=
    QuasiFiniteAt.FiniteResidueFamily.neighborhoodBranchPoint_snd
      f s x h_image C ci ⟨ap, hap⟩ hq a.1 _
  have hyq (a : T) : q (y a) = x a.1 :=
    QuasiFiniteAt.FiniteResidueFamily.neighborhoodBranchPoint_fst
      f s x h_image C ci ⟨ap, hap⟩ hq a.1 _
  have hyinj : Function.Injective y :=
    QuasiFiniteAt.FiniteResidueFamily.indexedNeighborhoodBranchPoint_injective
      f s x h_image C ci ⟨ap, hap⟩ hq h_injective
  have hyisolated (a : T) : IsOpen ({p.asFiber (y a)} : Set (p.fiber (p (y a)))) :=
    QuasiFiniteAt.FiniteResidueFamily.neighborhoodBranchPoint_isolated
      f s x h_image C ci ⟨ap, hap⟩ hq a.1 _
  obtain ⟨W, O, o, hO⟩ := finiteOpenEtaleNeighborhoodsFinite p N.point y hyp hyisolated
  let g := W.obj.toEtale.hom
  let τ := g ≫ φ
  letI : AlgebraicGeometry.Etale g := W.obj.toEtale.prop
  letI : AlgebraicGeometry.Etale φ := N.toEtale.prop
  letI : AlgebraicGeometry.Etale τ := AlgebraicGeometry.Etale.etale_comp _ _
  have hτ : τ W.obj.point = s := by
    change φ (g W.obj.point) = s
    rw [W.obj.map_point]
    exact N.map_point
  let U : EtaleNeighborhood S s := EtaleNeighborhood.of (Scheme.Etale.mk τ) W.obj.point hτ
  letI : IsIso (g.residueFieldMap W.obj.point) := W.property
  let e : pullback p g ≅ pullback f τ := pullbackLeftPullbackSndIso f φ g
  let k := QuasiFinite.FiniteOpenAt.comparison f φ g τ rfl
  have hkq : k ≫ q = pullback.fst f τ := by
    dsimp only [k, q, QuasiFinite.FiniteOpenAt.comparison, pullback.map]
    rw [pullback.lift_fst, Category.comp_id]
  have hkp : k ≫ p = pullback.snd f τ ≫ g := by
    dsimp only [k, p, QuasiFinite.FiniteOpenAt.comparison, pullback.map]
    rw [pullback.lift_snd]
  have hek : e.hom ≫ k = pullback.fst p g := by
    apply pullback.hom_ext
    · rw [Category.assoc, hkq]
      exact pullbackLeftPullbackSndIso_hom_fst f φ g
    · rw [Category.assoc, hkp, ← Category.assoc]
      change (e.hom ≫ pullback.snd f τ) ≫ g = _
      rw [pullbackLeftPullbackSndIso_hom_snd]
      exact pullback.condition.symm
  let V (a : T) := e.hom ''ᵁ O a
  let I (a : T) := e.hom.isoImage (O a)
  let v (a : T) : V a := (I a).hom (o a)
  let pv (a : T) := (V a).ι ≫ pullback.snd f τ
  let qv (a : T) := (V a).ι ≫ k
  let lp (a : T) := (O a).ι ≫ pullback.snd p g
  let lq (a : T) := (O a).ι ≫ pullback.fst p g
  have hip (a : T) : (I a).hom ≫ pv a = lp a := by
    dsimp only [pv, lp]
    rw [← Category.assoc, Scheme.Hom.isoImage_hom_ι, Category.assoc]
    exact congrArg ((O a).ι ≫ ·) (pullbackLeftPullbackSndIso_hom_snd f φ g)
  have hiq (a : T) : (I a).hom ≫ qv a = lq a := by
    dsimp only [qv, lq]
    rw [← Category.assoc, Scheme.Hom.isoImage_hom_ι, Category.assoc, hek]
  have hpform (a : T) : pv a = (I a).inv ≫ lp a := by
    rw [← hip a]
    simp
  have hqform (a : T) : qv a = (I a).inv ≫ lq a := by
    rw [← hiq a]
    simp
  have hvback (a : T) : (I a).inv (v a) = o a :=
    (Scheme.homeoOfIso (I a)).symm_apply_apply (o a)
  have hvp (a : T) : pv a (v a) = W.obj.point := by
    rw [hpform, Scheme.Hom.comp_apply, hvback]
    obtain ⟨_, hu, _, _⟩ := hO a
    exact (hu (o a)).mpr rfl
  have hvq (a : T) : qv a (v a) = y a := by
    obtain ⟨_, _, hx, _⟩ := hO a
    rw [hqform, Scheme.Hom.comp_apply, hvback]
    exact hx
  have hvfinite (a : T) : IsFinite (pv a) := by
    obtain ⟨hf, _, _, _⟩ := hO a
    rw [hpform]
    exact @AlgebraicGeometry.IsFinite.instCompScheme _ _ (I a).inv _ (lp a)
      (inferInstance) hf
  have hvunique (a : T) (w : V a) (hw : pv a w = W.obj.point) : w = v a := by
    obtain ⟨_, hu, _, _⟩ := hO a
    have hw' : lp a ((I a).inv w) = W.obj.point := by
      rw [← Scheme.Hom.comp_apply, ← hpform]
      exact hw
    have heq : (I a).inv w = o a := (hu _).mp hw'
    exact (Scheme.homeoOfIso (I a)).symm.injective (heq.trans (hvback a).symm)
  have hvresidue (a : T) :
      ((W.obj.toEtale.left.residueFieldCongr (hvp a)).inv ≫
        (pv a).residueFieldMap (v a)).hom.Finite ∧
      ((W.obj.toEtale.left.residueFieldCongr (hvp a)).inv ≫
        (pv a).residueFieldMap (v a)).hom.IsPurelyInseparable := by
    obtain ⟨_, _, hx, hr⟩ := hO a
    letI := hr
    haveI : IsIso ((lq a).residueFieldMap (o a)) :=
      IsIso.of_isIso_comp_left (P.residueFieldCongr hx).inv _
    haveI : IsIso ((lq a).residueFieldMap ((I a).inv (v a))) := by
      rw [hvback]
      infer_instance
    haveI : IsIso ((qv a).residueFieldMap (v a)) := by
      rw [hqform, Scheme.residueFieldMap_comp]
      infer_instance
    haveI : IsIso ((P.residueFieldCongr (hvq a)).inv ≫ (qv a).residueFieldMap (v a)) :=
      inferInstance
    haveI : IsIso ((N.toEtale.left.residueFieldCongr W.obj.map_point).inv ≫
        g.residueFieldMap W.obj.point) := inferInstance
    have hsquare : qv a ≫ p = pv a ≫ g := by
      dsimp only [qv, pv]
      rw [Category.assoc, hkp]
      simp only [Category.assoc]
    have hb := QuasiFiniteAt.FiniteResidueFamily.neighborhoodBranchPoint_residueField_properties
      f s x h_image C ci ⟨ap, hap⟩ hq a.1
      (QuasiFiniteAt.FiniteResidueFamily.neighborhoodBranchEnumeration
        f s x h_image C ci ⟨ap, hap⟩ hq a.1 a.2)
    exact QuasiFinite.FiniteOpenAt.residueFieldMap_finite_purelyInseparable_of_square
      (qv a) (pv a) p g hsquare (v a) (y a) W.obj.point N.point
      (hvq a) (hvp a) (hyp a) W.obj.map_point hb.1 hb.2
  have hvmaps (a : T) : pullback.fst f τ ((V a).ι (v a)) = x a.1 := by
    calc
      pullback.fst f τ ((V a).ι (v a)) = q (qv a (v a)) :=
        congrArg (fun t : pullback f τ ⟶ X ↦ t ((V a).ι (v a))) hkq.symm
      _ = x a.1 := by rw [hvq]; exact hyq a
  have hvinj : Function.Injective (fun a : T ↦ (V a).ι (v a)) := by
    intro a b hab
    apply hyinj
    exact (hvq a).symm.trans ((congrArg k hab).trans (hvq b))
  refine ⟨U, m, fun i j ↦ V ⟨i, j⟩, fun i j ↦ v ⟨i, j⟩,
    fun i j ↦ hvfinite ⟨i, j⟩, fun i j ↦ hvp ⟨i, j⟩,
    fun i j w hw ↦ hvunique ⟨i, j⟩ w hw,
    fun i j ↦ (hvresidue ⟨i, j⟩).1, fun i j ↦ (hvresidue ⟨i, j⟩).2,
    hvinj, fun i j ↦ hvmaps ⟨i, j⟩, ?_⟩
  intro i w hw hwx
  change pullback.snd f τ w = W.obj.point at hw
  change pullback.fst f τ w = x i at hwx
  have hkwp : p (k w) = N.point := by
    calc
      p (k w) = g (pullback.snd f τ w) := congrArg (fun t : pullback f τ ⟶ N.toEtale.left ↦ t w) hkp
      _ = N.point := by rw [hw]; exact W.obj.map_point
  have hkwq : q (k w) = x i :=
    (congrArg (fun t : pullback f τ ⟶ X ↦ t w) hkq).trans hwx
  obtain ⟨j, hj⟩ := QuasiFiniteAt.FiniteResidueFamily.indexedNeighborhoodBranchPoint_exhaustive
    f s x h_image C ci ⟨ap, hap⟩ hq i (k w) hkwp hkwq
  refine ⟨j, ?_⟩
  exact QuasiFinite.FiniteOpenAt.point_ext_of_residueFieldMap_isIso
    (QuasiFinite.FiniteOpenAt.comparison_isPullback f φ g τ rfl) W.obj.point
    w ((V ⟨i, j⟩).ι (v ⟨i, j⟩)) hw (hvp ⟨i, j⟩)
    (hj.symm.trans (hvq ⟨i, j⟩).symm)

/-- The existence form of the explicit finite-open construction. -/
@[stacks 02LM]
theorem exists_finiteOpen_etaleNeighborhoods_purelyInseparable
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (s : S) (n : ℕ) (x : Fin n → X) (h_image : ∀ i, f (x i) = s)
    (h_injective : Function.Injective x)
    (h_isolated : ∀ i, IsOpen ({f.asFiber (x i)} : Set (f.fiber (f (x i))))) :
    ∃ (U : EtaleNeighborhood S s) (m : Fin n → ℕ)
      (V : ∀ i, Fin (m i) → (pullback f U.toEtale.hom).Opens)
      (v : ∀ i j, V i j),
      let P := pullback f U.toEtale.hom
      let p := pullback.snd f U.toEtale.hom
      let q := pullback.fst f U.toEtale.hom
      let pV := fun i j ↦ (V i j).ι ≫ p
      ∃ (h_finite : ∀ i j, IsFinite (pV i j))
        (h_point : ∀ i j, pV i j (v i j) = U.point)
        (h_unique : ∀ i j (w : V i j), pV i j w = U.point → w = v i j)
        (h_residue_finite : ∀ i j,
          ((Scheme.residueFieldCongr (h_point i j)).inv ≫
            (pV i j).residueFieldMap (v i j)).hom.Finite)
        (h_residue_purelyInseparable : ∀ i j,
          ((Scheme.residueFieldCongr (h_point i j)).inv ≫
            (pV i j).residueFieldMap (v i j)).hom.IsPurelyInseparable)
        (h_distinct : Function.Injective (fun a : Σ i, Fin (m i) ↦
          (V a.1 a.2).ι (v a.1 a.2)))
        (h_mapsTo : ∀ i j, q ((V i j).ι (v i j)) = x i),
        ∀ i (w : P), p w = U.point → q w = x i →
          ∃ j, w = (V i j).ι (v i j) := by
  let D := finiteOpenEtaleNeighborhoodsPurelyInseparable f s n x h_image h_injective h_isolated
  exact ⟨D.1, D.2.1, D.2.2.1, D.2.2.2.1, D.2.2.2.2⟩


set_option backward.isDefEq.respectTransparency false in
/-- Finite open charts in a separated morphism can be made disjoint without
changing their marked singleton fibres. The new chart is the old chart minus
all the other charts; the remaining summand is their common complement. -/
private theorem disjointify_finiteOpen_singleton_fibers
    {P B : Scheme.{u}} (p : P ⟶ B) [IsSeparated p]
    {ι : Type*} [Finite ι] (b : B) (V : ι → P.Opens) (v : ∀ i, V i)
    (hfinite : ∀ i, IsFinite ((V i).ι ≫ p))
    (hpoint : ∀ i, ((V i).ι ≫ p) (v i) = b)
    (hunique : ∀ i (w : V i), ((V i).ι ≫ p) w = b → w = v i)
    (hdistinct : Function.Injective (fun i ↦ (V i).ι (v i))) :
    ∃ (D : Option ι → P.Opens) (d : ∀ i, D (some i)),
      iSup D = ⊤ ∧
      Pairwise (fun i j ↦ Disjoint (D i : Set P) (D j : Set P)) ∧
      (∀ i, IsClopen (D i : Set P)) ∧
      ∀ i, ∃ h : D (some i) ≤ V i,
        IsFinite ((D (some i)).ι ≫ p) ∧ P.homOfLE h (d i) = v i := by
  classical
  have hclosed (i : ι) : IsClosed (V i : Set P) := by
    letI := hfinite i
    letI : IsFinite (V i).ι := IsFinite.of_comp (V i).ι p
    simpa only [Scheme.Opens.range_ι] using (V i).ι.isClosedMap.isClosed_range
  let other (i : ι) : P.Opens := ⨆ j : {j : ι // j ≠ i}, V j.val
  have hother (i : ι) : IsClosed (other i : Set P) := by
    simpa only [other, TopologicalSpace.Opens.coe_iSup] using
      (isClosed_iUnion_of_finite (fun j : {j : ι // j ≠ i} ↦ hclosed j.val))
  let A (i : ι) : P.Opens := V i ⊓ ⟨(other i : Set P)ᶜ, (hother i).isOpen_compl⟩
  have hAclosed (i : ι) : IsClosed (A i : Set P) :=
    (hclosed i).inter (other i).isOpen.isClosed_compl
  have hv (i : ι) : (v i).val ∈ A i := by
    refine ⟨(v i).property, ?_⟩
    intro hi
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hi
    have he : (⟨(v i).val, hj⟩ : V j.val) = v j.val :=
      hunique j.val _ (hpoint i)
    exact j.property (hdistinct (congrArg Subtype.val he).symm)
  have hpair : Pairwise (fun i j ↦ Disjoint (A i : Set P) (A j : Set P)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    exact hzi.2 (TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨j, hij.symm⟩, hzj.1⟩)
  let union : P.Opens := ⨆ i, A i
  have hUnion : IsClosed (union : Set P) := by
    simpa only [union, TopologicalSpace.Opens.coe_iSup] using
      (isClosed_iUnion_of_finite hAclosed)
  let R : P.Opens := ⟨(union : Set P)ᶜ, hUnion.isOpen_compl⟩
  let D : Option ι → P.Opens := fun i ↦ i.elim R A
  let d (i : ι) : D (some i) := ⟨(v i).val, hv i⟩
  refine ⟨D, d, ?_, ?_, ?_, ?_⟩
  · apply top_unique
    intro z hz
    by_cases h : z ∈ union
    · obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨some i, hi⟩
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨none, h⟩
  · intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact False.elim (hij rfl)
      | some j =>
        apply Set.disjoint_left.mpr
        intro z hzR hzA
        exact hzR (TopologicalSpace.Opens.mem_iSup.mpr ⟨j, hzA⟩)
    | some i =>
      cases j with
      | none =>
        apply Set.disjoint_left.mpr
        intro z hzA hzR
        exact hzR (TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hzA⟩)
      | some j => exact hpair (fun e ↦ hij (congrArg some e))
  · intro i
    cases i with
    | none => exact ⟨union.isOpen.isClosed_compl, R.isOpen⟩
    | some i => exact ⟨hAclosed i, (A i).isOpen⟩
  · intro i
    let h : D (some i) ≤ V i := inf_le_left
    let k := P.homOfLE h
    have hkclosed : IsClosed (Set.range k) := by
      change IsClosed (Set.range (P.homOfLE h))
      change IsClosed ((P.homOfLE h).opensRange : Set (V i))
      rw [Scheme.opensRange_homOfLE]
      exact (hAclosed i).preimage (V i).ι.continuous
    letI : IsClosedImmersion k := IsClosedImmersion.of_isPreimmersion k hkclosed
    have hk : k ≫ (V i).ι = (D (some i)).ι := P.homOfLE_ι h
    have hf : IsFinite ((D (some i)).ι ≫ p) := by
      rw [← hk, Category.assoc]
      letI := hfinite i
      infer_instance
    refine ⟨h, hf, ?_⟩
    apply Subtype.ext
    exact P.homOfLE_apply h (d i)

set_option backward.isDefEq.respectTransparency false in
/-- Finitely many distinct isolated points in one fibre of a separated locally finite type
morphism admit an elementary étale base neighbourhood whose pullback decomposes into pairwise
disjoint clopen pieces: a finite piece with one distinguished-fibre point and unchanged residue
field for each selected point, and a complementary piece avoiding all selected points. -/
@[stacks 02LN]
theorem exists_clopen_decomposition_etaleNeighborhood {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] [IsSeparated f] (s : S) (n : ℕ) (x : Fin n → X)
    (h_image : ∀ i, f (x i) = s) (h_distinct : Function.Injective x)
    (h_isolated : ∀ i, IsOpen ({f.asFiber (x i)} : Set (f.fiber (f (x i))))) :
    ∃ U : EtaleNeighborhood.Elementary S s,
      let E := U.obj
      let P := pullback f E.toEtale.hom
      ∃ (D : Option (Fin n) → P.Opens) (v : ∀ i, D (some i))
        (_ : iSup D = ⊤)
        (_ : Pairwise (fun j k ↦ Disjoint (D j : Set P) (D k : Set P)))
        (_ : ∀ j, IsClopen (D j : Set P))
        (_ : ∀ i,
          let V := D (some i)
          let p := V.ι ≫ pullback.snd f E.toEtale.hom
          let q := V.ι ≫ pullback.fst f E.toEtale.hom
          ∃ (_ : IsFinite p)
            (_ : ∀ w : V, p w = E.point ↔ w = v i)
            (hvX : q (v i) = x i),
            IsIso ((X.residueFieldCongr hvX).inv ≫ q.residueFieldMap (v i))),
        let W := D none
        let p := W.ι ≫ pullback.snd f E.toEtale.hom
        let q := W.ι ≫ pullback.fst f E.toEtale.hom
        ∀ w : W, p w = E.point → ∀ i, q w ≠ x i := by
  classical
  obtain ⟨U, V, v, hV⟩ :=
    exists_finiteOpen_etaleNeighborhoods f s n x h_image h_isolated
  let E := U.obj
  let P := pullback f E.toEtale.hom
  let p := pullback.snd f E.toEtale.hom
  let q := pullback.fst f E.toEtale.hom
  have hf (i : Fin n) : IsFinite ((V i).ι ≫ p) := (hV i).choose
  have hp (i : Fin n) : ((V i).ι ≫ p) (v i) = E.point :=
    ((hV i).choose_spec.choose (v i)).mpr rfl
  have hu (i : Fin n) (w : V i) (hw : ((V i).ι ≫ p) w = E.point) : w = v i :=
    ((hV i).choose_spec.choose w).mp hw
  have hx (i : Fin n) : ((V i).ι ≫ q) (v i) = x i :=
    (hV i).choose_spec.choose_spec.choose
  have hinj : Function.Injective (fun i ↦ (V i).ι (v i)) := by
    intro i j hij
    apply h_distinct
    exact (hx i).symm.trans ((congrArg q hij).trans (hx j))
  obtain ⟨D, d, hcover, hdisjoint, hclopen, hD⟩ :=
    disjointify_finiteOpen_singleton_fibers p E.point V v hf hp hu hinj
  refine ⟨U, D, d, hcover, hdisjoint, hclopen, ?_, ?_⟩
  · intro i
    obtain ⟨h, hfin, he⟩ := hD i
    let k := P.homOfLE h
    have hkp : k ≫ ((V i).ι ≫ p) = (D (some i)).ι ≫ p := by
      rw [← Category.assoc, Scheme.homOfLE_ι]
    have hkq : k ≫ ((V i).ι ≫ q) = (D (some i)).ι ≫ q := by
      rw [← Category.assoc, Scheme.homOfLE_ι]
    have hpoint : ((D (some i)).ι ≫ p) (d i) = E.point := by
      rw [← hkp, Scheme.Hom.comp_apply, he]
      exact hp i
    have hunique (w : D (some i)) : ((D (some i)).ι ≫ p) w = E.point ↔ w = d i := by
      constructor
      · intro hw
        apply k.injective
        rw [he]
        exact hu i (k w) (by simpa only [← Scheme.Hom.comp_apply, hkp] using hw)
      · rintro rfl
        exact hpoint
    have hmaps : ((D (some i)).ι ≫ q) (d i) = x i := by
      rw [← hkq, Scheme.Hom.comp_apply, he]
      exact hx i
    haveI : IsIso ((X.residueFieldCongr (hx i)).inv ≫
        ((V i).ι ≫ q).residueFieldMap (v i)) :=
      (hV i).choose_spec.choose_spec.choose_spec
    haveI : IsIso (((V i).ι ≫ q).residueFieldMap (v i)) :=
      IsIso.of_isIso_comp_left (X.residueFieldCongr (hx i)).inv _
    haveI : IsIso (((V i).ι ≫ q).residueFieldMap (k (d i))) := by
      rw [he]
      infer_instance
    haveI : IsIso (((D (some i)).ι ≫ q).residueFieldMap (d i)) := by
      rw [← hkq, Scheme.residueFieldMap_comp]
      infer_instance
    exact ⟨hfin, hunique, hmaps, inferInstance⟩
  · change ∀ w : D none, ((D none).ι ≫ p) w = E.point →
      ∀ i, ((D none).ι ≫ q) w ≠ x i
    intro w hw i hwi
    letI : IsIso (E.toEtale.hom.residueFieldMap E.point) := U.property
    have heq : w.val = (V i).ι (v i) :=
      QuasiFinite.FiniteOpenAt.point_ext_of_residueFieldMap_isIso
        (IsPullback.of_hasPullback f E.toEtale.hom) E.point w.val ((V i).ι (v i))
        hw (hp i) (hwi.trans (hx i).symm)
    obtain ⟨h, _, he⟩ := hD i
    have hd : (D (some i)).ι (d i) = (V i).ι (v i) := by
      exact (congrArg (fun t : (D (some i)).toScheme ⟶ P ↦ t (d i))
        (P.homOfLE_ι h)).symm.trans (congrArg (fun z ↦ (V i).ι z) he)
    exact Set.disjoint_left.mp (hdisjoint (show (none : Option (Fin n)) ≠ some i from
      by simp)) w.property (by
        rw [heq, ← hd]
        exact (d i).property)


set_option backward.isDefEq.respectTransparency false in
/-- Finitely many distinct isolated points in one fibre of a separated locally finite type
morphism admit, after an étale base neighbourhood, a pairwise disjoint clopen decomposition into
finite pieces with singleton distinguished fibres and purely inseparable residue-field extensions,
together with a complementary piece avoiding the selected points. -/
@[stacks 02LO]
theorem exists_clopen_decomposition_purelyInseparable {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] [IsSeparated f] (s : S) (n : ℕ) (x : Fin n → X)
    (h_image : ∀ i, f (x i) = s) (h_distinct : Function.Injective x)
    (h_isolated : ∀ i, IsOpen ({f.asFiber (x i)} : Set (f.fiber (f (x i))))) :
    ∃ (U : EtaleNeighborhood S s) (m : Fin n → ℕ)
      (D : Option (Σ i, Fin (m i)) → (pullback f U.toEtale.hom).Opens)
      (v : ∀ i j, D (some ⟨i, j⟩)),
      let P := pullback f U.toEtale.hom
      ∃ (_ : iSup D = ⊤)
        (_ : Pairwise (fun a b ↦ Disjoint (D a : Set P) (D b : Set P)))
        (_ : ∀ a, IsClopen (D a : Set P))
        (_ : ∀ i j,
          let V := D (some ⟨i, j⟩)
          let pV := V.ι ≫ pullback.snd f U.toEtale.hom
          let qV := V.ι ≫ pullback.fst f U.toEtale.hom
          ∃ (_ : IsFinite pV)
            (h_point : pV (v i j) = U.point)
            (_ : ∀ w : V, pV w = U.point → w = v i j)
            (_ : qV (v i j) = x i),
            ((Scheme.residueFieldCongr h_point).inv ≫
              pV.residueFieldMap (v i j)).hom.IsPurelyInseparable),
        let W := D none
        let pW := W.ι ≫ pullback.snd f U.toEtale.hom
        let qW := W.ι ≫ pullback.fst f U.toEtale.hom
        ∀ w : W, pW w = U.point → ∀ i, qW w ≠ x i := by
  classical
  obtain ⟨U, m, V, v, hf, hp, hu, hrfinite, hrpure, hinj, hx, hexhaust⟩ :=
    exists_finiteOpen_etaleNeighborhoods_purelyInseparable f s n x h_image h_distinct h_isolated
  let P := pullback f U.toEtale.hom
  let p := pullback.snd f U.toEtale.hom
  let q := pullback.fst f U.toEtale.hom
  let T := Σ i, Fin (m i)
  obtain ⟨D, d, hcover, hdisjoint, hclopen, hD⟩ :=
    disjointify_finiteOpen_singleton_fibers p U.point
      (fun a : T ↦ V a.1 a.2) (fun a ↦ v a.1 a.2)
      (fun a ↦ hf a.1 a.2) (fun a ↦ hp a.1 a.2)
      (fun a w hw ↦ hu a.1 a.2 w hw) hinj
  refine ⟨U, m, D, fun i j ↦ d ⟨i, j⟩, hcover, hdisjoint, hclopen, ?_, ?_⟩
  · intro i j
    obtain ⟨h, hfin, he⟩ := hD ⟨i, j⟩
    let k := P.homOfLE h
    let pv := (D (some ⟨i, j⟩)).ι ≫ p
    have hkp : k ≫ ((V i j).ι ≫ p) = pv := by
      rw [← Category.assoc, Scheme.homOfLE_ι]
    have hpoint : pv (d ⟨i, j⟩) = U.point := by
      rw [← hkp, Scheme.Hom.comp_apply, he]
      exact hp i j
    have hunique (w : D (some ⟨i, j⟩)) (hw : pv w = U.point) : w = d ⟨i, j⟩ := by
      apply k.injective
      rw [he]
      apply hu i j (k w)
      exact ((Scheme.Hom.comp_apply k ((V i j).ι ≫ p) w).symm.trans
        (congrArg (fun t : (D (some ⟨i, j⟩)).toScheme ⟶ U.toEtale.left ↦ t w) hkp)).trans hw
    have hmaps : ((D (some ⟨i, j⟩)).ι ≫ q) (d ⟨i, j⟩) = x i := by
      have heval := congrArg (fun z ↦ (V i j).ι z) he
      have hd : (D (some ⟨i, j⟩)).ι (d ⟨i, j⟩) = (V i j).ι (v i j) := by
        exact (congrArg (fun t : (D (some ⟨i, j⟩)).toScheme ⟶ P ↦ t (d ⟨i, j⟩))
          (P.homOfLE_ι h)).symm.trans heval
      exact (congrArg q hd).trans (hx i j)
    haveI : IsIso (((V i j).toScheme.residueFieldCongr he).inv ≫
        k.residueFieldMap (d ⟨i, j⟩)) := inferInstance
    haveI : IsIso ((U.toEtale.left.residueFieldCongr (show U.point = U.point from rfl)).inv ≫
        (𝟙 U.toEtale.left : U.toEtale.left ⟶ U.toEtale.left).residueFieldMap U.point) :=
      inferInstance
    have hres := QuasiFinite.FiniteOpenAt.residueFieldMap_finite_purelyInseparable_of_square
      k pv ((V i j).ι ≫ p) (𝟙 U.toEtale.left)
      (hkp.trans (Category.comp_id pv).symm)
      (d ⟨i, j⟩) (v i j) U.point U.point he hpoint (hp i j) rfl
      (hrfinite i j) (hrpure i j)
    exact ⟨hfin, hpoint, hunique, hmaps, hres.2⟩
  · change ∀ w : D none, ((D none).ι ≫ p) w = U.point →
      ∀ i, ((D none).ι ≫ q) w ≠ x i
    intro w hw i hwi
    obtain ⟨j, hj⟩ := hexhaust i w.val hw hwi
    obtain ⟨h, _, he⟩ := hD ⟨i, j⟩
    have hd : (D (some ⟨i, j⟩)).ι (d ⟨i, j⟩) = (V i j).ι (v i j) := by
      exact (congrArg (fun t : (D (some ⟨i, j⟩)).toScheme ⟶ P ↦ t (d ⟨i, j⟩))
        (P.homOfLE_ι h)).symm.trans (congrArg (fun z ↦ (V i j).ι z) he)
    exact Set.disjoint_left.mp (hdisjoint (show (none : Option T) ≠ some ⟨i, j⟩ from
      by simp)) w.property (by
        rw [hj, ← hd]
        exact (d ⟨i, j⟩).property)


/-- After an elementary étale base change, a separated locally finite type morphism with
finitely many isolated points in the distinguished fibre decomposes into a finite clopen part
and a clopen part whose distinguished fibre has no isolated points. -/
@[stacks 02LP]
theorem exists_clopen_decomposition_noIsolatedFiber {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] [IsSeparated f] (s : S)
    (h_isolated : Set.Finite
      {x : f.fiber s | IsOpen ({x} : Set (f.fiber s))}) :
    ∃ U : EtaleNeighborhood.Elementary S s,
      let E := U.obj
      let P := pullback f E.toEtale.hom
      ∃ (W V : P.Opens)
        (_ : W ⊔ V = ⊤)
        (_ : Disjoint (W : Set P) (V : Set P))
        (_ : IsClopen (W : Set P))
        (_ : IsClopen (V : Set P)),
        let pV := V.ι ≫ pullback.snd f E.toEtale.hom
        let pW := W.ι ≫ pullback.snd f E.toEtale.hom
        ∃ (_ : IsFinite pV),
          ∀ w : pW.fiber E.point,
            ¬ IsOpen ({w} : Set (pW.fiber E.point)) := sorry

/-- If the point-set fibre of a separated locally finite type morphism is finite, then after an
elementary étale base change it decomposes into a finite clopen part and a clopen part with empty
distinguished fibre. -/
@[stacks 02LP]
theorem exists_clopen_decomposition_emptyFiber_of_finite {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] [IsSeparated f] (s : S)
    (h_finite : Set.Finite (f ⁻¹' ({s} : Set S))) :
    ∃ U : EtaleNeighborhood.Elementary S s,
      let E := U.obj
      let P := pullback f E.toEtale.hom
      ∃ (W V : P.Opens)
        (_ : W ⊔ V = ⊤)
        (_ : Disjoint (W : Set P) (V : Set P))
        (_ : IsClopen (W : Set P))
        (_ : IsClopen (V : Set P)),
        let pV := V.ι ≫ pullback.snd f E.toEtale.hom
        let pW := W.ι ≫ pullback.snd f E.toEtale.hom
        ∃ (_ : IsFinite pV), IsEmpty (pW.fiber E.point) := sorry

end AlgebraicGeometry.Scheme.Hom
