module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood.Refinement
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood.Sections
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Filtered.Final

@[expose] public section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.EtaleNeighborhood.Elementary

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- The specified residue-field point of an elementary neighbourhood, obtained
by inverting its structural residue map. -/
noncomputable def residueFieldPoint {S : Scheme.{u}} {s : S} (U : Elementary S s) :
    Spec (.of (S.residueField s)) ⟶ U.obj.toEtale.left :=
  Spec.map (residueIso U).inv ≫ U.obj.toEtale.left.fromSpecResidueField U.obj.point

@[reassoc (attr := simp)]
theorem residueFieldPoint_over {S : Scheme.{u}} {s : S} (U : Elementary S s) :
    residueFieldPoint U ≫ U.obj.toEtale.hom = S.fromSpecResidueField s := by
  unfold residueFieldPoint
  rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Spec.map_comp_assoc]
  have he : U.obj.toEtale.hom.residueFieldMap U.obj.point ≫ (residueIso U).inv =
      (S.residueFieldCongr U.obj.map_point).hom := by
    apply (cancel_epi (S.residueFieldCongr U.obj.map_point.symm).hom).1
    change (residueIso U).hom ≫ (residueIso U).inv = _
    simp only [Iso.hom_inv_id, Scheme.residueFieldCongr_trans_hom,
      Scheme.residueFieldCongr_refl, Iso.refl_hom]
  rw [he]
  exact Scheme.residueFieldCongr_fromSpecResidueField U.obj.map_point

@[simp]
theorem residueFieldPoint_point {S : Scheme.{u}} {s : S} (U : Elementary S s)
    (p : Spec (.of (S.residueField s))) : residueFieldPoint U p = U.obj.point := by
  change U.obj.toEtale.left.fromSpecResidueField U.obj.point
    ((Spec.map (residueIso U).inv) p) = U.obj.point
  exact Scheme.fromSpecResidueField_apply U.obj.point _

/-- The fibre product, pointed by the two specified residue-field points, is
again elementary. Both projection arrows go out of the refining object. -/
theorem exists_commonElementaryRefinement {S : Scheme.{u}} {s : S}
    (U V : Elementary S s) :
    ∃ (W : Elementary S s) (_ : W ⟶ U) (_ : W ⟶ V), True := by
  let f : U.obj.toEtale.left ⟶ S := U.obj.toEtale.hom
  let g : V.obj.toEtale.left ⟶ S := V.obj.toEtale.hom
  letI : Etale f := U.obj.toEtale.prop
  letI : Etale g := V.obj.toEtale.prop
  let t : Spec (.of (S.residueField s)) ⟶ Limits.pullback f g :=
    Limits.pullback.lift (residueFieldPoint U) (residueFieldPoint V) (by simp [f, g])
  let p := t (closedPoint (S.residueField s))
  have hp₁ : Limits.pullback.fst f g p = U.obj.point := by
    have ht := Limits.pullback.lift_fst (residueFieldPoint U) (residueFieldPoint V)
      (show residueFieldPoint U ≫ f = residueFieldPoint V ≫ g by simp [f, g])
    exact (congrArg (fun k => k (closedPoint (S.residueField s))) ht).trans
      (residueFieldPoint_point U _)
  have hp₂ : Limits.pullback.snd f g p = V.obj.point := by
    have ht := Limits.pullback.lift_snd (residueFieldPoint U) (residueFieldPoint V)
      (show residueFieldPoint U ≫ f = residueFieldPoint V ≫ g by simp [f, g])
    exact (congrArg (fun k => k (closedPoint (S.residueField s))) ht).trans
      (residueFieldPoint_point V _)
  let N := EtaleNeighborhood.of (Scheme.Etale.mk (Limits.pullback.fst f g ≫ f)) p
    (by change f (Limits.pullback.fst f g p) = s; rw [hp₁]; exact U.obj.map_point)
  have hN : N.IsElementary := by
    exact residueFieldMap_isIso_of_residueField_lift
      (Limits.pullback.fst f g ≫ f) s t (by
        change Limits.pullback.lift _ _ _ ≫ (Limits.pullback.fst f g ≫ f) = _
        rw [← Category.assoc, Limits.pullback.lift_fst]
        exact residueFieldPoint_over U)
  exact ⟨Elementary.of N hN,
    ObjectProperty.homMk (EtaleNeighborhood.Hom.of
      (MorphismProperty.Over.homMk (Limits.pullback.fst f g) rfl) hp₁),
    ObjectProperty.homMk (EtaleNeighborhood.Hom.of
      (MorphismProperty.Over.homMk (Limits.pullback.snd f g) Limits.pullback.condition.symm) hp₂),
    trivial⟩

/-- The category of elementary étale neighborhoods of a point of a scheme is cofiltered. -/
instance instIsCofiltered (S : Scheme.{u}) (s : S) :
    IsCofiltered (Elementary S s) where
  nonempty := ⟨identityNeighborhood S s⟩
  cone_objs := exists_commonElementaryRefinement
  cone_maps := by
    intro U V a b
    have hκ : pointedResidueMap (EtaleNeighborhood.Hom.toEtaleHom a.hom).left
        U.obj.point V.obj.point (EtaleNeighborhood.Hom.map_point a.hom) =
        pointedResidueMap (EtaleNeighborhood.Hom.toEtaleHom b.hom).left
          U.obj.point V.obj.point (EtaleNeighborhood.Hom.map_point b.hom) := by
      apply (cancel_epi (residueIso V).hom).1
      exact (residueIso_transition a).symm.trans (residueIso_transition b)
    obtain ⟨N, h, hopen, heq⟩ :=
      exists_equalizingOpenRefinement_of_residueFieldMap_eq a.hom b.hom hκ
    letI : IsOpenImmersion h.toEtaleHom.left := hopen
    have hN : N.IsElementary := by
      have hw : h.toEtaleHom.left ≫ U.obj.toEtale.hom = N.toEtale.hom :=
        h.toEtaleHom.w
      change IsIso (N.toEtale.hom.residueFieldMap N.point)
      rw [← hw, Scheme.residueFieldMap_comp]
      haveI : IsIso (U.obj.toEtale.hom.residueFieldMap
          (h.toEtaleHom.left N.point)) := by
        rw [h.map_point]
        exact U.property
      infer_instance
    refine ⟨Elementary.of N hN, ObjectProperty.homMk h, ?_⟩
    apply ObjectProperty.hom_ext
    exact heq

/-- The affine open bases containing a point of an arbitrary scheme. -/
abbrev AffineBase (S : Scheme.{u}) (s : S) := {O : S.affineOpens // s ∈ O.1}

/-- An affine base always exists, without selecting one as mathematical data. -/
theorem exists_affineBase (S : Scheme.{u}) (s : S) : Nonempty (AffineBase S s) := by
  obtain ⟨_, ⟨O, hO, rfl⟩, hs, _⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (show s ∈ (⊤ : S.Opens) from trivial) (⊤ : S.Opens).isOpen
  exact ⟨⟨⟨O, hO⟩, hs⟩⟩

/-- Affine elementary neighbourhoods whose structure map factors through a
fixed actual affine open of the base. Morphisms point from refinements to the
neighbourhoods they refine, and are all ambient pointed scheme morphisms. -/
def affineOverOpenProperty {S : Scheme.{u}} {s : S} (O : S.affineOpens) :
    ObjectProperty (Elementary S s) := fun U =>
  IsAffine U.obj.toEtale.left ∧
    ∃ f : U.obj.toEtale.left ⟶ O.1.toScheme, f ≫ O.1.ι = U.obj.toEtale.hom

abbrev AffineOverOpen {S : Scheme.{u}} {s : S} (O : S.affineOpens) :=
  (affineOverOpenProperty (s := s) O).FullSubcategory

/-- Forget the affine restriction. In particular an arrow `V ⟶ U` is sent
to that same arrow, rather than reversed. Sections reverse it later. -/
abbrev affineOverOpenInclusion {S : Scheme.{u}} {s : S} (O : S.affineOpens) :=
  (affineOverOpenProperty (s := s) O).ι

/-- Restrict an elementary neighbourhood to an actual open containing its point.
The underlying scheme and map are the open subscheme and its inclusion. -/
def restrictOpen {S : Scheme.{u}} {s : S} (U : Elementary S s)
    (P : U.obj.toEtale.left.Opens) (hp : U.obj.point ∈ P) : Elementary S s := by
  letI : Etale U.obj.toEtale.hom := U.obj.toEtale.prop
  refine Elementary.of (EtaleNeighborhood.of
    (Scheme.Etale.mk (P.ι ≫ U.obj.toEtale.hom)) ⟨U.obj.point, hp⟩ U.obj.map_point) ?_
  change IsIso ((P.ι ≫ U.obj.toEtale.hom).residueFieldMap ⟨U.obj.point, hp⟩)
  rw [Scheme.residueFieldMap_comp]
  change IsIso (U.obj.toEtale.hom.residueFieldMap U.obj.point ≫
    P.ι.residueFieldMap ⟨U.obj.point, hp⟩)
  letI : IsIso (U.obj.toEtale.hom.residueFieldMap U.obj.point) := U.property
  infer_instance

/-- The specified restriction morphism, with its direction visible in the type. -/
def restrictOpenMap {S : Scheme.{u}} {s : S} (U : Elementary S s)
    (P : U.obj.toEtale.left.Opens) (hp : U.obj.point ∈ P) : restrictOpen U P hp ⟶ U :=
  ObjectProperty.homMk (EtaleNeighborhood.Hom.of
    (MorphismProperty.Over.homMk P.ι rfl) rfl)

/-- Every elementary neighbourhood admits an affine restriction over any fixed
affine open of the base containing the selected point. The witness is an actual
open subscheme, not a chosen affine model. -/
theorem exists_affineOverOpen_refinement {S : Scheme.{u}} {s : S}
    (O : S.affineOpens) (hs : s ∈ O.1) (U : Elementary S s) :
    ∃ V : AffineOverOpen (s := s) O,
      Nonempty ((affineOverOpenInclusion O).obj V ⟶ U) := by
  have hx : U.obj.point ∈ U.obj.toEtale.hom ⁻¹ᵁ O.1 := by
    change U.obj.toEtale.hom U.obj.point ∈ O.1
    rw [U.obj.map_point]
    exact hs
  obtain ⟨_, ⟨P, hP, rfl⟩, hp, hle⟩ := U.obj.toEtale.left.isBasis_affineOpens.exists_subset_of_mem_open
    hx (U.obj.toEtale.hom ⁻¹ᵁ O.1).isOpen
  let V := restrictOpen U P hp
  have hV : affineOverOpenProperty O V := by
    refine ⟨?_, U.obj.toEtale.hom.resLE O.1 P hle, ?_⟩
    · change IsAffine (Scheme.Opens.toScheme (X := U.obj.toEtale.left) P)
      exact hP
    · exact U.obj.toEtale.hom.resLE_comp_ι hle
  exact ⟨⟨V, hV⟩, ⟨restrictOpenMap U P hp⟩⟩

/-- The affine refinement system inherits common refinements and equalizers
from the ambient elementary neighbourhood category. -/
theorem affineOverOpen_isCofiltered {S : Scheme.{u}} {s : S}
    (O : S.affineOpens) (hs : s ∈ O.1) : IsCofiltered (AffineOverOpen (s := s) O) :=
  IsCofiltered.of_exists_of_isCofiltered_of_fullyFaithful
    (affineOverOpenInclusion O) (exists_affineOverOpen_refinement O hs)

/-- Two objects in the affine system admit a common affine refinement.
Both arrows go out of the refining object. -/
theorem exists_commonAffineOverOpen_refinement {S : Scheme.{u}} {s : S}
    (O : S.affineOpens) (hs : s ∈ O.1) (U V : AffineOverOpen (s := s) O) :
    ∃ W : AffineOverOpen (s := s) O, Nonempty (W ⟶ U) ∧ Nonempty (W ⟶ V) := by
  letI := affineOverOpen_isCofiltered O hs
  obtain ⟨W, f, g, _⟩ := IsCofilteredOrEmpty.cone_objs U V
  exact ⟨W, ⟨f⟩, ⟨g⟩⟩

/-- The geometric inclusion is initial; its opposite, used for sections, is final. -/
theorem affineOverOpen_initial {S : Scheme.{u}} {s : S}
    (O : S.affineOpens) (hs : s ∈ O.1) :
    (affineOverOpenInclusion (s := s) O).Initial :=
  Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful
    (affineOverOpenInclusion O) (exists_affineOverOpen_refinement O hs)

/-- All actual affine open neighbourhoods of the base point. No chart is selected. -/
abbrev AffineRefinementBase (S : Scheme.{u}) (s : S) :=
  { O : S.affineOpens // s ∈ O.1 }

/-- Every scheme point has an affine base neighbourhood. -/
theorem affineRefinementBase_nonempty (S : Scheme.{u}) (s : S) :
    Nonempty (AffineRefinementBase S s) := by
  obtain ⟨O, hO, hs, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := S) (x := s) (U := ⊤) trivial
  exact ⟨⟨⟨O, hO⟩, hs⟩⟩

/-- Affine elementary neighbourhoods whose structural map lands in the specified
actual affine base open. This is a full subcategory: arrows go from refinements
to the neighbourhoods they refine. The range condition is precisely factorization
through the open immersion, and does not require the ambient scheme to be affine. -/
def affineRefinementProperty {S : Scheme.{u}} {s : S}
    (B : AffineRefinementBase S s) : ObjectProperty (Elementary S s) :=
  fun U => IsAffine U.obj.toEtale.left ∧
    ∀ x : U.obj.toEtale.left, U.obj.toEtale.hom x ∈ B.1.1

abbrev AffineRefinement {S : Scheme.{u}} {s : S}
    (B : AffineRefinementBase S s) := (affineRefinementProperty B).FullSubcategory

/-- The inclusion retains the actual pointed scheme and the actual transition. -/
abbrev affineRefinementInclusion {S : Scheme.{u}} {s : S}
    (B : AffineRefinementBase S s) : AffineRefinement B ⥤ Elementary S s :=
  (affineRefinementProperty B).ι

/-- The actual factorization through the prescribed base open, supplied by the
open immersion's universal property. -/
noncomputable def affineRefinementToBase {S : Scheme.{u}} {s : S}
    (B : AffineRefinementBase S s) (U : AffineRefinement B) :
    U.obj.obj.toEtale.left ⟶ B.1.1.toScheme :=
  IsOpenImmersion.lift B.1.1.ι U.obj.obj.toEtale.hom (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact U.property.2 x)

@[reassoc (attr := simp)]
theorem affineRefinementToBase_fac {S : Scheme.{u}} {s : S}
    (B : AffineRefinementBase S s) (U : AffineRefinement B) :
    affineRefinementToBase B U ≫ B.1.1.ι = U.obj.obj.toEtale.hom :=
  IsOpenImmersion.lift_fac _ _ _

/-- The factorization is etale, since its composite with the base open
immersion is the original etale structure morphism. -/
instance affineRefinementToBase_etale {S : Scheme.{u}} {s : S}
    (B : AffineRefinementBase S s) (U : AffineRefinement B) :
    Etale (affineRefinementToBase B U) := by
  letI : Etale U.obj.obj.toEtale.hom := U.obj.obj.toEtale.prop
  letI : Etale (affineRefinementToBase B U ≫ B.1.1.ι) := by
    rw [affineRefinementToBase_fac]
    infer_instance
  exact Etale.of_comp _ B.1.1.ι

/-- View a refinement as an elementary neighbourhood of the actual affine
open base. Its scheme and point are unchanged, and the structure map is the
specified open-immersion factorization. -/
noncomputable def affineRefinementOverBase {S : Scheme.{u}} {s : S}
    (B : AffineRefinementBase S s) (U : AffineRefinement B) :
    Elementary B.1.1.toScheme ⟨s, B.2⟩ := by
  refine Elementary.of (EtaleNeighborhood.of
    (Scheme.Etale.mk (affineRefinementToBase B U)) U.obj.obj.point ?_) ?_
  · apply Subtype.ext
    exact (congrArg (fun f => f U.obj.obj.point)
      (affineRefinementToBase_fac B U)).trans U.obj.obj.map_point
  · change IsIso ((affineRefinementToBase B U).residueFieldMap U.obj.obj.point)
    have hc : IsIso (((affineRefinementToBase B U) ≫ B.1.1.ι).residueFieldMap
        U.obj.obj.point) := by
      rw [affineRefinementToBase_fac]
      exact U.obj.property
    rw [Scheme.residueFieldMap_comp] at hc
    exact (isIso_comp_left_iff _ _).mp hc

instance affineRefinementOverBase_isAffine {S : Scheme.{u}} {s : S}
    (B : AffineRefinementBase S s) (U : AffineRefinement B) :
    IsAffine (affineRefinementOverBase B U).obj.toEtale.left := U.property.1

/-- Any elementary neighbourhood admits an affine open source refinement landing
in any prescribed affine open neighbourhood of the base point. The proof uses
an affine open inside the inverse image; no existence proof is used to define data. -/
theorem exists_affineRefinement {S : Scheme.{u}} {s : S}
    (B : AffineRefinementBase S s) (U : Elementary S s) :
    ∃ V : AffineRefinement B, Nonempty ((affineRefinementInclusion B).obj V ⟶ U) := by
  have hu : U.obj.point ∈ U.obj.toEtale.hom ⁻¹ᵁ B.1.1 := by
    change U.obj.toEtale.hom U.obj.point ∈ B.1.1
    rw [U.obj.map_point]
    exact B.2
  obtain ⟨O, hO, hp, hsub⟩ := exists_isAffineOpen_mem_and_subset hu
  let A : U.obj.toEtale.left.affineOpens := ⟨O, hO⟩
  refine ⟨⟨affineSourceShrink U A hp, ?_⟩,
    ⟨restrictSourceMap U O.ι ⟨U.obj.point, hp⟩ rfl⟩⟩
  refine ⟨affineSourceShrink_isAffine U A hp, ?_⟩
  intro x
  exact hsub x.property

/-- An actual affine open inside `W` containing `x`, obtained from the existing
affine cover of the open subscheme. No refinement existence certificate is
used to select mathematical data. -/
noncomputable def affineOpenWithin {X : Scheme.{u}} (W : X.Opens) (x : W) :
    X.affineOpens :=
  ⟨(W.toScheme.affineCover.f (W.toScheme.affineCover.idx x) ≫ W.ι).opensRange,
    isAffineOpen_opensRange _⟩

theorem affineOpenWithin_mem {X : Scheme.{u}} (W : X.Opens) (x : W) :
    x.1 ∈ (affineOpenWithin W x).1 := by
  obtain ⟨y, hy⟩ := W.toScheme.affineCover.covers x
  exact ⟨y, congrArg Subtype.val hy⟩

theorem affineOpenWithin_le {X : Scheme.{u}} (W : X.Opens) (x : W) :
    (affineOpenWithin W x).1 ≤ W := by
  rintro _ ⟨y, rfl⟩
  exact (W.toScheme.affineCover.f (W.toScheme.affineCover.idx x) y).property

/-- The affine base supplied by the scheme's existing affine cover. Its
choice will disappear from the section-stage calculation rules. -/
noncomputable def affineBaseAt (S : Scheme.{u}) (s : S) : AffineRefinementBase S s :=
  ⟨affineOpenWithin ⊤ ⟨s, trivial⟩, affineOpenWithin_mem ⊤ ⟨s, trivial⟩⟩

/-- A specified affine open in the source lying over the prescribed base. -/
noncomputable def affineRefinementAtOpen {S : Scheme.{u}} {s : S}
    (B : AffineRefinementBase S s) (U : Elementary S s) :
    U.obj.toEtale.left.affineOpens :=
  affineOpenWithin (U.obj.toEtale.hom ⁻¹ᵁ B.1.1)
    ⟨U.obj.point, by change U.obj.toEtale.hom U.obj.point ∈ B.1.1; rw [U.obj.map_point]; exact B.2⟩

theorem affineRefinementAtOpen_mem {S : Scheme.{u}} {s : S}
    (B : AffineRefinementBase S s) (U : Elementary S s) :
    U.obj.point ∈ (affineRefinementAtOpen B U).1 :=
  affineOpenWithin_mem _ _

theorem affineRefinementAtOpen_le {S : Scheme.{u}} {s : S}
    (B : AffineRefinementBase S s) (U : Elementary S s) :
    (affineRefinementAtOpen B U).1 ≤ U.obj.toEtale.hom ⁻¹ᵁ B.1.1 :=
  affineOpenWithin_le _ _

/-- An affine refinement given by an actual source open, rather than by
choosing an object from the cofilteredness proposition. -/
noncomputable def affineRefinementAt {S : Scheme.{u}} {s : S}
    (B : AffineRefinementBase S s) (U : Elementary S s) : AffineRefinement B := by
  refine ⟨restrictOpen U (affineRefinementAtOpen B U).1
    (affineRefinementAtOpen_mem B U), ?_, ?_⟩
  · change IsAffine (affineRefinementAtOpen B U).1.toScheme
    infer_instance
  · intro x
    exact affineRefinementAtOpen_le B U x.property

/-- The actual open inclusion from the specified affine refinement. -/
noncomputable def affineRefinementAtMap {S : Scheme.{u}} {s : S}
    (B : AffineRefinementBase S s) (U : Elementary S s) :
    (affineRefinementAt B U).obj ⟶ U :=
  restrictOpenMap U (affineRefinementAtOpen B U).1 (affineRefinementAtOpen_mem B U)

/-- A transition can be compared with any actual open source restriction by
shrinking its source over an affine open inside the intersection of the two
base opens. This is a proved existence statement about actual open subschemes;
it does not use cofilteredness. -/
theorem exists_affineRefinement_open_square {S : Scheme.{u}} {s : S}
    (B C : AffineRefinementBase S s) (U V : Elementary S s)
    (P : U.obj.toEtale.left.Opens) (hp : U.obj.point ∈ P) (f : V ⟶ U) :
    ∃ (D : AffineRefinementBase S s) (_ : D.1.1 ≤ B.1.1) (_ : D.1.1 ≤ C.1.1)
      (W : AffineRefinement D) (g : W.obj ⟶ restrictOpen U P hp) (h : W.obj ⟶ V),
      (EtaleNeighborhood.Hom.toEtaleHom g.hom).left ≫ P.ι =
        (EtaleNeighborhood.Hom.toEtaleHom h.hom).left ≫
          (EtaleNeighborhood.Hom.toEtaleHom f.hom).left := by
  obtain ⟨O, hO, hs, hsub⟩ := exists_isAffineOpen_mem_and_subset
    (show s ∈ B.1.1 ⊓ C.1.1 from ⟨B.2, C.2⟩)
  let D : AffineRefinementBase S s := ⟨⟨O, hO⟩, hs⟩
  let q := (EtaleNeighborhood.Hom.toEtaleHom f.hom).left
  let Q : V.obj.toEtale.left.Opens := q ⁻¹ᵁ P
  have hv : V.obj.point ∈ Q := by
    change q V.obj.point ∈ P
    rw [show q V.obj.point = U.obj.point from EtaleNeighborhood.Hom.map_point f.hom]
    exact hp
  let k : restrictOpen V Q hv ⟶ restrictOpen U P hp :=
    ObjectProperty.homMk (EtaleNeighborhood.Hom.of
      (MorphismProperty.Over.homMk (q.resLE P Q le_rfl) (by
        change q.resLE P Q le_rfl ≫ (P.ι ≫ U.obj.toEtale.hom) =
          Q.ι ≫ V.obj.toEtale.hom
        rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]
        exact congrArg (fun t => Q.ι ≫ t) (EtaleNeighborhood.Hom.toEtaleHom f.hom).w))
      (by
        apply Subtype.ext
        change ((q.resLE P Q le_rfl) ⟨V.obj.point, hv⟩).1 = U.obj.point
        exact (Scheme.Hom.coe_resLE_apply q le_rfl ⟨V.obj.point, hv⟩).trans
          (EtaleNeighborhood.Hom.map_point f.hom)))
  obtain ⟨W, ⟨h⟩⟩ := exists_affineRefinement D (restrictOpen V Q hv)
  refine ⟨D, fun _ hz => (hsub hz).1, fun _ hz => (hsub hz).2,
    W, h ≫ k, h ≫ restrictOpenMap V Q hv, ?_⟩
  change ((EtaleNeighborhood.Hom.toEtaleHom h.hom).left ≫ q.resLE P Q le_rfl) ≫ P.ι =
    ((EtaleNeighborhood.Hom.toEtaleHom h.hom).left ≫ Q.ι) ≫ q
  rw [Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]

/-- The affine refinement system is cofiltered, including equalization of
parallel arrows, by full faithfulness and the proved refinement existence. -/
instance affineRefinement_isCofiltered {S : Scheme.{u}} {s : S}
    (B : AffineRefinementBase S s) : IsCofiltered (AffineRefinement B) :=
  IsCofiltered.of_exists_of_isCofiltered_of_fullyFaithful
    (affineRefinementInclusion B) (exists_affineRefinement B)

/-- Two affine refinements have a common affine refinement over the same base. -/
theorem exists_commonAffineRefinement {S : Scheme.{u}} {s : S}
    (B : AffineRefinementBase S s) (U V : AffineRefinement B) :
    ∃ (W : AffineRefinement B) (_ : W ⟶ U) (_ : W ⟶ V), True :=
  IsCofilteredOrEmpty.cone_objs U V

/-- The inclusion is initial; after taking opposites it is final, as required
for the contravariant global-sections diagram. -/
instance affineRefinementInclusion_initial {S : Scheme.{u}} {s : S}
    (B : AffineRefinementBase S s) : (affineRefinementInclusion B).Initial :=
  Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful
    (affineRefinementInclusion B) (exists_affineRefinement B)

/-- The functor into the complete, universe-lifted sections index. A geometric
arrow `V ⟶ U` becomes an arrow from the sections of `U` to those of `V`. -/
def affineRefinementSectionsIndex {S : Scheme.{u}} {s : S}
    (B : AffineRefinementBase S s) :
    (AffineRefinement B)ᵒᵖ ⥤ ULiftHom.{u + 1} ((Elementary S s)ᵒᵖ) :=
  (affineRefinementInclusion B).op ⋙ ULiftHom.up

/-- Affine refinements are cofinal in the actual full sections index, including
its hom-universe lift. -/
instance affineRefinementSectionsIndex_final {S : Scheme.{u}} {s : S}
    (B : AffineRefinementBase S s) : (affineRefinementSectionsIndex B).Final := by
  letI : (ULiftHom.up : (Elementary S s)ᵒᵖ ⥤
      ULiftHom.{u + 1} ((Elementary S s)ᵒᵖ)).IsEquivalence :=
    ULiftHom.equiv.isEquivalence_functor
  unfold affineRefinementSectionsIndex
  infer_instance


/-- The opposite affine refinement system maps to the full, universe-lifted
sections index. A geometric arrow `V ⟶ U` gives a sections arrow from `U` to `V`. -/
def affineOverOpenSectionsIndex {S : Scheme.{u}} {s : S} (O : S.affineOpens) :
    (AffineOverOpen (s := s) O)ᵒᵖ ⥤ ULiftHom.{u + 1} ((Elementary S s)ᵒᵖ) :=
  (affineOverOpenInclusion O).op ⋙ ULiftHom.up

/-- Restricting the full sections diagram to affine elementary neighbourhoods
over any affine open containing the base point is cofinal. -/
theorem affineOverOpenSectionsIndex_final {S : Scheme.{u}} {s : S}
    (O : S.affineOpens) (hs : s ∈ O.1) :
    (affineOverOpenSectionsIndex (s := s) O).Final := by
  letI := affineOverOpen_initial O hs
  letI : (ULiftHom.up : (Elementary S s)ᵒᵖ ⥤
      ULiftHom.{u + 1} ((Elementary S s)ᵒᵖ)).IsEquivalence :=
    ULiftHom.equiv.isEquivalence_functor
  unfold affineOverOpenSectionsIndex
  infer_instance


end AlgebraicGeometry.Scheme.EtaleNeighborhood.Elementary
