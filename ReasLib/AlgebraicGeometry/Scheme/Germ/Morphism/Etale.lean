module

public import ReasLib.AlgebraicGeometry.Scheme.Germ.Category
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Basic

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Germ

/-- A morphism of scheme germs is étale when it has a representative that is étale at the
distinguished source point. -/
class Etale {X Y : Germ} (f : X ⟶ Y) : Prop where
  /-- An étale representative of the germ morphism. -/
  exists_representation :
    ∃ r : Hom.Representative X Y,
      Hom.mk r = f ∧ r.hom.EtaleAt (X.pointIn r.neighborhood r.mem_neighborhood)

/-- An étale scheme morphism is étale at each point. -/
private theorem etaleAt_of_etale {S T : Scheme.{u}} (f : S ⟶ T)
    [AlgebraicGeometry.Etale f] (x : S) : f.EtaleAt x := by
  obtain ⟨V, hV, hxV, _⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : T.Opens) from trivial)
  obtain ⟨U, hU, hxU, e⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ f ⁻¹ᵁ V from hxV)
  exact ⟨⟨V, hV⟩, ⟨U, hU⟩, hxU, e, f.etale_appLE hV hU e⟩

/-- An open immersion of the source does not change étaleness at its image point. -/
private theorem etaleAt_of_comp_openImmersion {R S T : Scheme.{u}} (i : R ⟶ S)
    [IsOpenImmersion i] (f : S ⟶ T) (x : R)
    (h : (i ≫ f).EtaleAt x) : f.EtaleAt (i x) := by
  obtain ⟨V, U, hx, e, h⟩ := h
  have e' : i ''ᵁ U.1 ≤ f ⁻¹ᵁ V.1 := Set.image_subset_iff.mpr e
  refine ⟨V, ⟨i ''ᵁ U.1, U.2.image_of_isOpenImmersion i⟩,
    ⟨x, hx, rfl⟩, e', ?_⟩
  haveI : IsIso (i.appLE (i ''ᵁ U.1) U.1 (i.preimage_image_eq _).ge) :=
    inferInstanceAs (IsIso (i.app _ ≫
      R.presheaf.map (eqToHom (i.preimage_image_eq _).symm).op))
  rw [← Scheme.Hom.appLE_comp_appLE i f V.1 (i ''ᵁ U.1) U.1 e'
    (i.preimage_image_eq _).ge, CommRingCat.hom_comp,
    RingHom.Etale.respectsIso.cancel_right_isIso] at h
  exact h

/-- Étaleness at a point is witnessed by an étale restriction on a source neighborhood. -/
private theorem etaleAt_iff_exists_open {S T : Scheme.{u}} (f : S ⟶ T) (x : S) :
    f.EtaleAt x ↔ ∃ U : S.Opens, x ∈ U ∧ AlgebraicGeometry.Etale (U.ι ≫ f) := by
  constructor
  · rintro ⟨V, U, hx, e, h⟩
    haveI : AlgebraicGeometry.Etale (f.resLE V.1 U.1 e) := by
      rw [HasRingHomProperty.iff_of_isAffine (P := @AlgebraicGeometry.Etale)]
      haveI : (RingHom.toMorphismProperty RingHom.Etale).RespectsIso :=
        RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.Etale.respectsIso
      exact (MorphismProperty.arrow_mk_iso_iff (RingHom.toMorphismProperty RingHom.Etale)
        (arrowResLEAppIso f V.1 U.1 e)).mpr h
    refine ⟨U.1, hx, ?_⟩
    rw [← f.resLE_comp_ι e]
    infer_instance
  · rintro ⟨U, hx, h⟩
    letI := h
    exact etaleAt_of_comp_openImmersion U.ι f ⟨x, hx⟩
      (etaleAt_of_etale (U.ι ≫ f) ⟨x, hx⟩)

/-- Pointwise étaleness is invariant under restricting the source by an open immersion. -/
private theorem etaleAt_comp_openImmersion_iff {R S T : Scheme.{u}} (i : R ⟶ S)
    [IsOpenImmersion i] (f : S ⟶ T) (x : R) :
    (i ≫ f).EtaleAt x ↔ f.EtaleAt (i x) := by
  refine ⟨etaleAt_of_comp_openImmersion i f x, ?_⟩
  intro h
  obtain ⟨U, hx, hU⟩ := (etaleAt_iff_exists_open f (i x)).mp h
  apply (etaleAt_iff_exists_open (i ≫ f) x).mpr
  refine ⟨i ⁻¹ᵁ U, hx, ?_⟩
  letI := hU
  have : AlgebraicGeometry.Etale ((i ∣_ U) ≫ U.ι ≫ f) := inferInstance
  simpa only [← Category.assoc, morphismRestrict_ι] using this

namespace Etale

/-- A representative étale at the distinguished source point defines an étale germ morphism. -/
theorem ofRepresentative {X Y : Germ} (r : Hom.Representative X Y)
    (hr : r.hom.EtaleAt (X.pointIn r.neighborhood r.mem_neighborhood)) :
    Etale (Hom.mk r) := by
  exact ⟨r, rfl, hr⟩

end Etale

/-- A represented germ morphism is étale exactly when its representative is étale at the
distinguished source point. -/
theorem etale_mk_iff {X Y : Germ} (r : Hom.Representative X Y) :
    Etale (Hom.mk r) ↔
      r.hom.EtaleAt (X.pointIn r.neighborhood r.mem_neighborhood) := by
  constructor
  · intro h
    obtain ⟨s, hs, hsEt⟩ := h.exists_representation
    obtain ⟨W, hx, hWs, hWr, e⟩ := (Hom.mk_eq_mk_iff s r).mp hs
    have hs' : (X.scheme.homOfLE hWs ≫ s.hom).EtaleAt (X.pointIn W hx) :=
      (etaleAt_comp_openImmersion_iff _ _ _).mpr (by
        simpa only [pointIn, Scheme.homOfLE_apply'] using hsEt)
    rw [e] at hs'
    have hr := (etaleAt_comp_openImmersion_iff _ _ _).mp hs'
    simpa only [pointIn, Scheme.homOfLE_apply'] using hr
  · exact Etale.ofRepresentative r

/-- Stacks 04QS: a germ morphism is étale exactly when it has a representative that is an étale
morphism of schemes on its whole neighborhood. This holds because étaleness at a point is an
open condition. -/
theorem etale_iff_exists_etale_representative {X Y : Germ} (f : X ⟶ Y) :
    Etale f ↔ ∃ r : Hom.Representative X Y, Hom.mk r = f ∧ AlgebraicGeometry.Etale r.hom :=
  by
    constructor
    · intro h
      obtain ⟨r, hr, hEt⟩ := h.exists_representation
      obtain ⟨U, hxU, hU⟩ := (etaleAt_iff_exists_open r.hom _).mp hEt
      let W := r.neighborhood.ι ''ᵁ U
      have hxW : X.point ∈ W :=
        ⟨X.pointIn r.neighborhood r.mem_neighborhood, hxU, rfl⟩
      have hWr : W ≤ r.neighborhood := r.neighborhood.ι_image_le U
      let s : Hom.Representative X Y := Hom.Representative.of W hxW
        (X.scheme.homOfLE hWr ≫ r.hom) (by
          simpa only [Scheme.Hom.comp_apply, pointIn, Scheme.homOfLE_apply'] using
            r.map_point)
      refine ⟨s, ?_, ?_⟩
      · apply Eq.trans _ hr
        apply (Hom.mk_eq_mk_iff s r).mpr
        exact ⟨W, hxW, le_rfl, hWr, by
          simp only [s, Hom.Representative.of, Scheme.homOfLE_rfl, Category.id_comp]⟩
      · change AlgebraicGeometry.Etale (X.scheme.homOfLE hWr ≫ r.hom)
        letI := hU
        have : AlgebraicGeometry.Etale
            ((r.neighborhood.ι.isoImage U).inv ≫ U.ι ≫ r.hom) := inferInstance
        simpa only [← Category.assoc, Scheme.Opens.isoImage_ι_inv_ι] using this
    · rintro ⟨r, hr, hEt⟩
      letI := hEt
      rw [← hr]
      exact Etale.ofRepresentative r (etaleAt_of_etale r.hom _)

/-- The identity morphism of a scheme germ is étale. -/
instance instEtaleId (X : Germ) : Etale (𝟙 X) := by
  change Etale (Hom.mk (Hom.Representative.of ⊤ (Hom.mem_top X)
    ((⊤ : X.scheme.Opens).ι ≫ 𝟙 X.scheme)
    (Hom.ofGlobal_mapPoint (𝟙 X.scheme) (Hom.id_mapPoint X))))
  apply Etale.ofRepresentative
  change (((⊤ : X.scheme.Opens).ι ≫ 𝟙 X.scheme)).EtaleAt _
  exact etaleAt_of_etale _ _

/-- A composite of étale morphisms of scheme germs is étale. -/
instance instEtaleComp {X Y Z : Germ} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Etale f] [Etale g] : Etale (f ≫ g) := by
  obtain ⟨r, hr, hEtR⟩ := (etale_iff_exists_etale_representative f).mp inferInstance
  obtain ⟨s, hs, hEtS⟩ := (etale_iff_exists_etale_representative g).mp inferInstance
  apply (etale_iff_exists_etale_representative (f ≫ g)).mpr
  refine ⟨Hom.Representative.comp r s, ?_, ?_⟩
  · change Hom.mk (Hom.Representative.comp r s) = Hom.comp f g
    rw [← hr, ← hs]
    rfl
  · letI := hEtR
    letI := hEtS
    change AlgebraicGeometry.Etale
      ((r.neighborhood.ι.isoImage (r.hom ⁻¹ᵁ s.neighborhood)).inv ≫
        (r.hom ∣_ s.neighborhood) ≫ s.hom)
    infer_instance

end AlgebraicGeometry.Scheme.Germ
