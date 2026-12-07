module

public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.Scheme

/-!
# Restriction of scheme deformations to an open subscheme

A morphism `(f, g) : (B, Y) ⟶ (A, X)` of flat scheme pairs has a
corresponding open of `Y` for each open `U ⊂ X`. Restricting along that
open yields a functor `Def_X ⥤ Def_U` of deformation categories over
`ArtinianLocalAlgCat`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open scoped AlgebraicGeometry BasedFunctor

noncomputable section

universe u

namespace FlatSchemeCat

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace Hom

variable {Λ k}

/-- A cartesian morphism to a residue pair induces a homeomorphism on schemes. -/
theorem isHomeomorph_schemeHom_of_residue {src : FlatSchemeCat Λ k}
    {X : Scheme.{u}} {hX : X ⟶ Spec (CommRingCat.of k)}
    (f : src ⟶ ofResidue Λ k X hX) : IsHomeomorph f.schemeHom := by
  have hs : Function.Surjective f.baseHom.hom := by
    intro x
    obtain ⟨r, hr⟩ := src.base.residueFieldIso.surjective x
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
    refine ⟨a, ?_⟩
    have h := congrArg (fun g ↦ g (IsLocalRing.residue src.base.carrier a))
      f.baseHom.residue_compat
    change f.baseHom.hom a = src.base.residueFieldIso
      (IsLocalRing.residue src.base.carrier a) at h
    exact h.trans hr
  letI : Subsingleton (Spec (CommRingCat.of src.base.carrier)) := by
    change Subsingleton (PrimeSpectrum src.base.carrier)
    refine ⟨fun x y ↦ PrimeSpectrum.ext ?_⟩
    exact (IsLocalRing.eq_maximalIdeal (IsArtinianRing.isMaximal_of_isPrime x.asIdeal)).trans
      (IsLocalRing.eq_maximalIdeal (IsArtinianRing.isMaximal_of_isPrime y.asIdeal)).symm
  letI : IsClosedImmersion (specMap f.baseHom) :=
    IsClosedImmersion.spec_of_surjective _ hs
  letI : Surjective (specMap f.baseHom) := inferInstance
  letI : IsClosedImmersion f.schemeHom :=
    MorphismProperty.of_isPullback f.isPullback.flip inferInstance
  letI : Surjective f.schemeHom :=
    MorphismProperty.of_isPullback f.isPullback.flip inferInstance
  exact isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨f.schemeHom.isClosedEmbedding.isEmbedding, f.schemeHom.surjective⟩

/-- Cartesian base change between residue-identified Artinian local bases preserves
the underlying topological space. -/
theorem isHomeomorph_schemeHom {src tgt : FlatSchemeCat Λ k}
    (f : src ⟶ tgt) : IsHomeomorph f.schemeHom := by
  let t := ArtinianLocalAlgCat.toResidue tgt.base
  let Z := Limits.pullback tgt.structureHom (specMap t)
  let hZ : Z ⟶ Spec (CommRingCat.of k) := Limits.pullback.snd _ _
  let j : tgt ⟶ ofResidue Λ k Z hZ :=
    Hom.of t (Limits.pullback.fst _ _) (IsPullback.of_hasPullback _ _)
  have hj := isHomeomorph_schemeHom_of_residue j
  have hfj := isHomeomorph_schemeHom_of_residue (f ≫ j)
  refine ⟨f.schemeHom.continuous, ?_, ?_, ?_⟩
  · exact hj.homeomorph.comp_isOpenMap_iff'.mp hfj.isOpenMap
  · intro x y h
    obtain ⟨x', rfl⟩ := hj.surjective x
    obtain ⟨y', rfl⟩ := hj.surjective y
    exact congrArg j.schemeHom (hfj.injective h)
  · intro x
    obtain ⟨z, hz⟩ := hfj.surjective x
    exact ⟨j.schemeHom z, hz⟩

/-- The image of an open of the target scheme is open in the source scheme. -/
theorem isOpen_image {src tgt : FlatSchemeCat Λ k} (f : src ⟶ tgt)
    (U : tgt.scheme.Opens) :
    IsOpen (Set.image (fun x ↦ f.schemeHom x) (U : Set tgt.scheme)) :=
  f.isHomeomorph_schemeHom.isOpenMap _ U.isOpen

/-- The corresponding open of the source scheme attached to an open of the target. -/
def correspondingOpen {src tgt : FlatSchemeCat Λ k} (f : src ⟶ tgt)
    (U : tgt.scheme.Opens) : src.scheme.Opens where
  carrier := Set.image (fun x ↦ f.schemeHom x) (U : Set tgt.scheme)
  is_open' := f.isOpen_image U

/-- The carrier of the corresponding open is the image of the given open. -/
theorem correspondingOpen_carrier {src tgt : FlatSchemeCat Λ k} (f : src ⟶ tgt)
    (U : tgt.scheme.Opens) :
    (f.correspondingOpen U : Set src.scheme) =
      Set.image (fun x ↦ f.schemeHom x) (U : Set tgt.scheme) :=
  rfl

/-- Membership in the corresponding open is membership in the scheme-map image. -/
theorem mem_correspondingOpen {src tgt : FlatSchemeCat Λ k} (f : src ⟶ tgt)
    {U : tgt.scheme.Opens} {y : src.scheme} :
    y ∈ f.correspondingOpen U ↔
      ∃ x ∈ (U : Set tgt.scheme), f.schemeHom x = y :=
  Iff.rfl

end Hom

/-- The structure map of a restricted deformation is flat. -/
theorem restrictObj_isFlat (X : Scheme.{u})
    (hX : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens)
    (ξ : deformationCategory Λ k X hX) :
    AlgebraicGeometry.Flat
      ((ξ.hom.correspondingOpen U).ι ≫ ξ.left.structureHom) := by
  letI := ξ.left.flatness
  infer_instance

/-- The restricted pair attached to a deformation and an open subscheme. -/
def restrictObj (X : Scheme.{u})
    (hX : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens)
    (ξ : deformationCategory Λ k X hX) : FlatSchemeCat Λ k :=
  of ξ.left.base (ξ.hom.correspondingOpen U).toScheme
    ((ξ.hom.correspondingOpen U).ι ≫ ξ.left.structureHom)
    (restrictObj_isFlat Λ k X hX U ξ)

/-- The restricted pair keeps the original Artinian local base. -/
theorem restrictObj_base (X : Scheme.{u})
    (hX : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens)
    (ξ : deformationCategory Λ k X hX) :
    (restrictObj Λ k X hX U ξ).base = ξ.left.base :=
  rfl

/-- The cartesian morphism from a restricted deformation to the residue pair. -/
def restrictHom (X : Scheme.{u})
    (hX : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens)
    (ξ : deformationCategory Λ k X hX) :
    restrictObj Λ k X hX U ξ ⟶ ofResidue Λ k U.toScheme (U.ι ≫ hX) where
  baseHom := ξ.hom.baseHom
  schemeHom :=
    ξ.hom.schemeHom.resLE (ξ.hom.correspondingOpen U) U (fun x hx ↦ ⟨x, hx, rfl⟩)
  isPullback := by
    refine IsPullback.paste_vert (v₁₁ := U.ι)
      (v₁₂ := (ξ.hom.correspondingOpen U).ι) ?_ ξ.hom.isPullback
    apply IsOpenImmersion.isPullback
    · exact (Scheme.Hom.resLE_comp_ι _ _).symm
    · refine (congrArg (fun V ↦ ξ.hom.schemeHom ⁻¹ᵁ V)
        (Scheme.Opens.opensRange_ι (ξ.hom.correspondingOpen U))).trans ?_
      refine (?_ : ξ.hom.schemeHom ⁻¹ᵁ (ξ.hom.correspondingOpen U) = U).trans
        (Scheme.Opens.opensRange_ι U).symm
      apply TopologicalSpace.Opens.ext
      exact Set.preimage_image_eq _ ξ.hom.isHomeomorph_schemeHom.injective

/-- The restricted deformation keeps the original base morphism. -/
theorem restrictHom_baseHom (X : Scheme.{u})
    (hX : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens)
    (ξ : deformationCategory Λ k X hX) :
    (restrictHom Λ k X hX U ξ).baseHom = ξ.hom.baseHom :=
  rfl

/-- A morphism of deformations restricts to the corresponding opens. -/
def restrictMap (X : Scheme.{u})
    (hX : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens)
    {ξ η : deformationCategory Λ k X hX} (φ : ξ ⟶ η) :
    restrictObj Λ k X hX U ξ ⟶ restrictObj Λ k X hX U η where
  baseHom := φ.left.baseHom
  schemeHom :=
    φ.left.schemeHom.resLE (ξ.hom.correspondingOpen U) (η.hom.correspondingOpen U)
      (fun y ⟨x, hxU, hxy⟩ ↦
        ⟨x, hxU,
          (congrArg (fun h ↦ h.schemeHom x) (Over.w φ)).symm.trans
            (congrArg (fun z ↦ φ.left.schemeHom z) hxy)⟩)
  isPullback := by
    refine IsPullback.paste_vert (v₁₁ := (η.hom.correspondingOpen U).ι)
      (v₁₂ := (ξ.hom.correspondingOpen U).ι) ?_ φ.left.isPullback
    apply IsOpenImmersion.isPullback
    · exact (Scheme.Hom.resLE_comp_ι _ _).symm
    · refine (congrArg (fun V ↦ φ.left.schemeHom ⁻¹ᵁ V)
        (Scheme.Opens.opensRange_ι (ξ.hom.correspondingOpen U))).trans ?_
      refine (?_ : φ.left.schemeHom ⁻¹ᵁ (ξ.hom.correspondingOpen U) =
        η.hom.correspondingOpen U).trans
          (Scheme.Opens.opensRange_ι (η.hom.correspondingOpen U)).symm
      apply TopologicalSpace.Opens.ext
      change φ.left.schemeHom ⁻¹' (ξ.hom.schemeHom '' (U : Set X)) =
        η.hom.schemeHom '' (U : Set X)
      have hw := congrArg Hom.schemeHom (Over.w φ)
      change η.hom.schemeHom ≫ φ.left.schemeHom = ξ.hom.schemeHom at hw
      ext y
      constructor
      · rintro ⟨x, hx, hxy⟩
        exact ⟨x, hx, φ.left.isHomeomorph_schemeHom.injective
          ((congrArg (fun g ↦ g x) hw).trans hxy)⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, (congrArg (fun g ↦ g x) hw).symm⟩

/-- Restricted cartesian morphisms are determined by their base and scheme maps. -/
theorem restrictionHom_ext {src tgt : FlatSchemeCat Λ k} {f g : src ⟶ tgt}
    (hb : f.baseHom = g.baseHom) (hs : f.schemeHom = g.schemeHom) : f = g := by
  cases f
  cases g
  cases hb
  cases hs
  rfl

/-- Restricted morphisms commute with the structure maps to the residue pair. -/
theorem restrictMap_w (X : Scheme.{u})
    (hX : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens)
    {ξ η : deformationCategory Λ k X hX} (φ : ξ ⟶ η) :
    restrictMap Λ k X hX U φ ≫ restrictHom Λ k X hX U η =
      restrictHom Λ k X hX U ξ := by
  apply restrictionHom_ext
  · have h := congrArg Hom.baseHom (Over.w φ)
    exact h
  · apply (cancel_mono (ξ.hom.correspondingOpen U).ι).mp
    change
      (η.hom.schemeHom.resLE (η.hom.correspondingOpen U) U _ ≫
        φ.left.schemeHom.resLE (ξ.hom.correspondingOpen U) (η.hom.correspondingOpen U) _) ≫
          (ξ.hom.correspondingOpen U).ι =
      ξ.hom.schemeHom.resLE (ξ.hom.correspondingOpen U) U _ ≫
        (ξ.hom.correspondingOpen U).ι
    simp only [Category.assoc, Scheme.Hom.resLE_comp_ι,
      Scheme.Hom.resLE_comp_ι_assoc]
    exact congrArg (fun f ↦ U.ι ≫ f.schemeHom) (Over.w φ)

/-- The ordinary functor restricting deformations to a corresponding open. -/
def restrictFunctor (X : Scheme.{u})
    (hX : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) :
    deformationCategory Λ k X hX ⥤ deformationCategory Λ k U.toScheme (U.ι ≫ hX) where
  obj ξ := Over.mk (restrictHom Λ k X hX U ξ)
  map φ := Over.homMk (restrictMap Λ k X hX U φ) (restrictMap_w Λ k X hX U φ)
  map_id ξ := by
    apply Over.OverMorphism.ext
    apply restrictionHom_ext
    · rfl
    · change Scheme.Hom.resLE (𝟙 ξ.left.scheme) _ _ _ = 𝟙 _
      simp
  map_comp φ ψ := by
    apply Over.OverMorphism.ext
    apply restrictionHom_ext
    · rfl
    · change (ψ.left.schemeHom ≫ φ.left.schemeHom).resLE _ _ _ =
        ψ.left.schemeHom.resLE _ _ _ ≫ φ.left.schemeHom.resLE _ _ _
      rw [Scheme.Hom.resLE_comp_resLE]

/-- Objects of the restriction functor are restricted deformations. -/
theorem restrictFunctor_obj (X : Scheme.{u})
    (hX : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens)
    (ξ : deformationCategory Λ k X hX) :
    (restrictFunctor Λ k X hX U).obj ξ = Over.mk (restrictHom Λ k X hX U ξ) :=
  rfl

/-- The ordinary restriction functor lies strictly over the Artinian base. -/
theorem restrictFunctor_comp_forget (X : Scheme.{u})
    (hX : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) :
    restrictFunctor Λ k X hX U ⋙
        Over.forget (Fiber.fiberInclusion.obj (residueObj Λ k U.toScheme (U.ι ≫ hX))) ⋙
          forget Λ k =
      Over.forget (Fiber.fiberInclusion.obj (residueObj Λ k X hX)) ⋙ forget Λ k := by
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦
    ((Category.id_comp (f.left.baseHom ≫ 𝟙 _)).trans
      (Category.comp_id f.left.baseHom)).symm)

/-- The based functor restricting deformations to a corresponding open. -/
def restrictOpen (X : Scheme.{u})
    (hX : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) :
    BasedCategory.ofFunctor
        (Over.forget (Fiber.fiberInclusion.obj (residueObj Λ k X hX)) ⋙ forget Λ k) ⥤ᵇ
      BasedCategory.ofFunctor
        (Over.forget (Fiber.fiberInclusion.obj (residueObj Λ k U.toScheme (U.ι ≫ hX))) ⋙
          forget Λ k) :=
  BasedFunctor.ofFunctor (restrictFunctor Λ k X hX U)
    (restrictFunctor_comp_forget Λ k X hX U)

/-- The underlying ordinary functor of the based restriction functor. -/
theorem restrictOpen_toFunctor (X : Scheme.{u})
    (hX : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) :
    (restrictOpen Λ k X hX U).toFunctor = restrictFunctor Λ k X hX U :=
  rfl

end FlatSchemeCat

end
