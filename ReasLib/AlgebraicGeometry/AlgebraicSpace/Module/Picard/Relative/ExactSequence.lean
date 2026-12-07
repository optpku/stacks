module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Picard.Relative
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Picard.WithSection.FiberIsoClasses

/-!
# Exactness and splitting of the relative Picard sequence

If the canonical structure-sheaf map is an isomorphism after every scheme base
change, pullback on Picard groups is injective and its image is the kernel of
the map to the relative Picard sheaf. A chosen section makes this map
surjective, and pullback along the base-changed section retracts Picard
pullback independently of the structure-sheaf hypothesis.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open AlgebraicGeometry.AlgebraicSpace.CohStack

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativePicard

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

/-- The canonical map from the Picard group of a scheme base change to the
relative Picard sheaf is the component of the sheafification unit. -/
def toFunctor (f : X ⟶ B) (σ : SchemesOver B) :
    (fiber f σ).PicardGroup → (picardFunctor f).obj.obj (op σ) :=
  ((sheafificationAdjunction (SchemesOver.fppfTopology B) (Type (u + 1))).unit.app
    (presheaf f)).app (op σ)

/-- Pullback along the base change of a chosen section is a left inverse of
Picard pullback along the fibre projection. -/
theorem picardSequence_split (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    (τ : SchemesOver B) :
    Function.LeftInverse (Picard.WithSection.sectionPicard f σ hσ τ)
      (picardPullback (fiberToBase f τ)) := by
  intro L
  change picardPullback (Picard.WithSection.sectionFiber f σ hσ τ)
      (picardPullback (fiberToBase f τ) L) = L
  have hcomp := congrArg (fun p ↦ p L)
    (picardPullback_comp (Picard.WithSection.sectionFiber f σ hσ τ)
      (fiberToBase f τ))
  calc
    _ = picardPullback
        (Picard.WithSection.sectionFiber f σ hσ τ ≫ fiberToBase f τ) L := by
      simpa only [AddMonoidHom.comp_apply] using hcomp.symm
    _ = picardPullback (𝟙 (ofOver τ.left)) L := by
      change picardPullback
        (Picard.WithSection.sectionFiber f σ hσ τ ≫ pullback.snd f τ.hom) L =
          picardPullback (𝟙 (ofOver τ.left)) L
      exact congrArg (fun q ↦ picardPullback q L)
        (Picard.WithSection.sectionFiber_snd f σ hσ τ)
    _ = L := by rw [picardPullback_id]; rfl

/- The sheaf-level comparison is induced by the actual inclusion of the
   section kernel into the relative Picard presheaf.  It therefore uses the
   same sheafification functor and unit as `toFunctor`. -/
def kernelSheafToPicard (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B) :
    Picard.WithSection.kernelSheaf f σ hσ ⟶ picardFunctor f :=
  (presheafToSheaf (SchemesOver.fppfTopology B) (Type (u + 1))).map
    (Picard.WithSection.kernelPresheafToRelative f σ hσ)

/- Evaluation on a raw kernel class is the unit evaluation followed by the
   subtype inclusion.  The statement is kept separate so consumers need not
   unfold either sheafification or the kernel presheaf. -/
theorem kernelSheafToPicard_eval (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    (τ : SchemesOver B) (c : (Picard.WithSection.sectionPicard f σ hσ τ).ker) :
    (kernelSheafToPicard f σ hσ).hom.app (op τ)
        (((sheafificationAdjunction (SchemesOver.fppfTopology B) (Type (u + 1))).unit.app
          (Picard.WithSection.kernelPresheaf f σ hσ)).app (op τ) c) =
      toFunctor f τ c.val := by
  have h := (sheafificationAdjunction (SchemesOver.fppfTopology B) (Type (u + 1))).unit.naturality
    (Picard.WithSection.kernelPresheafToRelative f σ hσ)
  exact (congrArg (fun t ↦ t.app (op τ) c) h).symm

/-- The projection supplied by the split Picard sequence subtracts the
pullback of the restriction to the section. -/
def kernelProjection (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    (τ : SchemesOver B) (L : (fiber f τ).PicardGroup) :
    (Picard.WithSection.sectionPicard f σ hσ τ).ker :=
  ⟨L - picardPullback (fiberToBase f τ) (Picard.WithSection.sectionPicard f σ hσ τ L), by
    change Picard.WithSection.sectionPicard f σ hσ τ
      (L - picardPullback (fiberToBase f τ) (Picard.WithSection.sectionPicard f σ hσ τ L)) = 0
    rw [map_sub, picardSequence_split f σ hσ τ]
    exact sub_self _⟩

/-- Pullback from the test scheme commutes with restriction of Picard classes. -/
theorem fiberToBase_picard_naturality (f : X ⟶ B)
    {τ ρ : SchemesOver B} (h : τ ⟶ ρ) (L : (ofOver ρ.left).PicardGroup) :
    picardPullback (fiberMap f h) (picardPullback (fiberToBase f ρ) L) =
      picardPullback (fiberToBase f τ) (picardPullback ((ofOverFunctor S).map h.left) L) := by
  calc
    _ = picardPullback (fiberMap f h ≫ fiberToBase f ρ) L :=
      (congrArg (fun p ↦ p L) (picardPullback_comp (fiberMap f h) (fiberToBase f ρ))).symm
    _ = picardPullback (fiberToBase f τ ≫ (ofOverFunctor S).map h.left) L :=
      congrArg (fun g ↦ picardPullback g L) (fiberMap_snd f h)
    _ = _ := congrArg (fun p ↦ p L)
      (picardPullback_comp (fiberToBase f τ) ((ofOverFunctor S).map h.left))

/-- The split projection is natural in the test scheme. -/
def kernelPresheafProjection (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B) :
    presheaf f ⟶ Picard.WithSection.kernelPresheaf f σ hσ where
  app τ := TypeCat.ofHom (kernelProjection f σ hσ τ.unop)
  naturality := by
    intro τ ρ h
    apply ConcreteCategory.hom_ext
    intro L
    change (fiber f τ.unop).PicardGroup at L
    apply Subtype.ext
    change picardPullback (fiberMap f h.unop) L -
        picardPullback (fiberToBase f ρ.unop)
          (Picard.WithSection.sectionPicard f σ hσ ρ.unop
            (picardPullback (fiberMap f h.unop) L)) =
      picardPullback (fiberMap f h.unop)
        (L - picardPullback (fiberToBase f τ.unop)
          (Picard.WithSection.sectionPicard f σ hσ τ.unop L))
    rw [map_sub, Picard.WithSection.sectionPicard_naturality]
    rw [fiberToBase_picard_naturality]

/-- The split projection is the identity on the section kernel. -/
theorem kernelPresheafToRelative_projection (f : X ⟶ B) (σ : B ⟶ X)
    (hσ : σ ≫ f = 𝟙 B) :
    Picard.WithSection.kernelPresheafToRelative f σ hσ ≫
        kernelPresheafProjection f σ hσ = 𝟙 _ := by
  ext τ c
  change (Picard.WithSection.sectionPicard f σ hσ τ.unop).ker at c
  apply Subtype.ext
  change c.val - picardPullback (fiberToBase f τ.unop)
    (Picard.WithSection.sectionPicard f σ hσ τ.unop c.val) = c.val
  exact (congrArg (fun a ↦ c.val - a)
    ((congrArg (picardPullback (fiberToBase f τ.unop)) c.property).trans
      (picardPullback (fiberToBase f τ.unop)).map_zero)).trans (sub_zero c.val)

/-- Subtracting a line pulled back from the base does not change its image
under the Picard sheafification unit. This is the descent part of the split
exact sequence; the projection itself was constructed before this obligation. -/
theorem toFunctor_kernelProjection (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    (h_iso : ∀ τ : SchemesOver B, IsIso (structureSheafMap (fiberToBase f τ)))
    (τ : SchemesOver B) (L : (fiber f τ).PicardGroup) :
    toFunctor f τ (kernelProjection f σ hσ τ L).val = toFunctor f τ L := sorry

/-- The comparison uses the actual inclusion and the sheafification of the
explicit split projection as its two maps. No inverse is selected from an
isomorphism proposition. -/
def kernelSheafToPicardIso (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    (h_iso : ∀ τ : SchemesOver B, IsIso (structureSheafMap (fiberToBase f τ))) :
    Picard.WithSection.kernelSheaf f σ hσ ≅ picardFunctor f where
  hom := kernelSheafToPicard f σ hσ
  inv := (presheafToSheaf (SchemesOver.fppfTopology B) (Type (u + 1))).map
    (kernelPresheafProjection f σ hσ)
  hom_inv_id := by
    exact ((presheafToSheaf (SchemesOver.fppfTopology B) (Type (u + 1))).map_comp
      (Picard.WithSection.kernelPresheafToRelative f σ hσ)
      (kernelPresheafProjection f σ hσ)).symm.trans
        ((congrArg (fun q ↦
          (presheafToSheaf (SchemesOver.fppfTopology B) (Type (u + 1))).map q)
          (kernelPresheafToRelative_projection f σ hσ)).trans
            ((presheafToSheaf (SchemesOver.fppfTopology B) (Type (u + 1))).map_id _))
  inv_hom_id := by
    apply Sheaf.hom_ext
    apply sheafify_hom_ext (SchemesOver.fppfTopology B) _ _ (picardFunctor f).property
    change toSheafify (SchemesOver.fppfTopology B) (presheaf f) ≫
        (sheafifyMap (SchemesOver.fppfTopology B) (kernelPresheafProjection f σ hσ) ≫
          sheafifyMap (SchemesOver.fppfTopology B)
            (Picard.WithSection.kernelPresheafToRelative f σ hσ)) =
      toSheafify (SchemesOver.fppfTopology B) (presheaf f) ≫ 𝟙 _
    calc
      _ = toSheafify (SchemesOver.fppfTopology B) (presheaf f) ≫
          sheafifyMap (SchemesOver.fppfTopology B)
            (kernelPresheafProjection f σ hσ ≫
              Picard.WithSection.kernelPresheafToRelative f σ hσ) :=
        congrArg (fun q ↦ toSheafify (SchemesOver.fppfTopology B) (presheaf f) ≫ q)
          (sheafifyMap_comp (SchemesOver.fppfTopology B)
            (kernelPresheafProjection f σ hσ)
            (Picard.WithSection.kernelPresheafToRelative f σ hσ)).symm
      _ = (kernelPresheafProjection f σ hσ ≫
          Picard.WithSection.kernelPresheafToRelative f σ hσ) ≫
            toSheafify (SchemesOver.fppfTopology B) (presheaf f) :=
        (toSheafify_naturality (SchemesOver.fppfTopology B)
          (kernelPresheafProjection f σ hσ ≫
            Picard.WithSection.kernelPresheafToRelative f σ hσ)).symm
      _ = _ := by
        ext τ L
        change (fiber f τ.unop).PicardGroup at L
        exact toFunctor_kernelProjection f σ hσ h_iso τ.unop L

@[simp]
theorem kernelSheafToPicardIso_hom (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    (h_iso : ∀ τ : SchemesOver B, IsIso (structureSheafMap (fiberToBase f τ))) :
    (kernelSheafToPicardIso f σ hσ h_iso).hom = kernelSheafToPicard f σ hσ := rfl

@[simp]
theorem kernelSheafToPicardIso_inv (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    (h_iso : ∀ τ : SchemesOver B, IsIso (structureSheafMap (fiberToBase f τ))) :
    (kernelSheafToPicardIso f σ hσ h_iso).inv =
      (presheafToSheaf (SchemesOver.fppfTopology B) (Type (u + 1))).map
        (kernelPresheafProjection f σ hσ) := rfl

/-- Isomorphism of the canonical comparison follows from its explicit inverse. -/
theorem kernelSheafToPicard_isIso (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    (h_iso : ∀ τ : SchemesOver B, IsIso (structureSheafMap (fiberToBase f τ))) :
    IsIso (kernelSheafToPicard f σ hσ) := by
  change IsIso (kernelSheafToPicardIso f σ hσ h_iso).hom
  infer_instance

/- Combining the geometric fibre-class comparison with the kernel descent
   comparison gives the layer comparison used by re-descent consumers. -/
def fiberClassSheafToPicardIso (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    (h_iso : ∀ τ : SchemesOver B, IsIso (structureSheafMap (fiberToBase f τ))) :
    Picard.WithSection.fiberClassSheaf f σ hσ ≅ picardFunctor f :=
  Picard.WithSection.fiberClassSheafKernelIso f σ hσ ≪≫
    kernelSheafToPicardIso f σ hσ h_iso

/-- The canonical comparison map sends a Picard class to its image under the
sheafification unit of the relative Picard presheaf. -/
theorem toFunctor_apply (f : X ⟶ B) (σ : SchemesOver B)
    (L : (fiber f σ).PicardGroup) :
    toFunctor f σ L =
      ((sheafificationAdjunction (SchemesOver.fppfTopology B) (Type (u + 1))).unit.app
        (presheaf f)).app (op σ) L := rfl

/-- If the canonical structure-sheaf map is an isomorphism after every scheme
base change, Picard pullback is injective and its image consists exactly of the
classes mapping to the basepoint of the relative Picard sheaf. -/
theorem picardSequence_exact (f : X ⟶ B)
    (h_iso : ∀ σ : SchemesOver B, IsIso (structureSheafMap (fiberToBase f σ)))
    (σ : SchemesOver B) :
    Function.Injective (picardPullback (fiberToBase f σ)) ∧
      ∀ L : (fiber f σ).PicardGroup,
        toFunctor f σ L = toFunctor f σ 0 ↔
          L ∈ Set.range (picardPullback (fiberToBase f σ)) := sorry

/-- If a morphism has a chosen section and the canonical structure-sheaf map
is an isomorphism after every scheme base change, the canonical map from the
Picard group of each base change to the relative Picard sheaf is surjective. -/
theorem picardSequence_surjective (f : X ⟶ B) (σ : B ⟶ X) (hσ : σ ≫ f = 𝟙 B)
    (h_iso : ∀ τ : SchemesOver B, IsIso (structureSheafMap (fiberToBase f τ)))
    (τ : SchemesOver B) :
    Function.Surjective (toFunctor f τ) := sorry

end AlgebraicGeometry.AlgebraicSpace.RelativePicard
