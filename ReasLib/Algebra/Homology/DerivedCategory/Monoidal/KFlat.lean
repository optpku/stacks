module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Localization.Monoidal.Braided
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.QuasiIso.Monoidal

/-!
# Derived tensor products from K-flat localization

@stack 0FPB

The derived symmetric monoidal structure is obtained by localizing the full subcategory of
K-flat homotopy objects at its restricted quasi-isomorphisms.  The source localization functor
is the inclusion of K-flat objects followed by `DerivedCategory.Qh`; no monoidality assertion is
made for all quasi-isomorphisms in the ambient homotopy category.
-/

@[expose] public section

open CategoryTheory.Limits CategoryTheory.MonoidalCategory ComplexShape

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory.KFlat

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable [MonoidalCategory C] [SymmetricCategory C] [MonoidalPreadditive C]
variable [∀ G₁ G₂ : GradedObject ℤ C, GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ C,
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]

/-- The localization functor from K-flat homotopy objects to the derived category. -/
@[stacks 0FPB "K-flat localization functor"]
noncomputable abbrev localizationFunctor :
    HomotopyCategory.KFlat C ⥤ DerivedCategory C :=
  (HomotopyCategory.kFlat C).ι ⋙
    (DerivedCategory.Qh : HomotopyCategory C (up ℤ) ⥤ DerivedCategory C)

/-- The proposition that the K-flat localization functor realizes localization at restricted
quasi-isomorphisms. -/
@[stacks 0FPB "localization condition"]
abbrev IsLocalization : Prop :=
  (localizationFunctor (C := C)).IsLocalization
    (HomotopyCategory.KFlat.quasiIso (C := C))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The K-flat localization functor presents the derived category as the localization at
restricted quasi-isomorphisms. Right fractions can be refined by a K-flat resolution of their
auxiliary object; the same refinement detects equality of fractions. This proves full
faithfulness of the localized inclusion, and resolutions give essential surjectivity.

The proof works directly with Mathlib's fraction calculus. It does not use the deferred
full-subcategory cover instances, and it installs no global localization instance. -/
@[stacks 0FPB "K-flat localization model"]
theorem localizationIsLocalization [HomotopyCategory.KFlat.HasResolutions C] :
    IsLocalization (C := C) := by
  let P := HomotopyCategory.kFlat C
  let W := HomotopyCategory.quasiIso C (up ℤ)
  let L := (DerivedCategory.Qh : HomotopyCategory C (up ℤ) ⥤ DerivedCategory C)
  -- Use Mathlib's proved triangulated fraction calculus, rather than the deferred
  -- saturated-system/full-subcategory-cover instances.
  letI : W.HasRightCalculusOfFractions := by
    dsimp [W]
    rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
    infer_instance
  have cover : ∀ X : HomotopyCategory C (up ℤ),
      ∃ (Y : P.FullSubcategory) (s : Y.obj ⟶ X), W s := by
    intro X
    obtain ⟨r⟩ := (inferInstance : HomotopyCategory.KFlat.HasResolutions C) X
    exact ⟨r.X₁, r.w, r.hw⟩
  change (P.ι ⋙ L).IsLocalization (W.inverseImage P.ι)
  let S := W.inverseImage P.ι
  letI : S.HasRightCalculusOfFractions := by
    refine { toIsMultiplicative := inferInstance, exists_rightFraction := ?_, ext := ?_ }
    · intro X Y φ
      let a : W.LeftFraction X.obj Y.obj := ⟨φ.f.hom, φ.s.hom, φ.hs⟩
      obtain ⟨b, hb⟩ := a.exists_rightFraction
      obtain ⟨Z, s, hs⟩ := cover b.X'
      refine ⟨⟨ObjectProperty.homMk (s ≫ b.s), W.comp_mem _ _ hs b.hs,
        ObjectProperty.homMk (s ≫ b.f)⟩, ?_⟩
      apply ObjectProperty.hom_ext
      change (s ≫ b.s) ≫ φ.f.hom = (s ≫ b.f) ≫ φ.s.hom
      simpa only [Category.assoc] using congrArg (s ≫ ·) hb
    · intro X Y Y' f g s hs h
      obtain ⟨Z, t, ht, heq⟩ :=
        MorphismProperty.HasRightCalculusOfFractions.ext (W := W) f.hom g.hom s.hom hs
          (congrArg (fun k => k.hom) h)
      obtain ⟨Z', r, hr⟩ := cover Z
      refine ⟨Z', ObjectProperty.homMk (r ≫ t), W.comp_mem _ _ hr ht, ?_⟩
      apply ObjectProperty.hom_ext
      change (r ≫ t) ≫ f.hom = (r ≫ t) ≫ g.hom
      simpa only [Category.assoc] using congrArg (r ≫ ·) heq
  let h : S.IsInvertedBy (P.ι ⋙ L) := fun _ _ f hf => Localization.inverts L W f.hom hf
  let G := Localization.Construction.lift (P.ι ⋙ L) h
  have map_Q {X Y : P.FullSubcategory} (f : X ⟶ Y) :
      G.map (S.Q.map f) = L.map f.hom := by
    change (Localization.Construction.lift (P.ι ⋙ L) h).map (S.Q.map f) = (P.ι ⋙ L).map f
    simpa only [Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id] using
      Functor.congr_hom (Localization.Construction.fac (P.ι ⋙ L) h) f
  have map_fraction {X Y : P.FullSubcategory} (z : S.RightFraction X Y) :
      G.map (z.map S.Q (Localization.inverts S.Q S)) =
        (MorphismProperty.RightFraction.mk z.s.hom z.hs z.f.hom).map L
          (Localization.inverts L W) := by
    letI := Localization.inverts S.Q S z.s z.hs
    simp only [MorphismProperty.RightFraction.map, Functor.map_comp, Functor.map_inv, map_Q]
  have surj : Function.Surjective S.Q.obj := (Localization.Construction.objEquiv S).surjective
  haveI : G.Full := by
    constructor
    intro X Y f
    obtain ⟨X, rfl⟩ := surj X
    obtain ⟨Y, rfl⟩ := surj Y
    obtain ⟨z, hz⟩ := Localization.exists_rightFraction L W f
    obtain ⟨Z, s, hs⟩ := cover z.X'
    let z' : S.RightFraction X Y :=
      ⟨ObjectProperty.homMk (s ≫ z.s), W.comp_mem _ _ hs z.hs,
        ObjectProperty.homMk (s ≫ z.f)⟩
    refine ⟨z'.map S.Q (Localization.inverts S.Q S), ?_⟩
    rw [map_fraction, hz]
    haveI : IsIso (L.map s) := Localization.inverts L W s hs
    haveI : IsIso (L.map z.s) := Localization.inverts L W z.s z.hs
    haveI : IsIso (L.map (s ≫ z.s)) := Localization.inverts L W _ (W.comp_mem _ _ hs z.hs)
    change inv (L.map (s ≫ z.s)) ≫ L.map (s ≫ z.f) = inv (L.map z.s) ≫ L.map z.f
    simp only [Functor.map_comp, IsIso.inv_comp, Category.assoc,
      IsIso.inv_hom_id_assoc]
  haveI : G.Faithful := by
    constructor
    intro X Y f g heq
    obtain ⟨X, rfl⟩ := surj X
    obtain ⟨Y, rfl⟩ := surj Y
    obtain ⟨z, rfl⟩ := Localization.exists_rightFraction S.Q S f
    obtain ⟨z', rfl⟩ := Localization.exists_rightFraction S.Q S g
    rw [map_fraction, map_fraction] at heq
    obtain ⟨Z, t, t', hs, hf, ht⟩ :=
      (MorphismProperty.RightFraction.map_eq_iff L W _ _).mp heq
    obtain ⟨Z', r, hr⟩ := cover Z
    apply (MorphismProperty.RightFraction.map_eq_iff S.Q S z z').mpr
    refine ⟨Z', ObjectProperty.homMk (r ≫ t), ObjectProperty.homMk (r ≫ t'),
      ?_, ?_, ?_⟩
    · apply ObjectProperty.hom_ext
      change (r ≫ t) ≫ z.s.hom = (r ≫ t') ≫ z'.s.hom
      simpa only [Category.assoc] using congrArg (r ≫ ·) hs
    · apply ObjectProperty.hom_ext
      change (r ≫ t) ≫ z.f.hom = (r ≫ t') ≫ z'.f.hom
      simpa only [Category.assoc] using congrArg (r ≫ ·) hf
    · change W ((r ≫ t) ≫ z.s.hom)
      rw [Category.assoc]
      exact W.comp_mem _ _ hr ht
  haveI : G.EssSurj := by
    constructor
    intro Y
    haveI := Localization.essSurj L W
    obtain ⟨X, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := L) Y
    obtain ⟨Z, s, hs⟩ := cover X
    exact ⟨S.Q.obj Z, ⟨Localization.isoOfHom L W s hs ≪≫ e⟩⟩
  exact { inverts := h, isEquivalence := { } }

section Monoidal

variable [HomotopyCategory.Koszul.TensorDescends (C := C)]
variable [HomotopyCategory.KFlat.TensorDescends (C := C)]
variable [IsLocalization (C := C)]

/-- The chosen tensor unit in the derived category is the image of the K-flat tensor unit. -/
@[stacks 0FPB "derived tensor unit"]
noncomputable def unitIso :
    (localizationFunctor (C := C)).obj (𝟙_ (HomotopyCategory.KFlat C)) ≅
      (localizationFunctor (C := C)).obj (𝟙_ (HomotopyCategory.KFlat C)) :=
  Iso.refl _

/-- The monoidal structure on the derived category induced by K-flat localization. -/
@[stacks 0FPB, stacks 0FNQ "derived tensor product", instance_reducible]
noncomputable instance monoidalCategory : MonoidalCategory (DerivedCategory C) :=
  inferInstanceAs
    (MonoidalCategory
      (LocalizedMonoidal (localizationFunctor (C := C))
        (HomotopyCategory.KFlat.quasiIso (C := C)) (unitIso (C := C))))

/-- The K-flat localization functor is strong monoidal for the derived tensor product. -/
@[implicit_reducible]
noncomputable instance localizationMonoidal :
    (localizationFunctor (C := C)).Monoidal :=
  inferInstanceAs
    ((Localization.Monoidal.toMonoidalCategory
      (localizationFunctor (C := C)) (HomotopyCategory.KFlat.quasiIso (C := C))
      (unitIso (C := C))).Monoidal)

/-- The symmetric structure on the derived category induced by the Koszul symmetry of K-flat
complexes. -/
@[stacks 0FPB, stacks 0FNQ "symmetric derived tensor product", implicit_reducible]
noncomputable instance symmetricCategory : SymmetricCategory (DerivedCategory C) :=
  inferInstanceAs
    (SymmetricCategory
      (LocalizedMonoidal (localizationFunctor (C := C))
        (HomotopyCategory.KFlat.quasiIso (C := C)) (unitIso (C := C))))

/-- The K-flat localization functor preserves the symmetric braiding. -/
@[implicit_reducible]
noncomputable instance localizationBraided :
    (localizationFunctor (C := C)).Braided :=
  inferInstanceAs
    ((Localization.Monoidal.toMonoidalCategory
      (localizationFunctor (C := C)) (HomotopyCategory.KFlat.quasiIso (C := C))
      (unitIso (C := C))).Braided)

/-- The unit comparison of the K-flat localization functor. -/
@[stacks 0FPB "derived tensor unit comparison"]
noncomputable def mapUnitIso :
    𝟙_ (DerivedCategory C) ≅
      (localizationFunctor (C := C)).obj (𝟙_ (HomotopyCategory.KFlat C)) :=
  Functor.Monoidal.εIso (localizationFunctor (C := C))

/-- The tensor comparison of the K-flat localization functor. -/
@[stacks 0FPB "derived tensor comparison"]
noncomputable def mapTensorIso (P Q : HomotopyCategory.KFlat C) :
    (localizationFunctor (C := C)).obj P ⊗
        (localizationFunctor (C := C)).obj Q ≅
      (localizationFunctor (C := C)).obj (P ⊗ Q) :=
  Functor.Monoidal.μIso (localizationFunctor (C := C)) P Q

end Monoidal

end CategoryTheory.DerivedCategory.KFlat



/- Axiom-audit boundary: the three class-shaped hypotheses on the concrete data declarations are
kept explicit rather than installed as global instances. After forgetting the K-flat subtype proofs,
the tensor object, tensor morphisms, unit, and associator agree definitionally with their ambient
owners; their remaining `sorryAx` is confined to membership and coherence proof fields. -/
