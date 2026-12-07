module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism
public import ReasLib.AlgebraicGeometry.Scheme.Seminormal
public import ReasLib.RingTheory.Seminormal

/-!
# Absolute weak normalization and seminormalization

This module defines categories of commutative algebras and schemes whose structure morphisms are
universal homeomorphisms, with or without residue-field isomorphisms, and records their
normalization objects and universal properties.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u

namespace AlgebraicGeometry

/-- An isomorphism of schemes is a universal homeomorphism. -/
theorem UniversalHomeomorphism.of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    UniversalHomeomorphism f := by
  constructor
  intro X' Y' i₁ i₂ f' h
  haveI : IsIso f' := h.isIso_fst_of_isIso
  exact topologically_iso_le (fun g ↦ IsHomeomorph g) (fun e ↦ e.isHomeomorph)
    f' inferInstance

/-- The property of an `A`-algebra whose affine spectrum map to `Spec A` is a universal
homeomorphism. -/
@[stacks 0EUR]
abbrev absoluteWeakNormalizationAlgebraProperty (A : Type u) [CommRing A] :
    ObjectProperty (CommAlgCat.{u} A) :=
  fun B : CommAlgCat.{u} A ↦
    UniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap A B)))

/-- An `A`-algebra has the absolute-weak-normalization property exactly when its affine spectrum
map to `Spec A` is a universal homeomorphism. -/
theorem absoluteWeakNormalizationAlgebraProperty_iff
    (A : Type u) [CommRing A] (B : CommAlgCat.{u} A) :
    absoluteWeakNormalizationAlgebraProperty A B ↔
      UniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap A B))) := Iff.rfl

/-- The category of `A`-algebras whose affine spectrum maps are universal homeomorphisms. -/
@[stacks 0EUR]
abbrev AbsoluteWeakNormalizationAlgebras (A : Type u) [CommRing A] : Type (u + 1) :=
  (absoluteWeakNormalizationAlgebraProperty A).FullSubcategory

/-- Every object in the absolute-weak-normalization algebra category has a universally
homeomorphic affine spectrum map. -/
theorem AbsoluteWeakNormalizationAlgebras.property
    (A : Type u) [CommRing A] (B : AbsoluteWeakNormalizationAlgebras A) :
    UniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap A (B.1 : Type u)))) := B.2

/-- The property of an `A`-algebra whose affine spectrum map to `Spec A` is a universal
homeomorphism and induces isomorphisms on all residue fields. -/
@[stacks 0EUR]
abbrev seminormalizationAlgebraProperty (A : Type u) [CommRing A] :
    ObjectProperty (CommAlgCat.{u} A) :=
  fun B : CommAlgCat.{u} A ↦
    let f : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
      Spec.map (CommRingCat.ofHom (algebraMap A B))
    UniversalHomeomorphism f ∧ ∀ x : Spec (CommRingCat.of B), IsIso (f.residueFieldMap x)

/-- An `A`-algebra has the seminormalization property exactly when its affine spectrum map is a
universal homeomorphism inducing isomorphisms on all residue fields. -/
theorem seminormalizationAlgebraProperty_iff
    (A : Type u) [CommRing A] (B : CommAlgCat.{u} A) :
    seminormalizationAlgebraProperty A B ↔
      (let f : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
        Spec.map (CommRingCat.ofHom (algebraMap A B))
      UniversalHomeomorphism f ∧ ∀ x : Spec (CommRingCat.of B), IsIso (f.residueFieldMap x)) := Iff.rfl

/-- The category of `A`-algebras whose affine spectrum maps are universal homeomorphisms and
induce isomorphisms on all residue fields. -/
@[stacks 0EUR]
abbrev SeminormalizationAlgebras (A : Type u) [CommRing A] : Type (u + 1) :=
  (seminormalizationAlgebraProperty A).FullSubcategory

/-- Every object in the seminormalization algebra category has a universally homeomorphic affine
spectrum map inducing isomorphisms on all residue fields. -/
theorem SeminormalizationAlgebras.property
    (A : Type u) [CommRing A] (B : SeminormalizationAlgebras A) :
    (let f : Spec (CommRingCat.of (B.1 : Type u)) ⟶ Spec (CommRingCat.of A) :=
      Spec.map (CommRingCat.ofHom (algebraMap A (B.1 : Type u)))
    UniversalHomeomorphism f ∧
      ∀ x : Spec (CommRingCat.of (B.1 : Type u)), IsIso (f.residueFieldMap x)) := B.2

/-- The category of `A`-algebras inducing universal homeomorphisms on affine spectra has a
terminal object. -/
@[stacks 0EUR, instance]
instance instHasTerminalAbsoluteWeakNormalizationAlgebras
    (A : Type u) [CommRing A] :
    HasTerminal (AbsoluteWeakNormalizationAlgebras A) := sorry

/-- The map from an algebra to the terminal absolute weak normalization is an isomorphism exactly
when the algebra is absolutely weakly normal. -/
@[stacks 0EUR]
theorem isIso_to_absoluteWeakNormalization_iff_absolutelyWeaklyNormalRing
    (A : Type u) [CommRing A] (B : AbsoluteWeakNormalizationAlgebras A) :
    IsIso (terminal.from B : B ⟶ ⊤_ (AbsoluteWeakNormalizationAlgebras A)) ↔
      AbsolutelyWeaklyNormalRing (B.1 : Type u) := sorry

/-- The category of `A`-algebras inducing universal homeomorphisms and residue-field isomorphisms
on affine spectra has a terminal object. -/
@[stacks 0EUR, instance]
instance instHasTerminalSeminormalizationAlgebras
    (A : Type u) [CommRing A] :
    HasTerminal (SeminormalizationAlgebras A) := sorry

/-- The map from an algebra to the terminal seminormalization is an isomorphism exactly when the
algebra is seminormal. -/
@[stacks 0EUR]
theorem isIso_to_seminormalization_iff_seminormalRing
    (A : Type u) [CommRing A] (B : SeminormalizationAlgebras A) :
    IsIso (terminal.from B : B ⟶ ⊤_ (SeminormalizationAlgebras A)) ↔
      SeminormalRing (B.1 : Type u) := sorry

/-- Every ring homomorphism induces a unique compatible homomorphism between the terminal
absolute weak normalizations. -/
@[stacks 0EUR]
theorem existsUnique_absoluteWeakNormalizationMap
    {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A') :
    ∃! φawn : ((⊤_ (AbsoluteWeakNormalizationAlgebras A)).1 : Type u) →+*
        ((⊤_ (AbsoluteWeakNormalizationAlgebras A')).1 : Type u),
      φawn.comp (algebraMap A ((⊤_ (AbsoluteWeakNormalizationAlgebras A)).1 : Type u)) =
        (algebraMap A' ((⊤_ (AbsoluteWeakNormalizationAlgebras A')).1 : Type u)).comp φ := sorry

/-- Every ring homomorphism induces a unique compatible homomorphism between the terminal
seminormalizations. -/
@[stacks 0EUR]
theorem existsUnique_seminormalizationMap
    {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A') :
    ∃! φsn : ((⊤_ (SeminormalizationAlgebras A)).1 : Type u) →+*
        ((⊤_ (SeminormalizationAlgebras A')).1 : Type u),
      φsn.comp (algebraMap A ((⊤_ (SeminormalizationAlgebras A)).1 : Type u)) =
        (algebraMap A' ((⊤_ (SeminormalizationAlgebras A')).1 : Type u)).comp φ := sorry

end AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

/-- The category of universal homeomorphisms to a scheme. -/
@[stacks 0EUS]
abbrev AbsoluteWeakNormalizationOver (X : Scheme.{u}) : Type (u + 1) :=
  (CategoryTheory.MorphismProperty.overObj
    (@UniversalHomeomorphism : MorphismProperty Scheme.{u}) (X := X)).FullSubcategory

/-- The structure morphism of an object in the absolute weak normalization category is a
universal homeomorphism. -/
theorem AbsoluteWeakNormalizationOver.property
    (X : Scheme.{u}) (Y : AbsoluteWeakNormalizationOver X) :
    UniversalHomeomorphism Y.1.hom := Y.2

/-- The property of a scheme over `X` whose structure morphism is a universal homeomorphism and
induces isomorphisms on all residue fields. -/
@[stacks 0EUS]
abbrev seminormalizationOverProperty (X : Scheme.{u}) : ObjectProperty (Over X) :=
  fun Y : Over X ↦
    UniversalHomeomorphism Y.hom ∧
      ∀ y : Y.left, IsIso (Scheme.Hom.residueFieldMap Y.hom y)

/-- A scheme over `X` has the seminormalization property exactly when its structure morphism is a
universal homeomorphism inducing isomorphisms on all residue fields. -/
theorem seminormalizationOverProperty_iff (X : Scheme.{u}) (Y : Over X) :
    seminormalizationOverProperty X Y ↔
      UniversalHomeomorphism Y.hom ∧
        ∀ y : Y.left, IsIso (Scheme.Hom.residueFieldMap Y.hom y) := Iff.rfl

/-- The category of universal homeomorphisms to a scheme that induce isomorphisms on all residue
fields. -/
@[stacks 0EUS]
abbrev SeminormalizationOver (X : Scheme.{u}) : Type (u + 1) :=
  (seminormalizationOverProperty X).FullSubcategory

/-- The structure morphism of an object in the seminormalization category is a universal
homeomorphism inducing isomorphisms on all residue fields. -/
theorem SeminormalizationOver.property
    (X : Scheme.{u}) (Y : SeminormalizationOver X) :
    UniversalHomeomorphism Y.1.hom ∧
      ∀ y : Y.1.left, IsIso (Scheme.Hom.residueFieldMap Y.1.hom y) := Y.2

/-- The category of universal homeomorphisms to a scheme has an initial object. -/
@[stacks 0EUS, instance]
instance instHasInitialAbsoluteWeakNormalizationOver (X : Scheme.{u}) :
    HasInitial (AbsoluteWeakNormalizationOver X) := sorry

/-- The canonical morphism from the absolute weak normalization to an object is an isomorphism
exactly when the source scheme of that object is absolutely weakly normal. -/
@[stacks 0EUS]
theorem isIso_initialTo_iff_absolutelyWeaklyNormal
    (X : Scheme.{u}) (Y : AbsoluteWeakNormalizationOver X) :
    IsIso (initial.to Y : (⊥_ (AbsoluteWeakNormalizationOver X)) ⟶ Y) ↔
      AbsolutelyWeaklyNormal Y.1.left := sorry

/-- The category of universal homeomorphisms to a scheme that induce residue-field isomorphisms
has an initial object. -/
@[stacks 0EUS, instance]
instance instHasInitialSeminormalizationOver (X : Scheme.{u}) :
    HasInitial (SeminormalizationOver X) := sorry

/-- The canonical morphism from the seminormalization to an object is an isomorphism exactly when
the source scheme of that object is seminormal. -/
@[stacks 0EUS]
theorem isIso_initialTo_iff_seminormal
    (X : Scheme.{u}) (Y : SeminormalizationOver X) :
    IsIso (initial.to Y : (⊥_ (SeminormalizationOver X)) ⟶ Y) ↔
      Seminormal Y.1.left := sorry

/-- Every scheme morphism induces a unique compatible morphism between the corresponding
absolute weak normalizations. -/
@[stacks 0EUS]
theorem existsUnique_absoluteWeakNormalizationMap
    {X X' : Scheme.{u}} (h : X' ⟶ X) :
    ∃! hawn : (⊥_ (AbsoluteWeakNormalizationOver X')).1.left ⟶
        (⊥_ (AbsoluteWeakNormalizationOver X)).1.left,
      hawn ≫ (⊥_ (AbsoluteWeakNormalizationOver X)).1.hom =
        (⊥_ (AbsoluteWeakNormalizationOver X')).1.hom ≫ h := by
  let Z : AbsoluteWeakNormalizationOver X' :=
    ⟨Over.mk (pullback.snd (⊥_ (AbsoluteWeakNormalizationOver X)).1.hom h),
      UniversalHomeomorphism.pullback_snd
        (AbsoluteWeakNormalizationOver.property X (⊥_ (AbsoluteWeakNormalizationOver X))) h⟩
  let f : (⊥_ (AbsoluteWeakNormalizationOver X')) ⟶ Z := initial.to Z
  refine ⟨f.hom.left ≫ pullback.fst _ _, ?_, ?_⟩
  · calc
      (f.hom.left ≫ pullback.fst _ _) ≫ _ =
          f.hom.left ≫ (pullback.fst _ _ ≫ _) := Category.assoc _ _ _
      _ = f.hom.left ≫ (pullback.snd _ _ ≫ h) :=
        congrArg (fun k ↦ f.hom.left ≫ k) pullback.condition
      _ = (f.hom.left ≫ pullback.snd _ _) ≫ h := (Category.assoc _ _ _).symm
      _ = _ := congrArg (fun k ↦ k ≫ h) (Over.w f.hom)
  · intro g hg
    have hgf : (homMk (Over.homMk
        (pullback.lift g (⊥_ (AbsoluteWeakNormalizationOver X')).1.hom hg)
        (pullback.lift_snd _ _ hg)) : (⊥_ (AbsoluteWeakNormalizationOver X')) ⟶ Z) = f :=
      initial.hom_ext _ _
    have hh := congrArg
      (fun k : (⊥_ (AbsoluteWeakNormalizationOver X')) ⟶ Z ↦
        k.hom.left ≫ pullback.fst (⊥_ (AbsoluteWeakNormalizationOver X)).1.hom h) hgf
    exact (pullback.lift_fst _ _ hg).symm.trans hh

/-- Every scheme morphism induces a unique compatible morphism between the corresponding
seminormalizations. -/
@[stacks 0EUS]
theorem existsUnique_seminormalizationMap
    {X X' : Scheme.{u}} (h : X' ⟶ X) :
    ∃! hsn : (⊥_ (SeminormalizationOver X')).1.left ⟶
        (⊥_ (SeminormalizationOver X)).1.left,
      hsn ≫ (⊥_ (SeminormalizationOver X)).1.hom =
        (⊥_ (SeminormalizationOver X')).1.hom ≫ h := sorry

/-- A scheme is seminormal exactly when its canonical seminormalization morphism is an
isomorphism. -/
@[stacks 0H3G]
theorem seminormal_iff_isIso_seminormalizationMap (X : Scheme.{u}) :
    Seminormal X ↔ IsIso ((⊥_ (SeminormalizationOver X)).1.hom) := by
  let Y : SeminormalizationOver X :=
    ⟨Over.mk (𝟙 X), ⟨UniversalHomeomorphism.of_isIso (𝟙 X),
      fun x ↦ by
        change IsIso (Scheme.Hom.residueFieldMap (𝟙 X) x)
        rw [residueFieldMap_id]
        exact IsIso.id (X.residueField x)⟩⟩
  have hw : (initial.to Y).hom.left = (⊥_ (SeminormalizationOver X)).1.hom := by
    exact (Category.comp_id _).symm.trans (Over.w (initial.to Y).hom)
  calc
    _ ↔ IsIso (initial.to Y) := (isIso_initialTo_iff_seminormal X Y).symm
    _ ↔ IsIso (initial.to Y).hom := (isIso_hom_iff (initial.to Y)).symm
    _ ↔ IsIso ((Over.forget X).map (initial.to Y).hom) :=
      (isIso_iff_of_reflects_iso _ (Over.forget X)).symm
    _ ↔ _ := (congrArg IsIso hw).to_iff

/-- A universal homeomorphism from a reduced scheme admitting a section is an isomorphism. -/
theorem isIso_of_universalHomeomorphism_of_section
    {X Y : Scheme.{u}} (π : Y ⟶ X) (s : X ⟶ Y)
    [UniversalHomeomorphism π] [IsReduced Y] (hs : s ≫ π = 𝟙 X) : IsIso π := by
  haveI : IsSeparated π := isSeparated_of_injective π π.isHomeomorph.injective
  haveI : IsClosedImmersion (s ≫ π) := by rw [hs]; infer_instance
  haveI : IsClosedImmersion s := IsClosedImmersion.of_comp s π
  haveI : Surjective s := ⟨by
    intro y
    refine ⟨π y, π.isHomeomorph.injective ?_⟩
    exact congrArg (fun f : X ⟶ X ↦ f (π y)) hs⟩
  haveI : IsIso s := isIso_of_isClosedImmersion_of_surjective s
  haveI : IsIso (s ≫ π) := by rw [hs]; infer_instance
  exact IsIso.of_isIso_comp_left s π

/-- A scheme is seminormal exactly when every universal homeomorphism to it from a reduced
scheme that induces isomorphisms on residue fields is an isomorphism. -/
@[stacks 0H3G]
theorem seminormal_iff_universalHomeomorphism_isIso
    (X : Scheme.{u}) :
    Seminormal X ↔
      ∀ {Y : Scheme.{u}} (π : Y ⟶ X), UniversalHomeomorphism π →
        (∀ y : Y, IsIso (π.residueFieldMap y)) → IsReduced Y → IsIso π := by
  constructor
  · intro hX Y π hπ hκ hY
    let N := ⊥_ (SeminormalizationOver X)
    let Y' : SeminormalizationOver X := ⟨Over.mk π, ⟨hπ, hκ⟩⟩
    haveI : IsIso N.1.hom := (seminormal_iff_isIso_seminormalizationMap X).mp hX
    haveI : UniversalHomeomorphism π := hπ
    haveI : IsReduced Y := hY
    let s : X ⟶ Y := inv N.1.hom ≫ (initial.to Y').hom.left
    have hw : (initial.to Y').hom.left ≫ π = N.1.hom := Over.w (initial.to Y').hom
    have hs : s ≫ π = 𝟙 X := by
      calc
        s ≫ π = inv N.1.hom ≫ ((initial.to Y').hom.left ≫ π) := Category.assoc _ _ _
        _ = inv N.1.hom ≫ N.1.hom := congrArg (fun k ↦ inv N.1.hom ≫ k) hw
        _ = 𝟙 X := IsIso.inv_hom_id N.1.hom
    exact isIso_of_universalHomeomorphism_of_section π s hs
  · intro hX
    let N := ⊥_ (SeminormalizationOver X)
    have he : (initial.to N : N ⟶ N) = 𝟙 N := initial.hom_ext _ _
    haveI : IsIso (initial.to N : N ⟶ N) := by rw [he]; infer_instance
    have hN : Seminormal N.1.left := (isIso_initialTo_iff_seminormal X N).mp inferInstance
    have hred : IsReduced N.1.left := @isReduced_of_seminormal N.1.left hN
    exact (seminormal_iff_isIso_seminormalizationMap X).mpr
      (hX _ (SeminormalizationOver.property X N).1
      (SeminormalizationOver.property X N).2 hred)

/-- A scheme is absolutely weakly normal exactly when its canonical absolute weak normalization
morphism is an isomorphism. -/
@[stacks 0H3H]
theorem absolutelyWeaklyNormal_iff_isIso_absoluteWeakNormalizationMap (X : Scheme.{u}) :
    AbsolutelyWeaklyNormal X ↔ IsIso ((⊥_ (AbsoluteWeakNormalizationOver X)).1.hom) := by
  let Y : AbsoluteWeakNormalizationOver X :=
    ⟨Over.mk (𝟙 X), UniversalHomeomorphism.of_isIso (𝟙 X)⟩
  have hw : (initial.to Y).hom.left = (⊥_ (AbsoluteWeakNormalizationOver X)).1.hom := by
    exact (Category.comp_id _).symm.trans (Over.w (initial.to Y).hom)
  calc
    _ ↔ IsIso (initial.to Y) := (isIso_initialTo_iff_absolutelyWeaklyNormal X Y).symm
    _ ↔ IsIso (initial.to Y).hom := (isIso_hom_iff (initial.to Y)).symm
    _ ↔ IsIso ((Over.forget X).map (initial.to Y).hom) :=
      (isIso_iff_of_reflects_iso _ (Over.forget X)).symm
    _ ↔ _ := (congrArg IsIso hw).to_iff

/-- A scheme is absolutely weakly normal exactly when every universal homeomorphism to it from a
reduced scheme is an isomorphism. -/
@[stacks 0H3H]
theorem absolutelyWeaklyNormal_iff_universalHomeomorphism_isIso_of_isReduced
    (X : Scheme.{u}) :
    AbsolutelyWeaklyNormal X ↔
      ∀ {Y : Scheme.{u}} (π : Y ⟶ X), UniversalHomeomorphism π → IsReduced Y → IsIso π := by
  constructor
  · intro hX Y π hπ hY
    let N := ⊥_ (AbsoluteWeakNormalizationOver X)
    let Y' : AbsoluteWeakNormalizationOver X := ⟨Over.mk π, hπ⟩
    haveI : IsIso N.1.hom := (absolutelyWeaklyNormal_iff_isIso_absoluteWeakNormalizationMap X).mp hX
    haveI : UniversalHomeomorphism π := hπ
    haveI : IsReduced Y := hY
    let s : X ⟶ Y := inv N.1.hom ≫ (initial.to Y').hom.left
    have hw : (initial.to Y').hom.left ≫ π = N.1.hom := Over.w (initial.to Y').hom
    have hs : s ≫ π = 𝟙 X := by
      calc
        s ≫ π = inv N.1.hom ≫ ((initial.to Y').hom.left ≫ π) := Category.assoc _ _ _
        _ = inv N.1.hom ≫ N.1.hom := congrArg (fun k ↦ inv N.1.hom ≫ k) hw
        _ = 𝟙 X := IsIso.inv_hom_id N.1.hom
    exact isIso_of_universalHomeomorphism_of_section π s hs
  · intro hX
    let N := ⊥_ (AbsoluteWeakNormalizationOver X)
    have he : (initial.to N : N ⟶ N) = 𝟙 N := initial.hom_ext _ _
    haveI : IsIso (initial.to N : N ⟶ N) := by rw [he]; infer_instance
    have hN : AbsolutelyWeaklyNormal N.1.left := (isIso_initialTo_iff_absolutelyWeaklyNormal X N).mp inferInstance
    have hred : IsReduced N.1.left := @isReduced_of_absolutelyWeaklyNormal N.1.left hN
    exact (absolutelyWeaklyNormal_iff_isIso_absoluteWeakNormalizationMap X).mpr
      (hX _ (AbsoluteWeakNormalizationOver.property X N) hred)

end AlgebraicGeometry.Scheme
