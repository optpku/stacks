module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Polynomial algebras and the opposite site C_{B/A}

Polynomial algebras over a commutative ring form a full subcategory of the slice over
a fixed target algebra. Its opposite is the polynomial site `C_{B/A}`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace Algebra

/-- An `A`-algebra is polynomial when it is isomorphic to a multivariate polynomial algebra
over `A`. -/
class IsPolynomial (A P : Type u) [CommRing A] [CommRing P] [Algebra A P] : Prop where
  /-- There is an `A`-algebra identification with `MvPolynomial σ A` for some type of
  variables. -/
  exists_repr : ∃ σ : Type u, Nonempty (P ≃ₐ[A] MvPolynomial σ A)

/-- Being a polynomial `A`-algebra is equivalent to the existence of a multivariate
polynomial presentation. -/
theorem IsPolynomial.iff (A P : Type u) [CommRing A] [CommRing P] [Algebra A P] :
    IsPolynomial A P ↔ ∃ σ : Type u, Nonempty (P ≃ₐ[A] MvPolynomial σ A) := by
  exact ⟨fun h ↦ h.exists_repr, fun h ↦ ⟨h⟩⟩

end Algebra

namespace MvPolynomial

/-- Multivariate polynomial algebras are polynomial algebras. -/
instance instIsPolynomial {A : Type u} [CommRing A] {σ : Type u} :
    Algebra.IsPolynomial A (MvPolynomial σ A) where
  exists_repr := ⟨σ, ⟨AlgEquiv.refl⟩⟩

end MvPolynomial

namespace Algebra

/-- The object property on `Over (CommAlgCat.of A B)` of having a polynomial `A`-algebra as
source. -/
abbrev isPolynomialOver (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    ObjectProperty (Over (CommAlgCat.of A B)) :=
  fun X ↦ IsPolynomial A X.left

/-- Unfolding `isPolynomialOver` recovers the polynomial-source property. -/
theorem isPolynomialOver_iff {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (X : Over (CommAlgCat.of A B)) :
    isPolynomialOver A B X ↔ IsPolynomial A X.left := Iff.rfl

/-- The category of `A`-algebra maps `P ⟶ B` with `P` a polynomial algebra over `A`. -/
abbrev PolynomialOver (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :=
  (isPolynomialOver A B).FullSubcategory

/-- The opposite of the category of polynomial `A`-algebra maps to `B`, with the chaotic
topology `⊥` in which all presheaves are sheaves. -/
abbrev PolynomialSite (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :=
  (PolynomialOver A B)ᵒᵖ

namespace PolynomialOver

/-- The polynomial object `A[σ] ⟶ B` associated to a generating map `σ → B`. -/
noncomputable def ofGenerators (A : Type u) {B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {σ : Type u} (f : σ → B) : PolynomialOver A B where
  obj := Over.mk (CommAlgCat.ofHom (MvPolynomial.aeval f))
  property := MvPolynomial.instIsPolynomial

/-- The underlying arrow of `ofGenerators A f` is evaluation of polynomials at `f`. -/
theorem ofGenerators_obj (A : Type u) {B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {σ : Type u} (f : σ → B) :
    (ofGenerators A f).obj = Over.mk (CommAlgCat.ofHom (MvPolynomial.aeval f)) := rfl

/-- Membership in `PolynomialOver A B` is the polynomial-source property on the over
category of `B`. -/
theorem mem_iff {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (X : Over (CommAlgCat.of A B)) :
    IsPolynomial A X.left ↔ ∃ Y : PolynomialOver A B, Y.obj = X := by
  constructor
  · intro h
    exact ⟨⟨X, h⟩, rfl⟩
  · rintro ⟨Y, rfl⟩
    exact Y.property

/-- Every polynomial algebra map to `B` factors in the over category through a polynomial
algebra on a generating set of cardinality at most that of `B`, as a retraction. -/
theorem exists_generating_set_cardinal_le {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {σ : Type u} (f : σ → B) :
    ∃ (ι : Type u) (g : ι → B)
      (r : (ofGenerators A f).obj ⟶ (ofGenerators A g).obj)
      (s : (ofGenerators A g).obj ⟶ (ofGenerators A f).obj),
      Cardinal.mk ι ≤ Cardinal.mk B ∧ s ≫ r = 𝟙 (ofGenerators A g).obj := by
  classical
  let q : σ → Set.range f := fun i ↦ ⟨f i, ⟨i, rfl⟩⟩
  let t : Set.range f → σ := fun b ↦ Classical.choose b.property
  have ht (b : Set.range f) : f (t b) = b := Classical.choose_spec b.property
  let g : Set.range f → B := Subtype.val
  let r : (ofGenerators A f).obj ⟶ (ofGenerators A g).obj :=
    Over.homMk (CommAlgCat.ofHom (MvPolynomial.aeval (fun i ↦ MvPolynomial.X (q i))))
      (by
        apply CommAlgCat.hom_ext
        change (MvPolynomial.aeval g).comp
          (MvPolynomial.aeval (fun i ↦ MvPolynomial.X (q i))) = MvPolynomial.aeval f
        ext i
        simp [g, q])
  let s : (ofGenerators A g).obj ⟶ (ofGenerators A f).obj :=
    Over.homMk (CommAlgCat.ofHom (MvPolynomial.aeval (fun b ↦ MvPolynomial.X (t b))))
      (by
        apply CommAlgCat.hom_ext
        change (MvPolynomial.aeval f).comp
          (MvPolynomial.aeval (fun b ↦ MvPolynomial.X (t b))) = MvPolynomial.aeval g
        ext b
        simpa [g] using ht b)
  refine ⟨Set.range f, g, r, s, Cardinal.mk_set_le _, ?_⟩
  apply Over.OverMorphism.ext
  apply CommAlgCat.hom_ext
  change (MvPolynomial.aeval (fun i ↦ MvPolynomial.X (q i))).comp
    (MvPolynomial.aeval (fun b ↦ MvPolynomial.X (t b))) = AlgHom.id A _
  apply MvPolynomial.algHom_ext
  intro b
  simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.id_apply]
  have hqt : q (t b) = b := Subtype.ext (ht b)
  exact congrArg (MvPolynomial.X : Set.range f → MvPolynomial (Set.range f) A) hqt

end PolynomialOver

namespace PolynomialSite

/-- The underlying source of an object of `PolynomialSite A B` is a polynomial `A`-algebra. -/
theorem unop_isPolynomial {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (X : PolynomialSite A B) :
    IsPolynomial A X.unop.obj.left := X.unop.property

end PolynomialSite

end Algebra

namespace CommAlgCat.Over.Polynomial

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- A polynomial algebra over a target algebra, specified by a variable type and an
augmentation from the multivariate polynomial algebra. -/
noncomputable def ofMvPolynomial (ι : Type u) (aug : MvPolynomial ι A →ₐ[A] B) :
    Algebra.PolynomialOver A B where
  obj := Over.mk (CommAlgCat.ofHom aug)
  property := MvPolynomial.instIsPolynomial

/-- The underlying over-object of the polynomial algebra specified by an augmentation
is that augmentation. -/
theorem ofMvPolynomial_obj (ι : Type u) (aug : MvPolynomial ι A →ₐ[A] B) :
    (ofMvPolynomial A B ι aug).obj = Over.mk (CommAlgCat.ofHom aug) := rfl

end CommAlgCat.Over.Polynomial

namespace Algebra.PolynomialOver

set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- The weak terminal polynomial augmentation `A[B] → B`. -/
noncomputable abbrev resolutionZero : PolynomialOver A B := ofGenerators A (_root_.id : B → B)

/-- The next free polynomial augmentation `A[A[B]] → B`. -/
noncomputable abbrev resolutionOne : PolynomialOver A B :=
  ofGenerators A (MvPolynomial.aeval (_root_.id : B → B) : MvPolynomial B A →ₐ[A] B)

/-- Evaluation of a polynomial generator at the polynomial it names. -/
noncomputable def resolutionFace₀ : resolutionOne A B ⟶ resolutionZero A B :=
  ObjectProperty.homMk (Over.homMk
    (CommAlgCat.ofHom (MvPolynomial.aeval (_root_.id : MvPolynomial B A → MvPolynomial B A)))
    (by
      apply CommAlgCat.hom_ext
      change (MvPolynomial.aeval (_root_.id : B → B)).comp
        (MvPolynomial.aeval (_root_.id : MvPolynomial B A → MvPolynomial B A)) =
          MvPolynomial.aeval (MvPolynomial.aeval (_root_.id : B → B))
      ext p
      simp))

/-- Replace a polynomial generator by the variable indexed by its augmentation in `B`. -/
noncomputable def resolutionFace₁ : resolutionOne A B ⟶ resolutionZero A B :=
  ObjectProperty.homMk (Over.homMk
    (CommAlgCat.ofHom (MvPolynomial.aeval
      (fun p : MvPolynomial B A ↦ MvPolynomial.X (MvPolynomial.aeval (_root_.id : B → B) p))))
    (by
      apply CommAlgCat.hom_ext
      change (MvPolynomial.aeval (_root_.id : B → B)).comp
        (MvPolynomial.aeval (fun p : MvPolynomial B A ↦
          MvPolynomial.X (MvPolynomial.aeval (_root_.id : B → B) p))) =
          MvPolynomial.aeval (MvPolynomial.aeval (_root_.id : B → B))
      ext p
      simp))

variable {A B}

/-- A variable type from the polynomial presentation already supplied by the object.
The choice uses `IsPolynomial.exists_repr`, not an asserted existence of resolutions. -/
noncomputable def presentationVariables (X : PolynomialOver A B) : Type u :=
  Classical.choose X.property.exists_repr

/-- The actual algebra equivalence in the object's given polynomial presentation. -/
noncomputable def presentation (X : PolynomialOver A B) :
    X.obj.left ≃ₐ[A] MvPolynomial (presentationVariables X) A :=
  Classical.choice (Classical.choose_spec X.property.exists_repr)

/-- The value in `B` of a generator of a polynomial object. -/
noncomputable def generatorValue (X : PolynomialOver A B) (i : presentationVariables X) : B :=
  X.obj.hom.hom ((presentation X).symm (MvPolynomial.X i))

/-- Construct an algebra map over `B` by giving compatible images of polynomial generators. -/
noncomputable def homOfImages (X Y : PolynomialOver A B)
    (v : presentationVariables X → Y.obj.left)
    (hv : ∀ i, Y.obj.hom.hom (v i) = generatorValue X i) : X ⟶ Y :=
  ObjectProperty.homMk (Over.homMk
    (CommAlgCat.ofHom ((MvPolynomial.aeval v).comp (presentation X).toAlgHom))
    (by
      apply CommAlgCat.hom_ext
      change Y.obj.hom.hom.comp ((MvPolynomial.aeval v).comp (presentation X).toAlgHom) =
        X.obj.hom.hom
      apply (AlgHom.cancel_right (f := (presentation X).symm.toAlgHom)
        (presentation X).symm.surjective).mp
      ext i
      simpa [AlgHom.comp_apply, generatorValue] using hv i))

/-- The specified map has the specified values on the chosen generators. -/
@[simp]
theorem homOfImages_generator (X Y : PolynomialOver A B)
    (v : presentationVariables X → Y.obj.left)
    (hv : ∀ i, Y.obj.hom.hom (v i) = generatorValue X i) (i : presentationVariables X) :
    (homOfImages X Y v hv).hom.left.hom
      ((presentation X).symm (MvPolynomial.X i)) = v i := by
  simp [homOfImages]

/-- Maps out of a polynomial object agree if they agree on its presented variables. -/
theorem hom_ext_on_generators {X Y : PolynomialOver A B} {f g : X ⟶ Y}
    (h : ∀ i, f.hom.left.hom ((presentation X).symm (MvPolynomial.X i)) =
      g.hom.left.hom ((presentation X).symm (MvPolynomial.X i))) : f = g := by
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  apply CommAlgCat.hom_ext
  apply (AlgHom.cancel_right (f := (presentation X).symm.toAlgHom)
    (presentation X).symm.surjective).mp
  exact MvPolynomial.algHom_ext h

/-- A specified map from every polynomial object to the weak terminal free augmentation. -/
noncomputable def toResolutionZero (X : PolynomialOver A B) : X ⟶ resolutionZero A B :=
  homOfImages X _ (fun i ↦ MvPolynomial.X (generatorValue X i))
    (fun i ↦ by
      change MvPolynomial.aeval (_root_.id : B → B) (MvPolynomial.X _) = _
      simp)

/-- For any map to `A[B]`, a generatorwise lift to `A[A[B]]`. Its two faces are
the given map and the specified weak terminal map. -/
noncomputable def liftToResolutionOne (X : PolynomialOver A B)
    (g : X ⟶ resolutionZero A B) : X ⟶ resolutionOne A B :=
  homOfImages X _
    (fun i ↦ MvPolynomial.X (g.hom.left.hom ((presentation X).symm (MvPolynomial.X i))))
    (fun i ↦ by
      change MvPolynomial.aeval (MvPolynomial.aeval (_root_.id : B → B))
        (MvPolynomial.X _) = _
      rw [MvPolynomial.aeval_X]
      exact congrArg (fun f : X.obj.left →ₐ[A] B ↦
        f ((presentation X).symm (MvPolynomial.X i)))
        (congrArg CommAlgCat.Hom.hom g.hom.w))

/-- The evaluation face of the specified lift is the original map. -/
@[reassoc (attr := simp)]
theorem liftToResolutionOne_face₀ (X : PolynomialOver A B)
    (g : X ⟶ resolutionZero A B) :
    liftToResolutionOne X g ≫ resolutionFace₀ A B = g := by
  apply hom_ext_on_generators
  intro i
  change (MvPolynomial.aeval (_root_.id : MvPolynomial B A → MvPolynomial B A))
    ((liftToResolutionOne X g).hom.left.hom
      ((presentation X).symm (MvPolynomial.X i))) = _
  simp [liftToResolutionOne]

/-- The augmentation face of the specified lift is the chosen weak terminal map. -/
@[reassoc (attr := simp)]
theorem liftToResolutionOne_face₁ (X : PolynomialOver A B)
    (g : X ⟶ resolutionZero A B) :
    liftToResolutionOne X g ≫ resolutionFace₁ A B = toResolutionZero X := by
  apply hom_ext_on_generators
  intro i
  change (MvPolynomial.aeval (fun p : MvPolynomial B A ↦
      MvPolynomial.X (MvPolynomial.aeval (_root_.id : B → B) p)))
    ((liftToResolutionOne X g).hom.left.hom
      ((presentation X).symm (MvPolynomial.X i))) = _
  simp only [liftToResolutionOne, homOfImages_generator, MvPolynomial.aeval_X,
    toResolutionZero]
  congr 1
  exact congrArg (fun f : X.obj.left →ₐ[A] B ↦
    f ((presentation X).symm (MvPolynomial.X i)))
    (congrArg CommAlgCat.Hom.hom g.hom.w)

end Algebra.PolynomialOver

universe v w

namespace Algebra.PolynomialOver

set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {𝒜 : Type v} [Category.{w} 𝒜] [HasCoequalizers 𝒜]
variable (F : PolynomialOver A B ⥤ 𝒜)

/-- A small coequalizer model for colimit over the full polynomial category. -/
noncomputable abbrev colimitObj : 𝒜 :=
  coequalizer (F.map (resolutionFace₀ A B)) (F.map (resolutionFace₁ A B))

/-- After the coequalizer projection, every map to the weak terminal free augmentation
agrees with the specified generatorwise map. -/
theorem map_toResolutionZero {X : PolynomialOver A B} (g : X ⟶ resolutionZero A B) :
    F.map g ≫ coequalizer.π (F.map (resolutionFace₀ A B)) (F.map (resolutionFace₁ A B)) =
      F.map (toResolutionZero X) ≫
        coequalizer.π (F.map (resolutionFace₀ A B)) (F.map (resolutionFace₁ A B)) := by
  calc
    _ = F.map (liftToResolutionOne X g) ≫ F.map (resolutionFace₀ A B) ≫
        coequalizer.π (F.map (resolutionFace₀ A B)) (F.map (resolutionFace₁ A B)) := by
      rw [← Category.assoc, ← F.map_comp, liftToResolutionOne_face₀]
    _ = F.map (liftToResolutionOne X g) ≫ F.map (resolutionFace₁ A B) ≫
        coequalizer.π (F.map (resolutionFace₀ A B)) (F.map (resolutionFace₁ A B)) := by
      rw [coequalizer.condition]
    _ = _ := by
      rw [← Category.assoc, ← F.map_comp, liftToResolutionOne_face₁]

/-- The coequalizer cocone on the entire polynomial category. All of its legs are
specified using the generatorwise weak terminal maps. -/
noncomputable def colimitCocone : Cocone F where
  pt := colimitObj F
  ι :=
    { app := fun X ↦ F.map (toResolutionZero X) ≫
        coequalizer.π (F.map (resolutionFace₀ A B)) (F.map (resolutionFace₁ A B))
      naturality := fun X Y f ↦ by
        change F.map f ≫ (F.map (toResolutionZero Y) ≫
          coequalizer.π (F.map (resolutionFace₀ A B)) (F.map (resolutionFace₁ A B))) =
            (F.map (toResolutionZero X) ≫
              coequalizer.π (F.map (resolutionFace₀ A B)) (F.map (resolutionFace₁ A B))) ≫ 𝟙 _
        rw [Category.comp_id, ← Category.assoc, ← F.map_comp]
        exact map_toResolutionZero F (f ≫ toResolutionZero Y) }

/-- At `A[B]`, the cocone leg is the coequalizer projection itself. -/
@[simp]
theorem colimitCocone_ι_zero :
    (colimitCocone F).ι.app (resolutionZero A B) =
      coequalizer.π (F.map (resolutionFace₀ A B)) (F.map (resolutionFace₁ A B)) := by
  simpa [colimitCocone] using (map_toResolutionZero F (𝟙 (resolutionZero A B))).symm

/-- The displayed small coequalizer satisfies the universal property of colimit on
the full polynomial category. The descent map is the actual coequalizer descent. -/
noncomputable def colimitCoconeIsColimit : IsColimit (colimitCocone F) where
  desc s := coequalizer.desc (s.ι.app (resolutionZero A B))
    (by rw [s.w (resolutionFace₀ A B), s.w (resolutionFace₁ A B)])
  fac s X := by
    change (F.map (toResolutionZero X) ≫ _) ≫ _ = _
    rw [Category.assoc, coequalizer.π_desc]
    exact s.w (toResolutionZero X)
  uniq s m hm := by
    apply coequalizer.hom_ext
    rw [coequalizer.π_desc, ← hm (resolutionZero A B), colimitCocone_ι_zero]

/-- Although the polynomial category is large, its colimits need only coequalizers
in the coefficient category, by the explicit free two-stage model above. -/
instance hasColimitsOfShape (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    (𝒜 : Type v) [Category.{w} 𝒜] [HasCoequalizers 𝒜] :
    HasColimitsOfShape (PolynomialOver A B) 𝒜 where
  has_colimit F := ⟨⟨colimitCocone F, colimitCoconeIsColimit F⟩⟩

/-- The chosen colimit is identified with the explicit small coequalizer model using
the two fully constructed universal cocones. -/
noncomputable def colimitIsoCoequalizer : colimit F ≅ colimitObj F :=
  (colimit.isColimit F).coconePointUniqueUpToIso (colimitCoconeIsColimit F)

/-- The colimit comparison sends each leg to the displayed generatorwise cocone leg. -/
@[reassoc (attr := simp)]
theorem ι_colimitIsoCoequalizer_hom (X : PolynomialOver A B) :
    colimit.ι F X ≫ (colimitIsoCoequalizer F).hom =
      F.map (toResolutionZero X) ≫
        coequalizer.π (F.map (resolutionFace₀ A B)) (F.map (resolutionFace₁ A B)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit F) (colimitCoconeIsColimit F) X

end Algebra.PolynomialOver

namespace Algebra.PolynomialSite

open CategoryTheory.Limits

/-- The presheaf indexing category is the double opposite polynomial category;
transport its explicitly constructed colimits across the native double-opposite equivalence. -/
instance hasColimitsOfShape (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    (𝒜 : Type v) [Category.{w} 𝒜] [HasCoequalizers 𝒜] :
    HasColimitsOfShape (PolynomialSite A B)ᵒᵖ 𝒜 :=
  hasColimitsOfShape_of_equivalence (opOpEquivalence (PolynomialOver A B)).symm

end Algebra.PolynomialSite
