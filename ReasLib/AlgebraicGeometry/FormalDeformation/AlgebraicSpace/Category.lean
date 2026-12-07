module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat.BaseChange
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Residue
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic

/-!
# Flat algebraic spaces over Artinian local algebras

Objects consist of an Artinian local algebra and an algebraic space flat over
its spectrum. Morphisms have covariant base arrows and contravariant space
arrows forming cartesian squares.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits Functor

noncomputable section

universe u

namespace FlatAlgebraicSpaceCat

/-- The spectrum of the base ring. -/
abbrev specBase (Λ : Type u) [CommRing Λ] : Scheme.{u} :=
  Spec (CommRingCat.of Λ)

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/-- The spectrum structure morphism induced by the stored algebra structure. -/
def specHom (A : ArtinianLocalAlgCat Λ k) :
    Spec (CommRingCat.of A.carrier) ⟶ specBase Λ :=
  Spec.map (CommRingCat.ofHom (@algebraMap Λ A.carrier _ _ A.algebra))

/-- The algebraic space represented by the spectrum of an Artinian local algebra. -/
def specObj (A : ArtinianLocalAlgCat Λ k) : AlgebraicSpace (specBase Λ) :=
  ofOver (Over.mk (specHom A))

/-- The spectrum algebraic space is represented by its spectrum structure morphism. -/
theorem specObj_eq (A : ArtinianLocalAlgCat Λ k) :
    specObj A = ofOver (Over.mk (specHom A)) := rfl

/-- Spectrum maps of algebra morphisms commute with their structure morphisms. -/
theorem specMap_w {A B : ArtinianLocalAlgCat Λ k} (f : A ⟶ B) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ specHom A = specHom B := by
  unfold specHom
  rw [← Spec.map_comp]
  congr 1
  ext x
  exact f.hom.commutes x

/-- The contravariant spectrum map of an Artinian local algebra morphism. -/
def specMap {A B : ArtinianLocalAlgCat Λ k} (f : A ⟶ B) :
    specObj B ⟶ specObj A :=
  yoneda.map (Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (specMap_w f))

/-- The spectrum map is the Yoneda image of its morphism of schemes over the base. -/
theorem specMap_eq {A B : ArtinianLocalAlgCat Λ k} (f : A ⟶ B) :
    specMap f = yoneda.map
      (Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (specMap_w f) :
        Over.mk (specHom B) ⟶ Over.mk (specHom A)) := rfl

/-- The spectrum map of an identity algebra morphism is the identity. -/
@[simp] theorem specMap_id (A : ArtinianLocalAlgCat Λ k) :
    specMap (𝟙 A) = 𝟙 (specObj A) := by
  have h : (Over.homMk (Spec.map (CommRingCat.ofHom (ArtinianLocalAlgCat.Hom.toRingHom (𝟙 A))))
      (specMap_w (𝟙 A)) : Over.mk (specHom A) ⟶ Over.mk (specHom A)) = 𝟙 _ := by
    apply Over.OverMorphism.ext
    change Spec.map (𝟙 (CommRingCat.of A.carrier)) = 𝟙 _
    exact Spec.map_id _
  exact (congrArg yoneda.map h).trans (yoneda.map_id _)

/-- Spectrum maps reverse composition of algebra morphisms. -/
@[simp] theorem specMap_comp {A B C : ArtinianLocalAlgCat Λ k}
    (f : A ⟶ B) (g : B ⟶ C) :
    specMap (f ≫ g) = specMap g ≫ specMap f := by
  have h : (Over.homMk (Spec.map (CommRingCat.ofHom (f ≫ g).toRingHom))
      (specMap_w (f ≫ g)) : Over.mk (specHom C) ⟶ Over.mk (specHom A)) =
      (Over.homMk (Spec.map (CommRingCat.ofHom g.toRingHom)) (specMap_w g) :
        Over.mk (specHom C) ⟶ Over.mk (specHom B)) ≫
      (Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (specMap_w f) :
        Over.mk (specHom B) ⟶ Over.mk (specHom A)) := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (g.toRingHom.comp f.toRingHom)) =
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Spec.map (CommRingCat.ofHom f.toRingHom)
    exact Spec.map_comp (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom g.toRingHom)
  exact (congrArg yoneda.map h).trans (yoneda.map_comp _ _)

end FlatAlgebraicSpaceCat

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

open FlatAlgebraicSpaceCat (specBase specObj specMap)

/-- An Artinian local algebra together with an algebraic space flat over its spectrum. -/
def FlatAlgebraicSpaceCat : Type (u + 1) :=
  Σ A : ArtinianLocalAlgCat Λ k, Σ X : AlgebraicSpace (specBase Λ),
    { structureHom : X ⟶ specObj A // AlgebraicSpace.Flat structureHom }

namespace FlatAlgebraicSpaceCat

variable {Λ k}

/-- The base algebra of a flat algebraic space over an Artinian local algebra. -/
def base (X : FlatAlgebraicSpaceCat Λ k) : ArtinianLocalAlgCat Λ k := X.1

/-- The underlying algebraic space over the spectrum of the base ring. -/
def space (X : FlatAlgebraicSpaceCat Λ k) : AlgebraicSpace (specBase Λ) := X.2.1

/-- The structure morphism to the spectrum of the stored Artinian local algebra. -/
def structureHom (X : FlatAlgebraicSpaceCat Λ k) : X.space ⟶ specObj X.base := X.2.2.1

/-- The stored structure morphism of a flat algebraic space is flat. -/
abbrev isFlat (X : FlatAlgebraicSpaceCat Λ k) : AlgebraicSpace.Flat X.structureHom := X.2.2.2

/-- Pair an Artinian local algebra with an algebraic space flat over it. -/
def of (A : ArtinianLocalAlgCat Λ k) (X : AlgebraicSpace (specBase Λ))
    (structureHom : X ⟶ specObj A) (hflat : AlgebraicSpace.Flat structureHom) :
    FlatAlgebraicSpaceCat Λ k :=
  ⟨A, X, structureHom, hflat⟩

/-- The constructor recovers its base, space, structure morphism, and flatness. -/
theorem of_spec (A : ArtinianLocalAlgCat Λ k) (X : AlgebraicSpace (specBase Λ))
    (structureHom : X ⟶ specObj A) (hflat : AlgebraicSpace.Flat structureHom) :
    (of A X structureHom hflat).base = A ∧
      (of A X structureHom hflat).space = X ∧
      (of A X structureHom hflat).structureHom = structureHom ∧
      AlgebraicSpace.Flat (of A X structureHom hflat).structureHom := ⟨rfl, rfl, rfl, hflat⟩

/-- A covariant base arrow and a contravariant space arrow forming a cartesian square. -/
def Hom (Y X : FlatAlgebraicSpaceCat Λ k) : Type (u + 1) :=
  Σ baseHom : Y.base ⟶ X.base,
    { spaceHom : X.space ⟶ Y.space //
      IsPullback spaceHom X.structureHom Y.structureHom (specMap baseHom) }

namespace Hom

/-- The base arrow of a cartesian morphism of flat algebraic spaces. -/
def baseHom {Y X : FlatAlgebraicSpaceCat Λ k} (f : Hom Y X) : Y.base ⟶ X.base := f.1

/-- The oppositely directed space arrow of a cartesian morphism. -/
def spaceHom {Y X : FlatAlgebraicSpaceCat Λ k} (f : Hom Y X) : X.space ⟶ Y.space := f.2.1

/-- The square underlying a morphism of flat algebraic spaces is cartesian. -/
abbrev isPullback {Y X : FlatAlgebraicSpaceCat Λ k} (f : Hom Y X) :
    IsPullback f.spaceHom X.structureHom Y.structureHom (specMap f.baseHom) := f.2.2

/-- Construct a cartesian morphism from its base arrow, space arrow, and pullback condition. -/
def of {Y X : FlatAlgebraicSpaceCat Λ k} (baseHom : Y.base ⟶ X.base)
    (spaceHom : X.space ⟶ Y.space)
    (isPullback : IsPullback spaceHom X.structureHom Y.structureHom (specMap baseHom)) :
    Hom Y X :=
  ⟨baseHom, spaceHom, isPullback⟩

/-- The identity cartesian morphism has identity base and space arrows. -/
def id (X : FlatAlgebraicSpaceCat Λ k) : Hom X X :=
  of (𝟙 X.base) (𝟙 X.space) (by
    rw [specMap_id]
    exact IsPullback.of_id_fst)

/-- Composition composes base arrows covariantly and space arrows in reverse order. -/
def comp {X Y Z : FlatAlgebraicSpaceCat Λ k} (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  of (f.baseHom ≫ g.baseHom) (g.spaceHom ≫ f.spaceHom) (by
    rw [specMap_comp]
    exact g.isPullback.paste_horiz f.isPullback)

/-- A cartesian morphism has a pullback square and satisfies its commutativity equation. -/
theorem spec {Y X : FlatAlgebraicSpaceCat Λ k} (f : Hom Y X) :
    IsPullback f.spaceHom X.structureHom Y.structureHom (specMap f.baseHom) ∧
      f.spaceHom ≫ Y.structureHom = X.structureHom ≫ specMap f.baseHom := ⟨f.isPullback, f.isPullback.w⟩

/-- The identity cartesian morphism has identity base arrow. -/
theorem id_baseHom (X : FlatAlgebraicSpaceCat Λ k) : (id X).baseHom = 𝟙 X.base := rfl

/-- The base arrow of a composite is the composite of the base arrows. -/
theorem comp_baseHom {X Y Z : FlatAlgebraicSpaceCat Λ k} (f : Hom X Y) (g : Hom Y Z) :
    (comp f g).baseHom = f.baseHom ≫ g.baseHom := rfl

/-- Cartesian morphisms are determined by their base and space arrows. -/
@[ext] theorem ext {Y X : FlatAlgebraicSpaceCat Λ k} {f g : Hom Y X}
    (hbase : f.baseHom = g.baseHom) (hspace : f.spaceHom = g.spaceHom) : f = g := by
  rcases f with ⟨fb, fs, hf⟩
  rcases g with ⟨gb, gs, hg⟩
  change fb = gb at hbase
  change fs = gs at hspace
  cases hbase
  cases hspace
  rfl

end Hom

/-- Flat algebraic spaces over Artinian local algebras form a category with cartesian morphisms. -/
instance category : Category.{u + 1} (FlatAlgebraicSpaceCat Λ k) :=
  let laws :
      (∀ {X Y : FlatAlgebraicSpaceCat Λ k} (f : Hom X Y), Hom.comp (Hom.id X) f = f) ∧
      (∀ {X Y : FlatAlgebraicSpaceCat Λ k} (f : Hom X Y), Hom.comp f (Hom.id Y) = f) ∧
      (∀ {W X Y Z : FlatAlgebraicSpaceCat Λ k} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
        Hom.comp (Hom.comp f g) h = Hom.comp f (Hom.comp g h)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro X Y f
      apply Hom.ext
      · exact Category.id_comp f.baseHom
      · exact Category.comp_id f.spaceHom
    · intro X Y f
      apply Hom.ext
      · exact Category.comp_id f.baseHom
      · exact Category.id_comp f.spaceHom
    · intro W X Y Z f g h
      apply Hom.ext
      · exact Category.assoc f.baseHom g.baseHom h.baseHom
      · exact (Category.assoc h.spaceHom g.spaceHom f.spaceHom).symm
  { Hom := Hom, id := Hom.id, comp := Hom.comp,
    id_comp := laws.1, comp_id := laws.2.1, assoc := laws.2.2 }

variable (Λ k)

/-- The projection sends a flat algebraic space to its base and a cartesian morphism to its base arrow. -/
def forget : FlatAlgebraicSpaceCat Λ k ⥤ ArtinianLocalAlgCat Λ k where
  obj X := X.base
  map f := f.baseHom
  map_id := Hom.id_baseHom
  map_comp := Hom.comp_baseHom

/-- The projection functor evaluates to the stored base algebra. -/
theorem forget_obj (X : FlatAlgebraicSpaceCat Λ k) : (forget Λ k).obj X = X.base := rfl

/-- The projection functor sends a cartesian morphism to its base arrow. -/
theorem forget_map {Y X : FlatAlgebraicSpaceCat Λ k} (f : Y ⟶ X) :
    (forget Λ k).map f = f.baseHom := rfl

/-- A cartesian square gives unique factorization over a prescribed base map. -/
theorem Hom.existsUnique_factor {P Q R : FlatAlgebraicSpaceCat Λ k}
    (f : P ⟶ Q) (g : P ⟶ R) (h : Q.base ⟶ R.base)
    (hb : g.baseHom = f.baseHom ≫ h) :
    ∃! l : Q ⟶ R, l.baseHom = h ∧ f ≫ l = g := by
  have hg : IsPullback g.spaceHom R.structureHom P.structureHom
      (specMap h ≫ specMap f.baseHom) := by
    rw [← specMap_comp, ← hb]
    exact g.isPullback
  let l : Q ⟶ R := Hom.of h
    (f.isPullback.lift g.spaceHom (R.structureHom ≫ specMap h)
      (by rw [hg.w, Category.assoc]))
    (IsPullback.of_right' hg f.isPullback)
  have hlb : l.baseHom = h := rfl
  have hlf : l.spaceHom ≫ f.spaceHom = g.spaceHom :=
    f.isPullback.lift_fst _ _ _
  have hls : l.spaceHom ≫ Q.structureHom = R.structureHom ≫ specMap h :=
    f.isPullback.lift_snd _ _ _
  refine ⟨l, ⟨hlb, Hom.ext hb.symm hlf⟩, ?_⟩
  rintro m ⟨hmb, hmf⟩
  apply Hom.ext (hmb.trans hlb.symm)
  apply f.isPullback.hom_ext
  · exact (congrArg Hom.spaceHom hmf).trans hlf.symm
  · exact (m.isPullback.w.trans (by rw [hmb])).trans hls.symm

/-- Every cartesian spectrum square is strongly cartesian for the opposite projection. -/
theorem isStronglyCartesian_op {x y : (FlatAlgebraicSpaceCat Λ k)ᵒᵖ} (φ : x ⟶ y) :
    (forget Λ k).op.IsStronglyCartesian ((forget Λ k).op.map φ) φ where
  universal_property' := by
    intro z g φ' hφ'
    have hb : φ'.unop.baseHom = φ.unop.baseHom ≫ g.unop := by
      have he := IsHomLift.eq_of_isHomLift (forget Λ k).op
        (g ≫ (forget Λ k).op.map φ) φ'
      exact congrArg Quiver.Hom.unop he.symm
    obtain ⟨l, hl, huniq⟩ := Hom.existsUnique_factor Λ k φ.unop φ'.unop g.unop hb
    refine ⟨l.op, ⟨?_, ?_⟩, ?_⟩
    · have he : g = (forget Λ k).op.map l.op :=
        Quiver.Hom.unop_inj hl.1.symm
      rw [he]
      infer_instance
    · exact Quiver.Hom.unop_inj hl.2
    · rintro m ⟨hm, hmf⟩
      apply Quiver.Hom.unop_inj
      apply huniq
      refine ⟨?_, congrArg Quiver.Hom.unop hmf⟩
      exact congrArg Quiver.Hom.unop
        (IsHomLift.eq_of_isHomLift (forget Λ k).op g m).symm

/-- The projection from flat algebraic spaces to Artinian local algebras is cofibered in groupoids. -/
instance instIsFiberedInGroupoids_forget :
    IsFibered.InGroupoids (forget Λ k).op where
  toIsFibered := IsFibered.of_exists_isStronglyCartesian (by
    intro a R f
    let P : FlatAlgebraicSpaceCat Λ k := of R.unop
      (pullback a.unop.structureHom (specMap f.unop))
      (pullback.snd _ _) (Flat.pullback_snd a.unop.isFlat _)
    let φ : a.unop ⟶ P := Hom.of f.unop (pullback.fst _ _)
      (IsPullback.of_hasPullback _ _)
    exact ⟨Opposite.op P, φ.op, isStronglyCartesian_op Λ k φ.op⟩)
  all_isCartesian φ := by
    letI := isStronglyCartesian_op Λ k φ
    infer_instance

end FlatAlgebraicSpaceCat
