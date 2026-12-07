module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Residue
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic

/-!
# Flat schemes over Artinian local algebras
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor

universe u

noncomputable section

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace FlatSchemeCat

/-- An Artinian local algebra together with a scheme flat over its spectrum. -/
structure Object where
  /-- The Artinian local base algebra. -/
  base : ArtinianLocalAlgCat Λ k
  /-- The scheme over the base algebra. -/
  scheme : Scheme.{u}
  /-- The structure morphism to the spectrum of the base algebra. -/
  structureHom : scheme ⟶ Spec (CommRingCat.of base.carrier)
  /-- The structure morphism is flat. -/
  isFlat : AlgebraicGeometry.Flat structureHom

/-- Construct explicit flat-scheme data from a base, a scheme, and a flat structure map. -/
def Object.of (base : ArtinianLocalAlgCat Λ k) (scheme : Scheme.{u})
    (structureHom : scheme ⟶ Spec (CommRingCat.of base.carrier))
    (isFlat : AlgebraicGeometry.Flat structureHom) : Object Λ k :=
  ⟨base, scheme, structureHom, isFlat⟩

end FlatSchemeCat

/-- The categorical interface of schemes flat over Artinian local algebras. -/
def FlatSchemeCat := FlatSchemeCat.Object Λ k

namespace FlatSchemeCat

variable {Λ k}

/-- The base algebra of a flat scheme. -/
def base (P : FlatSchemeCat Λ k) : ArtinianLocalAlgCat Λ k := Object.base P

/-- The underlying scheme of a flat scheme over an Artinian local algebra. -/
def scheme (P : FlatSchemeCat Λ k) : Scheme.{u} := Object.scheme P

/-- The structure map of a flat scheme to the spectrum of its base algebra. -/
def structureHom (P : FlatSchemeCat Λ k) : P.scheme ⟶ Spec (CommRingCat.of P.base.carrier) :=
  Object.structureHom P

/-- The stored flatness proof of the structure map of a flat scheme. -/
abbrev flatness (P : FlatSchemeCat Λ k) : AlgebraicGeometry.Flat P.structureHom :=
  Object.isFlat P

/-- Pair an Artinian local algebra with a scheme flat over its spectrum. -/
def of (A : ArtinianLocalAlgCat Λ k) (X : Scheme.{u})
    (structureHom : X ⟶ Spec (CommRingCat.of A.carrier))
    (isFlat : AlgebraicGeometry.Flat structureHom) : FlatSchemeCat Λ k :=
  Object.of Λ k A X structureHom isFlat

/-- The structure morphism of an object in the flat-scheme category is flat. -/
theorem spec (P : FlatSchemeCat Λ k) : AlgebraicGeometry.Flat P.structureHom := P.flatness

/-- The contravariant spectrum map induced by a morphism of Artinian local algebras. -/
def specMap {A B : ArtinianLocalAlgCat Λ k} (f : A ⟶ B) :
    Spec (CommRingCat.of B.carrier) ⟶ Spec (CommRingCat.of A.carrier) :=
  Spec.map (CommRingCat.ofHom (ArtinianLocalAlgCat.Hom.toRingHom f))

/-- The spectrum map of an identity algebra morphism is the identity. -/
theorem specMap_id (A : ArtinianLocalAlgCat Λ k) :
    specMap (𝟙 A) = 𝟙 (Spec (CommRingCat.of A.carrier)) := by
  change Spec.map (𝟙 (CommRingCat.of A.carrier)) = _
  exact Spec.map_id _

/-- The spectrum map reverses composition of algebra morphisms. -/
theorem specMap_comp {A B C : ArtinianLocalAlgCat Λ k} (f : A ⟶ B) (g : B ⟶ C) :
    specMap (f ≫ g) = specMap g ≫ specMap f := by
  change Spec.map (CommRingCat.ofHom f.toRingHom ≫ CommRingCat.ofHom g.toRingHom) = _
  exact Spec.map_comp _ _

/-- A base-algebra map and a reversed scheme map forming a cartesian spectrum square. -/
structure Arrow (src tgt : FlatSchemeCat Λ k) where
  /-- The morphism of base algebras. -/
  baseHom : src.base ⟶ tgt.base
  /-- The reversed morphism of schemes. -/
  schemeHom : tgt.scheme ⟶ src.scheme
  /-- The spectrum square is cartesian. -/
  isPullback : IsPullback schemeHom tgt.structureHom src.structureHom (specMap baseHom)

/-- Construct explicit arrow data from a cartesian spectrum square. -/
def Arrow.of {src tgt : FlatSchemeCat Λ k} (baseHom : src.base ⟶ tgt.base)
    (schemeHom : tgt.scheme ⟶ src.scheme)
    (isPullback : IsPullback schemeHom tgt.structureHom src.structureHom (specMap baseHom)) :
    Arrow src tgt :=
  ⟨baseHom, schemeHom, isPullback⟩

/-- The categorical interface of cartesian morphisms between flat schemes. -/
def Hom (src tgt : FlatSchemeCat Λ k) := Arrow src tgt

namespace Hom

/-- The base-algebra map underlying a cartesian flat-scheme morphism. -/
def baseHom {src tgt : FlatSchemeCat Λ k} (f : Hom src tgt) : src.base ⟶ tgt.base :=
  Arrow.baseHom f

/-- The reversed scheme map underlying a cartesian flat-scheme morphism. -/
def schemeHom {src tgt : FlatSchemeCat Λ k} (f : Hom src tgt) : tgt.scheme ⟶ src.scheme :=
  Arrow.schemeHom f

/-- The cartesian spectrum square of a flat-scheme morphism. -/
abbrev isPullback {src tgt : FlatSchemeCat Λ k} (f : Hom src tgt) :
    IsPullback f.schemeHom tgt.structureHom src.structureHom (specMap f.baseHom) :=
  Arrow.isPullback f

/-- Construct a cartesian flat-scheme morphism from its base and scheme maps. -/
def of {src tgt : FlatSchemeCat Λ k} (baseHom : src.base ⟶ tgt.base)
    (schemeHom : tgt.scheme ⟶ src.scheme)
    (isPullback : IsPullback schemeHom tgt.structureHom src.structureHom (specMap baseHom)) :
    Hom src tgt :=
  Arrow.of baseHom schemeHom isPullback

/-- Identity base and scheme maps form a cartesian spectrum square. -/
theorem id_isPullback (P : FlatSchemeCat Λ k) :
    IsPullback (𝟙 P.scheme) P.structureHom P.structureHom (specMap (𝟙 P.base)) := by
  rw [specMap_id]
  exact IsPullback.id_horiz _

/-- The composite of two cartesian spectrum squares is cartesian. -/
theorem comp_isPullback {src mid tgt : FlatSchemeCat Λ k} (f : Hom src mid) (g : Hom mid tgt) :
    IsPullback (g.schemeHom ≫ f.schemeHom) tgt.structureHom src.structureHom
      (specMap (f.baseHom ≫ g.baseHom)) := by
  rw [specMap_comp]
  exact g.isPullback.paste_horiz f.isPullback

/-- The identity cartesian morphism of a flat scheme. -/
def id (P : FlatSchemeCat Λ k) : Hom P P :=
  of (𝟙 P.base) (𝟙 P.scheme) (id_isPullback P)

/-- Compose base maps in order and scheme maps in reverse order. -/
def comp {src mid tgt : FlatSchemeCat Λ k} (f : Hom src mid) (g : Hom mid tgt) : Hom src tgt :=
  of (f.baseHom ≫ g.baseHom) (g.schemeHom ≫ f.schemeHom) (comp_isPullback f g)

/-- A cartesian flat-scheme morphism has a commuting and cartesian spectrum square. -/
theorem spec {src tgt : FlatSchemeCat Λ k} (f : Hom src tgt) :
    f.schemeHom ≫ src.structureHom = tgt.structureHom ≫ specMap f.baseHom ∧
      IsPullback f.schemeHom tgt.structureHom src.structureHom (specMap f.baseHom) :=
  ⟨f.isPullback.w, f.isPullback⟩

/-- The identity flat-scheme morphism has identity base map. -/
theorem id_baseHom (P : FlatSchemeCat Λ k) : (id P).baseHom = 𝟙 P.base := rfl

/-- The base map of a composite is the composite of the base maps. -/
theorem comp_baseHom {src mid tgt : FlatSchemeCat Λ k} (f : Hom src mid)
    (g : Hom mid tgt) : (comp f g).baseHom = f.baseHom ≫ g.baseHom := rfl

/-- The identity cartesian morphism is a left identity for composition. -/
theorem id_comp {src tgt : FlatSchemeCat Λ k} (f : Hom src tgt) : comp (id src) f = f := by
  cases f
  simp [comp, id, of, Arrow.of, baseHom, schemeHom]

/-- The identity cartesian morphism is a right identity for composition. -/
theorem comp_id {src tgt : FlatSchemeCat Λ k} (f : Hom src tgt) : comp f (id tgt) = f := by
  cases f
  simp [comp, id, of, Arrow.of, baseHom, schemeHom]

/-- Composition of cartesian flat-scheme morphisms is associative. -/
theorem assoc {first second third fourth : FlatSchemeCat Λ k}
    (f : Hom first second) (g : Hom second third) (h : Hom third fourth) :
    comp (comp f g) h = comp f (comp g h) := by
  cases f
  cases g
  cases h
  simp [comp, of, Arrow.of, baseHom, schemeHom, Category.assoc]

end Hom

/-- Flat schemes over Artinian local algebras form a category with cartesian morphisms. -/
instance category : Category.{u} (FlatSchemeCat Λ k) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.assoc

namespace Hom

/-- Cartesian flat-scheme morphisms are determined by their two underlying maps. -/
theorem ext {src tgt : FlatSchemeCat Λ k} {f g : src ⟶ tgt}
    (hb : f.baseHom = g.baseHom) (hs : f.schemeHom = g.schemeHom) : f = g := by
  cases f
  cases g
  cases hb
  cases hs
  rfl

/-- A cartesian square gives unique factorization over a prescribed base map. -/
theorem existsUnique_factor {P Q R : FlatSchemeCat Λ k} (f : P ⟶ Q) (g : P ⟶ R)
    (h : Q.base ⟶ R.base) (hb : g.baseHom = f.baseHom ≫ h) :
    ∃! l : Q ⟶ R, l.baseHom = h ∧ f ≫ l = g := by
  have hg : IsPullback g.schemeHom R.structureHom P.structureHom
      (specMap h ≫ specMap f.baseHom) := by
    rw [← specMap_comp, ← hb]
    exact g.isPullback
  let l : Q ⟶ R := Hom.of h
    (f.isPullback.lift g.schemeHom (R.structureHom ≫ specMap h)
      (by rw [hg.w, Category.assoc]))
    (IsPullback.of_right' hg f.isPullback)
  have hlb : l.baseHom = h := rfl
  have hlf : l.schemeHom ≫ f.schemeHom = g.schemeHom :=
    f.isPullback.lift_fst _ _ _
  have hls : l.schemeHom ≫ Q.structureHom = R.structureHom ≫ specMap h :=
    f.isPullback.lift_snd _ _ _
  refine ⟨l, ⟨hlb, Hom.ext hb.symm hlf⟩, ?_⟩
  rintro m ⟨hmb, hmf⟩
  apply Hom.ext (hmb.trans hlb.symm)
  apply f.isPullback.hom_ext
  · exact (congrArg Hom.schemeHom hmf).trans hlf.symm
  · exact (m.isPullback.w.trans (by rw [hmb])).trans hls.symm

end Hom

section Forget

variable (Λ k)

/-- The projection of a flat scheme to its Artinian local base algebra. -/
def forget : FlatSchemeCat Λ k ⥤ ArtinianLocalAlgCat Λ k where
  obj := base
  map := Hom.baseHom
  map_id := Hom.id_baseHom
  map_comp := Hom.comp_baseHom

/-- The projection functor selects the stored base algebra. -/
theorem forget_obj (P : FlatSchemeCat Λ k) : (forget Λ k).obj P = P.base := rfl

/-- The projection functor selects the stored base morphism. -/
theorem forget_map {src tgt : FlatSchemeCat Λ k} (f : src ⟶ tgt) :
    (forget Λ k).map f = f.baseHom := rfl

/-- Every cartesian spectrum square is strongly cartesian for the opposite projection. -/
theorem isStronglyCartesian_op {x y : (FlatSchemeCat Λ k)ᵒᵖ} (φ : x ⟶ y) :
    (forget Λ k).op.IsStronglyCartesian ((forget Λ k).op.map φ) φ where
  universal_property' := by
    intro z g φ' hφ'
    have hb : φ'.unop.baseHom = φ.unop.baseHom ≫ g.unop := by
      have he := IsHomLift.eq_of_isHomLift (forget Λ k).op
        (g ≫ (forget Λ k).op.map φ) φ'
      exact congrArg Quiver.Hom.unop he.symm
    obtain ⟨l, hl, huniq⟩ := Hom.existsUnique_factor φ.unop φ'.unop g.unop hb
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

/-- The flat-scheme projection is cofibered in groupoids. -/
instance instIsFiberedInGroupoids_forget : IsFibered.InGroupoids (forget Λ k).op where
  toIsFibered := IsFibered.of_exists_isStronglyCartesian (by
    intro a R f
    letI : AlgebraicGeometry.Flat a.unop.structureHom := a.unop.flatness
    let P : FlatSchemeCat Λ k := of R.unop
      (Limits.pullback a.unop.structureHom (specMap f.unop))
      (Limits.pullback.snd _ _) (inferInstance)
    let φ : a.unop ⟶ P := Hom.of f.unop (Limits.pullback.fst _ _)
      (IsPullback.of_hasPullback _ _)
    exact ⟨Opposite.op P, φ.op, isStronglyCartesian_op Λ k φ.op⟩)
  all_isCartesian φ := by
    letI := isStronglyCartesian_op Λ k φ
    infer_instance

end Forget

end FlatSchemeCat
