module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Reduced.Structure

/-!
# Radicial morphisms of algebraic spaces

A morphism of algebraic spaces over a scheme is radicial when every field-valued
fibre, after reduction, is empty or the spectrum of a purely inseparable extension
of the source field. This is strictly stronger than universal injectivity.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The algebraic space over `S` represented by `Spec(L)`, structured over `S` by
`Spec.map (algebraMap K L) ≫ σ`. -/
abbrev specFieldExtension {S : Scheme.{u}} {K : Type u} [Field K]
    (σ : Spec (.of K) ⟶ S) (L : Type u) [Field L] [Algebra K L] :
    AlgebraicSpace S :=
  ofOver (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ σ))

/-- `specFieldExtension σ L` is `ofOver` of `Spec(L)` with structure morphism
`Spec.map (algebraMap K L) ≫ σ`. -/
theorem specFieldExtension_eq {S : Scheme.{u}} {K : Type u} [Field K]
    (σ : Spec (.of K) ⟶ S) (L : Type u) [Field L] [Algebra K L] :
    specFieldExtension σ L =
      ofOver (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ σ)) :=
  rfl

/-- The morphism `Spec(L) ⟶ Spec(K)` of algebraic spaces over `S` induced by
`algebraMap K L`. -/
def specFieldExtensionHom {S : Scheme.{u}} {K : Type u} [Field K]
    (σ : Spec (.of K) ⟶ S) (L : Type u) [Field L] [Algebra K L] :
    specFieldExtension σ L ⟶ ofOver (Over.mk σ) :=
  ofOverHomMk (Spec.map (CommRingCat.ofHom (algebraMap K L))) rfl

/-- `specFieldExtensionHom σ L` is `ofOverHomMk` of `Spec.map (algebraMap K L)`. -/
theorem specFieldExtensionHom_eq {S : Scheme.{u}} {K : Type u} [Field K]
    (σ : Spec (.of K) ⟶ S) (L : Type u) [Field L] [Algebra K L] :
    specFieldExtensionHom σ L =
      ofOverHomMk (Spec.map (CommRingCat.ofHom (algebraMap K L))) rfl :=
  rfl

/-- The reduced fibre `(Spec(K) ×_Y X)_red` of `f` at a field-valued point of `Y`. -/
abbrev reducedFiber {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (p : FieldValuedPoint Y) : AlgebraicSpace S :=
  reduction (pullback p.hom f)

/-- `reducedFiber f p` is the reduction of the fibre product `Spec(K) ×_Y X`. -/
theorem reducedFiber_eq {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (p : FieldValuedPoint Y) :
    reducedFiber f p = reduction (pullback p.hom f) :=
  rfl

/-- The structure morphism of the reduced fibre over `Spec(K)`. -/
def reducedFiberHom {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (p : FieldValuedPoint Y) :
    reducedFiber f p ⟶ ofOver (Over.mk p.structureHom) :=
  reductionι (pullback p.hom f) ≫ pullback.fst p.hom f

/-- `reducedFiberHom f p` is the composite of the reduction inclusion with the
projection to `Spec(K)`. -/
theorem reducedFiberHom_eq {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (p : FieldValuedPoint Y) :
    reducedFiberHom f p =
      reductionι (pullback p.hom f) ≫ pullback.fst p.hom f :=
  rfl

/-- An algebraic space over `Spec(K)` is empty, or isomorphic over `Spec(K)` to
`Spec(L)` for a purely inseparable field extension `L / K`. -/
def isEmptyOrPurelyInseparableOver {S : Scheme.{u}} {K : Type u} [Field K]
    (σ : Spec (.of K) ⟶ S) {X : AlgebraicSpace S}
    (π : X ⟶ ofOver (Over.mk σ)) : Prop :=
  IsEmpty (Points X) ∨
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : IsPurelyInseparable K L)
      (e : X ≅ specFieldExtension σ L),
      e.hom ≫ specFieldExtensionHom σ L = π

/-- The empty-or-purely-inseparable condition holds exactly when the point space is
empty or there is an isomorphism to the spectrum of a purely inseparable extension
whose canonical projection agrees with the given map to `Spec(K)`. -/
theorem isEmptyOrPurelyInseparableOver_iff {S : Scheme.{u}} {K : Type u} [Field K]
    (σ : Spec (.of K) ⟶ S) {X : AlgebraicSpace S}
    (π : X ⟶ ofOver (Over.mk σ)) :
    isEmptyOrPurelyInseparableOver σ π ↔
      IsEmpty (Points X) ∨
        ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : IsPurelyInseparable K L)
          (e : X ≅ specFieldExtension σ L),
          e.hom ≫ specFieldExtensionHom σ L = π :=
  Iff.rfl

namespace isEmptyOrPurelyInseparableOver

/-- The empty algebraic space over `Spec(K)` satisfies
`isEmptyOrPurelyInseparableOver`. -/
theorem of_isEmpty {S : Scheme.{u}} {K : Type u} [Field K]
    (σ : Spec (.of K) ⟶ S) {X : AlgebraicSpace S}
    (π : X ⟶ ofOver (Over.mk σ)) (h : IsEmpty (Points X)) :
    isEmptyOrPurelyInseparableOver σ π :=
  Or.inl h

/-- An algebraic space isomorphic over `Spec(K)` to `Spec(L)` for a purely
inseparable extension `L / K` satisfies `isEmptyOrPurelyInseparableOver`. -/
theorem of_specField {S : Scheme.{u}} {K : Type u} [Field K]
    (σ : Spec (.of K) ⟶ S) {X : AlgebraicSpace S}
    (π : X ⟶ ofOver (Over.mk σ)) (L : Type u) [Field L] [Algebra K L]
    [IsPurelyInseparable K L] (e : X ≅ specFieldExtension σ L)
    (h : e.hom ≫ specFieldExtensionHom σ L = π) :
    isEmptyOrPurelyInseparableOver σ π :=
  Or.inr ⟨L, inferInstance, inferInstance, inferInstance, e, h⟩

end isEmptyOrPurelyInseparableOver

/-- A morphism of algebraic spaces is radicial if every reduced field-valued fibre
is empty or the spectrum of a purely inseparable extension of the source field. -/
@[mk_iff]
class Radicial {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop where
  /-- Every reduced fibre `Spec(K) ×_Y X` is empty or `Spec(L)` for a purely
  inseparable extension `L / K`. -/
  reducedPullback :
    ∀ p : FieldValuedPoint Y,
      isEmptyOrPurelyInseparableOver p.structureHom (reducedFiberHom f p)

namespace Radicial

set_option backward.isDefEq.respectTransparency false in
/-- The identity morphism of an algebraic space is radicial. -/
instance id {S : Scheme.{u}} {X : AlgebraicSpace S} : Radicial (𝟙 X) := by
  constructor
  intro p
  let F := pullback p.hom (𝟙 X)
  let i : reduction F ⟶ F := reductionι F
  let q : F ⟶ ofOver (Over.mk p.structureHom) := pullback.fst p.hom (𝟙 X)
  let s : ofOver (Over.mk p.structureHom) ⟶ F :=
    pullback.lift (𝟙 _) p.hom (by simp)
  have hs : s ≫ q = 𝟙 _ := pullback.lift_fst _ _ _
  have hsq : q ≫ s = 𝟙 F := by
    apply pullback.hom_ext
    · change (q ≫ s) ≫ q = (𝟙 F) ≫ q
      rw [Category.assoc, hs, Category.comp_id, Category.id_comp]
    · change (q ≫ s) ≫ pullback.snd p.hom (𝟙 X) =
        (𝟙 F) ≫ pullback.snd p.hom (𝟙 X)
      rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      exact (pullback.condition (f := p.hom) (g := 𝟙 X)).trans (Category.comp_id _)
  haveI : IsClosedImmersion i := (reduction_spec F).2.1
  have hi : Function.Surjective (Points.map i) := (reduction_spec F).2.2
  letI : AlgebraicGeometry.IsReduced (Over.mk p.structureHom).left :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of p.K)))
  letI : IsReduced (ofOver (Over.mk p.structureHom)) :=
    instIsReduced_ofOver (Over.mk p.structureHom)
  obtain ⟨t, ht⟩ := (IsClosedImmersion.exists_lift_iff_range_subset i s).2 (by
    intro x _
    exact hi x)
  let e : reduction F ≅ ofOver (Over.mk p.structureHom) :=
    { hom := i ≫ q
      inv := t
      hom_inv_id := by
        apply (cancel_mono i).1
        simp only [Category.assoc, ht, hsq, Category.comp_id, Category.id_comp]
      inv_hom_id := by rw [← Category.assoc, ht, hs] }
  have hK : Spec.map (CommRingCat.ofHom (algebraMap p.K p.K)) = 𝟙 _ :=
    Spec.map_id _
  let eK : specFieldExtension p.structureHom p.K ≅ ofOver (Over.mk p.structureHom) :=
    (ofOverFunctor S).mapIso (Over.isoMk
      { hom := Spec.map (CommRingCat.ofHom (algebraMap p.K p.K))
        inv := 𝟙 _
        hom_inv_id := by
          change Spec.map (CommRingCat.ofHom (algebraMap p.K p.K)) ≫
            𝟙 (Spec (.of p.K)) = 𝟙 (Spec (.of p.K))
          rw [hK, Category.id_comp]
        inv_hom_id := by
          change 𝟙 (Spec (.of p.K)) ≫
            Spec.map (CommRingCat.ofHom (algebraMap p.K p.K)) = 𝟙 (Spec (.of p.K))
          rw [hK, Category.id_comp] } rfl)
  refine isEmptyOrPurelyInseparableOver.of_specField _ _ p.K (e ≪≫ eK.symm) ?_
  change (e.hom ≫ eK.inv) ≫ eK.hom = i ≫ q
  simp only [Category.assoc, eK.inv_hom_id, Category.comp_id]
  rfl

/-- A radicial morphism has empty-or-purely-inseparable reduced field-valued fibres. -/
theorem spec {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    [Radicial f] (p : FieldValuedPoint Y) :
    isEmptyOrPurelyInseparableOver p.structureHom (reducedFiberHom f p) :=
  Radicial.reducedPullback p

/-- A morphism is radicial as soon as every reduced field-valued fibre is empty or
the spectrum of a purely inseparable extension. -/
theorem of {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    (hf : ∀ p : FieldValuedPoint Y,
      isEmptyOrPurelyInseparableOver p.structureHom (reducedFiberHom f p)) :
    Radicial f :=
  ⟨hf⟩

end Radicial

/-- A morphism of algebraic spaces is radicial if and only if for every field `K`
and every morphism `Spec(K) ⟶ Y`, the reduced fibre is empty or `Spec(L)` for a
purely inseparable extension `L / K`. -/
theorem radicial_iff_forall_specField {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) :
    Radicial f ↔
      ∀ (K : Type u) [Field K] (σ : Spec (.of K) ⟶ S)
        (g : ofOver (Over.mk σ) ⟶ Y),
        isEmptyOrPurelyInseparableOver σ
          (reductionι (pullback g f) ≫ pullback.fst g f) :=
  by
    constructor
    · intro h K _ σ g
      exact h.spec (FieldValuedPoint.of K σ g)
    · intro h
      apply Radicial.of
      intro p
      exact h p.K p.structureHom p.hom

end AlgebraicGeometry.AlgebraicSpace
