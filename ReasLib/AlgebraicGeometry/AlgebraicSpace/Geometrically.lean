module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Irreducible
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChangeOfBase
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Reduced
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Decent

/-!
# Geometrically reduced, connected, irreducible, and integral algebraic spaces

An algebraic space over a field `k` is geometrically reduced, connected, irreducible,
or integral when every field base change along `Spec K ⟶ Spec k` has the corresponding
property.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CommRingCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {k : Type u} [Field k]

/-- An algebraic space over a field `k` is geometrically reduced if every base change
along a field extension `K/k` is reduced. -/
@[mk_iff]
class GeometricallyReduced (X : AlgebraicSpace (Spec (of k))) : Prop where
  /-- Every field base change of `X` is reduced. -/
  isReduced_baseChange :
    ∀ (K : Type u) [Field K] [Algebra k K],
      IsReduced (baseChange (Spec.map (ofHom (algebraMap k K))) X)

namespace GeometricallyReduced

/-- A geometrically reduced algebraic space remains reduced after every field base change. -/
theorem spec (X : AlgebraicSpace (Spec (of k))) [GeometricallyReduced X]
    (K : Type u) [Field K] [Algebra k K] :
    IsReduced (baseChange (Spec.map (ofHom (algebraMap k K))) X) :=
  GeometricallyReduced.isReduced_baseChange K

/-- Geometric reducedness is equivalent to reducedness after every field base change. -/
theorem iff (X : AlgebraicSpace (Spec (of k))) :
    GeometricallyReduced X ↔
      ∀ (K : Type u) [Field K] [Algebra k K],
        IsReduced (baseChange (Spec.map (ofHom (algebraMap k K))) X) :=
  ⟨fun h ↦ h.isReduced_baseChange, fun h ↦ ⟨h⟩⟩

end GeometricallyReduced

/-- An algebraic space over a field `k` is geometrically connected if every base change
along a field extension `K/k` has connected space of points. -/
@[mk_iff]
class GeometricallyConnected (X : AlgebraicSpace (Spec (of k))) : Prop where
  /-- Every field base change of `X` has connected space of points. -/
  connectedSpace_baseChange :
    ∀ (K : Type u) [Field K] [Algebra k K],
      ConnectedSpace (Points (baseChange (Spec.map (ofHom (algebraMap k K))) X))

namespace GeometricallyConnected

/-- A geometrically connected algebraic space remains connected after every field base change. -/
theorem spec (X : AlgebraicSpace (Spec (of k))) [GeometricallyConnected X]
    (K : Type u) [Field K] [Algebra k K] :
    ConnectedSpace (Points (baseChange (Spec.map (ofHom (algebraMap k K))) X)) :=
  GeometricallyConnected.connectedSpace_baseChange K

/-- Geometric connectedness is equivalent to connectedness of points after every field
base change. -/
theorem iff (X : AlgebraicSpace (Spec (of k))) :
    GeometricallyConnected X ↔
      ∀ (K : Type u) [Field K] [Algebra k K],
        ConnectedSpace (Points (baseChange (Spec.map (ofHom (algebraMap k K))) X)) :=
  ⟨fun h ↦ h.connectedSpace_baseChange, fun h ↦ ⟨h⟩⟩

end GeometricallyConnected

/-- An algebraic space over a field `k` is geometrically irreducible if every base change
along a field extension `K/k` has irreducible space of points. -/
@[mk_iff]
class GeometricallyIrreducible (X : AlgebraicSpace (Spec (of k))) : Prop where
  /-- Every field base change of `X` has irreducible space of points. -/
  irreducibleSpace_baseChange :
    ∀ (K : Type u) [Field K] [Algebra k K],
      IrreducibleSpace (Points (baseChange (Spec.map (ofHom (algebraMap k K))) X))

namespace GeometricallyIrreducible

/-- A geometrically irreducible algebraic space remains irreducible after every field
base change. -/
theorem spec (X : AlgebraicSpace (Spec (of k))) [GeometricallyIrreducible X]
    (K : Type u) [Field K] [Algebra k K] :
    IrreducibleSpace (Points (baseChange (Spec.map (ofHom (algebraMap k K))) X)) :=
  GeometricallyIrreducible.irreducibleSpace_baseChange K

/-- Geometric irreducibility is equivalent to irreducibility of points after every field
base change. -/
theorem iff (X : AlgebraicSpace (Spec (of k))) :
    GeometricallyIrreducible X ↔
      ∀ (K : Type u) [Field K] [Algebra k K],
        IrreducibleSpace (Points (baseChange (Spec.map (ofHom (algebraMap k K))) X)) :=
  ⟨fun h ↦ h.irreducibleSpace_baseChange, fun h ↦ ⟨h⟩⟩

end GeometricallyIrreducible

/-- An algebraic space over a field `k` is geometrically integral if every base change
along a field extension `K/k` is decent, reduced, and has irreducible space of points. -/
@[mk_iff]
class GeometricallyIntegral (X : AlgebraicSpace (Spec (of k))) : Prop where
  /-- Every field base change of `X` is decent. -/
  isDecent_baseChange :
    ∀ (K : Type u) [Field K] [Algebra k K],
      IsDecent (baseChange (Spec.map (ofHom (algebraMap k K))) X)
  /-- Every field base change of `X` is reduced. -/
  isReduced_baseChange :
    ∀ (K : Type u) [Field K] [Algebra k K],
      IsReduced (baseChange (Spec.map (ofHom (algebraMap k K))) X)
  /-- Every field base change of `X` has irreducible space of points. -/
  irreducibleSpace_baseChange :
    ∀ (K : Type u) [Field K] [Algebra k K],
      IrreducibleSpace (Points (baseChange (Spec.map (ofHom (algebraMap k K))) X))

namespace GeometricallyIntegral

/-- A geometrically integral algebraic space remains decent, reduced, and irreducible after
every field base change. -/
theorem spec (X : AlgebraicSpace (Spec (of k))) [GeometricallyIntegral X]
    (K : Type u) [Field K] [Algebra k K] :
    IsDecent (baseChange (Spec.map (ofHom (algebraMap k K))) X) ∧
      IsReduced (baseChange (Spec.map (ofHom (algebraMap k K))) X) ∧
      IrreducibleSpace (Points (baseChange (Spec.map (ofHom (algebraMap k K))) X)) :=
  ⟨GeometricallyIntegral.isDecent_baseChange K,
    GeometricallyIntegral.isReduced_baseChange K,
    GeometricallyIntegral.irreducibleSpace_baseChange K⟩

/-- Geometric integrality is equivalent to decency, reducedness, and irreducibility of points
after every field base change. -/
theorem iff (X : AlgebraicSpace (Spec (of k))) :
    GeometricallyIntegral X ↔
      (∀ (K : Type u) [Field K] [Algebra k K],
          IsDecent (baseChange (Spec.map (ofHom (algebraMap k K))) X)) ∧
        (∀ (K : Type u) [Field K] [Algebra k K],
          IsReduced (baseChange (Spec.map (ofHom (algebraMap k K))) X)) ∧
        ∀ (K : Type u) [Field K] [Algebra k K],
          IrreducibleSpace (Points (baseChange (Spec.map (ofHom (algebraMap k K))) X)) :=
  ⟨fun h ↦ ⟨h.isDecent_baseChange, h.isReduced_baseChange,
      h.irreducibleSpace_baseChange⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

end GeometricallyIntegral

private theorem irreducibleSpace_baseChange_ofOver_id
    (K : Type u) [Field K] [Algebra k K] :
    IrreducibleSpace (Points (baseChange (Spec.map (ofHom (algebraMap k K)))
      (ofOver (Over.mk (𝟙 (Spec (of k))))))) := by
  let g := Spec.map (ofHom (algebraMap k K))
  let U : Over (Spec (of K)) := (Over.pullback g).obj (Over.mk (𝟙 (Spec (of k))))
  let e : (baseChange g (ofOver (Over.mk (𝟙 (Spec (of k)))))).functorOfPoints ≅
      yoneda.obj U := baseChangePresheafYonedaIso g (Over.mk (𝟙 (Spec (of k))))
  haveI : IrreducibleSpace U.left :=
    (Scheme.Hom.homeomorph (Limits.pullback.snd (𝟙 (Spec (of k))) g)).irreducibleSpace_iff.mpr
      inferInstance
  haveI : IrreducibleSpace (Points (ofOver U)) :=
    (ofOver.pointsHomeomorph U).irreducibleSpace_iff.mp inferInstance
  let f : ofOver U ⟶ baseChange g (ofOver (Over.mk (𝟙 (Spec (of k))))) := e.inv
  let h : baseChange g (ofOver (Over.mk (𝟙 (Spec (of k))))) ⟶ ofOver U := e.hom
  have hs : Function.Surjective (Points.map f) := by
    intro x
    refine ⟨Points.map h x, ?_⟩
    rw [← Points.map_comp]
    have he : h ≫ f = 𝟙 _ := e.hom_inv_id
    rw [he, Points.map_id]
  exact hs.irreducibleSpace (Points.continuous_map f)

/-- The algebraic space `Spec k` over itself is geometrically reduced. -/
instance instGeometricallyReduced_ofOver_id :
    GeometricallyReduced (ofOver (Over.mk (𝟙 (Spec (of k))))) := by
  constructor
  intro K _ _
  let g := Spec.map (ofHom (algebraMap k K))
  let U : Over (Spec (of K)) := (Over.pullback g).obj (Over.mk (𝟙 (Spec (of k))))
  let e : (baseChange g (ofOver (Over.mk (𝟙 (Spec (of k)))))).functorOfPoints ≅
      yoneda.obj U := baseChangePresheafYonedaIso g (Over.mk (𝟙 (Spec (of k))))
  haveI : AlgebraicGeometry.IsReduced U.left :=
    ObjectProperty.prop_of_iso (P := fun Y : Scheme ↦ AlgebraicGeometry.IsReduced Y)
      (asIso (Limits.pullback.snd (𝟙 (Spec (of k))) g)).symm inferInstance
  have he : (MorphismProperty.over (@Etale)).presheaf e.inv := by
    refine ⟨Functor.relativelyRepresentable.of_isIso yoneda _, ?_⟩
    intro a b g fst snd h
    have : IsIso (yoneda.map snd) := h.isIso_snd_of_isIso
    have : IsIso snd := isIso_of_reflects_iso snd yoneda
    have : IsIso snd.left := inferInstanceAs (IsIso ((Over.forget _).map snd))
    change Etale snd.left
    infer_instance
  constructor
  exact ⟨U, e.inv, he, inferInstance, inferInstance⟩

/-- The algebraic space `Spec k` over itself is geometrically connected. -/
instance instGeometricallyConnected_ofOver_id :
    GeometricallyConnected (ofOver (Over.mk (𝟙 (Spec (of k))))) where
  connectedSpace_baseChange K _ _ := by
    letI := irreducibleSpace_baseChange_ofOver_id (k := k) K
    infer_instance

/-- The algebraic space `Spec k` over itself is geometrically irreducible. -/
instance instGeometricallyIrreducible_ofOver_id :
    GeometricallyIrreducible (ofOver (Over.mk (𝟙 (Spec (of k))))) where
  irreducibleSpace_baseChange K _ _ := irreducibleSpace_baseChange_ofOver_id K

/-- Transport a compact atlas across an isomorphism of functors of points. -/
private theorem isQuasiCompact_of_presheaf_iso {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (e : X.functorOfPoints ≅ Y.functorOfPoints) [IsQuasiCompact X] :
    IsQuasiCompact Y := by
  obtain ⟨U, p, hp, hsurj, hcompact⟩ :=
    IsQuasiCompact.exists_compact_etaleCover (X := X)
  letI := hsurj
  exact ⟨U, p ≫ e.hom,
    MorphismProperty.RespectsIso.postcomp _ e.hom p hp, inferInstance, hcompact⟩

/-- A pullback of an isomorphism has the same compact atlases as the test space. -/
private theorem quasiCompact_of_presheaf_iso {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (e : X.functorOfPoints ≅ Y.functorOfPoints) :
    QuasiCompact (show X ⟶ Y from e.hom) := by
  let f : X ⟶ Y := e.hom
  haveI : IsIso f := ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
  constructor
  intro Z P g pZ pX _ h
  haveI : IsIso pZ := h.isIso_fst_of_isIso
  let i : Z ≅ P := (asIso pZ).symm
  let e' : Z.functorOfPoints ≅ P.functorOfPoints :=
    ⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩
  exact isQuasiCompact_of_presheaf_iso e'

/-- An algebraic space represented by a field spectrum has its unique point represented
by the representing isomorphism itself. -/
private theorem isDecent_of_field_presheaf_iso {S : Scheme.{u}} {K : Type u} [Field K]
    (σ : Spec (of K) ⟶ S) {X : AlgebraicSpace S}
    (e : yoneda.obj (Over.mk σ) ≅ X.functorOfPoints) : IsDecent X := by
  let f : ofOver (Over.mk σ) ⟶ X := e.hom
  let h : X ⟶ ofOver (Over.mk σ) := e.inv
  haveI : IsIso f := ⟨⟨h, e.hom_inv_id, e.inv_hom_id⟩⟩
  constructor
  intro x
  induction x using Quotient.inductionOn with
  | h q =>
    let p := FieldValuedPoint.of K σ f
    refine ⟨p, ?_, ?_, ?_⟩
    · change QuasiCompact f
      exact quasiCompact_of_presheaf_iso (X := ofOver (Over.mk σ)) (Y := X) e
    · change Mono f
      infer_instance
    · let t : yoneda.obj q.overObj ⟶ yoneda.obj (Over.mk σ) :=
        (q.hom : yoneda.obj q.overObj ⟶ X.functorOfPoints) ≫ e.inv
      let a : q.overObj ⟶ Over.mk σ := yonedaEquiv t
      have ha : yoneda.map a = t := by
        apply yonedaEquiv.injective
        exact yonedaEquiv_yoneda_map a
      have hf : ofOverHomMk a.left (Over.w a) ≫ p.hom = q.hom := by
        have hm : ofOverHomMk a.left (Over.w a) = yoneda.map a := by
          change yoneda.map (Over.homMk a.left (Over.w a)) = yoneda.map a
          apply congrArg yoneda.map
          exact Over.OverMorphism.ext rfl
        change (ofOverHomMk a.left (Over.w a) :
          yoneda.obj q.overObj ⟶ yoneda.obj (Over.mk σ)) ≫ e.hom =
            (q.hom : yoneda.obj q.overObj ⟶ X.functorOfPoints)
        erw [hm, ha]
        dsimp only [t]
        erw [Category.assoc, e.inv_hom_id, Category.comp_id]
      exact Quotient.sound ⟨⟨q, ⟨a.left, Over.w a, hf⟩,
        FieldValuedPoint.Factorization.refl q⟩⟩

/-- The algebraic space `Spec k` over itself is geometrically integral. -/
instance instGeometricallyIntegral_ofOver_id :
    GeometricallyIntegral (ofOver (Over.mk (𝟙 (Spec (of k))))) := by
  refine ⟨?_, GeometricallyReduced.isReduced_baseChange,
    GeometricallyIrreducible.irreducibleSpace_baseChange⟩
  intro K _ _
  let g := Spec.map (ofHom (algebraMap k K))
  let U : Over (Spec (of K)) := (Over.pullback g).obj (Over.mk (𝟙 (Spec (of k))))
  let e : (baseChange g (ofOver (Over.mk (𝟙 (Spec (of k)))))).functorOfPoints ≅
      yoneda.obj U := baseChangePresheafYonedaIso g (Over.mk (𝟙 (Spec (of k))))
  let i0 : Limits.pullback (𝟙 (Spec (of k))) g ≅ Spec (of K) :=
    asIso (Limits.pullback.snd (𝟙 (Spec (of k))) g)
  let i : U ≅ Over.mk (𝟙 (Spec (of K))) := Over.isoMk i0
  exact isDecent_of_field_presheaf_iso (𝟙 (Spec (of K))) (e ≪≫ yoneda.mapIso i).symm

variable {X : AlgebraicSpace (Spec (of k))}

/-- A geometrically integral algebraic space over a field is geometrically reduced. -/
instance (priority := low) instGeometricallyReduced_of_geometricallyIntegral
    [GeometricallyIntegral X] : GeometricallyReduced X :=
  ⟨GeometricallyIntegral.isReduced_baseChange⟩

/-- A geometrically integral algebraic space over a field is geometrically irreducible. -/
instance (priority := low) instGeometricallyIrreducible_of_geometricallyIntegral
    [GeometricallyIntegral X] : GeometricallyIrreducible X :=
  ⟨GeometricallyIntegral.irreducibleSpace_baseChange⟩

/-- A geometrically irreducible algebraic space over a field is geometrically connected. -/
instance (priority := low) instGeometricallyConnected_of_geometricallyIrreducible
    [GeometricallyIrreducible X] : GeometricallyConnected X where
  connectedSpace_baseChange K _ _ := by
    letI := GeometricallyIrreducible.spec X K
    infer_instance

namespace GeometricallyIntegral

/-- A decent geometrically reduced and geometrically irreducible algebraic space is
geometrically integral. -/
instance of_geometricallyReduced_of_geometricallyIrreducible
    [IsDecent X] [GeometricallyReduced X] [GeometricallyIrreducible X] :
    GeometricallyIntegral X :=
  sorry

/-- For a decent algebraic space over a field, geometric integrality is equivalent
to geometric reducedness together with geometric irreducibility. -/
theorem iff_geometricallyReduced_and_geometricallyIrreducible [IsDecent X] :
    GeometricallyIntegral X ↔ GeometricallyReduced X ∧ GeometricallyIrreducible X := by
  constructor
  · intro h
    letI := h
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨hred, hirr⟩
    letI := hred
    letI := hirr
    infer_instance

end GeometricallyIntegral

end AlgebraicGeometry.AlgebraicSpace
