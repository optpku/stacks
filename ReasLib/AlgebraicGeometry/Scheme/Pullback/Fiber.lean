module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField.Extension
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure

/-!
# Pair-fibres of scheme pullbacks

The pair-fibre of a `Triplet` is the set of points of `X ×_S Y` lying over a
fixed compatible pair, together with its identification with the spectrum of
the tensor product of residue fields.
-/

@[expose] public section

open CategoryTheory Limits
open AlgebraicGeometry.Scheme.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Pullback

variable {X Y S : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S}

/-- A flat preimmersion induces isomorphisms on ordinary local rings. -/
theorem stalkMap_isIso_of_flat_preimmersion {Z W : Scheme.{u}}
    (q : Z ⟶ W) [Flat q] [IsPreimmersion q] (z : Z) : IsIso (q.stalkMap z) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨?_, q.stalkMap_surjective z⟩
  algebraize [(q.stalkMap z).hom]
  have : Module.FaithfullyFlat (W.presheaf.stalk (q z)) (Z.presheaf.stalk z) :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (Flat.stalkMap q z) (q.toLRSHom.prop z)
  exact ‹RingHom.FaithfullyFlat _›.injective

/-- A locally quasi-finite scheme over a one-point scheme has discrete topology.
No noetherian or reduced hypothesis on the base is needed. -/
theorem discreteTopology_of_locallyQuasiFinite_subsingleton {Z W : Scheme.{u}}
    (q : Z ⟶ W) [LocallyQuasiFinite q] [Subsingleton W] (w : W) :
    DiscreteTopology Z := by
  have he : q ⁻¹' ({w} : Set W) = Set.univ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  exact ((q.fiberHomeo w).trans
    ((Homeomorph.setCongr he).trans (Homeomorph.Set.univ Z))).discreteTopology

/-- A canonical stalk spectrum is an open branch whenever it factors through a
flat preimmersion into a discrete scheme. The stalk comparison follows from
flatness and surjectivity on stalks, rather than from a bijection of points. -/
theorem localBranch_isOpenImmersion {Z W : Scheme.{u}} (w : W)
    (q : Z ⟶ W) [Flat q] [IsPreimmersion q] [DiscreteTopology Z]
    [Subsingleton (Spec (W.presheaf.stalk w))]
    (j : Spec (W.presheaf.stalk w) ⟶ Z) (hj : j ≫ q = W.fromSpecStalk w) :
    IsOpenImmersion j := by
  apply IsOpenImmersion.iff_isIso_stalkMap.mpr
  refine ⟨Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    j.continuous (fun a b _ ↦ Subsingleton.elim a b)
    (fun _ _ ↦ isOpen_discrete _), ?_⟩
  intro z
  letI := stalkMap_isIso_of_flat_preimmersion q (j z)
  haveI : IsIso ((j ≫ q).stalkMap z) := by
    rw [hj]
    exact Scheme.PointClosure.fromSpecStalk_stalkMap_isIso w z
  rw [Scheme.Hom.stalkMap_comp] at this
  exact (isIso_comp_left_iff (q.stalkMap (j z)) (j.stalkMap z)).mp this

namespace Triplet

/-- The pair-fibre of a pullback triplet `T`, consisting of those points of
`X ×_S Y` that project to `T.x` and `T.y`. -/
def fiber (T : Triplet f g) : Set (pullback f g : Scheme) :=
  {w | pullback.fst f g w = T.x ∧ pullback.snd f g w = T.y}

/-- A point of the scheme pullback lies in the pair-fibre of `T` if and only if
its two projections are `T.x` and `T.y`. -/
theorem mem_fiber_iff (T : Triplet f g) (w : (pullback f g : Scheme)) :
    w ∈ T.fiber ↔ pullback.fst f g w = T.x ∧ pullback.snd f g w = T.y :=
  Iff.rfl

/-- The canonical map from `Spec T.tensor` lands in the pair-fibre of `T`. -/
theorem specTensorTo_mem_fiber (T : Triplet f g) (p : Spec T.tensor) :
    T.SpecTensorTo p ∈ T.fiber :=
  ⟨T.fst_SpecTensorTo_apply p, T.snd_SpecTensorTo_apply p⟩

/-- The concrete map from the pair-fibre of `T` to `Spec T.tensor`. -/
noncomputable def fiberToSpec (T : Triplet f g) : T.fiber → Spec T.tensor :=
  fun w =>
    Spec.map (tensorCongr (Triplet.ext w.2.1 w.2.2)).inv (SpecOfPoint w.1)

/-- The concrete map from `Spec T.tensor` to the pair-fibre of `T`. -/
noncomputable def specToFiber (T : Triplet f g) : Spec T.tensor → T.fiber :=
  fun p =>
    ⟨T.SpecTensorTo p, ⟨T.fst_SpecTensorTo_apply p, T.snd_SpecTensorTo_apply p⟩⟩

/-- The canonical tensor-point map into the pair-fibre. This is an explicit
formula alias for `specToFiber`, exposed for branch constructions. -/
def fiberPointOfTensor (T : Triplet f g) : Spec T.tensor → T.fiber :=
  T.specToFiber

@[simp]
theorem fiberPointOfTensor_eq (T : Triplet f g) :
    T.fiberPointOfTensor = T.specToFiber :=
  rfl

/-- The map `specToFiber` is a left inverse of `fiberToSpec`. -/
theorem specToFiber_leftInverse (T : Triplet f g) :
    Function.LeftInverse T.specToFiber T.fiberToSpec := by
  intro w
  apply Subtype.ext
  change T.SpecTensorTo
    (Spec.map (tensorCongr (Triplet.ext w.2.1 w.2.2)).inv (SpecOfPoint w.1)) = w.1
  rw [tensorCongr_inv, ← Scheme.Hom.comp_apply, tensorCongr_SpecTensorTo]
  exact SpecTensorTo_SpecOfPoint w.1

/-- The map `specToFiber` is a right inverse of `fiberToSpec`. -/
theorem specToFiber_rightInverse (T : Triplet f g) :
    Function.RightInverse T.specToFiber T.fiberToSpec := by
  intro p
  obtain ⟨e, he⟩ := carrierEquiv_eq_iff.mp (carrierEquiv.apply_symm_apply ⟨T, p⟩)
  exact he

/-- The canonical identification of the pair-fibre of `T` with `Spec T.tensor`. -/
noncomputable def fiberEquiv (T : Triplet f g) : T.fiber ≃ Spec T.tensor where
  toFun := T.fiberToSpec
  invFun := T.specToFiber
  left_inv := T.specToFiber_leftInverse
  right_inv := T.specToFiber_rightInverse

/-- The inverse of `fiberEquiv` is the underlying point of `SpecTensorTo`. -/
theorem fiberEquiv_symm_apply (T : Triplet f g) (p : Spec T.tensor) :
    (T.fiberEquiv.symm p).1 = T.SpecTensorTo p :=
  rfl

/-- The image of `SpecTensorTo` is exactly the pair-fibre of `T`. -/
theorem range_specTensorTo (T : Triplet f g) :
    Set.range T.SpecTensorTo = T.fiber := by
  ext w
  constructor
  · rintro ⟨p, rfl⟩
    exact T.specTensorTo_mem_fiber p
  · intro hw
    exact ⟨T.fiberToSpec ⟨w, hw⟩,
      congrArg Subtype.val (T.specToFiber_leftInverse ⟨w, hw⟩)⟩

/-- The pair-fibre is finite if the residue-field extension along the first
leg is finite. -/
theorem finite_fiber_of_finiteAt_fst (T : Triplet f g)
    (hfin : ResidueField.finiteAt f T.x) : T.fiber.Finite := by
  have hf : (f.residueFieldMap T.x).hom.Finite := hfin
  have hf' : ((S.residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x).hom.Finite := by
    rcases T with ⟨x, y, s, hx, hy⟩
    dsimp only at *
    subst s
    simpa using hf
  haveI : IsFinite (Spec.map ((S.residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x)) :=
    (IsFinite.SpecMap_iff _).mpr hf'
  haveI : IsFinite (Spec.map T.tensorInr) :=
    MorphismProperty.of_isPullback T.isPullback_SpecMap_tensor inferInstance
  haveI : IsLocallyArtinian (Spec T.tensor) :=
    IsLocallyArtinian.of_locallyQuasiFinite (Spec.map T.tensorInr)
  haveI : Finite (Spec T.tensor) := finite_of_compact_of_discrete
  rw [← T.range_specTensorTo]
  exact Set.finite_range T.SpecTensorTo

/-- The pair-fibre is finite if the residue-field extension along the second
leg is finite. -/
theorem finite_fiber_of_finiteAt_snd (T : Triplet f g)
    (hfin : ResidueField.finiteAt g T.y) : T.fiber.Finite := by
  have hg : (g.residueFieldMap T.y).hom.Finite := hfin
  have hg' : ((S.residueFieldCongr T.hy).inv ≫ g.residueFieldMap T.y).hom.Finite := by
    rcases T with ⟨x, y, s, hx, hy⟩
    dsimp only at *
    cases hy
    simpa using hg
  haveI : IsFinite (Spec.map ((S.residueFieldCongr T.hy).inv ≫ g.residueFieldMap T.y)) :=
    (IsFinite.SpecMap_iff _).mpr hg'
  haveI : IsFinite (Spec.map T.tensorInl) :=
    MorphismProperty.of_isPullback T.isPullback_SpecMap_tensor.flip inferInstance
  haveI : IsLocallyArtinian (Spec T.tensor) :=
    IsLocallyArtinian.of_locallyQuasiFinite (Spec.map T.tensorInl)
  haveI : Finite (Spec T.tensor) := finite_of_compact_of_discrete
  rw [← T.range_specTensorTo]
  exact Set.finite_range T.SpecTensorTo

/-- The pair-fibre is finite if either residue-field extension is finite. -/
theorem finite_fiber_of_finiteAt (T : Triplet f g)
    (hfin : ResidueField.finiteAt f T.x ∨ ResidueField.finiteAt g T.y) :
    T.fiber.Finite := by
  exact hfin.elim T.finite_fiber_of_finiteAt_fst T.finite_fiber_of_finiteAt_snd

/-- The pair-fibre is finite if the second leg is quasi-finite at `T.y`. -/
theorem finite_fiber_of_quasiFiniteAt (T : Triplet f g)
    (hg : g.QuasiFiniteAt T.y) : T.fiber.Finite := by
  have hres : (Y.residue T.y).hom.Finite :=
    RingHom.Finite.of_surjective _ IsLocalRing.residue_surjective
  have hκ : (g.residueFieldMap T.y).hom.QuasiFinite := by
    apply RingHom.QuasiFinite.of_comp (g := (S.residue (g T.y)).hom)
    rw [← CommRingCat.hom_comp, residue_residueFieldMap, CommRingCat.hom_comp]
    exact (RingHom.QuasiFinite.of_finite hres).comp hg
  letI : Algebra.QuasiFinite (S.residueField (g T.y)) (Y.residueField T.y) := hκ
  exact T.finite_fiber_of_finiteAt_snd Module.Finite.of_quasiFinite

end Triplet

end AlgebraicGeometry.Scheme.Pullback
