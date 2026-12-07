module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.RingTheory.Adjoin.FGBaseChange
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Group.Idempotent.Map
public import ReasLib.Algebra.Category.CommAlgCat.FilteredColimit
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Connected.FiniteSeparable
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Connected.IsSepClosed
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.ConnectedComponents
public import ReasLib.Topology.ConnectedComponents.Maps

/-!
# Closure of Affine Geometric Connectedness

This leaf owns closure of mathlib's canonical `GeometricallyConnected`
predicate for affine algebras over a field.  It is deliberately parallel to
the irreducible leaf while keeping the two distinct obstruction arguments out
of the public API.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits CommRingCat
open scoped TensorProduct

universe u v

namespace AlgebraicGeometry.SchemeOverField

namespace GeometricallyConnected

section

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

/-- Geometric connectedness descends along an injective morphism of affine algebras over a
field. -/
@[stacks 037V "injective affine descent"]
theorem of_injective
    {B : Type u} [CommRing B] [Algebra k B]
    (f : B →ₐ[k] A) (hf : Function.Injective f)
    (hA : GeometricallyConnected (Spec.map (ofHom (algebraMap k A)))) :
    GeometricallyConnected (Spec.map (ofHom (algebraMap k B))) := by
  apply iff_connectedSpace_primeSpectrum_baseChange.mpr
  intro K _ _
  let g : B ⊗[k] K →ₐ[k] A ⊗[k] K :=
    Algebra.TensorProduct.map f (AlgHom.id k K)
  have hg : Function.Injective g := by
    change Function.Injective (f.toLinearMap.rTensor K)
    exact Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hf
  haveI : ConnectedSpace (PrimeSpectrum (A ⊗[k] K)) :=
    iff_connectedSpace_primeSpectrum_baseChange.mp hA K
  have hd : DenseRange (PrimeSpectrum.comap g.toRingHom) :=
    (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr (by
      rw [(RingHom.injective_iff_ker_eq_bot g.toRingHom).mp hg]
      exact bot_le)
  haveI := hd.preconnectedSpace (PrimeSpectrum.continuous_comap g.toRingHom)
  haveI : Nonempty (PrimeSpectrum (B ⊗[k] K)) :=
    Nonempty.map (PrimeSpectrum.comap g.toRingHom) inferInstance
  exact ⟨inferInstance⟩

/-- Lemma 10.48.5 (1) (Tag 037V): every subalgebra of a geometrically connected affine
algebra over a field is geometrically connected. -/
@[stacks 037V]
theorem of_subalgebra
    (S : Subalgebra k A)
    (hA : GeometricallyConnected (Spec.map (ofHom (algebraMap k A)))) :
    GeometricallyConnected (Spec.map (ofHom (algebraMap k S))) := by
  apply of_injective S.val
  intro x y hxy
  exact Subtype.ext hxy
  exact hA

/-- A subalgebra of a geometrically connected affine algebra inherits the canonical
geometric-connectedness instance. -/
@[stacks 037V "subalgebra instance"]
instance instSubalgebra
    (S : Subalgebra k A)
    [GeometricallyConnected (Spec.map (ofHom (algebraMap k A)))] :
    GeometricallyConnected (Spec.map (ofHom (algebraMap k S))) :=
  of_subalgebra S inferInstance

/-- Lemma 10.48.5 (2) (Tag 037V): geometric connectedness of every finitely generated
subalgebra implies geometric connectedness of the ambient affine algebra. -/
@[stacks 037V]
theorem of_forall_fg
    (h : ∀ S : Subalgebra k A, S.FG →
      GeometricallyConnected (Spec.map (ofHom (algebraMap k S)))) :
    GeometricallyConnected (Spec.map (ofHom (algebraMap k A))) := sorry

end

section

variable {k : Type u} {I : Type v} [Field k]
variable [Category I] [IsFilteredOrEmpty I]

/-- Lemma 10.48.5 (3) (Tag 037V): a filtered-or-empty colimit of geometrically connected
affine algebras over a field is geometrically connected. -/
@[stacks 037V]
theorem of_filteredColimit
    (F : I ⥤ CommAlgCat.{u} k) [HasColimit F]
    (hF : ∀ i, GeometricallyConnected
      (Spec.map (ofHom (algebraMap k (F.obj i))))) :
    GeometricallyConnected
      (Spec.map (ofHom (algebraMap k (colimit F : CommAlgCat.{u} k)))) := sorry

end

end GeometricallyConnected

namespace GeometricallyConnected.Spectrum

section

variable {k S : Type u}
variable [Field k] [CommRing S] [Algebra k S]

/-- Lemma 10.48.4 (Tag 037U): over a separably closed field, geometric connectedness of an
affine algebra is equivalent to connectedness of its prime spectrum. -/
@[stacks 037U]
theorem iff_connectedSpace_of_isSepClosed [IsSepClosed k] :
    GeometricallyConnected (Spec.map (ofHom (algebraMap k S))) ↔
      ConnectedSpace (PrimeSpectrum S) := by
  exact AlgebraicGeometry.GeometricallyConnected.iff_connectedSpace_of_isSepClosed
    (Spec.map (ofHom (algebraMap k S)))

/-- Lemma 10.48.2 (Tag 037S): an affine algebra over a field is geometrically
connected exactly when its prime spectrum stays connected after every finite
separable field extension. -/
@[stacks 037S]
theorem iff_finiteSeparable :
    GeometricallyConnected (Spec.map (ofHom (algebraMap k S))) ↔
      ∀ (K : Type u) [Field K] [Algebra k K] [FiniteDimensional k K]
        [Algebra.IsSeparable k K],
        ConnectedSpace (PrimeSpectrum (S ⊗[k] K)) := by
  let f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (ofHom (algebraMap k S))
  have hf := AlgebraicGeometry.GeometricallyConnected.iff_finiteSeparable f
  constructor
  · intro h K _ _ _ _
    have hK := hf.mp h K
    exact (pullbackSpecIso k S K).hom.homeomorph.connectedSpace_iff.mp hK
  · intro h
    apply hf.mpr
    intro K _ _ _ _
    have hK := h K
    exact (pullbackSpecIso k S K).hom.homeomorph.connectedSpace_iff.mpr hK

end

end GeometricallyConnected.Spectrum

namespace GeometricallyConnected.TensorProduct

section

variable {k R S : Type u}
variable [Field k] [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- Lemma 10.48.6 (Tag 037W), idempotent clause: if `S` is geometrically connected over `k`,
the tensor-product inclusion induces a bijection on idempotent elements. -/
@[stacks 037W]
theorem idempotentMap_bijective
    (hS : GeometricallyConnected (Spec.map (ofHom (algebraMap k S)))) :
    Function.Bijective
      (((Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] S).toRingHom).idempotentMap) := sorry

/-- Lemma 10.48.6 (Tag 037W), connected-components clause: if `S` is geometrically connected
over `k`, the tensor-product projection induces a bijection on connected components. -/
@[stacks 037W]
theorem connectedComponentsMap_bijective
    (hS : GeometricallyConnected (Spec.map (ofHom (algebraMap k S)))) :
    Function.Bijective
      ((PrimeSpectrum.continuous_comap
        (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] S)).connectedComponentsMap :
        ConnectedComponents (PrimeSpectrum (R ⊗[k] S)) →
          ConnectedComponents (PrimeSpectrum R)) := by
  letI := hS
  let f := Spec.map (ofHom (algebraMap k R))
  let g := Spec.map (ofHom (algebraMap k S))
  let e := (pullbackSpecIso k R S).inv.homeomorph
  have he : Function.Bijective e.continuous.connectedComponentsMap := by
    refine ⟨?_, ?_⟩
    · intro x y h
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe y
      have h' := congrArg e.symm.continuous.connectedComponentsMap h
      simpa using h'
    · intro y
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe y
      exact ⟨ConnectedComponents.mk (e.symm y), by simp⟩
  have hb := (AlgebraicGeometry.GeometricallyConnected.pullbackFstConnectedComponentsMap_bijective
    f g).comp he
  have hmap :
      (PrimeSpectrum.continuous_comap
        (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] S)).connectedComponentsMap =
      (pullback.fst f g).continuous.connectedComponentsMap ∘
        e.continuous.connectedComponentsMap := by
    ext x
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
    simp only [Function.comp_apply, Continuous.connectedComponentsMap_mk]
    congr 1
    exact congrArg (fun h : Spec (CommRingCat.of (R ⊗[k] S)) ⟶
      Spec (CommRingCat.of R) => h x) (pullbackSpecIso_inv_fst k R S).symm
  rw [hmap]
  exact hb

/-- A geometrically connected tensor factor preserves connectedness of the prime spectrum of a
connected affine algebra. -/
@[stacks 037W "connected tensor-product consequence"]
theorem connectedSpace_of_connected
    (hR : ConnectedSpace (PrimeSpectrum R))
    (hS : GeometricallyConnected (Spec.map (ofHom (algebraMap k S)))) :
    ConnectedSpace (PrimeSpectrum (R ⊗[k] S)) := by
  letI := hR
  have hb := connectedComponentsMap_bijective (R := R) hS
  haveI : Subsingleton (ConnectedComponents (PrimeSpectrum (R ⊗[k] S))) :=
    hb.injective.subsingleton
  haveI : Nonempty (ConnectedComponents (PrimeSpectrum (R ⊗[k] S))) :=
    hb.surjective.nonempty
  haveI : Nonempty (PrimeSpectrum (R ⊗[k] S)) :=
    ConnectedComponents.nonempty_iff_nonempty.mp inferInstance
  haveI : PreconnectedSpace (PrimeSpectrum (R ⊗[k] S)) := by
    rw [preconnectedSpace_iff_connectedComponent]
    intro x
    apply Set.eq_univ_of_forall
    intro y
    have hxy : ConnectedComponents.mk y = ConnectedComponents.mk x := Subsingleton.elim _ _
    have heq := ConnectedComponents.coe_eq_coe.mp hxy
    rw [← heq]
    exact mem_connectedComponent
  exact ⟨inferInstance⟩

/-- Lemma 10.48.1 (Tag 037R): over a separably closed field, the tensor product
of two affine algebras with connected prime spectra has connected prime spectrum. -/
@[stacks 037R]
theorem connectedSpace_of_isSepClosed [IsSepClosed k]
    (hR : ConnectedSpace (PrimeSpectrum R))
    (hS : ConnectedSpace (PrimeSpectrum S)) :
    ConnectedSpace (PrimeSpectrum (R ⊗[k] S)) := by
  apply connectedSpace_of_connected hR
  exact (AlgebraicGeometry.GeometricallyConnected.iff_connectedSpace_of_isSepClosed
    (Spec.map (ofHom (algebraMap k S)))).mpr hS

end

end GeometricallyConnected.TensorProduct

end AlgebraicGeometry.SchemeOverField
