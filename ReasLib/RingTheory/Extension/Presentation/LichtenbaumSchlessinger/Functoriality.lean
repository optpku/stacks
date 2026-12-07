module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.CategoryTheory.CommSq
public import ReasLib.RingTheory.CotangentComplex.Functoriality
public import ReasLib.RingTheory.Extension.Presentation.LichtenbaumSchlessinger
public import ReasLib.RingTheory.CotangentComplex.NaiveComparison.Explicit

/-!
# Functoriality of Lichtenbaum–Schlessinger complexes

A commutative square of algebras together with a factorization hom of polynomial
presentations, with a compatible map of relation indices, induces a cochain map
of Lichtenbaum–Schlessinger complexes after extension of scalars along `B → B'`.
-/

@[expose] public section

open CategoryTheory
open HomologicalComplex
open Algebra.Presentation
open scoped TensorProduct ChangeOfRings

noncomputable section

universe u

namespace Algebra.Presentation.LichtenbaumSchlessinger

variable {A B A' B' ι ι' σ τ : Type u}
variable [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
variable [Algebra A B] [Algebra A' B'] [Algebra A A'] [Algebra B B'] [Algebra A B']
variable [IsScalarTower A A' B'] [IsScalarTower A B B']

section RelationMaps

omit [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B']

/-- Coefficientwise application of a factorization hom, followed by the given map
of relation indices, as a map `F →+ F'`. -/
def mapFree (P : Presentation A B ι σ) (P' : Presentation A' B' ι' τ)
    (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ) : free P →+ free P' :=
  (Finsupp.mapDomain.addMonoidHom ρ).comp
    (Finsupp.mapRange.addMonoidHom f.toRingHom.toAddMonoidHom)

/-- `mapFree` sends a basis vector `single t p` to `single (ρ t) (f.toRingHom p)`. -/
theorem mapFree_single (P : Presentation A B ι σ) (P' : Presentation A' B' ι' τ)
    (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ) (t : σ) (p : P.Ring) :
    mapFree P P' f ρ (Finsupp.single t p) =
      Finsupp.single (ρ t) (f.toRingHom p) := by
  simp [mapFree] <;> rfl

/-- The identity map of a presentation acts identically on its free module. -/
theorem mapFree_refl (P : Presentation A B ι σ) :
    mapFree P P (.id P.toExtension) _root_.id = AddMonoidHom.id (free P) := by
  ext index coefficient
  simp [mapFree] <;> rfl

variable {A'' B'' ι'' υ : Type u} [CommRing A''] [CommRing B'']
  [Algebra A'' B''] [Algebra A' A''] [Algebra B' B'']
  [Algebra A A''] [Algebra B B'']
  [IsScalarTower A A' A''] [IsScalarTower B B' B''] in
/-- Free-module comparisons compose along the composite relation-index map. -/
theorem mapFree_comp (P : Presentation A B ι σ) (P' : Presentation A' B' ι' τ)
    (P'' : Presentation A'' B'' ι'' υ)
    (f : P.toExtension.Hom P'.toExtension) (g : P'.toExtension.Hom P''.toExtension)
    (ρ : σ → τ) (ρ' : τ → υ) :
    mapFree P P'' (g.comp f) (ρ' ∘ ρ) =
      (mapFree P' P'' g ρ').comp (mapFree P P' f ρ) := by
  ext index coefficient
  simp [mapFree] <;> rfl

/-- `mapFree` is semilinear on basis vectors with respect to the factorization hom. -/
theorem mapFree_smul_single (P : Presentation A B ι σ)
    (P' : Presentation A' B' ι' τ) (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ)
    (r : P.Ring) (t : σ) :
    mapFree P P' f ρ (r • Finsupp.single t (1 : P.Ring)) =
      Finsupp.single (ρ t) (f.toRingHom r) := by
  simp [Finsupp.smul_single, mapFree_single]

set_option backward.isDefEq.respectTransparency false in
/-- The free-module comparison is semilinear over the presentation-ring map. -/
theorem mapFree_smul (P : Presentation A B ι σ) (P' : Presentation A' B' ι' τ)
    (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ)
    (r : P.Ring) (x : free P) :
    mapFree P P' f ρ (r • x) = (show P'.Ring from f.toRingHom r) • mapFree P P' f ρ x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [smul_add, hx, hy]
  | single i a => simp [Finsupp.smul_single, mapFree_single, map_mul]

set_option backward.isDefEq.respectTransparency false in
/-- If the original relations are sent to the specified target relations, then
`mapFree` preserves `Rel`. -/
theorem mapFree_mem_rel (P : Presentation A B ι σ) (P' : Presentation A' B' ι' τ)
    (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ)
    (h_rel : ∀ t, f.toRingHom (P.relation t) = P'.relation (ρ t))
    {x : free P} (hx : x ∈ rel P) : mapFree P P' f ρ x ∈ rel P' := by
  have h (y : free P) :
      Finsupp.linearCombination P'.Ring P'.relation (mapFree P P' f ρ y) =
        f.toRingHom (Finsupp.linearCombination P.Ring P.relation y) := by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y z hy hz => simp [hy, hz]
    | single i a => simp [mapFree_single, Finsupp.linearCombination_single, h_rel]
  change Finsupp.linearCombination P'.Ring P'.relation _ = 0
  rw [h]
  change Finsupp.linearCombination P.Ring P.relation x = 0 at hx
  rw [hx, map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- If the original relations are sent to the specified target relations, then
`mapFree` preserves trivial relations. -/
theorem mapFree_mem_trivialRel (P : Presentation A B ι σ)
    (P' : Presentation A' B' ι' τ) (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ)
    (h_rel : ∀ t, f.toRingHom (P.relation t) = P'.relation (ρ t))
    {x : free P} (hx : x ∈ trivialRel P) : mapFree P P' f ρ x ∈ trivialRel P' := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨⟨i, j⟩, rfl⟩ := hy
      have h : mapFree P P' f ρ (trivialRelGen P i j) =
          trivialRelGen P' (ρ i) (ρ j) := by
        simp [trivialRelGen, map_sub, mapFree_single, h_rel, Finsupp.smul_single]
      change mapFree P P' f ρ (trivialRelGen P i j) ∈ trivialRel P'
      rw [h]
      exact Submodule.subset_span ⟨(ρ i, ρ j), rfl⟩
  | zero => simpa using (trivialRel P').zero_mem
  | add x y _ _ hx hy => simpa using (trivialRel P').add_mem hx hy
  | smul a x _ hx =>
      rw [mapFree_smul]
      exact (trivialRel P').smul_mem _ hx

/-- The induced map on relation modules `Rel →+ Rel'`. -/
def mapRel (P : Presentation A B ι σ) (P' : Presentation A' B' ι' τ)
    (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ)
    (h_rel : ∀ t, f.toRingHom (P.relation t) = P'.relation (ρ t)) :
    rel P →+ rel P' where
  toFun x := ⟨mapFree P P' f ρ (x : free P), mapFree_mem_rel P P' f ρ h_rel x.property⟩
  map_zero' := by
    apply Subtype.ext
    exact map_zero (mapFree P P' f ρ)
  map_add' := by
    intro x y
    apply Subtype.ext
    exact map_add (mapFree P P' f ρ) (x : free P) (y : free P)

/-- Unfolding of `mapRel` on the underlying free modules. -/
theorem mapRel_apply (P : Presentation A B ι σ) (P' : Presentation A' B' ι' τ)
    (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ)
    (h_rel : ∀ t, f.toRingHom (P.relation t) = P'.relation (ρ t)) (x : rel P) :
    (mapRel P P' f ρ h_rel x : free P') = mapFree P P' f ρ (x : free P) := rfl

/-- `mapRel` sends the submodule of trivial relations into the corresponding
submodule for `P'`. -/
theorem mapRel_map_trivialRel (P : Presentation A B ι σ)
    (P' : Presentation A' B' ι' τ) (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ)
    (h_rel : ∀ t, f.toRingHom (P.relation t) = P'.relation (ρ t)) :
    ((trivialRel P).comap (rel P).subtype).toAddSubgroup ≤
      AddSubgroup.comap (mapRel P P' f ρ h_rel)
        ((trivialRel P').comap (rel P').subtype).toAddSubgroup := by
  intro x hx
  exact mapFree_mem_trivialRel P P' f ρ h_rel hx

/-- The induced map on `Rel / TrivRel`. -/
def mapRelModTrivial (P : Presentation A B ι σ) (P' : Presentation A' B' ι' τ)
    (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ)
    (h_rel : ∀ t, f.toRingHom (P.relation t) = P'.relation (ρ t)) :
    relModTrivial P →+ relModTrivial P' :=
  QuotientAddGroup.map
    ((trivialRel P).comap (rel P).subtype).toAddSubgroup
    ((trivialRel P').comap (rel P').subtype).toAddSubgroup
    (mapRel P P' f ρ h_rel) (mapRel_map_trivialRel P P' f ρ h_rel)

/-- `mapRelModTrivial` sends the class of a relation to the class of its image. -/
theorem mapRelModTrivial_mk (P : Presentation A B ι σ)
    (P' : Presentation A' B' ι' τ) (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ)
    (h_rel : ∀ t, f.toRingHom (P.relation t) = P'.relation (ρ t)) (x : rel P) :
    mapRelModTrivial P P' f ρ h_rel (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (mapRel P P' f ρ h_rel x) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The quotient comparison is semilinear over the presentation-ring map. -/
theorem mapRelModTrivial_smul (P : Presentation A B ι σ)
    (P' : Presentation A' B' ι' τ) (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ)
    (h_rel : ∀ t, f.toRingHom (P.relation t) = P'.relation (ρ t))
    (r : P.Ring) (x : relModTrivial P) :
    mapRelModTrivial P P' f ρ h_rel (r • x) =
      (show P'.Ring from f.toRingHom r) • mapRelModTrivial P P' f ρ h_rel x := by
  refine Submodule.Quotient.induction_on _ x ?_
  intro y
  change Submodule.Quotient.mk (mapRel P P' f ρ h_rel (r • y)) =
    Submodule.Quotient.mk (f.toRingHom r • mapRel P P' f ρ h_rel y)
  congr 1
  apply Subtype.ext
  exact mapFree_smul P P' f ρ r (y : free P)

end RelationMaps

set_option backward.isDefEq.respectTransparency false in
/-- Degree-`0` comparison on cotangent spaces, as a map of `B`-modules into the
restriction of scalars of `P'.toExtension.CotangentSpace`. -/
def mapCotangentSpaceRestrict (P : Presentation A B ι σ)
    (P' : Presentation A' B' ι' τ) (f : P.toExtension.Hom P'.toExtension) :
    ModuleCat.of B P.toExtension.CotangentSpace ⟶
      (ModuleCat.restrictScalars (algebraMap B B')).obj
        (ModuleCat.of B' P'.toExtension.CotangentSpace) :=
  -- Local instance justification (defeq pin): restrictScalars uses Module.compHom along algebraMap B B'.
  letI : Module B P'.toExtension.CotangentSpace :=
    Module.compHom _ (algebraMap B B')
  ModuleCat.ofHom
    { toFun := Algebra.Extension.CotangentSpace.map f
      map_add' := map_add (Algebra.Extension.CotangentSpace.map f)
      map_smul' := by
        intro b x
        change Algebra.Extension.CotangentSpace.map f (b • x) =
          algebraMap B B' b • Algebra.Extension.CotangentSpace.map f x
        rw [map_smul]
        generalize Algebra.Extension.CotangentSpace.map f x = y
        induction y using TensorProduct.induction_on with
        | zero => simp only [TensorProduct.smul_zero]
        | add y z hy hz => simp only [TensorProduct.smul_add, hy, hz]
        | tmul c y => simp only [TensorProduct.smul_tmul', Algebra.smul_def, Algebra.algebraMap_self_apply] }

/-- Degree-`0` cochain component: the scalar extension of `CotangentSpace.map`
along `algebraMap B B'`. -/
def mapCotangentSpace (P : Presentation A B ι σ) (P' : Presentation A' B' ι' τ)
    (f : P.toExtension.Hom P'.toExtension) :
    (ModuleCat.extendScalars (algebraMap B B')).obj
        (ModuleCat.of B P.toExtension.CotangentSpace) ⟶
      ModuleCat.of B' P'.toExtension.CotangentSpace :=
  ((ModuleCat.extendRestrictScalarsAdj (algebraMap B B')).homEquiv _ _).symm
    (mapCotangentSpaceRestrict P P' f)

/-- Unfolding of `mapCotangentSpace` through the extension-restriction adjunction. -/
theorem mapCotangentSpace_eq (P : Presentation A B ι σ)
    (P' : Presentation A' B' ι' τ) (f : P.toExtension.Hom P'.toExtension) :
    mapCotangentSpace P P' f =
      ((ModuleCat.extendRestrictScalarsAdj (algebraMap B B')).homEquiv _ _).symm
        (mapCotangentSpaceRestrict P P' f) := rfl

/-- On pure tensors, the degree-`0` comparison sends `s ⊗ₜ D p` to
`algebraMap B B' s ⊗ₜ D (f.toRingHom p)`. -/
theorem mapCotangentSpace_tmul (P : Presentation A B ι σ)
    (P' : Presentation A' B' ι' τ) (f : P.toExtension.Hom P'.toExtension)
    (s : B) (p : P.toExtension.Ring) :
    (mapCotangentSpace P P' f).hom
        ((1 : B') ⊗ₜ[B, algebraMap B B']
          (s ⊗ₜ[P.toExtension.Ring] KaehlerDifferential.D A P.toExtension.Ring p)) =
      algebraMap B B' s ⊗ₜ[P'.toExtension.Ring]
        KaehlerDifferential.D A' P'.toExtension.Ring (f.toRingHom p) := by
  change (1 : B') • Algebra.Extension.CotangentSpace.map f
    (s ⊗ₜ[P.toExtension.Ring] KaehlerDifferential.D A P.toExtension.Ring p) = _
  rw [one_smul, Algebra.Extension.CotangentSpace.map_tmul]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Degree-`-1` comparison on `F ⊗ B`, as a map of `B`-modules into the restriction
of scalars of `F' ⊗ B'`. -/
def mapFreeTensorRestrict (P : Presentation A B ι σ)
    (P' : Presentation A' B' ι' τ) (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ) :
    ModuleCat.of B (B ⊗[P.Ring] free P) ⟶
      (ModuleCat.restrictScalars (algebraMap B B')).obj
        (ModuleCat.of B' (B' ⊗[P'.Ring] free P')) :=
  -- Local instance justification (noncanonical choice): Algebra P.Ring B' is the chosen composite P.Ring → B → B'.
  letI := ((algebraMap B B').comp (algebraMap P.Ring B)).toAlgebra
  -- Local instance justification (defeq pin): the tower P.Ring → B → B' is this composite.
  letI : IsScalarTower P.Ring B B' := IsScalarTower.of_algebraMap_eq' rfl
  -- Local instance justification (defeq pin): restrictScalars uses Module.compHom along algebraMap B B'.
  letI : Module B (B' ⊗[P'.Ring] free P') := Module.compHom _ (algebraMap B B')
  ModuleCat.ofHom
    { toFun :=
        (_root_.TensorProduct.lift)
          (LinearMap.mk₂ P.Ring
            (fun (b : B) (m : free P) ↦ algebraMap B B' b ⊗ₜ[P'.Ring] mapFree P P' f ρ m)
            (by intro b c x; simp [TensorProduct.add_tmul])
            (by
              intro r b x
              rw [TensorProduct.smul_tmul']
              congr 1
              simp only [Algebra.smul_def, map_mul,
                IsScalarTower.algebraMap_apply P.Ring B B'])
            (by intro b x y; simp [TensorProduct.tmul_add])
            (by
              intro r b x
              rw [mapFree_smul, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
              congr 1
              simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply P.Ring B B']
              exact congrArg (fun c : B' => c * algebraMap B B' b)
                (f.algebraMap_toRingHom r)))
      map_add' := by intros; apply map_add
      map_smul' := by
        intro b x
        change _ = algebraMap B B' b • (_ : B' ⊗[P'.Ring] free P')
        induction x using TensorProduct.induction_on with
        | zero => simp only [TensorProduct.smul_zero, map_zero, smul_zero]
        | add x y hx hy =>
            rw [TensorProduct.smul_add, map_add, map_add, hx, hy, smul_add]
        | tmul c x =>
            change algebraMap B B' (b * c) ⊗ₜ[P'.Ring] mapFree P P' f ρ x =
              algebraMap B B' b •
                (algebraMap B B' c ⊗ₜ[P'.Ring] mapFree P P' f ρ x)
            rw [map_mul, TensorProduct.smul_tmul']
            rfl }

/-- Degree-`-1` cochain component after extension of scalars along `algebraMap B B'`. -/
def mapFreeTensor (P : Presentation A B ι σ) (P' : Presentation A' B' ι' τ)
    (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ) :
    (ModuleCat.extendScalars (algebraMap B B')).obj
        (ModuleCat.of B (B ⊗[P.Ring] free P)) ⟶
      ModuleCat.of B' (B' ⊗[P'.Ring] free P') :=
  ((ModuleCat.extendRestrictScalarsAdj (algebraMap B B')).homEquiv _ _).symm
    (mapFreeTensorRestrict P P' f ρ)

/-- Unfolding of `mapFreeTensor` through the extension-restriction adjunction. -/
theorem mapFreeTensor_eq (P : Presentation A B ι σ)
    (P' : Presentation A' B' ι' τ) (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ) :
    mapFreeTensor P P' f ρ =
      ((ModuleCat.extendRestrictScalarsAdj (algebraMap B B')).homEquiv _ _).symm
        (mapFreeTensorRestrict P P' f ρ) := rfl

/-- The scalar-extended free-module comparison on pure tensors. -/
theorem mapFreeTensor_tmul (P : Presentation A B ι σ)
    (P' : Presentation A' B' ι' τ) (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ)
    (scalar : B') (coefficient : B) (vector : free P) :
    (mapFreeTensor P P' f ρ).hom
        (scalar ⊗ₜ[B, algebraMap B B'] (coefficient ⊗ₜ[P.Ring] vector)) =
      scalar • (algebraMap B B' coefficient ⊗ₜ[P'.Ring] mapFree P P' f ρ vector) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Degree-`-2` comparison on `S ⊗ Rel/TrivRel`, as a map of `B`-modules into the
restriction of scalars of the corresponding `P'` term. -/
def mapRelModTrivialTensorRestrict (P : Presentation A B ι σ)
    (P' : Presentation A' B' ι' τ) (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ)
    (h_rel : ∀ t, f.toRingHom (P.relation t) = P'.relation (ρ t)) :
    ModuleCat.of B (B ⊗[P.Ring] relModTrivial P) ⟶
      (ModuleCat.restrictScalars (algebraMap B B')).obj
        (ModuleCat.of B' (B' ⊗[P'.Ring] relModTrivial P')) :=
  -- Local instance justification (noncanonical choice): Algebra P.Ring B' is the chosen composite P.Ring → B → B'.
  letI := ((algebraMap B B').comp (algebraMap P.Ring B)).toAlgebra
  -- Local instance justification (defeq pin): the tower P.Ring → B → B' is this composite.
  letI : IsScalarTower P.Ring B B' := IsScalarTower.of_algebraMap_eq' rfl
  -- Local instance justification (defeq pin): restrictScalars uses Module.compHom along algebraMap B B'.
  letI : Module B (B' ⊗[P'.Ring] relModTrivial P') := Module.compHom _ (algebraMap B B')
  ModuleCat.ofHom
    { toFun :=
        (_root_.TensorProduct.lift)
          (LinearMap.mk₂ P.Ring
            (fun (b : B) (x : relModTrivial P) ↦
              algebraMap B B' b ⊗ₜ[P'.Ring] mapRelModTrivial P P' f ρ h_rel x)
            (by intro b c x; simp [TensorProduct.add_tmul])
            (by
              intro r b x
              rw [TensorProduct.smul_tmul']
              congr 1
              simp only [Algebra.smul_def, map_mul,
                IsScalarTower.algebraMap_apply P.Ring B B'])
            (by intro b x y; simp [TensorProduct.tmul_add])
            (by
              intro r b x
              rw [mapRelModTrivial_smul, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
              congr 1
              simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply P.Ring B B']
              exact congrArg (fun c : B' => c * algebraMap B B' b)
                (f.algebraMap_toRingHom r)))
      map_add' := by intros; apply map_add
      map_smul' := by
        intro b x
        change _ = algebraMap B B' b • (_ : B' ⊗[P'.Ring] relModTrivial P')
        induction x using TensorProduct.induction_on with
        | zero => simp only [TensorProduct.smul_zero, map_zero, smul_zero]
        | add x y hx hy =>
            rw [TensorProduct.smul_add, map_add, map_add, hx, hy, smul_add]
        | tmul c x =>
            change algebraMap B B' (b * c) ⊗ₜ[P'.Ring] mapRelModTrivial P P' f ρ h_rel x =
              algebraMap B B' b •
                (algebraMap B B' c ⊗ₜ[P'.Ring] mapRelModTrivial P P' f ρ h_rel x)
            rw [map_mul, TensorProduct.smul_tmul']
            rfl }

/-- Degree-`-2` cochain component after extension of scalars along `algebraMap B B'`. -/
def mapRelModTrivialTensor (P : Presentation A B ι σ)
    (P' : Presentation A' B' ι' τ) (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ)
    (h_rel : ∀ t, f.toRingHom (P.relation t) = P'.relation (ρ t)) :
    (ModuleCat.extendScalars (algebraMap B B')).obj
        (ModuleCat.of B (B ⊗[P.Ring] relModTrivial P)) ⟶
      ModuleCat.of B' (B' ⊗[P'.Ring] relModTrivial P') :=
  ((ModuleCat.extendRestrictScalarsAdj (algebraMap B B')).homEquiv _ _).symm
    (mapRelModTrivialTensorRestrict P P' f ρ h_rel)

/-- Unfolding of `mapRelModTrivialTensor` through the extension-restriction adjunction. -/
theorem mapRelModTrivialTensor_eq (P : Presentation A B ι σ)
    (P' : Presentation A' B' ι' τ) (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ)
    (h_rel : ∀ t, f.toRingHom (P.relation t) = P'.relation (ρ t)) :
    mapRelModTrivialTensor P P' f ρ h_rel =
      ((ModuleCat.extendRestrictScalarsAdj (algebraMap B B')).homEquiv _ _).symm
        (mapRelModTrivialTensorRestrict P P' f ρ h_rel) := rfl

omit [IsScalarTower A B B'] in
set_option backward.isDefEq.respectTransparency false in
/-- The free-module comparison commutes with differentiation of the relations. -/
theorem mapFreeTensor_toCotangentSpace (P : Presentation A B ι σ)
    (P' : Presentation A' B' ι' τ) (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ)
    (h_rel : ∀ t, f.toRingHom (P.relation t) = P'.relation (ρ t)) :
    mapFreeTensor P P' f ρ ≫ ModuleCat.ofHom (toCotangentSpace P') =
      (ModuleCat.extendScalars (algebraMap B B')).map
        (ModuleCat.ofHom (toCotangentSpace P)) ≫ mapCotangentSpace P P' f := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp_all [TensorProduct.tmul_add]
  | tmul b y =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y z hy hz => simp_all [TensorProduct.tmul_add]
      | single i a =>
          change toCotangentSpace P'
            ((1 : B') • (algebraMap B B' b ⊗ₜ[P'.Ring] mapFree P P' f ρ (Finsupp.single i a))) =
              (1 : B') • Algebra.Extension.CotangentSpace.map f
                (b ⊗ₜ[P.toExtension.Ring] toKaehler P (Finsupp.single i a))
          rw [one_smul, one_smul]
          rw [mapFree_single]
          change algebraMap B B' b ⊗ₜ[P'.Ring]
            toKaehler P' (Finsupp.single (ρ i) (f.toRingHom a)) = _
          simp only [toKaehler, Finsupp.linearCombination_single]
          let a₀ : P.toExtension.Ring := a
          change algebraMap B B' b ⊗ₜ[P'.toExtension.Ring]
            (f.toRingHom a₀ • KaehlerDifferential.D A' P'.toExtension.Ring (P'.relation (ρ i))) =
              Algebra.Extension.CotangentSpace.map f
                (b ⊗ₜ[P.toExtension.Ring]
                  (a₀ • KaehlerDifferential.D A P.toExtension.Ring (P.relation i)))
          rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
            Algebra.Extension.CotangentSpace.map_tmul]
          change _ = _ ⊗ₜ[P'.toExtension.Ring]
            KaehlerDifferential.D A' P'.toExtension.Ring (f.toRingHom (P.relation i))
          rw [h_rel]
          simp only [Algebra.smul_def, map_mul]
          congr 1
          exact congrArg (fun c : B' => c * algebraMap B B' b)
            (f.algebraMap_toRingHom a₀)

omit [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B'] in
set_option backward.isDefEq.respectTransparency false in
/-- The relation-quotient comparison commutes with the first differential. -/
theorem mapRelModTrivialTensor_toFreeTensor (P : Presentation A B ι σ)
    (P' : Presentation A' B' ι' τ) (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ)
    (h_rel : ∀ t, f.toRingHom (P.relation t) = P'.relation (ρ t)) :
    mapRelModTrivialTensor P P' f ρ h_rel ≫ ModuleCat.ofHom (toFreeTensor P') =
      (ModuleCat.extendScalars (algebraMap B B')).map
        (ModuleCat.ofHom (toFreeTensor P)) ≫ mapFreeTensor P P' f ρ := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp_all [TensorProduct.tmul_add]
  | tmul b y =>
      refine Submodule.Quotient.induction_on _ y ?_
      intro y
      change toFreeTensor P'
        ((1 : B') • (algebraMap B B' b ⊗ₜ[P'.Ring]
          mapRelModTrivial P P' f ρ h_rel (Submodule.Quotient.mk y))) = _
      rw [one_smul, mapRelModTrivial_mk, toFreeTensor_tmul_mk]
      change _ = (mapFreeTensor P P' f ρ).hom
        ((1 : B') ⊗ₜ[B, algebraMap B B'] toFreeTensor P (b ⊗ₜ[P.Ring] Submodule.Quotient.mk y))
      rw [toFreeTensor_tmul_mk]
      change algebraMap B B' b ⊗ₜ[P'.Ring] mapFree P P' f ρ (y : free P) =
        (1 : B') • (algebraMap B B' b ⊗ₜ[P'.Ring] mapFree P P' f ρ (y : free P))
      exact (one_smul _ _).symm

/-- Components of the cochain map of Lichtenbaum–Schlessinger complexes. -/
def map_f (P : Presentation A B ι σ) (P' : Presentation A' B' ι' τ)
    (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ)
    (h_rel : ∀ t, f.toRingHom (P.relation t) = P'.relation (ρ t)) :
    ∀ i : ℤ,
      (((ModuleCat.extendScalars (algebraMap B B')).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj (complex P)).X i ⟶
        (complex P').X i
  | Int.ofNat 0 =>
      (ModuleCat.extendScalars (algebraMap B B')).map (complex_X_zero P).hom ≫
        mapCotangentSpace P P' f ≫ (complex_X_zero P').inv
  | Int.negSucc 0 =>
      (ModuleCat.extendScalars (algebraMap B B')).map (complex_X_negOne P).hom ≫
        mapFreeTensor P P' f ρ ≫ (complex_X_negOne P').inv
  | Int.negSucc 1 =>
      (ModuleCat.extendScalars (algebraMap B B')).map (complex_X_negTwo P).hom ≫
        mapRelModTrivialTensor P P' f ρ h_rel ≫ (complex_X_negTwo P').inv
  | Int.negSucc (_n + 2) => 0
  | Int.ofNat (_n + 1) => 0

omit [IsScalarTower A B B'] in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison components commute with the differentials. -/
theorem map_f_comm (P : Presentation A B ι σ) (P' : Presentation A' B' ι' τ)
    (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ)
    (h_rel : ∀ t, f.toRingHom (P.relation t) = P'.relation (ρ t)) :
    ∀ i j : ℤ, (ComplexShape.up ℤ).Rel i j →
      map_f P P' f ρ h_rel i ≫ (complex P').d i j =
        (((ModuleCat.extendScalars (algebraMap B B')).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (complex P)).d i j ≫ map_f P P' f ρ h_rel j := by
  intro i j hij
  change i + 1 = j at hij
  subst j
  let F := ModuleCat.extendScalars (algebraMap B B')
  cases i with
  | ofNat n =>
      apply CategoryTheory.Limits.IsZero.eq_of_tgt
      exact (chainComplex P').isZero_extend_X ComplexShape.embeddingDownNat
        ((n : ℤ) + 1) (fun k h => by change -(k : ℤ) = (n : ℤ) + 1 at h; omega)
  | negSucc n =>
      cases n with
      | zero =>
          change (F.map (complex_X_negOne P).hom ≫ mapFreeTensor P P' f ρ ≫
            (complex_X_negOne P').inv) ≫ (complex P').d (-1) 0 =
              F.map ((complex P).d (-1) 0) ≫ F.map (complex_X_zero P).hom ≫
                mapCotangentSpace P P' f ≫ (complex_X_zero P').inv
          rw [complex_d_negOne_zero, complex_d_negOne_zero, F.map_comp, F.map_comp]
          simpa only [F, Category.assoc, Category.comp_id, Iso.inv_hom_id_assoc,
            ← Functor.map_comp_assoc, Iso.inv_hom_id, Functor.map_id, Category.id_comp] using
            congrArg (fun q => F.map (complex_X_negOne P).hom ≫ q ≫
              (complex_X_zero P').inv) (mapFreeTensor_toCotangentSpace P P' f ρ h_rel)
      | succ n =>
          cases n with
          | zero =>
              change (F.map (complex_X_negTwo P).hom ≫ mapRelModTrivialTensor P P' f ρ h_rel ≫
                (complex_X_negTwo P').inv) ≫ (complex P').d (-2) (-1) =
                  F.map ((complex P).d (-2) (-1)) ≫ F.map (complex_X_negOne P).hom ≫
                    mapFreeTensor P P' f ρ ≫ (complex_X_negOne P').inv
              rw [complex_d_negTwo_negOne, complex_d_negTwo_negOne, F.map_comp, F.map_comp]
              simpa only [F, Category.assoc, Category.comp_id, Iso.inv_hom_id_assoc,
                ← Functor.map_comp_assoc, Iso.inv_hom_id, Functor.map_id, Category.id_comp] using
                congrArg (fun q => F.map (complex_X_negTwo P).hom ≫ q ≫
                  (complex_X_negOne P').inv) (mapRelModTrivialTensor_toFreeTensor P P' f ρ h_rel)
          | succ n =>
              have hz := (complex P).isZero_of_isStrictlyGE (-2) (Int.negSucc (n + 2)) (by omega)
              have hd := hz.eq_of_src ((complex P).d _ (Int.negSucc (n + 2) + 1)) 0
              change (0 : _ ⟶ _) ≫ _ = F.map ((complex P).d _ _) ≫ _
              simp only [hd, F.map_zero, CategoryTheory.Limits.zero_comp]

/-- The cochain map of Lichtenbaum–Schlessinger complexes induced by a commutative
square of algebras and a compatible map of relation indices. -/
def map (P : Presentation A B ι σ) (P' : Presentation A' B' ι' τ)
    (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ)
    (h_rel : ∀ t, f.toRingHom (P.relation t) = P'.relation (ρ t)) :
    ((ModuleCat.extendScalars (algebraMap B B')).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (complex P) ⟶
      complex P' where
  f := map_f P P' f ρ h_rel
  comm' := map_f_comm P P' f ρ h_rel

/-- Unfolding of the components of `map`. -/
theorem map_f_eq (P : Presentation A B ι σ) (P' : Presentation A' B' ι' τ)
    (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ)
    (h_rel : ∀ t, f.toRingHom (P.relation t) = P'.relation (ρ t)) (i : ℤ) :
    (map P P' f ρ h_rel).f i = map_f P P' f ρ h_rel i := rfl

/-- Degree `0` of `map` is `mapCotangentSpace` after the degree-`0` identifications. -/
theorem map_f_zero (P : Presentation A B ι σ) (P' : Presentation A' B' ι' τ)
    (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ)
    (h_rel : ∀ t, f.toRingHom (P.relation t) = P'.relation (ρ t)) :
    (map P P' f ρ h_rel).f 0 =
      (ModuleCat.extendScalars (algebraMap B B')).map (complex_X_zero P).hom ≫
        mapCotangentSpace P P' f ≫ (complex_X_zero P').inv := rfl

/-- Degree `-1` of `map` is `mapFreeTensor` after the degree-`-1` identifications. -/
theorem map_f_negOne (P : Presentation A B ι σ) (P' : Presentation A' B' ι' τ)
    (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ)
    (h_rel : ∀ t, f.toRingHom (P.relation t) = P'.relation (ρ t)) :
    (map P P' f ρ h_rel).f (-1) =
      (ModuleCat.extendScalars (algebraMap B B')).map (complex_X_negOne P).hom ≫
        mapFreeTensor P P' f ρ ≫ (complex_X_negOne P').inv := rfl

/-- Degree `-2` of `map` is `mapRelModTrivialTensor` after the degree-`-2`
identifications. -/
theorem map_f_negTwo (P : Presentation A B ι σ) (P' : Presentation A' B' ι' τ)
    (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ)
    (h_rel : ∀ t, f.toRingHom (P.relation t) = P'.relation (ρ t)) :
    (map P P' f ρ h_rel).f (-2) =
      (ModuleCat.extendScalars (algebraMap B B')).map (complex_X_negTwo P).hom ≫
        mapRelModTrivialTensor P P' f ρ h_rel ≫ (complex_X_negTwo P').inv := rfl

/-- The identity presentation map acts identically on the relation quotient. -/
theorem mapRelModTrivial_refl (P : Presentation A B ι σ) :
    mapRelModTrivial P P (.id P.toExtension) _root_.id (fun _ => rfl) =
      AddMonoidHom.id (relModTrivial P) := by
  apply AddMonoidHom.ext
  intro x
  refine Submodule.Quotient.induction_on _ x ?_
  intro x
  change Submodule.Quotient.mk (mapRel P P (.id P.toExtension) _root_.id _ x) =
    Submodule.Quotient.mk x
  congr 1
  apply Subtype.ext
  exact DFunLike.congr_fun (mapFree_refl P) (x : free P)

set_option backward.isDefEq.respectTransparency false in
/-- The cotangent-space identity comparison is the scalar-unit map. -/
theorem mapCotangentSpace_refl (P : Presentation A B ι σ) :
    mapCotangentSpace P P (.id P.toExtension) =
      (ModuleCat.extendScalarsId B).hom.app (ModuleCat.of B P.toExtension.CotangentSpace) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  erw [ModuleCat.extendScalarsId_hom_app_one_tmul]
  change (1 : B) • Algebra.Extension.CotangentSpace.map (.id P.toExtension) x = x
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The free-module identity comparison is the scalar-unit map. -/
theorem mapFreeTensor_refl (P : Presentation A B ι σ) :
    mapFreeTensor P P (.id P.toExtension) _root_.id =
      (ModuleCat.extendScalarsId B).hom.app (ModuleCat.of B (B ⊗[P.Ring] free P)) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  erw [ModuleCat.extendScalarsId_hom_app_one_tmul]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp_all [TensorProduct.tmul_add]
  | tmul b y =>
      change (1 : B) • (algebraMap B B b ⊗ₜ[P.Ring]
        mapFree P P (.id P.toExtension) _root_.id y) = b ⊗ₜ[P.Ring] y
      rw [mapFree_refl]
      simp

set_option backward.isDefEq.respectTransparency false in
/-- The relation-quotient identity comparison is the scalar-unit map. -/
theorem mapRelModTrivialTensor_refl (P : Presentation A B ι σ) :
    mapRelModTrivialTensor P P (.id P.toExtension) _root_.id (fun _ => rfl) =
      (ModuleCat.extendScalarsId B).hom.app
        (ModuleCat.of B (B ⊗[P.Ring] relModTrivial P)) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  erw [ModuleCat.extendScalarsId_hom_app_one_tmul]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp_all [TensorProduct.tmul_add]
  | tmul b y =>
      change (1 : B) • (algebraMap B B b ⊗ₜ[P.Ring]
        mapRelModTrivial P P (.id P.toExtension) _root_.id (fun _ => rfl) y) =
          b ⊗ₜ[P.Ring] y
      rw [mapRelModTrivial_refl]
      simp

set_option backward.isDefEq.respectTransparency false in
/-- The identity comparison agrees degreewise with the canonical scalar-unit map. -/
theorem map_refl_f (P : Presentation A B ι σ) (degree : ℤ) :
    (map P P (.id P.toExtension) _root_.id (fun _ => rfl)).f degree =
      (ModuleCat.extendScalarsId B).hom.app ((complex P).X degree) := by
  have h {M N : ModuleCat B} (e : M ≅ N) :
      (ModuleCat.extendScalars (algebraMap B B)).map e.hom ≫
        (ModuleCat.extendScalarsId B).hom.app N ≫ e.inv =
          (ModuleCat.extendScalarsId B).hom.app M := by
    have hn := (ModuleCat.extendScalarsId B).hom.naturality e.hom
    change (ModuleCat.extendScalars (algebraMap B B)).map e.hom ≫
      (ModuleCat.extendScalarsId B).hom.app N =
        (ModuleCat.extendScalarsId B).hom.app M ≫ e.hom at hn
    erw [← Category.assoc, hn, Category.assoc, e.hom_inv_id, Category.comp_id]
  cases degree with
  | ofNat n =>
      cases n with
      | zero =>
          change (ModuleCat.extendScalars (algebraMap B B)).map (complex_X_zero P).hom ≫
            mapCotangentSpace P P (.id P.toExtension) ≫ (complex_X_zero P).inv = _
          erw [mapCotangentSpace_refl]
          exact h (complex_X_zero P)
      | succ n =>
          apply CategoryTheory.Limits.IsZero.eq_of_tgt
          exact (chainComplex P).isZero_extend_X ComplexShape.embeddingDownNat
            (Int.ofNat (n + 1)) (fun k hk => by
              change -(k : ℤ) = (n : ℤ) + 1 at hk
              omega)
  | negSucc n =>
      cases n with
      | zero =>
          change (ModuleCat.extendScalars (algebraMap B B)).map (complex_X_negOne P).hom ≫
            mapFreeTensor P P (.id P.toExtension) _root_.id ≫ (complex_X_negOne P).inv = _
          erw [mapFreeTensor_refl]
          exact h (complex_X_negOne P)
      | succ n =>
          cases n with
          | zero =>
              change (ModuleCat.extendScalars (algebraMap B B)).map (complex_X_negTwo P).hom ≫
                mapRelModTrivialTensor P P (.id P.toExtension) _root_.id (fun _ => rfl) ≫ (complex_X_negTwo P).inv = _
              erw [mapRelModTrivialTensor_refl]
              exact h (complex_X_negTwo P)
          | succ n =>
              apply CategoryTheory.Limits.IsZero.eq_of_tgt
              exact (complex P).isZero_of_isStrictlyGE (-2) (Int.negSucc (n + 2)) (by omega)

section Composition

variable {A'' B'' ι'' υ : Type u} [CommRing A''] [CommRing B'']
variable [Algebra A'' B''] [Algebra A' A''] [Algebra B' B'']
variable [Algebra A A''] [Algebra B B'']
variable [IsScalarTower A A' A''] [IsScalarTower B B' B'']
variable [Algebra A' B''] [Algebra A B'']
variable [IsScalarTower A' A'' B''] [IsScalarTower A' B' B'']
variable [IsScalarTower A A'' B''] [IsScalarTower A B B'']

omit [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B']
  [Algebra A' B''] [Algebra A B''] [IsScalarTower A' A'' B'']
  [IsScalarTower A' B' B''] [IsScalarTower A A'' B''] [IsScalarTower A B B''] in
/-- Quotient comparisons compose with the given relation-index maps. -/
theorem mapRelModTrivial_comp (P : Presentation A B ι σ)
    (P' : Presentation A' B' ι' τ) (P'' : Presentation A'' B'' ι'' υ)
    (f : P.toExtension.Hom P'.toExtension) (g : P'.toExtension.Hom P''.toExtension)
    (ρ : σ → τ) (ρ' : τ → υ)
    (h_rel : ∀ t, f.toRingHom (P.relation t) = P'.relation (ρ t))
    (h_rel' : ∀ t, g.toRingHom (P'.relation t) = P''.relation (ρ' t)) :
    mapRelModTrivial P P'' (g.comp f) (ρ' ∘ ρ)
        (fun t => (congrArg g.toRingHom (h_rel t)).trans (h_rel' (ρ t))) =
      (mapRelModTrivial P' P'' g ρ' h_rel').comp
        (mapRelModTrivial P P' f ρ h_rel) := by
  apply AddMonoidHom.ext
  intro x
  refine Submodule.Quotient.induction_on _ x ?_
  intro x
  change Submodule.Quotient.mk (mapRel P P'' (g.comp f) (ρ' ∘ ρ) _ x) =
    Submodule.Quotient.mk (mapRel P' P'' g ρ' h_rel' (mapRel P P' f ρ h_rel x))
  congr 1
  apply Subtype.ext
  exact DFunLike.congr_fun (mapFree_comp P P' P'' f g ρ ρ') (x : free P)

omit [Algebra B B'] [Algebra B' B''] [Algebra B B''] [IsScalarTower B B' B''] in
set_option backward.isDefEq.respectTransparency false in
/-- A pure-tensor criterion for composition through scalar extension. -/
private theorem scalarExtension_comp_of_one_tmul
    {φ : B →+* B'} {ψ : B' →+* B''} {χ : B →+* B''}
    (hcomp : χ = ψ.comp φ)
    {M : ModuleCat B} {M' : ModuleCat B'} {M'' : ModuleCat B''}
    {a : (ModuleCat.extendScalars χ).obj M ⟶ M''}
    {b : (ModuleCat.extendScalars φ).obj M ⟶ M'}
    {c : (ModuleCat.extendScalars ψ).obj M' ⟶ M''}
    (h : ∀ x : M, a ((1 : B'') ⊗ₜ[B, χ] x) =
      c ((1 : B'') ⊗ₜ[B', ψ] b ((1 : B') ⊗ₜ[B, φ] x))) :
    a = eqToHom (congrArg (fun φ => (ModuleCat.extendScalars φ).obj M) hcomp) ≫
      (ModuleCat.extendScalarsComp φ ψ).hom.app M ≫
        (ModuleCat.extendScalars ψ).map b ≫ c := by
  subst χ
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  simp only [eqToHom_refl, Category.id_comp, ModuleCat.comp_apply,
    ModuleCat.extendScalarsComp_hom_app_one_tmul]
  exact h x

omit [Algebra B B'] [Algebra B' B''] [Algebra B B''] [IsScalarTower B B' B''] in
set_option backward.isDefEq.respectTransparency false in
/-- Scalar-extension composition is preserved by changes of module models. -/
private theorem scalarExtension_comp_conjugate
    {φ : B →+* B'} {ψ : B' →+* B''} {χ : B →+* B''}
    (hcomp : χ = ψ.comp φ)
    {X M : ModuleCat B} {X' M' : ModuleCat B'} {X'' M'' : ModuleCat B''}
    (e : X ≅ M) (e' : X' ≅ M') (e'' : X'' ≅ M'')
    {a : (ModuleCat.extendScalars χ).obj M ⟶ M''}
    {b : (ModuleCat.extendScalars φ).obj M ⟶ M'}
    {c : (ModuleCat.extendScalars ψ).obj M' ⟶ M''}
    (h : a = eqToHom (congrArg (fun φ => (ModuleCat.extendScalars φ).obj M) hcomp) ≫
      (ModuleCat.extendScalarsComp φ ψ).hom.app M ≫
        (ModuleCat.extendScalars ψ).map b ≫ c) :
    (ModuleCat.extendScalars χ).map e.hom ≫ a ≫ e''.inv =
      eqToHom (congrArg (fun φ => (ModuleCat.extendScalars φ).obj X) hcomp) ≫
        (ModuleCat.extendScalarsComp φ ψ).hom.app X ≫
          (ModuleCat.extendScalars ψ).map
            ((ModuleCat.extendScalars φ).map e.hom ≫ b ≫ e'.inv) ≫
          ((ModuleCat.extendScalars ψ).map e'.hom ≫ c ≫ e''.inv) := by
  subst χ
  simp only [eqToHom_refl, Category.id_comp] at h ⊢
  rw [h]
  simp only [Functor.map_comp, Category.assoc]
  have hc : (ModuleCat.extendScalars ψ).map e'.inv ≫
      (ModuleCat.extendScalars ψ).map e'.hom = 𝟙 _ :=
    ((ModuleCat.extendScalars ψ).mapIso e').inv_hom_id
  rw [← Category.assoc ((ModuleCat.extendScalars ψ).map e'.inv)
    ((ModuleCat.extendScalars ψ).map e'.hom), hc]
  erw [Category.id_comp]
  rw [(ModuleCat.extendScalarsComp φ ψ).hom.naturality_assoc]
  rfl

omit [IsScalarTower A B B'] [IsScalarTower A' B' B''] [IsScalarTower A B B''] in
set_option backward.isDefEq.respectTransparency false in
/-- Cotangent-space comparisons compose through the scalar-extension associator. -/
theorem mapCotangentSpace_comp (P : Presentation A B ι σ)
    (P' : Presentation A' B' ι' τ) (P'' : Presentation A'' B'' ι'' υ)
    (f : P.toExtension.Hom P'.toExtension) (g : P'.toExtension.Hom P''.toExtension) :
    mapCotangentSpace P P'' (g.comp f) =
      eqToHom (congrArg (fun φ : B →+* B'' =>
        (ModuleCat.extendScalars φ).obj (ModuleCat.of B P.toExtension.CotangentSpace))
          (IsScalarTower.algebraMap_eq B B' B'')) ≫
        (ModuleCat.extendScalarsComp (algebraMap B B') (algebraMap B' B'')).hom.app _ ≫
          (ModuleCat.extendScalars (algebraMap B' B'')).map (mapCotangentSpace P P' f) ≫
            mapCotangentSpace P' P'' g := by
  apply scalarExtension_comp_of_one_tmul (IsScalarTower.algebraMap_eq B B' B'')
  intro x
  change (1 : B'') • Algebra.Extension.CotangentSpace.map (g.comp f) x =
    (1 : B'') • Algebra.Extension.CotangentSpace.map g
      ((1 : B') • Algebra.Extension.CotangentSpace.map f x)
  simp only [one_smul, Algebra.Extension.CotangentSpace.map_comp_apply]

omit [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B']
  [Algebra A' B''] [Algebra A B''] [IsScalarTower A' A'' B'']
  [IsScalarTower A' B' B''] [IsScalarTower A A'' B''] [IsScalarTower A B B''] in
set_option backward.isDefEq.respectTransparency false in
/-- Free-module comparisons compose through the scalar-extension associator. -/
theorem mapFreeTensor_comp (P : Presentation A B ι σ)
    (P' : Presentation A' B' ι' τ) (P'' : Presentation A'' B'' ι'' υ)
    (f : P.toExtension.Hom P'.toExtension) (g : P'.toExtension.Hom P''.toExtension)
    (ρ : σ → τ) (ρ' : τ → υ) :
    mapFreeTensor P P'' (g.comp f) (ρ' ∘ ρ) =
      eqToHom (congrArg (fun φ : B →+* B'' =>
        (ModuleCat.extendScalars φ).obj (ModuleCat.of B (B ⊗[P.Ring] free P)))
          (IsScalarTower.algebraMap_eq B B' B'')) ≫
        (ModuleCat.extendScalarsComp (algebraMap B B') (algebraMap B' B'')).hom.app _ ≫
          (ModuleCat.extendScalars (algebraMap B' B'')).map (mapFreeTensor P P' f ρ) ≫
            mapFreeTensor P' P'' g ρ' := by
  apply scalarExtension_comp_of_one_tmul (IsScalarTower.algebraMap_eq B B' B'')
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp_all [TensorProduct.tmul_add]
  | tmul b y =>
      change (1 : B'') • (algebraMap B B'' b ⊗ₜ[P''.Ring]
        mapFree P P'' (g.comp f) (ρ' ∘ ρ) y) =
          (mapFreeTensor P' P'' g ρ').hom
            ((1 : B'') ⊗ₜ[B', algebraMap B' B'']
              ((1 : B') • (algebraMap B B' b ⊗ₜ[P'.Ring] mapFree P P' f ρ y)))
      rw [one_smul, one_smul]
      change algebraMap B B'' b ⊗ₜ[P''.Ring] mapFree P P'' (g.comp f) (ρ' ∘ ρ) y =
        (1 : B'') • (algebraMap B' B'' (algebraMap B B' b) ⊗ₜ[P''.Ring]
          mapFree P' P'' g ρ' (mapFree P P' f ρ y))
      rw [one_smul, mapFree_comp P P' P'' f g ρ ρ',
        IsScalarTower.algebraMap_apply B B' B'']
      rfl

omit [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B']
  [Algebra A' B''] [Algebra A B''] [IsScalarTower A' A'' B'']
  [IsScalarTower A' B' B''] [IsScalarTower A A'' B''] [IsScalarTower A B B''] in
set_option backward.isDefEq.respectTransparency false in
/-- Relation-quotient comparisons compose through the scalar-extension associator. -/
theorem mapRelModTrivialTensor_comp (P : Presentation A B ι σ)
    (P' : Presentation A' B' ι' τ) (P'' : Presentation A'' B'' ι'' υ)
    (f : P.toExtension.Hom P'.toExtension) (g : P'.toExtension.Hom P''.toExtension)
    (ρ : σ → τ) (ρ' : τ → υ)
    (h_rel : ∀ t, f.toRingHom (P.relation t) = P'.relation (ρ t))
    (h_rel' : ∀ t, g.toRingHom (P'.relation t) = P''.relation (ρ' t)) :
    mapRelModTrivialTensor P P'' (g.comp f) (ρ' ∘ ρ)
        (fun t => (congrArg g.toRingHom (h_rel t)).trans (h_rel' (ρ t))) =
      eqToHom (congrArg (fun φ : B →+* B'' =>
        (ModuleCat.extendScalars φ).obj (ModuleCat.of B (B ⊗[P.Ring] relModTrivial P)))
          (IsScalarTower.algebraMap_eq B B' B'')) ≫
        (ModuleCat.extendScalarsComp (algebraMap B B') (algebraMap B' B'')).hom.app _ ≫
          (ModuleCat.extendScalars (algebraMap B' B'')).map
            (mapRelModTrivialTensor P P' f ρ h_rel) ≫
              mapRelModTrivialTensor P' P'' g ρ' h_rel' := by
  apply scalarExtension_comp_of_one_tmul (IsScalarTower.algebraMap_eq B B' B'')
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp_all [TensorProduct.tmul_add]
  | tmul b y =>
      change (1 : B'') • (algebraMap B B'' b ⊗ₜ[P''.Ring]
        mapRelModTrivial P P'' (g.comp f) (ρ' ∘ ρ) _ y) =
          (mapRelModTrivialTensor P' P'' g ρ' h_rel').hom
            ((1 : B'') ⊗ₜ[B', algebraMap B' B'']
              ((1 : B') • (algebraMap B B' b ⊗ₜ[P'.Ring]
                mapRelModTrivial P P' f ρ h_rel y)))
      rw [one_smul, one_smul, mapRelModTrivial_comp P P' P'' f g ρ ρ' h_rel h_rel']
      change algebraMap B B'' b ⊗ₜ[P''.Ring]
        mapRelModTrivial P' P'' g ρ' h_rel' (mapRelModTrivial P P' f ρ h_rel y) =
          (1 : B'') • (algebraMap B' B'' (algebraMap B B' b) ⊗ₜ[P''.Ring]
            mapRelModTrivial P' P'' g ρ' h_rel' (mapRelModTrivial P P' f ρ h_rel y))
      rw [one_smul, IsScalarTower.algebraMap_apply B B' B'']

set_option backward.isDefEq.respectTransparency false in
/-- Complex comparisons compose degreewise via the canonical scalar-extension associator. -/
theorem map_comp_f (P : Presentation A B ι σ)
    (P' : Presentation A' B' ι' τ) (P'' : Presentation A'' B'' ι'' υ)
    (f : P.toExtension.Hom P'.toExtension) (g : P'.toExtension.Hom P''.toExtension)
    (ρ : σ → τ) (ρ' : τ → υ)
    (h_rel : ∀ t, f.toRingHom (P.relation t) = P'.relation (ρ t))
    (h_rel' : ∀ t, g.toRingHom (P'.relation t) = P''.relation (ρ' t)) (degree : ℤ) :
    (map P P'' (g.comp f) (ρ' ∘ ρ)
        (fun t => (congrArg g.toRingHom (h_rel t)).trans (h_rel' (ρ t)))).f degree =
      eqToHom (congrArg (fun ringHom : B →+* B'' =>
        (ModuleCat.extendScalars ringHom).obj ((complex P).X degree))
          (IsScalarTower.algebraMap_eq B B' B'')) ≫
        (ModuleCat.extendScalarsComp (algebraMap B B') (algebraMap B' B'')).hom.app
          ((complex P).X degree) ≫
        (ModuleCat.extendScalars (algebraMap B' B'')).map
          ((map P P' f ρ h_rel).f degree) ≫
        (map P' P'' g ρ' h_rel').f degree := by
  cases degree with
  | ofNat n =>
      cases n with
      | zero =>
          exact scalarExtension_comp_conjugate (IsScalarTower.algebraMap_eq B B' B'')
              (complex_X_zero P) (complex_X_zero P') (complex_X_zero P'')
              (mapCotangentSpace_comp P P' P'' f g)
      | succ n =>
          apply CategoryTheory.Limits.IsZero.eq_of_tgt
          exact (chainComplex P'').isZero_extend_X ComplexShape.embeddingDownNat
            (Int.ofNat (n + 1)) (fun k hk => by
              change -(k : ℤ) = (n : ℤ) + 1 at hk
              omega)
  | negSucc n =>
      cases n with
      | zero =>
          exact scalarExtension_comp_conjugate (IsScalarTower.algebraMap_eq B B' B'')
              (complex_X_negOne P) (complex_X_negOne P') (complex_X_negOne P'')
              (mapFreeTensor_comp P P' P'' f g ρ ρ')
      | succ n =>
          cases n with
          | zero =>
              exact scalarExtension_comp_conjugate (IsScalarTower.algebraMap_eq B B' B'')
                  (complex_X_negTwo P) (complex_X_negTwo P') (complex_X_negTwo P'')
                  (mapRelModTrivialTensor_comp P P' P'' f g ρ ρ' h_rel h_rel')
          | succ n =>
              apply CategoryTheory.Limits.IsZero.eq_of_tgt
              exact (complex P'').isZero_of_isStrictlyGE (-2) (Int.negSucc (n + 2)) (by omega)

end Composition

end Algebra.Presentation.LichtenbaumSchlessinger

namespace Algebra.Presentation.LichtenbaumSchlessinger

variable {A B A' B' ι ι' σ τ : Type u}
variable [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
variable [Algebra A B] [Algebra A' B'] [Algebra A A'] [Algebra B B'] [Algebra A B']
variable [IsScalarTower A A' B'] [IsScalarTower A B B']

/-- The two paths around a commutative square of algebra maps agree. -/
theorem algebraMap_comp :
    (algebraMap A' B').comp (algebraMap A A') =
      (algebraMap B B').comp (algebraMap A B) := by
  rw [← IsScalarTower.algebraMap_eq A A' B', ← IsScalarTower.algebraMap_eq A B B']

/-- The comparison maps `toComplex` fit in a commutative square in the derived
category with the induced map of Lichtenbaum–Schlessinger complexes and
cotangent-complex functoriality. -/
theorem comparison_commSq (P : Presentation A B ι σ)
    (P' : Presentation A' B' ι' τ) (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ)
    (h_rel : ∀ t, f.toRingHom (P.relation t) = P'.relation (ρ t)) :
    CommSq
      (DerivedCategory.Q.map
        (((ModuleCat.extendScalars (algebraMap B B')).mapHomologicalComplex
          (ComplexShape.up ℤ)).map (toComplex P)))
      (DerivedCategory.Q.map
        (Algebra.CotangentComplex.map (algebraMap A B) (algebraMap A' B')
          (algebraMap A A') (algebraMap B B') algebraMap_comp))
      (DerivedCategory.Q.map (map P P' f ρ h_rel))
      (DerivedCategory.Q.map (toComplex P')) := sorry

/-- The two composites around the derived comparison square agree. -/
theorem comparison_commSq_w (P : Presentation A B ι σ)
    (P' : Presentation A' B' ι' τ) (f : P.toExtension.Hom P'.toExtension) (ρ : σ → τ)
    (h_rel : ∀ t, f.toRingHom (P.relation t) = P'.relation (ρ t)) :
    DerivedCategory.Q.map
          (((ModuleCat.extendScalars (algebraMap B B')).mapHomologicalComplex
            (ComplexShape.up ℤ)).map (toComplex P)) ≫
        DerivedCategory.Q.map (map P P' f ρ h_rel) =
      DerivedCategory.Q.map
          (Algebra.CotangentComplex.map (algebraMap A B) (algebraMap A' B')
            (algebraMap A A') (algebraMap B B') algebraMap_comp) ≫
        DerivedCategory.Q.map (toComplex P') := by
  exact (comparison_commSq P P' f ρ h_rel).w

end Algebra.Presentation.LichtenbaumSchlessinger
