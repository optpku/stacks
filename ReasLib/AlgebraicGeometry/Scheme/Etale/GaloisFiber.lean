module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import ReasLib.CategoryTheory.Action.Continuous
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.RingTheory.Etale.Field
public import ReasLib.AlgebraicGeometry.Scheme.Etale.OverField.Components

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Etale

/-- The actual spectrum of a finite separable field extension as an étale object. -/
def finiteSeparableSpec (K L : Type u) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] : (Spec (.of K)).Etale := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have hf : Etale f := by
    apply (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    change (algebraMap K L).Etale
    rw [RingHom.etale_algebraMap]
    exact
      { formallyEtale := Algebra.FormallyEtale.of_isSeparable K L
        finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance }
  exact MorphismProperty.Over.mk ⊤ f hf

instance finiteSeparableSpec_isFinite (K L : Type u) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    IsFinite (finiteSeparableSpec K L).hom := by
  change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K L)))
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

/-- The distinguished point is the specified intermediate-field embedding. -/
def finiteSeparablePoint (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
    (L : IntermediateField K Ω) [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    (Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).fiber.obj
      (finiteSeparableSpec K L) :=
  Over.homMk (Spec.map (CommRingCat.ofHom L.val.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom L.val.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K L)) =
        Spec.map (CommRingCat.ofHom (algebraMap K Ω))
    rw [← Spec.map_comp]
    congr 1)

/-- Affine coordinates of a specified lift of a field spectrum. -/
def fieldSpecPointHom (K Ω L : Type u) [Field K] [Field Ω] [Field L]
    [Algebra K Ω] [Algebra K L]
    (p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))) : L →ₐ[K] Ω where
  toRingHom := (Spec.preimage p.left).hom
  commutes' a := by
    have h : CommRingCat.ofHom (algebraMap K L) ≫ Spec.preimage p.left =
        CommRingCat.ofHom (algebraMap K Ω) := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage]
      exact Over.w p
    exact congrArg (fun r : CommRingCat.of K ⟶ CommRingCat.of Ω ↦ r.hom a) h

/-- Extend the actual point coordinates through the normal ambient field. -/
def fieldSpecPointExtension (K Ω L : Type u) [Field K] [Field Ω] [Field L]
    [Algebra K Ω] [Algebra K L] [Algebra L Ω] [IsScalarTower K L Ω] [Normal K Ω]
    (p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))) : Gal(Ω/K) :=
  let f := (fieldSpecPointHom K Ω L p).liftNormal Ω
  AlgEquiv.ofBijective f (AlgHom.normal_bijective K Ω Ω f)

theorem fieldSpecPointExtension_commutes (K Ω L : Type u) [Field K] [Field Ω] [Field L]
    [Algebra K Ω] [Algebra K L] [Algebra L Ω] [IsScalarTower K L Ω] [Normal K Ω]
    (p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))) (a : L) :
    fieldSpecPointExtension K Ω L p (algebraMap L Ω a) = fieldSpecPointHom K Ω L p a :=
  AlgHom.liftNormal_commutes _ Ω a

/-- Precomposition of a point is postcomposition of its field coordinates. -/
theorem fieldSpecPointHom_precomp (K Ω L : Type u) [Field K] [Field Ω] [Field L]
    [Algebra K Ω] [Algebra K L] (σ : Gal(Ω/K))
    (p q : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))))
    (h : q.left = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ p.left) :
    fieldSpecPointHom K Ω L q = σ.toAlgHom.comp (fieldSpecPointHom K Ω L p) := by
  have hr : Spec.preimage q.left = Spec.preimage p.left ≫ CommRingCat.ofHom σ.toRingHom := by
    apply Spec.map_injective
    have hp : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ p.left =
        Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (Spec.preimage p.left) :=
      congrArg (fun r ↦ Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ r)
        (Spec.map_preimage p.left).symm
    exact (Spec.map_preimage q.left).trans (h.trans (hp.trans (Spec.map_comp _ _).symm))
  ext a
  exact congrArg (fun r : CommRingCat.of L ⟶ CommRingCat.of Ω ↦ r.hom a) hr

@[simp]
theorem fieldSpecPointHom_finiteSeparablePoint (K Ω : Type u)
    [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
    (L : IntermediateField K Ω) [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    fieldSpecPointHom K Ω L (finiteSeparablePoint K Ω L) = L.val := by
  ext a
  change (Spec.preimage (Spec.map (CommRingCat.ofHom L.val.toRingHom))).hom a = L.val a
  rw [Spec.preimage_map]
  rfl

/-- The stabilizer of an embedding of a finite field extension is open in the Krull topology. -/
theorem fieldSpecPoint_stabilizer_isOpen (K Ω L : Type u)
    [Field K] [Field Ω] [Field L] [Algebra K Ω] [Algebra K L] [FiniteDimensional K L]
    (p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))) :
    IsOpen {σ : Gal(Ω/K) | Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ p.left = p.left} := by
  let e := fieldSpecPointHom K Ω L p
  let E := e.fieldRange
  letI : FiniteDimensional K E :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField e).toLinearEquiv
  have hset : {σ : Gal(Ω/K) | Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ p.left = p.left} =
      (E.fixingSubgroup : Set Gal(Ω/K)) := by
    ext σ
    constructor
    · intro h
      apply (IntermediateField.mem_fixingSubgroup_iff E σ).mpr
      rintro _ ⟨a, rfl⟩
      exact (congrArg (fun r : L →ₐ[K] Ω ↦ r a)
        (fieldSpecPointHom_precomp K Ω L σ p p h.symm)).symm
    · intro h
      have hfix := (IntermediateField.mem_fixingSubgroup_iff E σ).mp h
      have hr : Spec.preimage p.left ≫ CommRingCat.ofHom σ.toRingHom =
          Spec.preimage p.left := by
        ext a
        exact hfix (e a) ⟨a, rfl⟩
      have hp : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ p.left =
          Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (Spec.preimage p.left) :=
        congrArg (fun r ↦ Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ r)
          (Spec.map_preimage p.left).symm
      exact hp.trans ((Spec.map_comp _ _).symm.trans
        ((congrArg Spec.map hr).trans (Spec.map_preimage p.left)))
  rw [hset]
  exact IntermediateField.fixingSubgroup_isOpen E

/-- A geometric point of an étale object over a field has an open Galois stabilizer;
factor through its actual finite residue-field component. -/
theorem geometricPoint_stabilizer_isOpen (K Ω : Type u)
    [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
    (U : (Spec (.of K)).Etale)
    (x : (Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).fiber.obj U) :
    IsOpen {σ : Gal(Ω/K) | Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.left = x.left} := by
  let y := x.left (default : Spec (.of Ω))
  let L := U.left.residueField y
  let j := U.left.fromSpecResidueField y
  letI : IsOpenImmersion j := OverField.component_isOpenImmersion U y
  have hrange : Set.range x.left ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    refine ⟨default, ?_⟩
    exact (Scheme.fromSpecResidueField_apply (X := U.left) y _).trans
      (congrArg x.left (Subsingleton.elim (default : Spec (.of Ω)) z))
  let l : Spec (.of Ω) ⟶ Spec L := IsOpenImmersion.lift j x.left hrange
  have hl : l ≫ j = x.left := IsOpenImmersion.lift_fac _ _ _
  let f := j ≫ U.hom
  letI : Algebra K L := (Spec.preimage f).hom.toAlgebra
  have hstruct : Spec.map (CommRingCat.ofHom (algebraMap K L)) = j ≫ U.hom :=
    Spec.map_preimage f
  have hfinite : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
    rw [hstruct]
    exact OverField.componentMap_isFinite U y
  letI : FiniteDimensional K L :=
    RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp hfinite)
  let p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))) := Over.homMk l (by
    have hx : x.left ≫ U.hom = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := Over.w x
    exact (congrArg (fun r ↦ l ≫ r) hstruct).trans
      ((Category.assoc l j U.hom).symm.trans ((congrArg (fun r ↦ r ≫ U.hom) hl).trans hx)))
  have hset : {σ : Gal(Ω/K) | Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.left = x.left} =
      {σ : Gal(Ω/K) | Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ p.left = p.left} := by
    ext σ
    constructor
    · intro h
      apply (cancel_mono j).mp
      have hcomp : (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ l) ≫ j =
          Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.left :=
        (Category.assoc _ _ _).trans
          (congrArg (fun r ↦ Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ r) hl)
      exact hcomp.trans (h.trans hl.symm)
    · intro h
      have hcomp : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.left =
          (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ l) ≫ j :=
        (congrArg (fun r ↦ Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ r) hl.symm).trans
          (Category.assoc _ _ _).symm
      exact hcomp.trans ((congrArg (fun r ↦ r ≫ j) h).trans hl)
  rw [hset]
  exact fieldSpecPoint_stabilizer_isOpen K Ω L p

/-- Two embeddings into a normal extension differ by an automorphism of that extension. -/
theorem normal_algHom_orbit
    (K Ω L : Type u) [Field K] [Field Ω] [Field L]
    [Algebra K Ω] [Normal K Ω] [Algebra K L] (f g : L →ₐ[K] Ω) :
    ∃ σ : Gal(Ω/K), σ.toAlgHom.comp f = g := by
  letI : Algebra L Ω := f.toRingHom.toAlgebra
  letI : IsScalarTower K L Ω := IsScalarTower.of_algHom f
  let q : Ω →ₐ[K] Ω := g.liftNormal Ω
  refine ⟨AlgEquiv.ofBijective q (AlgHom.normal_bijective K Ω Ω q), ?_⟩
  ext x
  exact AlgHom.liftNormal_commutes g Ω x

/-- The Galois action is transitive on the geometric lifts of a field spectrum. -/
theorem fieldSpec_point_pretransitive
    (K Ω L : Type u) [Field K] [Field Ω] [Field L]
    [Algebra K Ω] [Normal K Ω] (f : Spec (.of L) ⟶ Spec (.of K))
    (x y : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶ Over.mk f) :
    ∃ σ : Gal(Ω/K), Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.left = y.left := by
  letI : Algebra K L := (Spec.preimage f).hom.toAlgebra
  let e (p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶ Over.mk f) :
      L →ₐ[K] Ω :=
    { toRingHom := (Spec.preimage p.left).hom
      commutes' := fun a ↦ by
        have h : Spec.preimage f ≫ Spec.preimage p.left =
            CommRingCat.ofHom (algebraMap K Ω) := by
          apply Spec.map_injective
          rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
          exact Over.w p
        exact congrArg (fun r : CommRingCat.of K ⟶ CommRingCat.of Ω ↦ r.hom a) h }
  obtain ⟨σ, hσ⟩ := normal_algHom_orbit K Ω L (e x) (e y)
  refine ⟨σ, ?_⟩
  have hr : Spec.preimage x.left ≫ CommRingCat.ofHom σ.toRingHom =
      Spec.preimage y.left := by
    ext a
    exact congrArg (fun r : L →ₐ[K] Ω ↦ r a) hσ
  calc
    _ = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (Spec.preimage x.left) :=
      congrArg (fun r ↦ Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ r)
        (Spec.map_preimage x.left).symm
    _ = Spec.map (Spec.preimage x.left ≫ CommRingCat.ofHom σ.toRingHom) :=
      (Spec.map_comp _ _).symm
    _ = Spec.map (Spec.preimage y.left) := congrArg Spec.map hr
    _ = y.left := Spec.map_preimage y.left

/-- Precomposition by a Galois automorphism on the `Spec Ksep`-points of an étale scheme
over `Spec K`. -/
noncomputable def galoisPointAction
    (K Ksep : Type u) [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
    (X : Scheme.Etale (Spec (.of K))) (σ : Gal(Ksep/K))
    (x : (@Scheme.pointSmallEtale (Spec (.of K)) Ksep inferInstance
      (IsSepClosure.sep_closed K)
      (Spec.map (CommRingCat.ofHom (algebraMap K Ksep)))).fiber.obj X) :
    (@Scheme.pointSmallEtale (Spec (.of K)) Ksep inferInstance
      (IsSepClosure.sep_closed K)
      (Spec.map (CommRingCat.ofHom (algebraMap K Ksep)))).fiber.obj X :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.left) (w := by
    change (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.left) ≫ X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K Ksep))
    calc
      _ = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (x.left ≫ X.hom) :=
        Category.assoc _ _ _
      _ = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K Ksep)) :=
        congrArg (fun f ↦ Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ f) (Over.w x)
      _ = _ := by
        rw [← Spec.map_comp]
        congr 1
        ext a
        exact σ.commutes a)

/-- The identity field automorphism fixes each specified geometric lift. -/
@[simp]
theorem galoisPointAction_one
    (K Ksep : Type u) [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
    (X : Scheme.Etale (Spec (.of K)))
    (x : (@Scheme.pointSmallEtale (Spec (.of K)) Ksep inferInstance
      (IsSepClosure.sep_closed K)
      (Spec.map (CommRingCat.ofHom (algebraMap K Ksep)))).fiber.obj X) :
    galoisPointAction K Ksep X 1 x = x := by
  apply Over.OverMorphism.ext
  change Spec.map (𝟙 (CommRingCat.of Ksep)) ≫ x.left = x.left
  simp

/-- Composition of field automorphisms gives the prescribed left action on lifts. -/
theorem galoisPointAction_mul
    (K Ksep : Type u) [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
    (X : Scheme.Etale (Spec (.of K))) (σ τ : Gal(Ksep/K))
    (x : (@Scheme.pointSmallEtale (Spec (.of K)) Ksep inferInstance
      (IsSepClosure.sep_closed K)
      (Spec.map (CommRingCat.ofHom (algebraMap K Ksep)))).fiber.obj X) :
    galoisPointAction K Ksep X (σ * τ) x =
      galoisPointAction K Ksep X σ (galoisPointAction K Ksep X τ x) := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (σ * τ).toRingHom) ≫ x.left =
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ x.left)
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

/-- The geometric-fiber functor from schemes étale over `Spec K` to discrete continuous
actions of `Gal(Ksep/K)` on their `Spec Ksep`-points. -/
noncomputable def galoisFiber
    (K Ksep : Type u) [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep] :
    Scheme.Etale (Spec (.of K)) ⥤ DiscreteContAction TopCat Gal(Ksep/K) :=
  letI : IsSepClosed Ksep := IsSepClosure.sep_closed K
  let s : Spec (.of Ksep) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K Ksep))
  { obj := fun X ↦
      let A : Action TopCat Gal(Ksep/K) :=
        { V := TopCat.discrete.obj
            ((@Scheme.pointSmallEtale (Spec (.of K)) Ksep inferInstance
              (IsSepClosure.sep_closed K) s).fiber.obj X)
          ρ :=
            { toFun := fun σ ↦
                @TopCat.ofHom _ _ ⊥ ⊥
                  (@ContinuousMap.mk _ _ ⊥ ⊥ (galoisPointAction K Ksep X σ)
                    continuous_bot),
              map_one' := by
                apply TopCat.ext
                intro x
                exact galoisPointAction_one K Ksep X x
              map_mul' := by
                intro σ τ
                apply TopCat.ext
                intro x
                exact galoisPointAction_mul K Ksep X σ τ x } }
      ⟨⟨A, (by
          letI : DiscreteTopology ((forget₂ (Action TopCat Gal(Ksep/K)) TopCat).obj A) := ⟨rfl⟩
          apply continuousSMul_iff_stabilizer_isOpen.mpr
          intro x
          change IsOpen {σ : Gal(Ksep/K) | galoisPointAction K Ksep X σ x = x}
          have hset : {σ : Gal(Ksep/K) | galoisPointAction K Ksep X σ x = x} =
              {σ : Gal(Ksep/K) | Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.left = x.left} := by
            ext σ
            constructor
            · intro h
              exact congrArg Over.Hom.left h
            · intro h
              exact Over.OverMorphism.ext h
          rw [hset]
          exact geometricPoint_stabilizer_isOpen K Ksep X x)⟩,
        (by exact ⟨rfl⟩)⟩
    map := fun {X Y} f ↦
      ObjectProperty.homMk <| ObjectProperty.homMk
        { hom := @TopCat.ofHom _ _ ⊥ ⊥
            (@ContinuousMap.mk _ _ ⊥ ⊥
              ((@Scheme.pointSmallEtale (Spec (.of K)) Ksep inferInstance
                (IsSepClosure.sep_closed K) s).fiber.map f) continuous_bot),
          comm := fun σ ↦ by
            apply TopCat.ext
            intro x
            apply Over.OverMorphism.ext
            exact Category.assoc _ _ _ }
    map_id := by
      intro X
      apply ObjectProperty.hom_ext
      apply ObjectProperty.hom_ext
      apply Action.hom_injective
      ext x
      change x ≫ (Etale.forget (Spec (.of K))).map (𝟙 X) = x
      simp
    map_comp := by
      intro X Y Z f g
      apply ObjectProperty.hom_ext
      apply ObjectProperty.hom_ext
      apply Action.hom_injective
      ext x
      change x ≫ (Etale.forget (Spec (.of K))).map (f ≫ g) =
        (x ≫ (Etale.forget (Spec (.of K))).map f) ≫ (Etale.forget (Spec (.of K))).map g
      simp }

/-- The underlying discrete topological space of `galoisFiber` is the canonical
`pointSmallEtale` fiber of `Spec Ksep ⟶ Spec K`. -/
theorem galoisFiber_obj_carrier
    (K Ksep : Type u) [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
    (X : Scheme.Etale (Spec (.of K))) :
    ((galoisFiber K Ksep).obj X).obj.obj.V =
      TopCat.discrete.obj
        ((@Scheme.pointSmallEtale (Spec (.of K)) Ksep inferInstance
          (IsSepClosure.sep_closed K)
          (Spec.map (CommRingCat.ofHom (algebraMap K Ksep)))).fiber.obj X) := rfl

/-- The Galois action on a geometric point is precomposition with the scheme automorphism
induced by the corresponding automorphism of `Ksep`. -/
theorem galoisFiber_smul_apply
    (K Ksep : Type u) [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
    (X : Scheme.Etale (Spec (.of K))) (σ : Gal(Ksep/K))
    (x : (@Scheme.pointSmallEtale (Spec (.of K)) Ksep inferInstance
      (IsSepClosure.sep_closed K)
      (Spec.map (CommRingCat.ofHom (algebraMap K Ksep)))).fiber.obj X) :
    ConcreteCategory.hom (((galoisFiber K Ksep).obj X).obj.obj.ρ σ) x =
      galoisPointAction K Ksep X σ x := rfl

/-- The map on geometric fibers induced by an étale morphism is postcomposition. -/
theorem galoisFiber_map_apply
    (K Ksep : Type u) [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
    {X Y : Scheme.Etale (Spec (.of K))} (f : X ⟶ Y)
    (x : (@Scheme.pointSmallEtale (Spec (.of K)) Ksep inferInstance
      (IsSepClosure.sep_closed K)
      (Spec.map (CommRingCat.ofHom (algebraMap K Ksep)))).fiber.obj X) :
    ((CategoryTheory.forget₂ (DiscreteContAction TopCat Gal(Ksep/K)) TopCat).map
      ((galoisFiber K Ksep).map f)) x =
      x ≫ (Scheme.Etale.forget (Spec (.of K))).map f := rfl

end AlgebraicGeometry.Scheme.Etale

end
