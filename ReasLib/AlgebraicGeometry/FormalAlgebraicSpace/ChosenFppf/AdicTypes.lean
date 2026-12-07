module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.RingTheory.Topology.Adic.Complete
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Basic

/-!
# Adic* and locally adic* formal algebraic spaces

An affine formal algebraic space is adic* when it arises as the directed
colimit of `Spec (A ⧸ I ^ (n + 1))` for an adic ring `A` with a finitely
generated ideal of definition, with bonding maps the canonical power
quotients. A formal algebraic space is locally adic* when every étale
affine chart that is representable by algebraic spaces is adic*.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite TopologicalRing

noncomputable section

universe u v

namespace AlgebraicGeometry

/-- An `ℕ`-indexed diagram of affine objects with thickening transitions has
sheaf colimit isomorphic to `X`. -/
def IsNatDirectedAffineThickeningColimit {𝒮 : ChosenBigFppfSite.{u, v}}
    {S : 𝒮.carrier} [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    (D : ℕ ⥤ 𝒮.bigAffineSite S)
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) : Prop :=
  (∀ {i j : ℕ} (f : i ⟶ j),
      IsThickening ((𝒮.bigAffineToScheme S).map (D.map f))) ∧
    ∃ (c : Cocone
        (D ⋙ 𝒮.bigAffineInclusion S ⋙
          (𝒮.bigTopology S).sheafifiedRepresentableFunctor)),
      Nonempty (IsColimit c) ∧ Nonempty (X ≅ c.pt)

/-- The `ℕ`-indexed thickening colimit predicate unpacks as thickening
transitions together with a sheaf colimit isomorphic to `X`. -/
theorem isNatDirectedAffineThickeningColimit_iff
    {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    (D : ℕ ⥤ 𝒮.bigAffineSite S)
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) :
    IsNatDirectedAffineThickeningColimit D X ↔
      (∀ {i j : ℕ} (f : i ⟶ j),
          IsThickening ((𝒮.bigAffineToScheme S).map (D.map f))) ∧
        ∃ (c : Cocone
            (D ⋙ 𝒮.bigAffineInclusion S ⋙
              (𝒮.bigTopology S).sheafifiedRepresentableFunctor)),
          Nonempty (IsColimit c) ∧ Nonempty (X ≅ c.pt) := Iff.rfl

/-- An `ℕ`-indexed diagram presents a sheaf as `Spf(A)` for an adic ring with a
finitely generated ideal of definition: it is a directed affine thickening
colimit, and the stage isomorphisms identify bonding maps with `Spec` of the
canonical quotients `A ⧸ I ^ (j + 1) →+* A ⧸ I ^ (i + 1)`. -/
def IsAdicPowerPresentation {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    {A : Type u} [CommRing A] [TopologicalSpace A] [IsAdicRing A]
    (I : Ideal A) (D : ℕ ⥤ 𝒮.bigAffineSite S)
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v)))
    (e : ∀ n, ((𝒮.bigAffineToScheme S).obj (D.obj n)) ≅
      Spec (CommRingCat.of (A ⧸ I ^ (n + 1)))) : Prop :=
  I.FG ∧ TopologicalRing.Ideal.IsIdealOfDefinition I ∧
    IsNatDirectedAffineThickeningColimit D X ∧
      ∀ {i j : ℕ} (f : i ⟶ j),
        CommSq ((𝒮.bigAffineToScheme S).map (D.map f)) (e i).hom (e j).hom
          (Spec.map (CommRingCat.ofHom
            (Ideal.Quotient.factorPow I (Nat.succ_le_succ (leOfHom f)))))

/-- An adic power presentation unpacks as a finitely generated topological
ideal of definition, an `ℕ`-indexed directed affine thickening colimit, and
commuting quotient squares on stages. -/
theorem isAdicPowerPresentation_iff {𝒮 : ChosenBigFppfSite.{u, v}}
    {S : 𝒮.carrier} [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    {A : Type u} [CommRing A] [TopologicalSpace A] [IsAdicRing A]
    (I : Ideal A) (D : ℕ ⥤ 𝒮.bigAffineSite S)
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v)))
    (e : ∀ n, ((𝒮.bigAffineToScheme S).obj (D.obj n)) ≅
      Spec (CommRingCat.of (A ⧸ I ^ (n + 1)))) :
    IsAdicPowerPresentation I D X e ↔
      I.FG ∧ TopologicalRing.Ideal.IsIdealOfDefinition I ∧
        IsNatDirectedAffineThickeningColimit D X ∧
          ∀ {i j : ℕ} (f : i ⟶ j),
            CommSq ((𝒮.bigAffineToScheme S).map (D.map f)) (e i).hom (e j).hom
              (Spec.map (CommRingCat.ofHom
                (Ideal.Quotient.factorPow I
                  (Nat.succ_le_succ (leOfHom f))))) := Iff.rfl

/-- An adic power presentation is an `ℕ`-indexed directed affine thickening
colimit. -/
theorem IsAdicPowerPresentation.isNatDirectedAffineThickeningColimit
    {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    {A : Type u} [CommRing A] [TopologicalSpace A] [IsAdicRing A]
    {I : Ideal A} {D : ℕ ⥤ 𝒮.bigAffineSite S}
    {X : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    {e : ∀ n, ((𝒮.bigAffineToScheme S).obj (D.obj n)) ≅
      Spec (CommRingCat.of (A ⧸ I ^ (n + 1)))}
    (h : IsAdicPowerPresentation I D X e) :
    IsNatDirectedAffineThickeningColimit D X := h.2.2.1

/-- Stage bonding maps in an adic power presentation are `Spec` of the
canonical power quotients. -/
theorem IsAdicPowerPresentation.commSq {𝒮 : ChosenBigFppfSite.{u, v}}
    {S : 𝒮.carrier} [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    {A : Type u} [CommRing A] [TopologicalSpace A] [IsAdicRing A]
    {I : Ideal A} {D : ℕ ⥤ 𝒮.bigAffineSite S}
    {X : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    {e : ∀ n, ((𝒮.bigAffineToScheme S).obj (D.obj n)) ≅
      Spec (CommRingCat.of (A ⧸ I ^ (n + 1)))}
    (h : IsAdicPowerPresentation I D X e) {i j : ℕ} (f : i ⟶ j) :
    CommSq ((𝒮.bigAffineToScheme S).map (D.map f)) (e i).hom (e j).hom
      (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.factorPow I (Nat.succ_le_succ (leOfHom f))))) :=
  h.2.2.2 f


/-- An affine formal algebraic space is adic* when it is the colimit of the
`ℕ`-indexed thickening system `Spec (A ⧸ I ^ (n + 1))` for an adic ring with a
finitely generated ideal of definition, with transition maps the canonical
power quotients. -/
class IsAdicStar {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) : Prop
    extends IsAffineFormalAlgebraicSpace X where
  /-- There is an adic presentation of `X` by successive quotients of a
  finitely generated ideal of definition, identified on objects and bonding
  maps. -/
  exists_adic_colimit :
    ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A) (_ : IsAdicRing A)
      (I : Ideal A) (D : ℕ ⥤ 𝒮.bigAffineSite S)
      (e : ∀ n, ((𝒮.bigAffineToScheme S).obj (D.obj n)) ≅
        Spec (CommRingCat.of (A ⧸ I ^ (n + 1)))),
        IsAdicPowerPresentation I D X e

namespace IsAdicStar

/-- A sheaf satisfying the fixed-site presentation condition is an adic*
affine formal algebraic space if it has an adic `ℕ`-indexed presentation
whose transitions are the canonical power quotients. -/
theorem of {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    {X : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    [ChosenBigFppfSite.IsCoequalizerOfRepresentables X]
    (A : Type u) [CommRing A] [TopologicalSpace A] [IsAdicRing A]
    (I : Ideal A) (D : ℕ ⥤ 𝒮.bigAffineSite S)
    (e : ∀ n, ((𝒮.bigAffineToScheme S).obj (D.obj n)) ≅
      Spec (CommRingCat.of (A ⧸ I ^ (n + 1))))
    (h : IsAdicPowerPresentation I D X e) : IsAdicStar X := by
  have hD : IsDirectedAffineThickeningColimit D X :=
    ⟨inferInstance, h.isNatDirectedAffineThickeningColimit⟩
  letI : IsDirected (ULift.{max u v} ℕ) (· ≤ ·) :=
    ⟨fun i j ↦ ⟨⟨max i.down j.down⟩, le_max_left _ _, le_max_right _ _⟩⟩
  exact
    { toIsAffineFormalAlgebraicSpace :=
        { toIsCoequalizerOfRepresentables := inferInstance
          exists_colimit := ⟨ULift.{max u v} ℕ, inferInstance, inferInstance,
            ULift.orderIso.equivalence.functor ⋙ D, hD.reindex ULift.orderIso⟩ }
      exists_adic_colimit :=
        ⟨A, inferInstance, inferInstance, inferInstance, I, D, e, h⟩ }

/-- An adic* affine formal algebraic space admits an adic `ℕ`-indexed
presentation by successive quotients, with bonding maps identified with
`Spec` of the canonical power quotients. -/
theorem spec {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) [IsAdicStar X] :
    ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A) (_ : IsAdicRing A)
      (I : Ideal A) (D : ℕ ⥤ 𝒮.bigAffineSite S)
      (e : ∀ n, ((𝒮.bigAffineToScheme S).obj (D.obj n)) ≅
        Spec (CommRingCat.of (A ⧸ I ^ (n + 1)))),
        IsAdicPowerPresentation I D X e := IsAdicStar.exists_adic_colimit

/-- An affine formal algebraic space is adic* iff it admits an adic `ℕ`-indexed
presentation by successive quotients with canonical bonding maps. -/
theorem iff {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) :
    IsAdicStar X ↔
      IsAffineFormalAlgebraicSpace X ∧
        ∃ (A : Type u) (_ : CommRing A) (_ : TopologicalSpace A)
          (_ : IsAdicRing A) (I : Ideal A) (D : ℕ ⥤ 𝒮.bigAffineSite S)
          (e : ∀ n, ((𝒮.bigAffineToScheme S).obj (D.obj n)) ≅
            Spec (CommRingCat.of (A ⧸ I ^ (n + 1)))),
            IsAdicPowerPresentation I D X e := by
  constructor
  · intro h
    exact ⟨h.toIsAffineFormalAlgebraicSpace, h.exists_adic_colimit⟩
  · rintro ⟨hAffine, hPresentation⟩
    exact
      { toIsAffineFormalAlgebraicSpace := hAffine
        exists_adic_colimit := hPresentation }

/-- The sheafified representable of an affine object of `(Sch/S)_fppf` is
adic*. -/
instance instSheafifiedRepresentable {𝒮 : ChosenBigFppfSite.{u, v}}
    {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (U : 𝒮.bigAffineSite S) :
    IsAdicStar
      ((𝒮.bigTopology S).sheafifiedRepresentable
        ((𝒮.bigAffineInclusion S).obj U)) := by
  let V := (𝒮.bigAffineToScheme S).obj U
  letI : IsAffine V := U.property
  let A : Type u := Γ(V, ⊤)
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  letI : IsAdicRing A :=
    { toIsTopologicalRing := inferInstance
      exists_ideal_isAdicComplete :=
        ⟨⊥, is_bot_adic_iff.mpr inferInstance, inferInstance⟩ }
  let D : ℕ ⥤ 𝒮.bigAffineSite S := (Functor.const ℕ).obj U
  let X := (𝒮.bigTopology S).sheafifiedRepresentable
    ((𝒮.bigAffineInclusion S).obj U)
  letI : IsCoequalizerOfRepresentables X :=
    { exists_presentation := ⟨(𝒮.bigAffineInclusion S).obj U,
        (𝒮.bigAffineInclusion S).obj U, 𝟙 X,
        inv (pullback.fst (𝟙 X) (𝟙 X)), inferInstance, inferInstance⟩ }
  let q (n : ℕ) : A ⧸ (⊥ : Ideal A) ^ (n + 1) ≃+* A :=
    (Ideal.quotEquivOfEq (by simp)).trans (RingEquiv.quotientBot A)
  let e (n : ℕ) : (𝒮.bigAffineToScheme S).obj (D.obj n) ≅
      Spec (CommRingCat.of (A ⧸ (⊥ : Ideal A) ^ (n + 1))) :=
    V.isoSpec ≪≫ Scheme.Spec.mapIso (q n).toCommRingCatIso.op
  let F := D ⋙ 𝒮.bigAffineInclusion S ⋙
    (𝒮.bigTopology S).sheafifiedRepresentableFunctor
  let c : Cocone F :=
    { pt := X
      ι := { app := fun _ ↦ 𝟙 X
             naturality := by
               intro i j f
               change (𝒮.bigTopology S).sheafifiedRepresentableFunctor.map
                   ((𝒮.bigAffineInclusion S).map (𝟙 U)) ≫ 𝟙 X = 𝟙 X ≫ 𝟙 X
               rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
               rfl } }
  have hc : IsColimit c :=
    { desc := fun s ↦ s.ι.app 0
      fac := by
        intro s j
        have h := s.w (homOfLE (Nat.zero_le j))
        change (𝒮.bigTopology S).sheafifiedRepresentableFunctor.map
            ((𝒮.bigAffineInclusion S).map (𝟙 U)) ≫ s.ι.app j = s.ι.app 0 at h
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp] at h
        change 𝟙 X ≫ s.ι.app 0 = s.ι.app j
        rw [Category.id_comp]
        exact h.symm
      uniq := by
        intro s m hm
        have h := hm 0
        change 𝟙 X ≫ m = s.ι.app 0 at h
        simpa only [Category.id_comp] using h }
  apply IsAdicStar.of A (⊥ : Ideal A) D e
  refine ⟨Submodule.fg_bot, ?_, ⟨?_, c, ⟨hc⟩, ⟨Iso.refl X⟩⟩, ?_⟩
  · refine ⟨isOpen_discrete _, ?_, inferInstance, inferInstance⟩
    intro W hW
    refine ⟨1, ?_⟩
    simpa using Set.singleton_subset_iff.mpr (mem_of_mem_nhds hW)
  · intro i j f
    change IsThickening ((𝒮.bigAffineToScheme S).map (𝟙 U))
    rw [CategoryTheory.Functor.map_id]
    infer_instance
  · intro i j f
    have hq : CommRingCat.ofHom (q j).toRingHom =
        CommRingCat.ofHom (Ideal.Quotient.factorPow (⊥ : Ideal A)
          (Nat.succ_le_succ (leOfHom f))) ≫
          CommRingCat.ofHom (q i).toRingHom := by
      apply CommRingCat.hom_ext
      apply Ideal.Quotient.ringHom_ext
      ext a
      simp [q, Ideal.Quotient.factorPow]
    refine ⟨?_⟩
    change (𝒮.bigAffineToScheme S).map (𝟙 U) ≫
        (V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (q j).toRingHom)) =
      (V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (q i).toRingHom)) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.factorPow (⊥ : Ideal A)
          (Nat.succ_le_succ (leOfHom f))))
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
      ← Spec.map_comp, hq]

end IsAdicStar

/-- A formal algebraic space is locally adic* when every morphism from an
affine formal algebraic space that is representable by algebraic spaces and
étale has adic* source. -/
class IsLocallyAdicStar {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) : Prop
    extends IsFormalAlgebraicSpace X where
  /-- Every representable étale morphism from an affine formal algebraic space
  has adic* source. -/
  of_etale_affine : ∀ {Y : Sheaf (𝒮.bigTopology S) (Type (max u v))} (f : Y ⟶ X),
    IsAffineFormalAlgebraicSpace Y →
      etale f → IsAdicStar Y

namespace IsLocallyAdicStar

/-- Locally adic* unpacks as a formal algebraic space whose affine étale atlas
objects are adic*. -/
theorem iff_atlas {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) :
    IsLocallyAdicStar X ↔
      IsFormalAlgebraicSpace X ∧
        ∃ (ι : Type (max u v))
          (X_ : ι → Sheaf (𝒮.bigTopology S) (Type (max u v)))
          (π : ∀ i, X_ i ⟶ X) (c : Cofan X_) (hc : IsColimit c),
            (∀ i, IsAffineFormalAlgebraicSpace (X_ i)) ∧
              (∀ i, etale (π i)) ∧
                Sheaf.IsLocallySurjective (Cofan.IsColimit.desc hc π) ∧
                  ∀ i, IsAdicStar (X_ i) := sorry

set_option backward.isDefEq.respectTransparency false in
/-- An adic* affine formal algebraic space is locally adic*, by the singleton
identity atlas and the atlas criterion. -/
instance ofAdicStar {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) [IsAdicStar X] :
    IsLocallyAdicStar X := by
  let c : Cofan (fun _ : PUnit.{max u v + 1} ↦ X) :=
    Cofan.mk X (fun _ ↦ 𝟙 X)
  let hc : IsColimit c := Cofan.isColimitMkOfUnique (Iso.refl X) _
  apply (iff_atlas X).mpr
  refine ⟨inferInstance, PUnit.{max u v + 1}, fun _ ↦ X, fun _ ↦ 𝟙 X,
    c, hc, fun _ ↦ inferInstance, fun _ ↦ ⟨?_, ?_⟩, ?_, fun _ ↦ inferInstance⟩
  · intro U ξ
    let e := (asIso (pullback.fst ξ (𝟙 X))).symm
    have hU : IsAlgebraicSpace ((𝒮.bigTopology S).sheafifiedRepresentable U) :=
      inferInstance
    refine ⟨?_, ?_⟩
    · exact ((𝒮.bigTopology S).sheafifiedRepresentableFunctor.relativelyRepresentable.arrow_mk_iso_iff
        (Arrow.isoMk e (prod.mapIso e e) (prod.diag_map e.hom).symm)).mp
          hU.representableDiagonal
    · obtain ⟨V, p, hp, hsurj⟩ := hU.atlas
      refine ⟨V, p ≫ e.hom, ?_, ?_⟩
      · exact MorphismProperty.RespectsIso.postcomp
          ((MorphismProperty.inverseImage (@Etale) (𝒮.bigToScheme S)).relative
            (𝒮.bigTopology S).sheafifiedRepresentableFunctor) e.hom p hp
      · letI := hsurj
        infer_instance
  · intro U ξ V φ hφ
    exact MorphismProperty.RespectsIso.postcomp
      ((MorphismProperty.inverseImage (@Etale) (𝒮.bigToScheme S)).relative
        (𝒮.bigTopology S).sheafifiedRepresentableFunctor) (pullback.fst ξ (𝟙 X)) φ hφ
  · have hdesc : Cofan.IsColimit.desc hc (fun _ ↦ 𝟙 X) = 𝟙 X := by
      have h := Cofan.IsColimit.fac hc (fun _ ↦ 𝟙 X) PUnit.unit
      change 𝟙 X ≫ Cofan.IsColimit.desc hc (fun _ ↦ 𝟙 X) = 𝟙 X at h
      simpa only [Category.id_comp] using h
    rw [hdesc]
    exact Sheaf.isLocallySurjective_of_iso (𝟙 X)

/-- A locally adic* formal algebraic space has every representable étale affine
chart adic*. -/
theorem spec {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) [IsLocallyAdicStar X]
    {Y : Sheaf (𝒮.bigTopology S) (Type (max u v))} (f : Y ⟶ X)
    (hY : IsAffineFormalAlgebraicSpace Y)
    (het : etale f) :
    IsAdicStar Y := IsLocallyAdicStar.of_etale_affine f hY het

end IsLocallyAdicStar

end AlgebraicGeometry
