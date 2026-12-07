module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Adjunction.Unique

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u v w

namespace AlgebraicGeometry.Scheme

variable {U X : Scheme.{u}}

/-- Composition with an étale morphism `j : U ⟶ X` sends the small étale site of
`U` to the small étale site of `X`. -/
abbrev etaleRestriction (j : U ⟶ X) [Etale j] : U.Etale ⥤ X.Etale :=
  MorphismProperty.Over.map (P := @Etale) (Q := (⊤ : MorphismProperty Scheme))
    (f := j) (inferInstance : Etale j)

/-- The étale site restriction functor is induced by composition with the
étale morphism. -/
theorem etaleRestriction_def (j : U ⟶ X) [Etale j] :
    etaleRestriction j =
      MorphismProperty.Over.map (P := @Etale) (Q := (⊤ : MorphismProperty Scheme))
        (f := j) (inferInstance : Etale j) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Composition with an étale morphism is continuous for the small étale
topologies. -/
instance etaleRestriction_isContinuous (j : U ⟶ X) [Etale j] :
    Functor.IsContinuous (etaleRestriction j) U.smallEtaleTopology X.smallEtaleTopology := by
  apply Functor.isContinuous_of_coverPreserving (K := X.smallEtaleTopology)
  · constructor
    intro ℱ Z T x hx Y₁ Y₂ W f₁ f₂ g₁ g₂ hg₁ hg₂ h
    have hEtale : Etale (f₁.left ≫ Y₁.hom) := by
      have hcomp : Etale ((f₁.left ≫ Y₁.hom) ≫ j) := by
        rw [Category.assoc]
        change Etale (f₁.left ≫ (Y₁.hom ≫ j))
        have hf := MorphismProperty.Over.w f₁
        change f₁.left ≫ (Y₁.hom ≫ j) = W.hom at hf
        rw [hf]
        infer_instance
      exact MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale)
        (f₁.left ≫ Y₁.hom) j (show Etale j from inferInstance) hcomp
    let W' : U.Etale := MorphismProperty.Over.mk (⊤ : MorphismProperty Scheme)
      (f₁.left ≫ Y₁.hom) hEtale
    have hh := congrArg (fun q => q.left) h
    change f₁.left ≫ g₁.left = f₂.left ≫ g₂.left at hh
    let g₁' : W' ⟶ Y₁ := MorphismProperty.Over.homMk f₁.left
    let g₂' : W' ⟶ Y₂ := MorphismProperty.Over.homMk f₂.left (by
      change f₂.left ≫ Y₂.hom = f₁.left ≫ Y₁.hom
      rw [← MorphismProperty.Over.w g₂, ← MorphismProperty.Over.w g₁]
      exact congrArg (fun q => q ≫ Z.hom) hh.symm)
    let e : (etaleRestriction j).obj W' ≅ W :=
      MorphismProperty.Over.isoMk (Iso.refl _) (by
        change W.hom = (f₁.left ≫ Y₁.hom) ≫ j
        rw [Category.assoc]
        exact (MorphismProperty.Over.w f₁).symm)
    have hf₁ : e.inv ≫ (etaleRestriction j).map g₁' = f₁ := by
      apply MorphismProperty.Over.Hom.ext
      rfl
    have hf₂ : e.inv ≫ (etaleRestriction j).map g₂' = f₂ := by
      apply MorphismProperty.Over.Hom.ext
      rfl
    have hx' := hx g₁' g₂' hg₁ hg₂ (by
      apply MorphismProperty.Over.Hom.ext
      exact hh)
    rw [← hf₁, ← hf₂]
    simp only [op_comp, Functor.map_comp, types_comp_apply]
    exact congrArg (fun q => ℱ.obj.map e.inv.op q) hx'
  · constructor
    intro Y R hR
    obtain ⟨𝒰, hOver, hEtale, hle⟩ := (mem_smallGrothendieckTopology Y R).mp hR
    let V (i : 𝒰.I₀) : U.Etale := (𝒰.X i).asOverProp U (hEtale i)
    let g (i : 𝒰.I₀) : V i ⟶ Y := (𝒰.f i).asOverProp U
    have hcover : Sieve.ofArrows (fun i ↦ (etaleRestriction j).obj (V i))
        (fun i ↦ (etaleRestriction j).map (g i)) ∈ X.smallEtaleTopology _ := by
      rw [ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
      intro y
      obtain ⟨i, z, hz⟩ := 𝒰.exists_eq y
      exact Set.mem_iUnion.mpr ⟨i, z, hz⟩
    apply X.smallEtaleTopology.superset_covering _ hcover
    apply Sieve.giGenerate.gc.le_iff_le.mpr
    intro W f hf
    obtain ⟨i⟩ := hf
    exact Sieve.image_mem_functorPushforward _ _ (hle _ _ ⟨i⟩)

/-- Composition and base change on small étale sites are canonically adjoint.
Only étaleness of `j` is needed, not that `j` is an open immersion. -/
def etaleRestrictionSiteAdjunction (j : U ⟶ X) [Etale j] :
    etaleRestriction j ⊣ smallEtalePullback j :=
  MorphismProperty.Over.mapPullbackAdj (@Etale) ⊤ j inferInstance trivial

/-- Restriction of coefficient-valued sheaves along an étale morphism is
precomposition with the opposite of composition of charts. This spelling keeps
the restriction interface available without importing extension by zero. -/
abbrev etaleSheafRestriction (j : U ⟶ X) [Etale j]
    (A : Type v) [Category.{w} A] :
    Sheaf X.smallEtaleTopology A ⥤ Sheaf U.smallEtaleTopology A :=
  (etaleRestriction j).sheafPushforwardContinuous A
    U.smallEtaleTopology X.smallEtaleTopology

/-- Restriction evaluates on the same chart, composed with `j`. -/
@[simp]
theorem etaleSheafRestriction_obj_obj (j : U ⟶ X) [Etale j]
    (A : Type v) [Category.{w} A] (F : Sheaf X.smallEtaleTopology A) (V : U.Etale) :
    ((etaleSheafRestriction j A).obj F).obj.obj (Opposite.op V) =
      F.obj.obj (Opposite.op ((etaleRestriction j).obj V)) := rfl

/-- Restrictions of sections use the original chart arrow. -/
@[simp]
theorem etaleSheafRestriction_obj_map (j : U ⟶ X) [Etale j]
    (A : Type v) [Category.{w} A] (F : Sheaf X.smallEtaleTopology A)
    {V W : U.Etale} (a : V ⟶ W) :
    ((etaleSheafRestriction j A).obj F).obj.map a.op =
      F.obj.map ((etaleRestriction j).map a).op := rfl

/-- The continuous site adjunction induces restriction left adjoint to the
usual small-étale direct image, for independent coefficient universes. -/
def etaleSheafRestrictionAdjunction (j : U ⟶ X) [Etale j]
    (A : Type v) [Category.{w} A] :
    etaleSheafRestriction j A ⊣
      (smallEtalePullback j).sheafPushforwardContinuous A
        X.smallEtaleTopology U.smallEtaleTopology :=
  (etaleRestrictionSiteAdjunction j).sheafPushforwardContinuous
    U.smallEtaleTopology X.smallEtaleTopology

set_option backward.isDefEq.respectTransparency false in
/-- On a chart, the restriction adjunction unit is restriction along the
canonical projection from its base change. -/
theorem etaleSheafRestrictionAdjunction_unit (j : U ⟶ X) [Etale j]
    (A : Type v) [Category.{w} A] (F : Sheaf X.smallEtaleTopology A) (V : X.Etale) :
    ((etaleSheafRestrictionAdjunction j A).unit.app F).hom.app (Opposite.op V) =
      F.obj.map ((etaleRestrictionSiteAdjunction j).counit.app V).op := by
  simp [etaleSheafRestrictionAdjunction]

set_option backward.isDefEq.respectTransparency false in
/-- The restriction adjunction counit is restriction along the canonical graph
of the chart's structure map. -/
theorem etaleSheafRestrictionAdjunction_counit (j : U ⟶ X) [Etale j]
    (A : Type v) [Category.{w} A] (F : Sheaf U.smallEtaleTopology A) (V : U.Etale) :
    ((etaleSheafRestrictionAdjunction j A).counit.app F).hom.app (Opposite.op V) =
      F.obj.map ((etaleRestrictionSiteAdjunction j).unit.app V).op := by
  simp [etaleSheafRestrictionAdjunction]

section InverseImageComparison

variable (j : U ⟶ X) [Etale j] (A : Type v) [Category.{w} A]
    [HasWeakSheafify U.smallEtaleTopology A]
    [∀ P : X.Etaleᵒᵖ ⥤ A, (smallEtalePullback j).op.HasLeftKanExtension P]

/-- The canonical comparison from étale restriction to small inverse image.
The target is definitionally `Sheaf.smallEtaleInverseImage j A` when that
abbreviation is imported. Both maps come from the specified adjunctions via
left-adjoint uniqueness; no isomorphism or choice of comparison is an input. -/
def etaleRestrictionIsoInverseImage :
    etaleSheafRestriction j A ≅
      (smallEtalePullback j).sheafPullback A X.smallEtaleTopology U.smallEtaleTopology :=
  (etaleSheafRestrictionAdjunction j A).leftAdjointUniq
    (smallEtalePullback_sheafAdjunction j A)

/-- The comparison carries the restriction unit to the small inverse-image unit. -/
theorem etaleRestrictionIsoInverseImage_unit (F : Sheaf X.smallEtaleTopology A) :
    (etaleSheafRestrictionAdjunction j A).unit.app F ≫
      ((smallEtalePullback j).sheafPushforwardContinuous A
        X.smallEtaleTopology U.smallEtaleTopology).map
        ((etaleRestrictionIsoInverseImage j A).hom.app F) =
      (smallEtalePullback_sheafAdjunction j A).unit.app F :=
  Adjunction.unit_leftAdjointUniq_hom_app _ _ F

set_option backward.isDefEq.respectTransparency false in
/-- The unit computation on each chart uses its canonical pullback projection. -/
theorem etaleRestrictionIsoInverseImage_unit_app
    (F : Sheaf X.smallEtaleTopology A) (V : X.Etale) :
    F.obj.map ((etaleRestrictionSiteAdjunction j).counit.app V).op ≫
      ((etaleRestrictionIsoInverseImage j A).hom.app F).hom.app
        (Opposite.op ((smallEtalePullback j).obj V)) =
      ((smallEtalePullback_sheafAdjunction j A).unit.app F).hom.app (Opposite.op V) := by
  simpa [etaleSheafRestrictionAdjunction] using
    congrArg (fun k ↦ k.hom.app (Opposite.op V))
    (etaleRestrictionIsoInverseImage_unit j A F)

set_option backward.isDefEq.respectTransparency false in
/-- On an arbitrary chart over `U`, the forward comparison is the
inverse-image unit followed by restriction along the graph of its structure map. -/
theorem etaleRestrictionIsoInverseImage_hom_app
    (F : Sheaf X.smallEtaleTopology A) (V : U.Etale) :
    ((etaleRestrictionIsoInverseImage j A).hom.app F).hom.app (Opposite.op V) =
      ((smallEtalePullback_sheafAdjunction j A).unit.app F).hom.app
          (Opposite.op ((etaleRestriction j).obj V)) ≫
        (((smallEtalePullback j).sheafPullback A
          X.smallEtaleTopology U.smallEtaleTopology).obj F).obj.map
          ((etaleRestrictionSiteAdjunction j).unit.app V).op := by
  have h := (etaleSheafRestrictionAdjunction j A).homEquiv_leftAdjointUniq_hom_app
    (smallEtalePullback_sheafAdjunction j A) F
  have h' := congrArg ((etaleSheafRestrictionAdjunction j A).homEquiv _ _).symm h
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit] at h'
  simpa [etaleSheafRestrictionAdjunction, etaleRestrictionIsoInverseImage] using
    congrArg (fun k ↦ k.hom.app (Opposite.op V)) h'

/-- The section formula followed by the inverse comparison recovers the
original section; it determines the inverse without additional choice data. -/
theorem etaleRestrictionIsoInverseImage_inv_app
    (F : Sheaf X.smallEtaleTopology A) (V : U.Etale) :
    ((smallEtalePullback_sheafAdjunction j A).unit.app F).hom.app
        (Opposite.op ((etaleRestriction j).obj V)) ≫
      (((smallEtalePullback j).sheafPullback A
        X.smallEtaleTopology U.smallEtaleTopology).obj F).obj.map
        ((etaleRestrictionSiteAdjunction j).unit.app V).op ≫
      ((etaleRestrictionIsoInverseImage j A).inv.app F).hom.app (Opposite.op V) =
      𝟙 (F.obj.obj (Opposite.op ((etaleRestriction j).obj V))) := by
  rw [← Category.assoc, ← etaleRestrictionIsoInverseImage_hom_app j A F V]
  exact congrArg (fun k ↦ k.hom.app (Opposite.op V))
    ((etaleRestrictionIsoInverseImage j A).hom_inv_id_app F)

/-- The comparison commutes with restrictions along chart arrows. -/
theorem etaleRestrictionIsoInverseImage_naturality
    (F : Sheaf X.smallEtaleTopology A) {V W : U.Etale} (a : V ⟶ W) :
    F.obj.map ((etaleRestriction j).map a).op ≫
      ((etaleRestrictionIsoInverseImage j A).hom.app F).hom.app (Opposite.op V) =
      ((etaleRestrictionIsoInverseImage j A).hom.app F).hom.app (Opposite.op W) ≫
        (((smallEtalePullback j).sheafPullback A
          X.smallEtaleTopology U.smallEtaleTopology).obj F).obj.map a.op :=
  ((etaleRestrictionIsoInverseImage j A).hom.app F).hom.naturality a.op

end InverseImageComparison

end AlgebraicGeometry.Scheme
