module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Representable.Pullback
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Surjective
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType.Fpqc
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyOfFiniteType.Fpqc
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Fpqc.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Representable.Property.Composition

/-!
# Finite type and locally finite type morphisms of formal spaces

The property is tested on the actual algebraic-space pullback along each scheme section.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

private theorem fppfPrecoverage_le_fpqcPrecoverage (S : Scheme.{u}) :
    AlgebraicSpace.fppfPrecoverage S ≤ AlgebraicSpace.fpqcPrecoverage S := by
  intro Z R hR
  obtain ⟨𝒰, rfl⟩ := R.exists_eq_preZeroHypercover
  exact (AlgebraicSpace.ofArrows_mem_fpqcPrecoverage_iff 𝒰.f).mpr
    (AlgebraicSpace.fpqcCovering_of_fppfCovering
      ((AlgebraicSpace.fppfCovering_iff_mem_precoverage 𝒰.X 𝒰.f).mpr hR))

private theorem isAlgebraicSpace_of_yoneda_iso {S : Scheme.{u}}
    {F : (Over S)ᵒᵖ ⥤ Type u} {U : Over S} (e : F ≅ yoneda.obj U) :
    AlgebraicSpace.IsAlgebraicSpace F := by
  refine ⟨(Presheaf.isSheaf_of_iso_iff e).mpr (AlgebraicSpace.ofOver_isSheaf U), ?_,
    ⟨U, e.inv, ?_, inferInstance⟩⟩
  · apply Functor.relativelyRepresentable.diag_of_map_from_obj
    intro V f
    have hf : yoneda.relativelyRepresentable (f ≫ e.hom) := by
      rw [← yoneda.map_preimage (f ≫ e.hom)]
      exact Functor.relativelyRepresentable.map _ _
    simpa using MorphismProperty.comp_mem _ _ _ hf
      (Functor.relativelyRepresentable.of_isIso yoneda e.inv)
  · refine ⟨Functor.relativelyRepresentable.of_isIso yoneda _, ?_⟩
    intro a b g fst snd h
    have : IsIso (yoneda.map snd) := h.isIso_snd_of_isIso
    have : IsIso snd := isIso_of_reflects_iso snd yoneda
    have : IsIso snd.left := inferInstanceAs (IsIso ((Over.forget S).map snd))
    change AlgebraicGeometry.Etale snd.left
    infer_instance

private theorem identityRepresentable {S : Scheme.{u}}
    {X : (Over S)ᵒᵖ ⥤ Type u} :
    AlgebraicSpace.representableByAlgebraicSpaces (𝟙 X) := by
  intro U ξ
  haveI : IsIso (pullback.fst ξ (𝟙 X)) :=
    (IsPullback.of_hasPullback ξ (𝟙 X)).isIso_fst_of_isIso
  exact isAlgebraicSpace_of_yoneda_iso (asIso (pullback.fst ξ (𝟙 X)))

private theorem presheaf_over_of_isIso (P : MorphismProperty Scheme.{u})
    [P.IsMultiplicative] [P.RespectsIso] {S : Scheme.{u}}
    {X Y : (Over S)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) [IsIso f] :
    (MorphismProperty.over (X := S) P).presheaf f := by
  letI : (MorphismProperty.over (X := S) P).IsMultiplicative := by
    rw [MorphismProperty.over_eq_inverseImage]
    infer_instance
  letI : (MorphismProperty.over (X := S) P).RespectsIso := by
    rw [MorphismProperty.over_eq_inverseImage]
    infer_instance
  exact (MorphismProperty.over (X := S) P).presheaf.of_isIso f

/-- A morphism of functors of points on schemes over `S` is locally of finite type
when it is representable by algebraic spaces and every Yoneda pullback is locally
of finite type as a morphism of algebraic spaces. -/
@[mk_iff]
class LocallyOfFiniteType {S : Scheme.{u}} {X Y : (Over S)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) : Prop where
  /-- `f` is representable by algebraic spaces. -/
  representable : AlgebraicSpace.representableByAlgebraicSpaces f
  /-- Every Yoneda pullback of `f` is locally of finite type. -/
  of_pullback :
    ∀ ⦃U : Over S⦄ (ξ : yoneda.obj U ⟶ Y),
      AlgebraicSpace.LocallyOfFiniteType
        (AlgebraicSpace.representableByAlgebraicSpaces.pullbackHom representable ξ)

namespace LocallyOfFiniteType

/-- The identity morphism of a functor of points is locally of finite type. -/
instance id {S : Scheme.{u}} {X : (Over S)ᵒᵖ ⥤ Type u} : LocallyOfFiniteType (𝟙 X) :=
  { representable := identityRepresentable (X := X)
    of_pullback := by
      intro U ξ
      apply AlgebraicSpace.LocallyOfFiniteType.of_presheaf
      haveI : IsIso (pullback.fst ξ (𝟙 X)) :=
        (IsPullback.of_hasPullback ξ (𝟙 X)).isIso_fst_of_isIso
      rw [AlgebraicSpace.representableByAlgebraicSpaces.pullbackHom_fst]
      exact presheaf_over_of_isIso (@AlgebraicGeometry.LocallyOfFiniteType)
        (pullback.fst ξ (𝟙 X)) }

/-- A locally of finite type morphism is representable by algebraic spaces,
and every Yoneda pullback is locally of finite type. -/
theorem spec {S : Scheme.{u}} {X Y : (Over S)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    [hf : LocallyOfFiniteType f] :
    AlgebraicSpace.representableByAlgebraicSpaces f ∧
      ∀ ⦃U : Over S⦄ (ξ : yoneda.obj U ⟶ Y),
        AlgebraicSpace.LocallyOfFiniteType
          (AlgebraicSpace.representableByAlgebraicSpaces.pullbackHom hf.representable ξ) :=
  ⟨hf.representable, hf.of_pullback⟩

/-- The composite of two locally of finite type morphisms of functors of points
is locally of finite type. -/
instance comp {S : Scheme.{u}} {X Y Z : (Over S)ᵒᵖ ⥤ Type u}
    (f : X ⟶ Y) (g : Y ⟶ Z) [LocallyOfFiniteType f] [LocallyOfFiniteType g] :
    LocallyOfFiniteType (f ≫ g) := by
  letI : MorphismProperty.IsLocalAtTarget
      (@AlgebraicSpace.LocallyOfFiniteType S)
      (AlgebraicSpace.fppfPrecoverage S) :=
    MorphismProperty.IsLocalAtTarget.of_le (fppfPrecoverage_le_fpqcPrecoverage S)
  have h := AlgebraicSpace.relativeAlgebraicSpaces.comp
    (P := @AlgebraicSpace.LocallyOfFiniteType S) f g
    ⟨‹LocallyOfFiniteType f›.representable, fun _ ↦ ‹LocallyOfFiniteType f›.of_pullback⟩
    ⟨‹LocallyOfFiniteType g›.representable, fun _ ↦ ‹LocallyOfFiniteType g›.of_pullback⟩
  exact ⟨h.1, h.2 h.1⟩

end LocallyOfFiniteType

/-- A morphism of functors of points on schemes over `S` is of finite type when
it is representable by algebraic spaces and every Yoneda pullback is of finite
type as a morphism of algebraic spaces. -/
@[mk_iff]
class FiniteType {S : Scheme.{u}} {X Y : (Over S)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) : Prop where
  /-- `f` is representable by algebraic spaces. -/
  representable : AlgebraicSpace.representableByAlgebraicSpaces f
  /-- Every Yoneda pullback of `f` is of finite type. -/
  of_pullback :
    ∀ ⦃U : Over S⦄ (ξ : yoneda.obj U ⟶ Y),
      AlgebraicSpace.FiniteType
        (AlgebraicSpace.representableByAlgebraicSpaces.pullbackHom representable ξ)

namespace FiniteType

/-- The identity morphism of a functor of points is of finite type. -/
instance id {S : Scheme.{u}} {X : (Over S)ᵒᵖ ⥤ Type u} : FiniteType (𝟙 X) :=
  { representable := identityRepresentable (X := X)
    of_pullback := by
      intro U ξ
      haveI : IsIso (pullback.fst ξ (𝟙 X)) :=
        (IsPullback.of_hasPullback ξ (𝟙 X)).isIso_fst_of_isIso
      let e : pullback ξ (𝟙 X) ≅ yoneda.obj U := asIso (pullback.fst ξ (𝟙 X))
      haveI : IsIso
          (AlgebraicSpace.representableByAlgebraicSpaces.pullbackHom
            (identityRepresentable (X := X)) ξ) :=
        ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
      exact
        { toQuasiCompact := AlgebraicSpace.QuasiCompact.of_isIso _
          toLocallyOfFiniteType := LocallyOfFiniteType.of_pullback ξ } }

/-- A finite-type morphism is representable by algebraic spaces, and every
Yoneda pullback is of finite type. -/
theorem spec {S : Scheme.{u}} {X Y : (Over S)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    [hf : FiniteType f] :
    AlgebraicSpace.representableByAlgebraicSpaces f ∧
      ∀ ⦃U : Over S⦄ (ξ : yoneda.obj U ⟶ Y),
        AlgebraicSpace.FiniteType
          (AlgebraicSpace.representableByAlgebraicSpaces.pullbackHom hf.representable ξ) :=
  ⟨hf.representable, hf.of_pullback⟩

/-- A finite type morphism of functors of points is locally of finite type. -/
instance instLocallyOfFiniteType {S : Scheme.{u}} {X Y : (Over S)ᵒᵖ ⥤ Type u}
    (f : X ⟶ Y) [FiniteType f] : LocallyOfFiniteType f :=
  { representable := ‹FiniteType f›.representable
    of_pullback := by
      intro U ξ
      letI : AlgebraicSpace.FiniteType
          (AlgebraicSpace.representableByAlgebraicSpaces.pullbackHom
            ‹FiniteType f›.representable ξ) := ‹FiniteType f›.of_pullback ξ
      infer_instance }

end FiniteType

/-- Finite type morphisms of functors of points are stable under composition. -/
instance finiteType_isStableUnderComposition {S : Scheme.{u}} :
    MorphismProperty.IsStableUnderComposition
      (@FiniteType S : MorphismProperty ((Over S)ᵒᵖ ⥤ Type u)) where
  comp_mem {X Y Z} f g hf hg := by
    letI : MorphismProperty.IsLocalAtTarget
        (@AlgebraicSpace.FiniteType S)
        (AlgebraicSpace.fppfPrecoverage S) :=
      MorphismProperty.IsLocalAtTarget.of_le (fppfPrecoverage_le_fpqcPrecoverage S)
    have h := AlgebraicSpace.relativeAlgebraicSpaces.comp
      (P := @AlgebraicSpace.FiniteType S) f g
      ⟨hf.representable, fun _ ↦ hf.of_pullback⟩
      ⟨hg.representable, fun _ ↦ hg.of_pullback⟩
    exact ⟨h.1, h.2 h.1⟩

/-- The composite of two finite type morphisms of functors of points is of finite type. -/
instance finiteType_comp {S : Scheme.{u}} {X Y Z : (Over S)ᵒᵖ ⥤ Type u}
    (f : X ⟶ Y) (g : Y ⟶ Z) [FiniteType f] [FiniteType g] :
    FiniteType (f ≫ g) :=
  MorphismProperty.comp_mem (@FiniteType S) f g inferInstance inferInstance

/-- Locally of finite type morphisms of functors of points are stable under composition. -/
instance locallyOfFiniteType_isStableUnderComposition {S : Scheme.{u}} :
    MorphismProperty.IsStableUnderComposition
      (@LocallyOfFiniteType S : MorphismProperty ((Over S)ᵒᵖ ⥤ Type u)) where
  comp_mem {X Y Z} f g hf hg := @LocallyOfFiniteType.comp S X Y Z f g hf hg

/-- A morphism of formal algebraic spaces is of finite type when it is locally
of finite type and the induced morphism of algebraic-space reductions is
quasi-compact. -/
@[mk_iff]
class IsFiniteType {S : Scheme.{u}} {X Y : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsFormalAlgebraicSpace Y]
    [Reduction X] [Reduction Y] (f : X ⟶ Y) : Prop
    extends LocallyOfFiniteType f where
  /-- The induced map of reductions is a quasi-compact morphism of algebraic
  spaces. -/
  map_quasiCompact : AlgebraicSpace.QuasiCompact (mapReduction f)

namespace IsFiniteType

/-- The identity morphism of a formal algebraic space is of finite type. -/
instance id {S : Scheme.{u}} {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [Reduction X] : IsFiniteType (𝟙 X) :=
  { toLocallyOfFiniteType := inferInstance
    map_quasiCompact := by
      change ReductionData.QuasiCompact
        (Reduction.toReductionData (inferInstance : Reduction X))
        (Reduction.toReductionData (inferInstance : Reduction X)) (𝟙 X)
      exact ReductionData.quasiCompact_id _ }

/-- A morphism of formal algebraic spaces is of finite type when it is locally
of finite type and the induced map of algebraic-space reductions is
quasi-compact. -/
theorem spec {S : Scheme.{u}} {X Y : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsFormalAlgebraicSpace Y]
    [Reduction X] [Reduction Y] (f : X ⟶ Y) [IsFiniteType f] :
    LocallyOfFiniteType f ∧ AlgebraicSpace.QuasiCompact (mapReduction f) :=
  ⟨inferInstance, ‹IsFiniteType f›.map_quasiCompact⟩

/-- A morphism of formal algebraic spaces is of finite type if and only if it
is representable by algebraic spaces and every scheme Yoneda pullback is of
finite type. -/
theorem iff_relativeAlgebraicSpaces {S : Scheme.{u}} {X Y : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsFormalAlgebraicSpace Y]
    [Reduction X] [Reduction Y] (f : X ⟶ Y) :
    IsFiniteType f ↔
      AlgebraicSpace.relativeAlgebraicSpaces (@AlgebraicSpace.FiniteType S) f := by
  constructor
  · intro hf
    have hq := (ReductionData.quasiCompact_iff_relativeAlgebraicSpaces
      (Reduction.toReductionData (inferInstance : Reduction X))
      (Reduction.toReductionData (inferInstance : Reduction Y)) f
      hf.representable).mp (show ReductionData.QuasiCompact
        (Reduction.toReductionData (inferInstance : Reduction X))
        (Reduction.toReductionData (inferInstance : Reduction Y)) f from hf.map_quasiCompact)
    refine ⟨hf.representable, ?_⟩
    intro ha U ξ
    exact
      { toQuasiCompact := hq.2 ha ξ
        toLocallyOfFiniteType := hf.of_pullback ξ }
  · intro hf
    refine
      { toLocallyOfFiniteType :=
          { representable := hf.1
            of_pullback := fun {_} ξ ↦ (hf.2 hf.1 ξ).toLocallyOfFiniteType }
        map_quasiCompact := ?_ }
    change ReductionData.QuasiCompact
      (Reduction.toReductionData (inferInstance : Reduction X))
      (Reduction.toReductionData (inferInstance : Reduction Y)) f
    apply (ReductionData.quasiCompact_iff_relativeAlgebraicSpaces
      (Reduction.toReductionData (inferInstance : Reduction X))
      (Reduction.toReductionData (inferInstance : Reduction Y)) f hf.1).mpr
    exact ⟨hf.1, fun ha _ ξ ↦ (hf.2 ha ξ).toQuasiCompact⟩

/-- A morphism of formal algebraic spaces is of finite type if and only if it
is of finite type in the Bootstrap-transfer sense. -/
theorem iff_finiteType {S : Scheme.{u}} {X Y : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsFormalAlgebraicSpace Y]
    [Reduction X] [Reduction Y] (f : X ⟶ Y) :
    IsFiniteType f ↔ FiniteType f := by
  rw [iff_relativeAlgebraicSpaces]
  exact
    ⟨fun hf ↦ ⟨hf.1, hf.2 hf.1⟩,
      fun hf ↦ ⟨hf.representable, fun _ ↦ hf.of_pullback⟩⟩

/-- A finite-type morphism of formal algebraic spaces is of finite type in the
Bootstrap-transfer sense. -/
instance instFiniteType {S : Scheme.{u}} {X Y : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsFormalAlgebraicSpace Y]
    [Reduction X] [Reduction Y] (f : X ⟶ Y) [IsFiniteType f] :
    FiniteType f := (iff_finiteType f).mp inferInstance

end IsFiniteType

namespace FiniteType

/-- A Bootstrap-transfer finite-type morphism of formal algebraic spaces is
locally of finite type with a quasi-compact induced morphism of reductions. -/
instance instIsFiniteType {S : Scheme.{u}} {X Y : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsFormalAlgebraicSpace Y]
    [Reduction X] [Reduction Y] (f : X ⟶ Y) [FiniteType f] :
    IsFiniteType f := (IsFiniteType.iff_finiteType f).mpr inferInstance

end FiniteType

end AlgebraicGeometry.FormalAlgebraicSpace
