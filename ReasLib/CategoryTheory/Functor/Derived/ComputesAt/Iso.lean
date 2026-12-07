module

public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt
public import ReasLib.CategoryTheory.Functor.Derived.Definedness.Domain
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Domain
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Isomorphism Closure for Computing Pointwise Derived Values

The pointwise condition that an object already computes a derived value is invariant under
isomorphism.  This leaf records the object-property instances and direct transport lemmas without
assuming a shift or triangulated structure.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open ObjectProperty

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  (F : D ⥤ D') (S : MorphismProperty D)
  [S.ContainsIdentities]

/-- Stacks 05SX: the objects computing the pointwise right-derived value of `F` are closed
under isomorphisms. -/
@[stacks 05SX]
instance Functor.RightDerived.ComputesAt.closedUnderIso :
    IsClosedUnderIsomorphisms (Functor.RightDerived.ComputesAt.objects F S) where
  of_iso := by
    intro X Y e hX
    letI : Functor.RightDerived.ComputesAt F S X := hX
    letI : Functor.RightDerived.DefinedAt F S Y :=
      (Functor.RightDerived.DefinedAt.objects F S).prop_of_iso e inferInstance
    haveI : IsIso (Functor.RightDerived.Value.map F S e.hom) :=
      (Functor.RightDerived.Value.mapIso F S e).isIso_hom
    have hsq :
        Functor.RightDerived.Value.ι F S (𝟙 X) (S.id_mem X) ≫
            Functor.RightDerived.Value.map F S e.hom =
          F.map e.hom ≫ Functor.RightDerived.Value.ι F S (𝟙 Y) (S.id_mem Y) :=
      Functor.RightDerived.Value.ι_map_of_square F S e.hom (𝟙 X) (𝟙 Y)
        (S.id_mem X) (S.id_mem Y) e.hom ⟨by simp⟩
    haveI : IsIso (F.map e.hom ≫
        Functor.RightDerived.Value.ι F S (𝟙 Y) (S.id_mem Y)) := by
      rw [← hsq]
      infer_instance
    refine { isIso_valueLeg := ?_ }
    exact (isIso_comp_left_iff (F.map e.hom)
      (Functor.RightDerived.Value.ι F S (𝟙 Y) (S.id_mem Y))).mp inferInstance

/-- Stacks 05SX: the objects computing the pointwise left-derived value of `F` are closed
under isomorphisms. -/
@[stacks 05SX]
instance Functor.LeftDerived.ComputesAt.closedUnderIso :
    IsClosedUnderIsomorphisms (Functor.LeftDerived.ComputesAt.objects F S) where
  of_iso := by
    intro X Y e hX
    letI : Functor.LeftDerived.ComputesAt F S X := hX
    letI : Functor.LeftDerived.DefinedAt F S Y :=
      (Functor.LeftDerived.DefinedAt.objects F S).prop_of_iso e inferInstance
    haveI : IsIso (Functor.LeftDerived.Value.map F S e.hom) :=
      (Functor.LeftDerived.Value.mapIso F S e).isIso_hom
    have hsq :
        Functor.LeftDerived.Value.map F S e.hom ≫
            Functor.LeftDerived.Value.π F S (𝟙 Y) (S.id_mem Y) =
          Functor.LeftDerived.Value.π F S (𝟙 X) (S.id_mem X) ≫ F.map e.hom :=
      Functor.LeftDerived.Value.map_π_of_square F S e.hom (𝟙 X) (𝟙 Y)
        (S.id_mem X) (S.id_mem Y) e.hom ⟨by simp⟩
    haveI : IsIso (Functor.LeftDerived.Value.map F S e.hom ≫
        Functor.LeftDerived.Value.π F S (𝟙 Y) (S.id_mem Y)) := by
      rw [hsq]
      infer_instance
    refine { isIso_valueProjection := ?_ }
    exact (isIso_comp_left_iff (Functor.LeftDerived.Value.map F S e.hom)
      (Functor.LeftDerived.Value.π F S (𝟙 Y) (S.id_mem Y))).mp inferInstance

/-- A right-derived computation condition transports along a source isomorphism. -/
@[stacks 05SX]
theorem Functor.RightDerived.ComputesAt.of_iso {X Y : D} (e : X ≅ Y)
    (hX : Functor.RightDerived.ComputesAt F S X) :
    Functor.RightDerived.ComputesAt F S Y :=
  (Functor.RightDerived.ComputesAt.objects F S).prop_of_iso e hX

/-- A left-derived computation condition transports along a source isomorphism. -/
@[stacks 05SX]
theorem Functor.LeftDerived.ComputesAt.of_iso {X Y : D} (e : X ≅ Y)
    (hX : Functor.LeftDerived.ComputesAt F S X) :
    Functor.LeftDerived.ComputesAt F S Y :=
  (Functor.LeftDerived.ComputesAt.objects F S).prop_of_iso e hX

end CategoryTheory
