module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.ToUnbounded
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.InternalHom.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Coherent.Category
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Dualizing.Basic

/-!
# Duality for dualizing complexes on algebraic spaces

Derived internal Hom into a dualizing complex on a locally Noetherian algebraic space
restricts to an anti-equivalence of complexes with coherent cohomology, equipped with the
canonical bidual isomorphism. On a quasi-compact algebraic space it exchanges bounded-below
and bounded-above coherent complexes and restricts to bounded coherent complexes.
-/

@[expose] public section
open CategoryTheory
open CategoryTheory.ObjectProperty
open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open DerivedCategory.TStructure
open scoped DerivedCategory.CohomologyIn
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.IsDualizingComplex
private theorem transportedBidualNaturality {C D : Type*} [Category C] [Category D] (e : C ≌ D)
    (H : Dᵒᵖ ⥤ D) (δ : 𝟭 D ⟶ H.rightOp ⋙ H)
    {L M : C} (f : L ⟶ M) :
    f ≫ (e.unitIso.hom.app M ≫ e.inverse.map
      (δ.app (e.functor.obj M) ≫
        H.map (e.counitIso.hom.app (H.obj (Opposite.op (e.functor.obj M)))).op)) =
    (e.unitIso.hom.app L ≫ e.inverse.map
      (δ.app (e.functor.obj L) ≫
        H.map (e.counitIso.hom.app (H.obj (Opposite.op (e.functor.obj L)))).op)) ≫
      ((e.functor.op ⋙ H ⋙ e.inverse).rightOp ⋙
        (e.functor.op ⋙ H ⋙ e.inverse)).map f := by
  simp only [Functor.comp_map, Functor.rightOp_map, Functor.op_map, Quiver.Hom.unop_op]
  erw [← Category.assoc, ← e.unit_naturality f]
  erw [Category.assoc, Category.assoc]
  erw [← e.inverse.map_comp, ← e.inverse.map_comp]
  apply congrArg (fun g => e.unitIso.hom.app L ≫ e.inverse.map g)
  have hδ : e.functor.map f ≫ δ.app (e.functor.obj M) =
      δ.app (e.functor.obj L) ≫ H.map (H.map (e.functor.map f).op).op :=
    δ.naturality (e.functor.map f)
  erw [← Category.assoc, hδ]
  erw [Category.assoc, Category.assoc]
  apply congrArg (fun g => δ.app (e.functor.obj L) ≫ g)
  erw [← H.map_comp, ← H.map_comp, ← op_comp, ← op_comp]
  exact congrArg (fun g => H.map g.op)
    (e.counit_naturality (H.map (e.functor.map f).op)).symm

variable {S : Scheme.{u}} {X : AlgebraicSpace S} [IsLocallyNoetherian X]
variable (K : DerivedQCoh X)
variable (hK : IsDualizingComplex K)
include hK

/-- The cohomology of a dualizing complex is coherent. -/
theorem coherentCohomology :
    DerivedCategory.cohomologyIn
      (SheafOfModules.isCoherent (structureSheaf X)) K.obj := sorry

/-- Derived internal Hom into a dualizing complex preserves coherent cohomology. -/
theorem coherentDualityObjMem
    (L : (D[SheafOfModules.isCoherent (structureSheaf X)])ᵒᵖ) :
    DerivedCategory.cohomologyIn
      (SheafOfModules.isCoherent (structureSheaf X))
      ((((DerivedCategory.cohomologyIn
        (SheafOfModules.isCoherent (structureSheaf X))).ι.op ⋙
        ModuleDerived.InternalHom.sourceFunctor K.obj).obj L)) := sorry

/-- Derived internal Hom into `K`, restricted to complexes with coherent cohomology. -/
noncomputable def coherentDuality :
    (D[SheafOfModules.isCoherent (structureSheaf X)])ᵒᵖ ⥤
      D[SheafOfModules.isCoherent (structureSheaf X)] :=
  (DerivedCategory.cohomologyIn
      (SheafOfModules.isCoherent (structureSheaf X))).lift
    ((DerivedCategory.cohomologyIn
      (SheafOfModules.isCoherent (structureSheaf X))).ι.op ⋙
      ModuleDerived.InternalHom.sourceFunctor K.obj)
    (coherentDualityObjMem K hK)

/-- The underlying object of `coherentDuality` is derived internal Hom into `K`. -/
theorem coherentDuality_obj_obj
    (L : (D[SheafOfModules.isCoherent (structureSheaf X)])ᵒᵖ) :
    ((coherentDuality K hK).obj L).obj =
      ModuleDerived.InternalHom.atlasObj (Opposite.unop L).obj K.obj := rfl

/-- Naturality of the bidual map after restricting to complexes with coherent cohomology. -/
theorem coherentBidualNaturality
    {L M : D[SheafOfModules.isCoherent (structureSheaf X)]} (f : L ⟶ M) :
    f ≫ homMk (ModuleDerived.InternalHom.toBidualApp K.obj M.obj) =
      homMk (ModuleDerived.InternalHom.toBidualApp K.obj L.obj) ≫
        ((coherentDuality K hK).rightOp ⋙ coherentDuality K hK).map f := by
  apply hom_ext
  exact transportedBidualNaturality (Modules.Atlas.derivedEquivalence X)
    (RingedSite.Hom.ModuleDerived.InternalHom.sourceFunctor
      (J := Modules.Atlas.topology X) (O := Modules.Atlas.commStructureSheaf X)
      ((Modules.Atlas.derivedEquivalence X).functor.obj K.obj))
    (RingedSite.Hom.ModuleDerived.InternalHom.toBidual
      (J := Modules.Atlas.topology X) (O := Modules.Atlas.commStructureSheaf X)
      ((Modules.Atlas.derivedEquivalence X).functor.obj K.obj)) f.hom

/-- The canonical bidual transformation on complexes with coherent cohomology. -/
noncomputable def coherentBidual :
    𝟭 (D[SheafOfModules.isCoherent (structureSheaf X)]) ⟶
      (coherentDuality K hK).rightOp ⋙ coherentDuality K hK where
  app L := homMk (ModuleDerived.InternalHom.toBidualApp K.obj L.obj)
  naturality _ _ f := coherentBidualNaturality K hK f

/-- The ambient component of `coherentBidual` is the canonical internal-Hom bidual map. -/
theorem coherentBidual_app_hom
    (L : D[SheafOfModules.isCoherent (structureSheaf X)]) :
    ((coherentBidual K hK).app L).hom =
      ModuleDerived.InternalHom.toBidualApp K.obj L.obj := rfl

/-- The canonical bidual transformation is an isomorphism. -/
instance coherentBidualIsIso : IsIso (coherentBidual K hK) := sorry

/-- Derived internal Hom into a dualizing complex is an anti-equivalence of complexes with coherent cohomology. -/
instance coherentDualityIsEquivalence :
    (coherentDuality K hK).IsEquivalence := by
  let η := asIso (coherentBidual K hK)
  exact Functor.IsEquivalence.mk' (coherentDuality K hK).rightOp (NatIso.op η.symm) η.symm

section PlusDuality
variable [IsQuasiCompact X]
open DerivedCategory.Plus.CohomologyIn

/-- Derived internal Hom into a dualizing complex sends bounded-below coherent complexes to bounded-above complexes. -/
theorem plusDualityObjBoundedAbove
    (L : (D⁺[SheafOfModules.isCoherent (structureSheaf X)])ᵒᵖ) :
    (t.minus : ObjectProperty (ModuleDerived X))
      ((((ambient (SheafOfModules.isCoherent (structureSheaf X))).op ⋙
        ModuleDerived.InternalHom.sourceFunctor K.obj).obj L)) := sorry

/-- The bounded-above image of a bounded-below coherent complex has coherent cohomology. -/
theorem plusDualityObjCoherent
    (L : (D⁺[SheafOfModules.isCoherent (structureSheaf X)])ᵒᵖ) :
    DerivedCategory.Minus.cohomologyIn
      (SheafOfModules.isCoherent (structureSheaf X))
      (((t.minus : ObjectProperty (ModuleDerived X)).lift
        ((ambient (SheafOfModules.isCoherent (structureSheaf X))).op ⋙
          ModuleDerived.InternalHom.sourceFunctor K.obj)
        (plusDualityObjBoundedAbove K hK)).obj L) := by
  exact coherentDualityObjMem K hK
    ((DerivedCategory.Plus.CohomologyIn.toUnbounded (SheafOfModules.isCoherent (structureSheaf X))).op.obj L)

/-- Derived internal Hom into `K`, from bounded-below to bounded-above coherent complexes. -/
noncomputable def plusDuality :
    (D⁺[SheafOfModules.isCoherent (structureSheaf X)])ᵒᵖ ⥤
      D⁻[SheafOfModules.isCoherent (structureSheaf X)] :=
  (DerivedCategory.Minus.cohomologyIn
      (SheafOfModules.isCoherent (structureSheaf X))).lift
    ((t.minus : ObjectProperty (ModuleDerived X)).lift
      ((ambient (SheafOfModules.isCoherent (structureSheaf X))).op ⋙
        ModuleDerived.InternalHom.sourceFunctor K.obj)
      (plusDualityObjBoundedAbove K hK))
    (plusDualityObjCoherent K hK)

/-- The ambient value of `plusDuality` is derived internal Hom into `K`. -/
theorem plusDuality_obj_obj_obj
    (L : (D⁺[SheafOfModules.isCoherent (structureSheaf X)])ᵒᵖ) :
    ((plusDuality K hK).obj L).obj.obj =
      ModuleDerived.InternalHom.atlasObj (Opposite.unop L).obj.obj K.obj := rfl

/-- On a quasi-compact algebraic space, this duality exchanges bounded-below and bounded-above coherent complexes. -/
instance plusDualityIsEquivalence :
    (plusDuality K hK).IsEquivalence := sorry
end PlusDuality

section BoundedDuality
variable [IsQuasiCompact X]
open DerivedCategory.Bounded.CohomologyIn

/-- Derived internal Hom into a dualizing complex preserves bounded complexes. -/
theorem boundedDualityObjBounded
    (L : (Dᵇ[SheafOfModules.isCoherent (structureSheaf X)])ᵒᵖ) :
    (t.bounded : ObjectProperty (ModuleDerived X))
      ((((ambient (SheafOfModules.isCoherent (structureSheaf X))).op ⋙
        ModuleDerived.InternalHom.sourceFunctor K.obj).obj L)) := by
  let P := SheafOfModules.isCoherent (structureSheaf X)
  let Lplus : D⁺[P] := ⟨⟨(Opposite.unop L).obj.obj, (Opposite.unop L).obj.property.1⟩,
    (Opposite.unop L).property⟩
  let Lminus : D⁻[P] := ⟨⟨(Opposite.unop L).obj.obj, (Opposite.unop L).obj.property.2⟩,
    (Opposite.unop L).property⟩
  refine ⟨?_, plusDualityObjBoundedAbove K hK (Opposite.op Lplus)⟩
  obtain ⟨M, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (plusDuality K hK) Lminus
  let Jp := DerivedCategory.Plus.CohomologyIn.toUnbounded P
  let Jm := DerivedCategory.Minus.CohomologyIn.toUnbounded P
  let e : (coherentDuality K hK).obj (Opposite.op (Jm.obj Lminus)) ≅
      Jp.obj (Opposite.unop M) :=
    (coherentDuality K hK).mapIso (Jm.mapIso i).op ≪≫
      (asIso ((coherentBidual K hK).app (Jp.obj (Opposite.unop M)))).symm
  exact (t.plus : ObjectProperty (ModuleDerived X)).prop_of_iso
    (((DerivedCategory.cohomologyIn P).ι.mapIso e).symm)
    (Opposite.unop M).obj.property

/-- The bounded image of a bounded coherent complex still has coherent cohomology. -/
theorem boundedDualityObjCoherent
    (L : (Dᵇ[SheafOfModules.isCoherent (structureSheaf X)])ᵒᵖ) :
    DerivedCategory.Bounded.cohomologyIn
      (SheafOfModules.isCoherent (structureSheaf X))
      (((t.bounded : ObjectProperty (ModuleDerived X)).lift
        ((ambient (SheafOfModules.isCoherent (structureSheaf X))).op ⋙
          ModuleDerived.InternalHom.sourceFunctor K.obj)
        (boundedDualityObjBounded K hK)).obj L) := by
  exact coherentDualityObjMem K hK
    ((DerivedCategory.Bounded.CohomologyIn.toUnbounded (SheafOfModules.isCoherent (structureSheaf X))).op.obj L)

/-- Derived internal Hom into `K`, restricted to bounded complexes with coherent cohomology. -/
noncomputable def boundedDuality :
    (Dᵇ[SheafOfModules.isCoherent (structureSheaf X)])ᵒᵖ ⥤
      Dᵇ[SheafOfModules.isCoherent (structureSheaf X)] :=
  (DerivedCategory.Bounded.cohomologyIn
      (SheafOfModules.isCoherent (structureSheaf X))).lift
    ((t.bounded : ObjectProperty (ModuleDerived X)).lift
      ((ambient (SheafOfModules.isCoherent (structureSheaf X))).op ⋙
        ModuleDerived.InternalHom.sourceFunctor K.obj)
      (boundedDualityObjBounded K hK))
    (boundedDualityObjCoherent K hK)

/-- The ambient value of `boundedDuality` is derived internal Hom into `K`. -/
theorem boundedDuality_obj_obj_obj
    (L : (Dᵇ[SheafOfModules.isCoherent (structureSheaf X)])ᵒᵖ) :
    ((boundedDuality K hK).obj L).obj.obj =
      ModuleDerived.InternalHom.atlasObj (Opposite.unop L).obj.obj K.obj := rfl

/-- On a quasi-compact algebraic space, this duality is an anti-equivalence on bounded coherent complexes. -/
instance boundedDualityIsEquivalence :
    (boundedDuality K hK).IsEquivalence := by
  let J := DerivedCategory.Bounded.CohomologyIn.toUnbounded
    (SheafOfModules.isCoherent (structureSheaf X))
  have hcomp : boundedDuality K hK ⋙ J ≅ J.op ⋙ coherentDuality K hK :=
    Iso.refl _
  haveI : (boundedDuality K hK).Faithful := Functor.Faithful.of_comp_iso hcomp
  haveI : (boundedDuality K hK).Full := Functor.Full.of_comp_faithful_iso hcomp
  refine { essSurj := ⟨?_⟩ }
  intro L
  refine ⟨Opposite.op ((boundedDuality K hK).obj (Opposite.op L)), ⟨?_⟩⟩
  exact J.preimageIso (asIso ((coherentBidual K hK).app (J.obj L))).symm
end BoundedDuality
end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.IsDualizingComplex
