module

public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Symmetric
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Underlying

/-!
# The universal map from a symmetric algebra

This file constructs the morphism from the symmetric algebra of a quasi-coherent module sheaf
to a quasi-coherent algebra induced by a map into its underlying module.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.SymmetricAlgebra

variable {S : Scheme.{u}} (ℱ : S.Modules) [ℱ.IsQuasicoherent]
variable (A : S.QcAlgebraUnder)

/-- The objectwise symmetric-algebra map induced by a module-sheaf morphism into the
underlying module of a quasi-coherent algebra. -/
noncomputable def liftApp
    (f : ℱ ⟶ QcAlgebraUnder.underlyingModule S A)
    (U : (Opens S)ᵒᵖ) :
    PresheafOfModules.SymmetricAlgebra.commRingObj S.presheaf ℱ.val U ⟶
      A.obj.right.obj.obj U :=
  -- Local instance justification (defeq pin): SymmetricAlgebra.lift must use the algebra structure induced by the sectionwise structure map A.obj.hom.hom.app U.
  letI : Algebra (S.presheaf.obj U) (A.obj.right.obj.obj U) :=
    (A.obj.hom.hom.app U).hom.toAlgebra
  CommRingCat.ofHom
    (_root_.SymmetricAlgebra.lift
      (PresheafOfModules.SymmetricAlgebra.homApp S.presheaf f.val U).hom).toRingHom

private theorem liftApp_ι
    (f : ℱ ⟶ QcAlgebraUnder.underlyingModule S A)
    (U : (Opens S)ᵒᵖ) (x : ℱ.val.obj U) :
    (liftApp ℱ A f U).hom
      (_root_.SymmetricAlgebra.ι (S.presheaf.obj U) (ℱ.val.obj U) x) =
      ((f.val.app U).hom x) := by
  letI : Algebra (S.presheaf.obj U) (A.obj.right.obj.obj U) :=
    (A.obj.hom.hom.app U).hom.toAlgebra
  exact _root_.SymmetricAlgebra.lift_ι_apply _ x

private theorem liftApp_algebraMap
    (f : ℱ ⟶ QcAlgebraUnder.underlyingModule S A)
    (U : (Opens S)ᵒᵖ) (r : S.presheaf.obj U) :
    (liftApp ℱ A f U).hom
      (algebraMap (S.presheaf.obj U)
        (_root_.SymmetricAlgebra (S.presheaf.obj U) (ℱ.val.obj U)) r) =
      (A.obj.hom.hom.app U).hom r := by
  letI : Algebra (S.presheaf.obj U) (A.obj.right.obj.obj U) :=
    (A.obj.hom.hom.app U).hom.toAlgebra
  let g : _root_.SymmetricAlgebra (S.presheaf.obj U) (ℱ.val.obj U) →ₐ[S.presheaf.obj U]
      A.obj.right.obj.obj U :=
    _root_.SymmetricAlgebra.lift
      (R := S.presheaf.obj U) (M := ℱ.val.obj U) (A := A.obj.right.obj.obj U)
      (PresheafOfModules.SymmetricAlgebra.homApp S.presheaf f.val U).hom
  exact g.commutes r

/-- The objectwise symmetric-algebra lifts commute with restriction of sections. -/
theorem liftPresheaf_naturality
    (f : ℱ ⟶ QcAlgebraUnder.underlyingModule S A)
    {U V : (Opens S)ᵒᵖ} (g : U ⟶ V) :
    (PresheafOfModules.SymmetricAlgebra.commRingPresheaf S.presheaf ℱ.val).map g ≫
        liftApp ℱ A f V =
      liftApp ℱ A f U ≫ A.obj.right.obj.map g := by
  ext x
  change (liftApp ℱ A f V).hom
      (PresheafOfModules.SymmetricAlgebra.restrictionRingHom S.presheaf ℱ.val g x) =
    (A.obj.right.obj.map g).hom ((liftApp ℱ A f U).hom x)
  induction x using _root_.SymmetricAlgebra.induction with
  | algebraMap r =>
    have h := congrArg (fun k ↦ k.hom r)
      (PresheafOfModules.SymmetricAlgebra.commRingUnit_naturality S.presheaf ℱ.val g)
    change algebraMap (S.presheaf.obj V)
      (_root_.SymmetricAlgebra (S.presheaf.obj V) (ℱ.val.obj V))
        ((S.presheaf.map g).hom r) =
      PresheafOfModules.SymmetricAlgebra.restrictionRingHom S.presheaf ℱ.val g
        (algebraMap (S.presheaf.obj U)
          (_root_.SymmetricAlgebra (S.presheaf.obj U) (ℱ.val.obj U)) r) at h
    rw [← h, liftApp_algebraMap, liftApp_algebraMap]
    exact congrArg (fun k ↦ k.hom r) (A.obj.hom.hom.naturality g)
  | ι x =>
    have h :
        PresheafOfModules.SymmetricAlgebra.restrictionRingHom S.presheaf ℱ.val g
          (_root_.SymmetricAlgebra.ι (S.presheaf.obj U) (ℱ.val.obj U) x) =
        _root_.SymmetricAlgebra.ι (S.presheaf.obj V) (ℱ.val.obj V)
          ((ℱ.val.map g).hom x) :=
      ModuleCat.symmetricAlgebra.mapRestrictScalars_ι
        (S.presheaf.map g).hom (ℱ.val.map g) x
    rw [h, liftApp_ι, liftApp_ι]
    exact congrArg (fun k ↦ k.hom x) (f.val.naturality g)
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The sectionwise symmetric-algebra lifts form a morphism of presheaves of commutative
rings. -/
noncomputable def liftPresheaf
    (f : ℱ ⟶ QcAlgebraUnder.underlyingModule S A) :
    PresheafOfModules.SymmetricAlgebra.commRingPresheaf S.presheaf ℱ.val ⟶
      A.obj.right.obj where
  app U := liftApp ℱ A f U
  naturality _ _ g := liftPresheaf_naturality ℱ A f g

/-- The morphism of commutative-ring sheaves obtained by descending the sectionwise
symmetric-algebra lift through sheafification. -/
noncomputable def liftSheaf
    (f : ℱ ⟶ QcAlgebraUnder.underlyingModule S A) :
    sheaf ℱ ⟶ A.obj.right :=
  ⟨sheafifyLift (Opens.grothendieckTopology S) (liftPresheaf ℱ A f)
      A.obj.right.property⟩

/-- The symmetric-algebra lift commutes with the structure maps from the structure sheaf. -/
theorem lift_comp_structureMap
    (f : ℱ ⟶ QcAlgebraUnder.underlyingModule S A) :
    structureMap ℱ ≫ liftSheaf ℱ A f = A.obj.hom := by
  apply Sheaf.hom_ext
  change (PresheafOfModules.SymmetricAlgebra.commRingUnit S.presheaf ℱ.val ≫
    toSheafify (Opens.grothendieckTopology S) _) ≫
      sheafifyLift (Opens.grothendieckTopology S) (liftPresheaf ℱ A f)
        A.obj.right.property = _
  rw [Category.assoc, toSheafify_sheafifyLift]
  ext U r
  exact liftApp_algebraMap ℱ A f U r

/-- The degree-one inclusion into the underlying module of the symmetric algebra. -/
noncomputable def ι :
    ℱ ⟶ QcAlgebraUnder.underlyingModule S (qcAlgebra ℱ) :=
  (SheafOfModules.RingedSite.SymmetricPower.degreeOneIso S.sheaf ℱ).hom ≫
    degreePieceToUnderlying ℱ 1

/-- The degree-one inclusion sends a section to its generator under the actual
ring-sheafification unit. -/
theorem ι_app (U : (Opens S)ᵒᵖ) (x : ℱ.val.obj U) :
    ((ι ℱ).val.app U).hom x =
      (sectionUnitApp ℱ U).hom
        (_root_.SymmetricAlgebra.ι (S.presheaf.obj U) (ℱ.val.obj U) x) := by
  exact degreeOneIso_hom_inclusion_app ℱ U x

/-- A module-sheaf map into a quasi-coherent algebra extends canonically to a morphism from
the corresponding symmetric algebra. -/
noncomputable def lift
    (f : ℱ ⟶ QcAlgebraUnder.underlyingModule S A) : qcAlgebra ℱ ⟶ A :=
  ⟨Under.homMk (liftSheaf ℱ A f) (lift_comp_structureMap ℱ A f)⟩

open SheafOfModules.RingedSite in
theorem liftUnderlyingModuleMap_app
    (f : ℱ ⟶ QcAlgebraUnder.underlyingModule S A)
    (U : (Opens S)ᵒᵖ) (a : (QcAlgebraUnder.sheaf S (qcAlgebra ℱ)).obj.obj U) :
    (((QcAlgebraUnder.underlyingModuleMap S (lift ℱ A f)).val.app U).hom) a =
      (((lift ℱ A f).hom.right.hom.app U).hom) a := by
  let α : QcAlgebraUnder.sheaf S (qcAlgebra ℱ) ⟶ QcAlgebraUnder.sheaf S A :=
    ((QcAlgebraUnder.forget S).map (lift ℱ A f)).right
  let rawUnit :
      SheafOfModules.unit (ringSheaf (Opens.grothendieckTopology S)
        (QcAlgebraUnder.sheaf S (qcAlgebra ℱ))) ⟶
        (restrictionAlong α).obj
          (SheafOfModules.unit (ringSheaf (Opens.grothendieckTopology S)
            (QcAlgebraUnder.sheaf S A))) := by
    let rawPush :=
      SheafOfModules.unitToPushforwardObjUnit
        (SheafOfModules.ChangeOfRings.homOverId
          (ringSheafMap (J := Opens.grothendieckTopology S) α))
    exact rawPush ≫
      (SheafOfModules.ChangeOfRings.pushforwardIso
        (ringSheafMap (J := Opens.grothendieckTopology S) α)).hom.app
        (SheafOfModules.unit (ringSheaf (Opens.grothendieckTopology S)
          (QcAlgebraUnder.sheaf S A)))
  let raw : QcAlgebraUnder.underlyingModule S (qcAlgebra ℱ) ⟶
      (restrictionAlong ((qcAlgebra ℱ).obj.hom ≫ α)).obj
        (unitModule (Opens.grothendieckTopology S) (QcAlgebraUnder.sheaf S A)) :=
    (restrictionAlong (qcAlgebra ℱ).obj.hom).map rawUnit
  have h (β : schemeCommRingSheaf S ⟶ QcAlgebraUnder.sheaf S A)
      (hβ : (qcAlgebra ℱ).obj.hom ≫ α = β) :
      ((((hβ ▸ raw : QcAlgebraUnder.underlyingModule S (qcAlgebra ℱ) ⟶
        (restrictionAlong β).obj (unitModule (Opens.grothendieckTopology S)
          (QcAlgebraUnder.sheaf S A)))).val.app U).hom) a =
        ((α.hom.app U).hom) a := by
    subst β
    rfl
  exact h A.obj.hom (lift ℱ A f).hom.w

/-- The symmetric-algebra lift restricts to the original map on degree-one generators. -/
theorem lift_ι
    (f : ℱ ⟶ QcAlgebraUnder.underlyingModule S A) :
    ι ℱ ≫ QcAlgebraUnder.underlyingModuleMap S (lift ℱ A f) = f := by
  ext U x
  change (((QcAlgebraUnder.underlyingModuleMap S (lift ℱ A f)).val.app
      (Opposite.op U)).hom)
    (((degreePieceToUnderlying ℱ 1).val.app (Opposite.op U)).hom
      (((degreeOneIso ℱ).hom.val.app (Opposite.op U)).hom x)) = _
  rw [liftUnderlyingModuleMap_app, degreeOneIso_hom_inclusion_app]
  have h := congrArg (fun k ↦ (k.app (Opposite.op U)).hom
      (_root_.SymmetricAlgebra.ι (S.presheaf.obj (Opposite.op U))
        (ℱ.val.obj (Opposite.op U)) x))
    (toSheafify_sheafifyLift (Opens.grothendieckTopology S)
      (liftPresheaf ℱ A f) A.obj.right.property)
  change ((liftSheaf ℱ A f).hom.app (Opposite.op U)).hom
      ((sectionUnitApp ℱ (Opposite.op U)).hom
        (_root_.SymmetricAlgebra.ι (S.presheaf.obj (Opposite.op U))
          (ℱ.val.obj (Opposite.op U)) x)) = _ at h
  exact h.trans (liftApp_ι ℱ A f (Opposite.op U) x)

set_option backward.isDefEq.respectTransparency false in
/-- Algebra morphisms from the symmetric algebra agree if they agree on all
degree-one generators. -/
theorem hom_ext {f g : qcAlgebra ℱ ⟶ A}
    (h : ∀ (U : (Opens S)ᵒᵖ) (x : ℱ.val.obj U),
      ((f.hom.right.hom.app U).hom) (((ι ℱ).val.app U).hom x) =
        ((g.hom.right.hom.app U).hom) (((ι ℱ).val.app U).hom x)) : f = g := by
  apply (QcAlgebraUnder.forget S).map_injective
  apply Under.UnderMorphism.ext
  apply Sheaf.hom_ext
  apply sheafify_hom_ext (Opens.grothendieckTopology S) _ _ A.obj.right.property
  ext U a
  change ((f.hom.right.hom.app U).hom)
      (((toSheafify (Opens.grothendieckTopology S)
        (PresheafOfModules.SymmetricAlgebra.commRingPresheaf S.presheaf ℱ.val)).app U).hom a) =
    ((g.hom.right.hom.app U).hom)
      (((toSheafify (Opens.grothendieckTopology S)
        (PresheafOfModules.SymmetricAlgebra.commRingPresheaf S.presheaf ℱ.val)).app U).hom a)
  induction a using _root_.SymmetricAlgebra.induction with
  | algebraMap r =>
    exact congrArg (fun k ↦ (k.hom.app U).hom r)
      ((Under.w f.hom).trans (Under.w g.hom).symm)
  | ι x =>
    have hx := h U x
    rw [ι_app] at hx
    convert hx using 1 <;> rfl
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

end AlgebraicGeometry.Scheme.SymmetricAlgebra
