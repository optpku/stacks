module

public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Functor
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Shift
public import ReasLib.CategoryTheory.Functor.Derived.Definedness.Shift
public import ReasLib.CategoryTheory.MorphismProperty.Triangulated.InverseImage
public import ReasLib.CategoryTheory.MorphismProperty.Shift.InverseImage
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Equivalence.Invariance
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Shift
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Localizing the Essential-Constancy Domain of a Derived Functor

Stacks 05SE concerns the full subcategory `E` of objects at which `RF` (resp. `LF`) is defined in
the sense of 05S9, i.e. where the localization-indexed diagram is essentially constant.  This leaf
restricts the denominators to `E`, records that they are morphisms of `E` (part (3)) and are
inverted by the derived functor (part (4)), and provides the induced factorization of the derived
functor through the localization of `E` (part (7)), together with the canonical shift
comparisons.  The triangulated parts live in `DefinedAt.Triangulated`.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Localization MorphismProperty ObjectProperty

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  (F : D ⥤ D') (S : MorphismProperty D)

namespace Functor.RightDerived.DefinedAt

/-- The localization class obtained by restricting `S` to the essential-constancy domain
`E` of the right-derived functor: `S_E = Arrows(E) ∩ S`. -/
@[stacks 05SE "restricted denominators on the right essential-constancy domain"]
abbrev system : MorphismProperty (Domain F S) :=
  fullSubcategoryLocalizationSystem (objects F S) S

namespace objects

set_option backward.isDefEq.respectTransparency false in
/-- An element of `S` whose source lies in the right essential-constancy domain has its target
in that domain. -/
@[stacks 05SE "(3), right-derived, source"]
instance inheritedFromSource [IsSaturatedMultiplicativeSystem S] :
    (objects F S).InheritedFromSource S where
  of_hom_of_source f hf h := ⟨IsFiltered.IsEssentiallyConstant.whiskerEquivalence
    (CostructuredArrow.mapIso (Localization.Construction.wIso f hf).symm) h.isEssentiallyConstant⟩

set_option backward.isDefEq.respectTransparency false in
/-- An element of `S` whose target lies in the right essential-constancy domain has its source
in that domain. -/
@[stacks 05SE "(3), right-derived, target"]
instance inheritedFromTarget [IsSaturatedMultiplicativeSystem S] :
    (objects F S).InheritedFromTarget S where
  of_hom_of_target f hf h := ⟨IsFiltered.IsEssentiallyConstant.whiskerEquivalence
    (CostructuredArrow.mapIso (Localization.Construction.wIso f hf)) h.isEssentiallyConstant⟩

end objects

/-- Stacks 05SE (5), right-derived: the restricted denominator system is saturated. -/
@[stacks 05SE "right-derived restricted saturated multiplicative system"]
instance system.isSaturatedMultiplicativeSystem [IsSaturatedMultiplicativeSystem S] :
    (system F S).IsSaturatedMultiplicativeSystem :=
  IsSaturatedMultiplicativeSystem.ofComponents (system F S)

/-- Stacks 05SE (5), right-derived: the restricted denominator system is compatible with the
triangulated structure whenever the essential-constancy domain is triangulated. -/
@[stacks 05SE "right-derived restricted triangulation-compatible system"]
instance system.isCompatibleWithTriangulation
    [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [(objects F S).IsTriangulated] [IsSaturatedMultiplicativeSystem S]
    [S.IsCompatibleWithTriangulation] :
    (system F S).IsCompatibleWithTriangulation := by
  change (S.inverseImage (objects F S).ι).IsCompatibleWithTriangulation
  exact MorphismProperty.IsCompatibleWithTriangulation.inverseImage S (objects F S).ι

/-- Stacks 05SE (8), right-derived: in an idempotent-complete target, the strong
essential-constancy domain is stable under retracts. -/
@[stacks 05SE "right-derived essential-constancy retract stability"]
instance objects.isStableUnderRetracts [IsIdempotentComplete D']
    [Limits.HasZeroObject D] [Limits.HasZeroObject D'] [HasShift D ℤ] [HasShift D' ℤ]
    [Preadditive D] [Preadditive D']
    [∀ n : ℤ, (shiftFunctor D n).Additive]
    [∀ n : ℤ, (shiftFunctor D' n).Additive]
    [Pretriangulated D] [Pretriangulated D']
    [CategoryTheory.IsTriangulated D] [CategoryTheory.IsTriangulated D']
    [F.CommShift ℤ] [F.IsTriangulated]
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation] :
    (objects F S).IsStableUnderRetracts := sorry

/-- The right-derived functor on its essential-constancy domain inverts the restricted
denominators. -/
@[stacks 05SE "(4), right-derived"]
theorem functor.isInvertedBy [IsSaturatedMultiplicativeSystem S] :
    (system F S).IsInvertedBy (functor F S) := by
  intro X Y f hf
  letI : Limits.HasColimit (CostructuredArrow.map (S.Q.map f.hom) ⋙
      CostructuredArrow.proj S.Q (S.Q.obj Y.obj) ⋙ F) :=
    inferInstanceAs (Limits.HasColimit (CostructuredArrow.proj S.Q (S.Q.obj X.obj) ⋙ F))
  change IsIso (Limits.colimit.pre (CostructuredArrow.proj S.Q (S.Q.obj Y.obj) ⋙ F)
    (CostructuredArrow.map (S.Q.map f.hom)))
  change IsIso (Limits.colimit.pre (CostructuredArrow.proj S.Q (S.Q.obj Y.obj) ⋙ F)
    (CostructuredArrow.mapIso (Localization.Construction.wIso f.hom hf)).functor)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The factorization of the right-derived functor on its essential-constancy domain through the
localization `S_E⁻¹ E`. Original arrows act by the value map; formal inverses act by colimit descent
along the formal inverse in the ambient localization. -/
@[stacks 05SE "(7), right-derived factorization"]
noncomputable abbrev localizationFactorization [IsSaturatedMultiplicativeSystem S] :
    (system F S).Localization ⥤ D' :=
  Quotient.lift (Localization.Construction.relations (system F S))
    (Quiv.lift
      { obj := fun X ↦ (functor F S).obj X.obj
        map := by
          intro X Y
          rintro (f | ⟨f, hf⟩)
          · exact (functor F S).map f
          · letI : F.HasPointwiseRightDerivedFunctorAt S X.obj.obj :=
              lePointwise F S _ X.obj.property
            letI : F.HasPointwiseRightDerivedFunctorAt S Y.obj.obj :=
              lePointwise F S _ Y.obj.property
            exact Limits.colimit.desc
              (CostructuredArrow.proj S.Q (S.Q.obj X.obj.obj) ⋙ F)
              { pt := (functor F S).obj Y.obj
                ι :=
                  { app := fun g ↦ Limits.colimit.ι
                      (CostructuredArrow.proj S.Q (S.Q.obj Y.obj.obj) ⋙ F)
                      (CostructuredArrow.mk
                        (g.hom ≫ (Localization.Construction.wIso f.hom hf).inv))
                    naturality := by
                      intro i j k
                      exact (Limits.colimit.cocone
                        (CostructuredArrow.proj S.Q (S.Q.obj Y.obj.obj) ⋙ F)).ι.naturality
                        ((CostructuredArrow.map
                          (Localization.Construction.wIso f.hom hf).inv).map k) } } })
    (by
      rintro X Y f g r
      cases r with
      | id X =>
          rw [Functor.map_id]
          simp only [Localization.Construction.ψ₁, Quiv.lift_map, Paths.of_map,
            Prefunctor.mapPath_toPath, composePath_toPath]
          change (functor F S).map (𝟙 X) = 𝟙 ((functor F S).obj X)
          exact (functor F S).map_id X
      | comp f g =>
          rw [Functor.map_comp]
          simp only [Localization.Construction.ψ₁, Quiv.lift_map,
            Paths.of_map, Prefunctor.mapPath_toPath, composePath_toPath]
          change (functor F S).map (f ≫ g) = (functor F S).map f ≫ (functor F S).map g
          exact (functor F S).map_comp f g
      | Winv₁ w hw =>
          rw [Functor.map_comp, Functor.map_id]
          simp only [Quiv.lift_map, Localization.Construction.ψ₁,
            Localization.Construction.ψ₂, Paths.of_map, Prefunctor.mapPath_toPath,
            composePath_toPath, composePath_id]
          apply Limits.colimit.hom_ext
          intro j
          change _ ≫ (RightDerived.Value.map F S w.hom ≫ _) = _
          erw [← Category.assoc, RightDerived.Value.ι_map, Limits.colimit.ι_desc]
          change Limits.colimit.ι _ (CostructuredArrow.mk
              ((j.hom ≫ (Localization.Construction.wIso w.hom hw).hom) ≫
                (Localization.Construction.wIso w.hom hw).inv)) = _ ≫ 𝟙 _
          erw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
          dsimp only [Domain.toPointwise, ObjectProperty.ιOfLE,
            Localization.Construction.ιPaths] at j ⊢ <;>
            simp only [Category.comp_id] <;> rfl
      | Winv₂ w hw =>
          rw [Functor.map_comp, Functor.map_id]
          simp only [Quiv.lift_map, Localization.Construction.ψ₁,
            Localization.Construction.ψ₂, Paths.of_map, Prefunctor.mapPath_toPath,
            composePath_toPath, composePath_id]
          apply Limits.colimit.hom_ext
          intro j
          change _ ≫ (_ ≫ RightDerived.Value.map F S w.hom) = _
          erw [← Category.assoc, Limits.colimit.ι_desc, RightDerived.Value.ι_map]
          change Limits.colimit.ι _ (CostructuredArrow.mk
              ((j.hom ≫ (Localization.Construction.wIso w.hom hw).inv) ≫
                (Localization.Construction.wIso w.hom hw).hom)) = _ ≫ 𝟙 _
          erw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
          dsimp only [Domain.toPointwise, ObjectProperty.ιOfLE,
            Localization.Construction.ιPaths] at j ⊢ <;>
            simp only [Category.comp_id] <;> rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison between the localized right-derived factorization and the
right-derived functor on the essential-constancy domain. -/
@[stacks 05SE "right-derived factorization comparison"]
noncomputable def facIso [IsSaturatedMultiplicativeSystem S] :
    (system F S).Q ⋙ localizationFactorization F S ≅ functor F S :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro X Y f
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    change (Quiv.lift _).map (Localization.Construction.ψ₁ (system F S) f) = _
    simp only [Localization.Construction.ψ₁, Quiv.lift_map, Paths.of_map,
      Prefunctor.mapPath_toPath, composePath_toPath])

/-- The explicit factorization carries its canonical comparison with the original functor. -/
noncomputable instance localizationFactorization.lifting [IsSaturatedMultiplicativeSystem S] :
    Localization.Lifting (system F S).Q (system F S) (functor F S)
      (localizationFactorization F S) :=
  ⟨facIso F S⟩

namespace localizationFactorization

set_option backward.isDefEq.respectTransparency false in
/-- The localized right-derived factorization maps a localized morphism of the domain by
conjugating the canonical pointwise value map with the factorization comparison. -/
@[stacks 05SE "right-derived factorization on localized morphisms"]
theorem map_Q [IsSaturatedMultiplicativeSystem S] {X Y : Domain F S} (f : X ⟶ Y) :
    (localizationFactorization F S).map ((system F S).Q.map f) =
      (facIso F S).hom.app X ≫ RightDerived.Value.map F S f.hom ≫
        (facIso F S).inv.app Y := by
  change (localizationFactorization F S).map ((system F S).Q.map f) =
    (facIso F S).hom.app X ≫ (functor F S).map f ≫ (facIso F S).inv.app Y
  have h := congrArg (fun k ↦ k ≫ (facIso F S).inv.app Y)
    ((facIso F S).hom.naturality f)
  simpa only [Functor.comp_map, Category.assoc, Iso.hom_inv_id_app, Category.comp_id] using h

end localizationFactorization

section Shift

variable [HasShift D ℤ] [HasShift D' ℤ] [F.CommShift ℤ] [S.IsCompatibleWithShift ℤ]

set_option backward.isDefEq.respectTransparency false in
private theorem toPointwise_shift_hom (n : ℤ) (X : Domain F S) :
    ((Definedness.property F S).isoMk
      (((objects F S).ι.commShiftIso n).app X ≪≫
        (((Definedness.property F S).ι.commShiftIso n).app
          ((Domain.toPointwise F S).obj X)).symm)).hom =
      (Functor.CommShift.OfComp.iso (show Domain.toPointwise F S ⋙ (Definedness.property F S).ι ≅ (objects F S).ι from Iso.refl _) n).hom.app X := by
  apply (Definedness.property F S).ι.map_injective
  change ((objects F S).ι.commShiftIso n).hom.app X ≫
      ((Definedness.property F S).ι.commShiftIso n).inv.app ((Domain.toPointwise F S).obj X) =
    (Definedness.property F S).ι.map
      ((Functor.CommShift.OfComp.iso (show Domain.toPointwise F S ⋙ (Definedness.property F S).ι ≅ (objects F S).ι from Iso.refl _) n).hom.app X)
  symm
  have h := (Functor.CommShift.OfComp.map_iso_hom_app (show Domain.toPointwise F S ⋙ (Definedness.property F S).ι ≅ (objects F S).ι from Iso.refl _) n X)
  simp only [Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id] at h
  erw [Functor.map_id, Category.id_comp] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion of the essential-constancy domain into the pointwise-existence domain commutes
with shifts; its comparison is transported from the two full-subcategory inclusions. -/
@[stacks 05SE "shift comparison of the right domain inclusion"]
noncomputable instance Domain.toPointwise.commShift : (Domain.toPointwise F S).CommShift ℤ where
  commShiftIso n := NatIso.ofComponents
    (fun X ↦ (Definedness.property F S).isoMk
      (((objects F S).ι.commShiftIso n).app X ≪≫
        (((Definedness.property F S).ι.commShiftIso n).app
          ((Domain.toPointwise F S).obj X)).symm))
    (by
      intro X Y f
      apply (Definedness.property F S).ι.map_injective
      change (objects F S).ι.map (f⟦n⟧') ≫
          ((objects F S).ι.commShiftIso n).hom.app Y ≫
            ((Definedness.property F S).ι.commShiftIso n).inv.app
              ((Domain.toPointwise F S).obj Y) =
        (((objects F S).ι.commShiftIso n).hom.app X ≫
          ((Definedness.property F S).ι.commShiftIso n).inv.app
            ((Domain.toPointwise F S).obj X)) ≫
          (Definedness.property F S).ι.map (((Domain.toPointwise F S).map f)⟦n⟧')
      rw [← Category.assoc, Functor.commShiftIso_hom_naturality, Category.assoc]
      change _ ≫ (shiftFunctor D n).map
          ((Definedness.property F S).ι.map ((Domain.toPointwise F S).map f)) ≫ _ = _
      rw [Functor.commShiftIso_inv_naturality, ← Category.assoc])
  commShiftIso_zero := by
    apply Iso.ext
    apply NatTrans.ext
    funext X
    have h := congrArg (fun e ↦ e.hom.app X)
      (Functor.CommShift.ofComp (show Domain.toPointwise F S ⋙ (Definedness.property F S).ι ≅ (objects F S).ι from Iso.refl _) ℤ).commShiftIso_zero
    change (Functor.CommShift.OfComp.iso (show Domain.toPointwise F S ⋙ (Definedness.property F S).ι ≅ (objects F S).ι from Iso.refl _) (0 : ℤ)).hom.app X = _ at h
    simpa only [← toPointwise_shift_hom F S, NatIso.ofComponents_hom_app] using h
  commShiftIso_add := by
    intro a b
    apply Iso.ext
    apply NatTrans.ext
    funext X
    have h := congrArg (fun e ↦ e.hom.app X)
      ((Functor.CommShift.ofComp (show Domain.toPointwise F S ⋙ (Definedness.property F S).ι ≅ (objects F S).ι from Iso.refl _) ℤ).commShiftIso_add a b)
    simp only [Functor.CommShift.isoAdd_hom_app] at h
    change (Functor.CommShift.OfComp.iso (show Domain.toPointwise F S ⋙ (Definedness.property F S).ι ≅ (objects F S).ι from Iso.refl _) (a + b)).hom.app X =
      (Domain.toPointwise F S).map ((shiftFunctorAdd (Domain F S) a b).hom.app X) ≫
        (Functor.CommShift.OfComp.iso (show Domain.toPointwise F S ⋙ (Definedness.property F S).ι ≅ (objects F S).ι from Iso.refl _) b).hom.app (X⟦a⟧) ≫
        (shiftFunctor (Definedness.Domain F S) b).map
          ((Functor.CommShift.OfComp.iso (show Domain.toPointwise F S ⋙ (Definedness.property F S).ι ≅ (objects F S).ι from Iso.refl _) a).hom.app X) ≫
        (shiftFunctorAdd (Definedness.Domain F S) a b).inv.app
          ((Domain.toPointwise F S).obj X) at h
    simpa only [Functor.CommShift.isoAdd_hom_app, NatIso.ofComponents_hom_app,
      ← toPointwise_shift_hom F S] using h

/-- The right-derived functor on its essential-constancy domain commutes with shifts. -/
@[stacks 05SE "(2), right-derived shift compatibility"]
noncomputable instance functor.commShift : (functor F S).CommShift ℤ :=
  inferInstanceAs ((Domain.toPointwise F S ⋙ Definedness.functor F S).CommShift ℤ)

set_option backward.isDefEq.respectTransparency false in
private theorem localizationFactorization_shift_hom [IsSaturatedMultiplicativeSystem S]
    (n : ℤ) (X : (system F S).Localization) :
    (let A := (Localization.Construction.objEquiv (system F S)).symm X;
      (localizationFactorization F S).mapIso
          (((system F S).Q.commShiftIso n).app A).symm ≪≫
        (facIso F S).app (A⟦n⟧) ≪≫
        ((functor F S).commShiftIso n).app A ≪≫
        (shiftFunctor D' n).mapIso ((facIso F S).app A).symm).hom =
      (Functor.commShiftOfLocalization.iso (system F S).Q (system F S)
        (functor F S) (localizationFactorization F S) n).hom.app X := by
  rcases X with ⟨⟨A⟩⟩
  change (localizationFactorization F S).map (((system F S).Q.commShiftIso n).inv.app A) ≫
      (Localization.Lifting.iso (system F S).Q (system F S)
        (functor F S) (localizationFactorization F S)).hom.app (A⟦n⟧) ≫
      ((functor F S).commShiftIso n).hom.app A ≫
      (shiftFunctor D' n).map ((Localization.Lifting.iso (system F S).Q (system F S)
        (functor F S) (localizationFactorization F S)).inv.app A) =
    (Functor.commShiftOfLocalization.iso (system F S).Q (system F S)
      (functor F S) (localizationFactorization F S) n).hom.app ((system F S).Q.obj A)
  exact (Functor.commShiftOfLocalization.iso_hom_app (system F S).Q (system F S)
    (functor F S) (localizationFactorization F S) n A).symm

set_option backward.isDefEq.respectTransparency false in
/-- The localized right-derived factorization commutes with shifts, using its comparison on
the original object underlying each localization object. -/
@[stacks 05SE "(7), right-derived factorization shift compatibility"]
noncomputable instance localizationFactorization.commShift [IsSaturatedMultiplicativeSystem S] :
    (localizationFactorization F S).CommShift ℤ where
  commShiftIso n := NatIso.ofComponents
    (fun X ↦
      let A := (Localization.Construction.objEquiv (system F S)).symm X
      (localizationFactorization F S).mapIso
          (((system F S).Q.commShiftIso n).app A).symm ≪≫
        (facIso F S).app (A⟦n⟧) ≪≫
        ((functor F S).commShiftIso n).app A ≪≫
        (shiftFunctor D' n).mapIso ((facIso F S).app A).symm)
    (by
      intro X Y f
      simpa only [← localizationFactorization_shift_hom F S] using
        (Functor.commShiftOfLocalization.iso (system F S).Q (system F S)
          (functor F S) (localizationFactorization F S) n).hom.naturality f)
  commShiftIso_zero := by
    ext X
    have h := congrArg (fun e ↦ e.hom.app X)
      (Functor.commShiftOfLocalization (system F S).Q (system F S) ℤ
        (functor F S) (localizationFactorization F S)).commShiftIso_zero
    change (Functor.commShiftOfLocalization.iso (system F S).Q (system F S)
      (functor F S) (localizationFactorization F S) 0).hom.app X = _ at h
    simpa only [← localizationFactorization_shift_hom F S,
      NatIso.ofComponents_hom_app] using h
  commShiftIso_add := by
    intro a b
    ext X
    have h := congrArg (fun e ↦ e.hom.app X)
      ((Functor.commShiftOfLocalization (system F S).Q (system F S) ℤ
        (functor F S) (localizationFactorization F S)).commShiftIso_add a b)
    simp only [Functor.CommShift.isoAdd_hom_app] at h
    change (Functor.commShiftOfLocalization.iso (system F S).Q (system F S)
        (functor F S) (localizationFactorization F S) (a + b)).hom.app X =
      (localizationFactorization F S).map
          ((shiftFunctorAdd (system F S).Localization a b).hom.app X) ≫
        (Functor.commShiftOfLocalization.iso (system F S).Q (system F S)
          (functor F S) (localizationFactorization F S) b).hom.app (X⟦a⟧) ≫
        (shiftFunctor D' b).map
          ((Functor.commShiftOfLocalization.iso (system F S).Q (system F S)
            (functor F S) (localizationFactorization F S) a).hom.app X) ≫
        (shiftFunctorAdd D' a b).inv.app ((localizationFactorization F S).obj X) at h
    simpa only [Functor.CommShift.isoAdd_hom_app, NatIso.ofComponents_hom_app,
      ← localizationFactorization_shift_hom F S] using h

set_option backward.isDefEq.respectTransparency false in
/-- The right-derived factorization comparison is compatible with shifts. -/
@[stacks 05SE "right-derived factorization comparison shift compatibility"]
noncomputable instance facIso.homCommShift [IsSaturatedMultiplicativeSystem S] :
    NatTrans.CommShift (facIso F S).hom ℤ where
  shift_comm := by
    intro n
    ext X
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.commShiftIso_comp_hom_app]
    change ((localizationFactorization F S).map
        (((system F S).Q.commShiftIso n).hom.app X) ≫
      ((localizationFactorization F S).map
          (((system F S).Q.commShiftIso n).inv.app X) ≫
        (facIso F S).hom.app (X⟦n⟧) ≫
        ((functor F S).commShiftIso n).hom.app X ≫
        (shiftFunctor D' n).map ((facIso F S).inv.app X))) ≫
      (shiftFunctor D' n).map ((facIso F S).hom.app X) =
      (facIso F S).hom.app (X⟦n⟧) ≫ ((functor F S).commShiftIso n).hom.app X
    simp only [Category.assoc]
    erw [← Functor.map_comp_assoc, Iso.hom_inv_id_app, Functor.map_id, Category.id_comp]
    erw [← Functor.map_comp, Iso.inv_hom_id_app, Functor.map_id, Category.comp_id]

end Shift

end Functor.RightDerived.DefinedAt

namespace Functor.LeftDerived.DefinedAt

/-- The localization class obtained by restricting `S` to the essential-constancy domain
`E` of the left-derived functor: `S_E = Arrows(E) ∩ S`. -/
@[stacks 05SE "restricted denominators on the left essential-constancy domain"]
abbrev system : MorphismProperty (Domain F S) :=
  fullSubcategoryLocalizationSystem (objects F S) S

namespace objects

set_option backward.isDefEq.respectTransparency false in
/-- An element of `S` whose source lies in the left essential-constancy domain has its target
in that domain. -/
@[stacks 05SE "(3), left-derived, source"]
instance inheritedFromSource [IsSaturatedMultiplicativeSystem S] :
    (objects F S).InheritedFromSource S where
  of_hom_of_source f hf h := ⟨IsCofiltered.IsEssentiallyConstant.whiskerEquivalence
    (StructuredArrow.mapIso (Localization.Construction.wIso f hf).symm) h.isEssentiallyConstant⟩

set_option backward.isDefEq.respectTransparency false in
/-- An element of `S` whose target lies in the left essential-constancy domain has its source
in that domain. -/
@[stacks 05SE "(3), left-derived, target"]
instance inheritedFromTarget [IsSaturatedMultiplicativeSystem S] :
    (objects F S).InheritedFromTarget S where
  of_hom_of_target f hf h := ⟨IsCofiltered.IsEssentiallyConstant.whiskerEquivalence
    (StructuredArrow.mapIso (Localization.Construction.wIso f hf)) h.isEssentiallyConstant⟩

end objects

/-- Stacks 05SE (5), left-derived: the restricted denominator system is saturated. -/
@[stacks 05SE "left-derived restricted saturated multiplicative system"]
instance system.isSaturatedMultiplicativeSystem [IsSaturatedMultiplicativeSystem S] :
    (system F S).IsSaturatedMultiplicativeSystem :=
  IsSaturatedMultiplicativeSystem.ofComponents (system F S)

/-- Stacks 05SE (5), left-derived: the restricted denominator system is compatible with the
triangulated structure whenever the essential-constancy domain is triangulated. -/
@[stacks 05SE "left-derived restricted triangulation-compatible system"]
instance system.isCompatibleWithTriangulation
    [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [(objects F S).IsTriangulated] [IsSaturatedMultiplicativeSystem S]
    [S.IsCompatibleWithTriangulation] :
    (system F S).IsCompatibleWithTriangulation := by
  change (S.inverseImage (objects F S).ι).IsCompatibleWithTriangulation
  exact MorphismProperty.IsCompatibleWithTriangulation.inverseImage S (objects F S).ι

/-- Stacks 05SE (8), left-derived: in an idempotent-complete target, the strong
essential-constancy domain is stable under retracts. -/
@[stacks 05SE "left-derived essential-constancy retract stability"]
instance objects.isStableUnderRetracts [IsIdempotentComplete D']
    [Limits.HasZeroObject D] [Limits.HasZeroObject D'] [HasShift D ℤ] [HasShift D' ℤ]
    [Preadditive D] [Preadditive D']
    [∀ n : ℤ, (shiftFunctor D n).Additive]
    [∀ n : ℤ, (shiftFunctor D' n).Additive]
    [Pretriangulated D] [Pretriangulated D']
    [CategoryTheory.IsTriangulated D] [CategoryTheory.IsTriangulated D']
    [F.CommShift ℤ] [F.IsTriangulated]
    [IsSaturatedMultiplicativeSystem S] [S.IsCompatibleWithTriangulation] :
    (objects F S).IsStableUnderRetracts := sorry

/-- The left-derived functor on its essential-constancy domain inverts the restricted
denominators. -/
@[stacks 05SE "(4), left-derived"]
theorem functor.isInvertedBy [IsSaturatedMultiplicativeSystem S] :
    (system F S).IsInvertedBy (functor F S) := by
  intro X Y f hf
  letI : Limits.HasLimit (StructuredArrow.map (S.Q.map f.hom) ⋙
      StructuredArrow.proj (S.Q.obj X.obj) S.Q ⋙ F) :=
    inferInstanceAs (Limits.HasLimit (StructuredArrow.proj (S.Q.obj Y.obj) S.Q ⋙ F))
  change IsIso (Limits.limit.pre (StructuredArrow.proj (S.Q.obj X.obj) S.Q ⋙ F)
    (StructuredArrow.map (S.Q.map f.hom)))
  change IsIso (Limits.limit.pre (StructuredArrow.proj (S.Q.obj X.obj) S.Q ⋙ F)
    (StructuredArrow.mapIso (Localization.Construction.wIso f.hom hf).symm).functor)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The factorization of the left-derived functor on its essential-constancy domain through the
localization `S_E⁻¹ E`. Original arrows act by the value map; formal inverses act by limit lifting
along the formal inverse in the ambient localization. -/
@[stacks 05SE "(7), left-derived factorization"]
noncomputable abbrev localizationFactorization [IsSaturatedMultiplicativeSystem S] :
    (system F S).Localization ⥤ D' :=
  Quotient.lift (Localization.Construction.relations (system F S))
    (Quiv.lift
      { obj := fun X ↦ (functor F S).obj X.obj
        map := by
          intro X Y
          rintro (f | ⟨f, hf⟩)
          · exact (functor F S).map f
          · letI : F.HasPointwiseLeftDerivedFunctorAt S X.obj.obj :=
              lePointwise F S _ X.obj.property
            letI : F.HasPointwiseLeftDerivedFunctorAt S Y.obj.obj :=
              lePointwise F S _ Y.obj.property
            exact Limits.limit.lift
              (StructuredArrow.proj (S.Q.obj Y.obj.obj) S.Q ⋙ F)
              { pt := (functor F S).obj X.obj
                π :=
                  { app := fun g ↦ Limits.limit.π
                      (StructuredArrow.proj (S.Q.obj X.obj.obj) S.Q ⋙ F)
                      (StructuredArrow.mk
                        ((Localization.Construction.wIso f.hom hf).inv ≫ g.hom))
                    naturality := by
                      intro i j k
                      exact (Limits.limit.cone
                        (StructuredArrow.proj (S.Q.obj X.obj.obj) S.Q ⋙ F)).π.naturality
                        ((StructuredArrow.map
                          (Localization.Construction.wIso f.hom hf).inv).map k) } } })
    (by
      rintro X Y f g r
      cases r with
      | id X =>
          rw [Functor.map_id]
          simp only [Localization.Construction.ψ₁, Quiv.lift_map, Paths.of_map,
            Prefunctor.mapPath_toPath, composePath_toPath]
          change (functor F S).map (𝟙 X) = 𝟙 ((functor F S).obj X)
          exact (functor F S).map_id X
      | comp f g =>
          rw [Functor.map_comp]
          simp only [Localization.Construction.ψ₁, Quiv.lift_map,
            Paths.of_map, Prefunctor.mapPath_toPath, composePath_toPath]
          change (functor F S).map (f ≫ g) = (functor F S).map f ≫ (functor F S).map g
          exact (functor F S).map_comp f g
      | Winv₁ w hw =>
          rw [Functor.map_comp, Functor.map_id]
          simp only [Quiv.lift_map, Localization.Construction.ψ₁,
            Localization.Construction.ψ₂, Paths.of_map, Prefunctor.mapPath_toPath,
            composePath_toPath, composePath_id]
          apply Limits.limit.hom_ext
          intro j
          change (LeftDerived.Value.map F S w.hom ≫ _) ≫ _ = _
          erw [Category.assoc, Limits.limit.lift_π, LeftDerived.Value.map_π]
          change Limits.limit.π _ (StructuredArrow.mk
              ((Localization.Construction.wIso w.hom hw).hom ≫
                (Localization.Construction.wIso w.hom hw).inv ≫ j.hom)) = 𝟙 _ ≫ _
          erw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
          dsimp only [Domain.toPointwise, ObjectProperty.ιOfLE,
            Localization.Construction.ιPaths] at j ⊢ <;>
            simp only [Category.id_comp] <;> rfl
      | Winv₂ w hw =>
          rw [Functor.map_comp, Functor.map_id]
          simp only [Quiv.lift_map, Localization.Construction.ψ₁,
            Localization.Construction.ψ₂, Paths.of_map, Prefunctor.mapPath_toPath,
            composePath_toPath, composePath_id]
          apply Limits.limit.hom_ext
          intro j
          change (_ ≫ LeftDerived.Value.map F S w.hom) ≫ _ = _
          erw [Category.assoc, LeftDerived.Value.map_π, Limits.limit.lift_π]
          change Limits.limit.π _ (StructuredArrow.mk
              ((Localization.Construction.wIso w.hom hw).inv ≫
                (Localization.Construction.wIso w.hom hw).hom ≫ j.hom)) = 𝟙 _ ≫ _
          erw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
          dsimp only [Domain.toPointwise, ObjectProperty.ιOfLE,
            Localization.Construction.ιPaths] at j ⊢ <;>
            simp only [Category.id_comp] <;> rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison between the localized left-derived factorization and the
left-derived functor on the essential-constancy domain. -/
@[stacks 05SE "left-derived factorization comparison"]
noncomputable def facIso [IsSaturatedMultiplicativeSystem S] :
    (system F S).Q ⋙ localizationFactorization F S ≅ functor F S :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro X Y f
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    change (Quiv.lift _).map (Localization.Construction.ψ₁ (system F S) f) = _
    simp only [Localization.Construction.ψ₁, Quiv.lift_map, Paths.of_map,
      Prefunctor.mapPath_toPath, composePath_toPath])

/-- The explicit factorization carries its canonical comparison with the original functor. -/
noncomputable instance localizationFactorization.lifting [IsSaturatedMultiplicativeSystem S] :
    Localization.Lifting (system F S).Q (system F S) (functor F S)
      (localizationFactorization F S) :=
  ⟨facIso F S⟩

namespace localizationFactorization

set_option backward.isDefEq.respectTransparency false in
/-- The localized left-derived factorization maps a localized morphism of the domain by
conjugating the canonical pointwise value map with the factorization comparison. -/
@[stacks 05SE "left-derived factorization on localized morphisms"]
theorem map_Q [IsSaturatedMultiplicativeSystem S] {X Y : Domain F S} (f : X ⟶ Y) :
    (localizationFactorization F S).map ((system F S).Q.map f) =
      (facIso F S).hom.app X ≫ LeftDerived.Value.map F S f.hom ≫
        (facIso F S).inv.app Y := by
  change (localizationFactorization F S).map ((system F S).Q.map f) =
    (facIso F S).hom.app X ≫ (functor F S).map f ≫ (facIso F S).inv.app Y
  have h := congrArg (fun k ↦ k ≫ (facIso F S).inv.app Y)
    ((facIso F S).hom.naturality f)
  simpa only [Functor.comp_map, Category.assoc, Iso.hom_inv_id_app, Category.comp_id] using h

end localizationFactorization

section Shift

variable [HasShift D ℤ] [HasShift D' ℤ] [F.CommShift ℤ] [S.IsCompatibleWithShift ℤ]

set_option backward.isDefEq.respectTransparency false in
private theorem toPointwise_shift_hom (n : ℤ) (X : Domain F S) :
    ((Definedness.property F S).isoMk
      (((objects F S).ι.commShiftIso n).app X ≪≫
        (((Definedness.property F S).ι.commShiftIso n).app
          ((Domain.toPointwise F S).obj X)).symm)).hom =
      (Functor.CommShift.OfComp.iso (show Domain.toPointwise F S ⋙ (Definedness.property F S).ι ≅ (objects F S).ι from Iso.refl _) n).hom.app X := by
  apply (Definedness.property F S).ι.map_injective
  change ((objects F S).ι.commShiftIso n).hom.app X ≫
      ((Definedness.property F S).ι.commShiftIso n).inv.app ((Domain.toPointwise F S).obj X) =
    (Definedness.property F S).ι.map
      ((Functor.CommShift.OfComp.iso (show Domain.toPointwise F S ⋙ (Definedness.property F S).ι ≅ (objects F S).ι from Iso.refl _) n).hom.app X)
  symm
  have h := (Functor.CommShift.OfComp.map_iso_hom_app (show Domain.toPointwise F S ⋙ (Definedness.property F S).ι ≅ (objects F S).ι from Iso.refl _) n X)
  simp only [Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id] at h
  erw [Functor.map_id, Category.id_comp] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion of the essential-constancy domain into the pointwise-existence domain commutes
with shifts; its comparison is transported from the two full-subcategory inclusions. -/
@[stacks 05SE "shift comparison of the left domain inclusion"]
noncomputable instance Domain.toPointwise.commShift : (Domain.toPointwise F S).CommShift ℤ where
  commShiftIso n := NatIso.ofComponents
    (fun X ↦ (Definedness.property F S).isoMk
      (((objects F S).ι.commShiftIso n).app X ≪≫
        (((Definedness.property F S).ι.commShiftIso n).app
          ((Domain.toPointwise F S).obj X)).symm))
    (by
      intro X Y f
      apply (Definedness.property F S).ι.map_injective
      change (objects F S).ι.map (f⟦n⟧') ≫
          ((objects F S).ι.commShiftIso n).hom.app Y ≫
            ((Definedness.property F S).ι.commShiftIso n).inv.app
              ((Domain.toPointwise F S).obj Y) =
        (((objects F S).ι.commShiftIso n).hom.app X ≫
          ((Definedness.property F S).ι.commShiftIso n).inv.app
            ((Domain.toPointwise F S).obj X)) ≫
          (Definedness.property F S).ι.map (((Domain.toPointwise F S).map f)⟦n⟧')
      rw [← Category.assoc, Functor.commShiftIso_hom_naturality, Category.assoc]
      change _ ≫ (shiftFunctor D n).map
          ((Definedness.property F S).ι.map ((Domain.toPointwise F S).map f)) ≫ _ = _
      rw [Functor.commShiftIso_inv_naturality, ← Category.assoc])
  commShiftIso_zero := by
    apply Iso.ext
    apply NatTrans.ext
    funext X
    have h := congrArg (fun e ↦ e.hom.app X)
      (Functor.CommShift.ofComp (show Domain.toPointwise F S ⋙ (Definedness.property F S).ι ≅ (objects F S).ι from Iso.refl _) ℤ).commShiftIso_zero
    change (Functor.CommShift.OfComp.iso (show Domain.toPointwise F S ⋙ (Definedness.property F S).ι ≅ (objects F S).ι from Iso.refl _) (0 : ℤ)).hom.app X = _ at h
    simpa only [← toPointwise_shift_hom F S, NatIso.ofComponents_hom_app] using h
  commShiftIso_add := by
    intro a b
    apply Iso.ext
    apply NatTrans.ext
    funext X
    have h := congrArg (fun e ↦ e.hom.app X)
      ((Functor.CommShift.ofComp (show Domain.toPointwise F S ⋙ (Definedness.property F S).ι ≅ (objects F S).ι from Iso.refl _) ℤ).commShiftIso_add a b)
    simp only [Functor.CommShift.isoAdd_hom_app] at h
    change (Functor.CommShift.OfComp.iso (show Domain.toPointwise F S ⋙ (Definedness.property F S).ι ≅ (objects F S).ι from Iso.refl _) (a + b)).hom.app X =
      (Domain.toPointwise F S).map ((shiftFunctorAdd (Domain F S) a b).hom.app X) ≫
        (Functor.CommShift.OfComp.iso (show Domain.toPointwise F S ⋙ (Definedness.property F S).ι ≅ (objects F S).ι from Iso.refl _) b).hom.app (X⟦a⟧) ≫
        (shiftFunctor (Definedness.Domain F S) b).map
          ((Functor.CommShift.OfComp.iso (show Domain.toPointwise F S ⋙ (Definedness.property F S).ι ≅ (objects F S).ι from Iso.refl _) a).hom.app X) ≫
        (shiftFunctorAdd (Definedness.Domain F S) a b).inv.app
          ((Domain.toPointwise F S).obj X) at h
    simpa only [Functor.CommShift.isoAdd_hom_app, NatIso.ofComponents_hom_app,
      ← toPointwise_shift_hom F S] using h

/-- The left-derived functor on its essential-constancy domain commutes with shifts. -/
@[stacks 05SE "(2), left-derived shift compatibility"]
noncomputable instance functor.commShift : (functor F S).CommShift ℤ :=
  inferInstanceAs ((Domain.toPointwise F S ⋙ Definedness.functor F S).CommShift ℤ)

set_option backward.isDefEq.respectTransparency false in
private theorem localizationFactorization_shift_hom [IsSaturatedMultiplicativeSystem S]
    (n : ℤ) (X : (system F S).Localization) :
    (let A := (Localization.Construction.objEquiv (system F S)).symm X;
      (localizationFactorization F S).mapIso
          (((system F S).Q.commShiftIso n).app A).symm ≪≫
        (facIso F S).app (A⟦n⟧) ≪≫
        ((functor F S).commShiftIso n).app A ≪≫
        (shiftFunctor D' n).mapIso ((facIso F S).app A).symm).hom =
      (Functor.commShiftOfLocalization.iso (system F S).Q (system F S)
        (functor F S) (localizationFactorization F S) n).hom.app X := by
  rcases X with ⟨⟨A⟩⟩
  change (localizationFactorization F S).map (((system F S).Q.commShiftIso n).inv.app A) ≫
      (Localization.Lifting.iso (system F S).Q (system F S)
        (functor F S) (localizationFactorization F S)).hom.app (A⟦n⟧) ≫
      ((functor F S).commShiftIso n).hom.app A ≫
      (shiftFunctor D' n).map ((Localization.Lifting.iso (system F S).Q (system F S)
        (functor F S) (localizationFactorization F S)).inv.app A) =
    (Functor.commShiftOfLocalization.iso (system F S).Q (system F S)
      (functor F S) (localizationFactorization F S) n).hom.app ((system F S).Q.obj A)
  exact (Functor.commShiftOfLocalization.iso_hom_app (system F S).Q (system F S)
    (functor F S) (localizationFactorization F S) n A).symm

set_option backward.isDefEq.respectTransparency false in
/-- The localized left-derived factorization commutes with shifts, using its comparison on
the original object underlying each localization object. -/
@[stacks 05SE "(7), left-derived factorization shift compatibility"]
noncomputable instance localizationFactorization.commShift [IsSaturatedMultiplicativeSystem S] :
    (localizationFactorization F S).CommShift ℤ where
  commShiftIso n := NatIso.ofComponents
    (fun X ↦
      let A := (Localization.Construction.objEquiv (system F S)).symm X
      (localizationFactorization F S).mapIso
          (((system F S).Q.commShiftIso n).app A).symm ≪≫
        (facIso F S).app (A⟦n⟧) ≪≫
        ((functor F S).commShiftIso n).app A ≪≫
        (shiftFunctor D' n).mapIso ((facIso F S).app A).symm)
    (by
      intro X Y f
      simpa only [← localizationFactorization_shift_hom F S] using
        (Functor.commShiftOfLocalization.iso (system F S).Q (system F S)
          (functor F S) (localizationFactorization F S) n).hom.naturality f)
  commShiftIso_zero := by
    ext X
    have h := congrArg (fun e ↦ e.hom.app X)
      (Functor.commShiftOfLocalization (system F S).Q (system F S) ℤ
        (functor F S) (localizationFactorization F S)).commShiftIso_zero
    change (Functor.commShiftOfLocalization.iso (system F S).Q (system F S)
      (functor F S) (localizationFactorization F S) 0).hom.app X = _ at h
    simpa only [← localizationFactorization_shift_hom F S,
      NatIso.ofComponents_hom_app] using h
  commShiftIso_add := by
    intro a b
    ext X
    have h := congrArg (fun e ↦ e.hom.app X)
      ((Functor.commShiftOfLocalization (system F S).Q (system F S) ℤ
        (functor F S) (localizationFactorization F S)).commShiftIso_add a b)
    simp only [Functor.CommShift.isoAdd_hom_app] at h
    change (Functor.commShiftOfLocalization.iso (system F S).Q (system F S)
        (functor F S) (localizationFactorization F S) (a + b)).hom.app X =
      (localizationFactorization F S).map
          ((shiftFunctorAdd (system F S).Localization a b).hom.app X) ≫
        (Functor.commShiftOfLocalization.iso (system F S).Q (system F S)
          (functor F S) (localizationFactorization F S) b).hom.app (X⟦a⟧) ≫
        (shiftFunctor D' b).map
          ((Functor.commShiftOfLocalization.iso (system F S).Q (system F S)
            (functor F S) (localizationFactorization F S) a).hom.app X) ≫
        (shiftFunctorAdd D' a b).inv.app ((localizationFactorization F S).obj X) at h
    simpa only [Functor.CommShift.isoAdd_hom_app, NatIso.ofComponents_hom_app,
      ← localizationFactorization_shift_hom F S] using h

set_option backward.isDefEq.respectTransparency false in
/-- The left-derived factorization comparison is compatible with shifts. -/
@[stacks 05SE "left-derived factorization comparison shift compatibility"]
noncomputable instance facIso.homCommShift [IsSaturatedMultiplicativeSystem S] :
    NatTrans.CommShift (facIso F S).hom ℤ where
  shift_comm := by
    intro n
    ext X
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.commShiftIso_comp_hom_app]
    change ((localizationFactorization F S).map
        (((system F S).Q.commShiftIso n).hom.app X) ≫
      ((localizationFactorization F S).map
          (((system F S).Q.commShiftIso n).inv.app X) ≫
        (facIso F S).hom.app (X⟦n⟧) ≫
        ((functor F S).commShiftIso n).hom.app X ≫
        (shiftFunctor D' n).map ((facIso F S).inv.app X))) ≫
      (shiftFunctor D' n).map ((facIso F S).hom.app X) =
      (facIso F S).hom.app (X⟦n⟧) ≫ ((functor F S).commShiftIso n).hom.app X
    simp only [Category.assoc]
    erw [← Functor.map_comp_assoc, Iso.hom_inv_id_app, Functor.map_id, Category.id_comp]
    erw [← Functor.map_comp, Iso.inv_hom_id_app, Functor.map_id, Category.comp_id]

end Shift

end Functor.LeftDerived.DefinedAt

end CategoryTheory
