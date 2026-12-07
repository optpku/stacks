module

public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Torsion
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.EtaleInverseImage
public import ReasLib.AlgebraicGeometry.Scheme.Sites.H.DerivedComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig.Proper
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fppf and étale derived comparisons

Small étale inverse images have no higher topology-comparison direct images.
Finite direct images commute with these inverse images, as do proper derived
direct images on bounded-below complexes with locally torsion cohomology.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.GrothendieckTopology
open CategoryTheory.Sheaf

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.FppfEtale

/-- The topology-comparison right derived functor exists by bounded-below
injective resolutions in the large-coefficient sheaf category. -/
instance epsilonPushforward_hasRightDerivedFunctor (X : Scheme.{u}) :
    (epsilonPushforward X).toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso
        (Sheaf (fppfTopology.over X) AddCommGrpCat.{u + 1})) :=
  Etale.SmallToBig.DerivedModels.hasRightDerivedFunctor (fppfTopology.over X)
    (epsilonPushforward X)

/-- The generic topology-comparison API uses the generated topologies directly.
Keep its resolution certificate in that form so instance search need not unfold
the `epsilonPushforward` and `fppfTopology` aliases. -/
instance (priority := 1100) epsilonComparisonPushforward_hasRightDerivedFunctor
    (X : Scheme.{u}) :
    (comparisonTopologyPushforwardAb
      (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) X).toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso
        (Sheaf (fppfPrecoverage.toGrothendieck.over X) AddCommGrpCat.{u + 1})) :=
  Etale.SmallToBig.DerivedModels.hasRightDerivedFunctor
    (fppfPrecoverage.toGrothendieck.over X)
    (comparisonTopologyPushforwardAb
      (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) X)

/-- The big fppf right derived direct image has the same proved resolution source. -/
instance fppfPushforward_hasRightDerivedFunctor {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (fppfPushforwardAb f).toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso
        (Sheaf (fppfTopology.over X) AddCommGrpCat.{u + 1})) :=
  Etale.SmallToBig.DerivedModels.hasRightDerivedFunctor (fppfTopology.over X)
    (fppfPushforwardAb f)

/-- The big étale direct image used in the comparison with fppf has a
bounded-below injective-resolution model. -/
instance etaleOverPushforward_hasRightDerivedFunctor {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ((Over.map f).sheafPushforwardCocontinuous AddCommGrpCat.{u + 1}
      (etaleTopology.over X) (etaleTopology.over Y)).toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso
        (Sheaf (etaleTopology.over X) AddCommGrpCat.{u + 1})) :=
  Etale.SmallToBig.DerivedModels.hasRightDerivedFunctor (etaleTopology.over X) _

/-- For an abelian sheaf `F` on `X_étale`, the canonical map
`π_X⁻¹ F ⟶ ε_{X,*}(a_X⁻¹ F)` is an isomorphism. -/
@[stacks 0DDS]
instance aInverse_unit_isIso {X : Scheme.{u}}
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    IsIso (aInverse_unit X F) := sorry

/-- For an abelian sheaf `F` on `X_étale` and `0 < i`, the higher
direct images `R^i ε_{X,*}(a_X⁻¹ F)` vanish. -/
@[stacks 0DDS]
theorem aInverse_higherDirectImage_isZero {X : Scheme.{u}}
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (i : ℕ) (hi : 0 < i) :
    IsZero
      (((epsilonPushforward X).rightDerived i).obj ((aInverseAb X).obj F)) := sorry

/-- For a finite morphism `f : X ⟶ Y` and an abelian sheaf `F` on
`X_étale`, inverse image along `a` identifies `R^i f_small,* F` with
`R^i f_big,fppf,* (a_X⁻¹ F)`. -/
@[stacks 0DDS]
theorem finite_higherDirectImage {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (i : ℕ) :
    IsIsomorphic
      ((aInverseAb Y).obj (((smallPushforwardAb f).rightDerived i).obj F))
      (((fppfPushforwardAb f).rightDerived i).obj ((aInverseAb X).obj F)) := sorry

/-- For `K` in `D⁺(X_étale)`, the canonical map
`π_X⁻¹ K ⟶ Rε_{X,*}(a_X⁻¹ K)` is an isomorphism. -/
@[stacks 0DDS]
instance derivedUnit_isIso {X : Scheme.{u}}
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})) :
    IsIso ((Derived.Plus.unit
      (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) X).app
        ((piInverseImagePlus X).obj K)) :=
  sorry

/-- For a finite morphism `f : X ⟶ Y` and `K` in `D⁺(X_étale)`,
inverse image along `a` identifies `Rf_small,* K` with `Rf_big,fppf,* (a_X⁻¹ K)`. -/
@[stacks 0DDS]
theorem finite_derivedPushforward {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})) :
    IsIsomorphic
      ((aInverseAbPlus Y).obj
        ((Adjunction.Derived.Plus.right (smallPushforwardAb f)).obj K))
      ((Derived.Over.Plus.pushforward fppfTopology f).obj
        ((aInverseAbPlus X).obj K)) := sorry

/-- The canonical inverse-image square for small étale and big fppf `D⁺`.
It composes the small-to-big étale square with the change-of-topology square. -/
def derivedInverseImageSquare {X Y : Scheme.{u}} (f : X ⟶ Y) :
    aInverseAbPlus Y ⋙ Derived.Over.Plus.pullback fppfTopology f ≅
      ExactFunctor.Derived.Plus.functor (Etale.SmallToBig.largeSmallPullbackExact f) ⋙
        aInverseAbPlus X :=
  Functor.associator (piInverseImagePlus Y)
      (Derived.Plus.pullback
        (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) Y)
      (Derived.Over.Plus.pullback fppfTopology f) ≪≫
    Functor.isoWhiskerLeft (piInverseImagePlus Y)
      (Derived.Plus.overMapPullbackComparisonIso
        (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) f).symm ≪≫
    (Functor.associator (piInverseImagePlus Y)
      (Derived.Over.Plus.pullback etaleTopology f)
      (Derived.Plus.pullback
        (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) X)).symm ≪≫
    Functor.isoWhiskerRight (Etale.SmallToBig.plusSmallBigInverseImageSquare_large f)
      (Derived.Plus.pullback
        (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) X) ≪≫
    Functor.associator
      (ExactFunctor.Derived.Plus.functor (Etale.SmallToBig.largeSmallPullbackExact f))
      (piInverseImagePlus X)
      (Derived.Plus.pullback
        (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) X)

/-- The canonical base-change mate
`Rf_small,* ⋙ a_Y⁻¹ ⟶ a_X⁻¹ ⋙ Rf_big,fppf,*`. -/
def derivedPushforwardComparison {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Adjunction.Derived.Plus.right (smallPushforwardAb f) ⋙ aInverseAbPlus Y ⟶
      aInverseAbPlus X ⋙ Derived.Over.Plus.pushforward fppfTopology f :=
  DerivedBaseChange.map
    (Etale.SmallToBig.DerivedModels.adjunction X.smallEtaleTopology
      (Etale.SmallToBig.largeSmallPullbackExact f)
      (smallPushforwardAb f)
      (@smallEtalePullback_sheafAdjunction Y X f AddCommGrpCat.{u + 1} _
        (Etale.SmallToBig.largeSmallEtale_hasWeakSheafify X)
        (Etale.SmallToBig.smallEtalePullback_large_hasLeftKanExtension f)))
    (Etale.SmallToBig.DerivedModels.adjunction (fppfTopology.over X)
      (fppfTopology.overMapPullbackExact f) (fppfPushforwardAb f)
      (fppfTopology.overMapCocontinuousAdjunction AddCommGrpCat.{u + 1} f))
    (derivedInverseImageSquare f)

/-- Canonical commutation `Rf_ét,* Rε_X,* ≅ Rε_Y,* Rf_fppf,*`.
This is obtained by conjugating the specified inverse-image square through the
two composite adjunctions, with no choice of an arbitrary comparison isomorphism. -/
def epsilonDerivedPushforwardIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Derived.Plus.pushforward
        (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) X ⋙
        Derived.Over.Plus.pushforward etaleTopology f ≅
      Derived.Over.Plus.pushforward fppfTopology f ⋙
        Derived.Plus.pushforward
          (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) Y :=
  conjugateIsoEquiv
    ((Derived.Over.Plus.adjunction etaleTopology f).comp
      (Derived.Plus.adjunction
        (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) X))
    ((Derived.Plus.adjunction
        (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) Y).comp
      (Derived.Over.Plus.adjunction fppfTopology f))
    (Derived.Plus.overMapPullbackComparisonIso
      (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) f).symm

section MateCompatibility
universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄
variable {C : Type u₁} {D : Type u₂} {E : Type u₃} {F : Type u₄}
variable [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E] [Category.{v₄} F]
variable {Le : C ⥤ D} {Re : D ⥤ C} {Lf : E ⥤ F} {Rf : F ⥤ E}
variable {Ly : C ⥤ E} {Ry : E ⥤ C} {Lx : D ⥤ F} {Rx : F ⥤ D}

set_option backward.isDefEq.respectTransparency false in
private theorem unit_mate_conjugate
    (ae : Le ⊣ Re) (af : Lf ⊣ Rf) (ay : Ly ⊣ Ry) (ax : Lx ⊣ Rx)
    (t : Le ⋙ Lx ≅ Ly ⋙ Lf) (c : C) (d : D) (q : Le.obj c ⟶ d) :
    ay.unit.app c ≫ Ry.map (af.unit.app (Ly.obj c) ≫
      Rf.map (t.inv.app c ≫ Lx.map q)) ≫
      (conjugateIsoEquiv (ae.comp ax) (ay.comp af) t.symm).inv.app (Lx.obj d) =
    ae.unit.app c ≫ Re.map q ≫ Re.map (ax.unit.app d) := by
  let e := conjugateIsoEquiv (ae.comp ax) (ay.comp af) t.symm
  change ay.unit.app c ≫ Ry.map (af.unit.app (Ly.obj c) ≫
    Rf.map (t.inv.app c ≫ Lx.map q)) ≫ e.inv.app (Lx.obj d) = _
  simp only [Ry.map_comp, Category.assoc]
  rw [← Functor.comp_map, e.inv.naturality, ← Category.assoc, ← Category.assoc]
  have hu := unit_conjugateEquiv (ay.comp af) (ae.comp ax) t.hom c
  change (ay.comp af).unit.app c ≫ e.inv.app ((Ly ⋙ Lf).obj c) = _ at hu
  simp only [Adjunction.comp_unit_app] at hu
  erw [hu]
  simp only [Functor.comp_map, Category.assoc,
    ← Re.map_comp, ← Rx.map_comp, t.hom_inv_id_app_assoc]
  erw [ax.unit.naturality]
  simp only [Functor.comp_map, Re.map_comp]

end MateCompatibility

section
variable {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
  {G : C₁ ⥤ C₂} {F : C₂ ⥤ C₁} (adj : G ⊣ F)
  {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂)
  [L₁.IsLocalization W₁] [L₂.IsLocalization W₂]
  {G' : D₁ ⥤ D₂} {F' : D₂ ⥤ D₁}
  (α : L₁ ⋙ G' ⟶ G ⋙ L₂) (β : F ⋙ L₁ ⟶ L₂ ⋙ F')
  [(F' ⋙ G').IsRightDerivedFunctor
    (Functor.whiskerRight β G' ≫ (Functor.associator _ _ _).hom) W₂]

set_option backward.isDefEq.respectTransparency false in
private theorem derived_counit_isIso_of_isIso [IsIso α] [IsIso adj.counit] :
    IsIso (adj.derivedε W₂ α β) := by
  let γ : (F ⋙ L₁) ⋙ G' ⟶ L₂ ⋙ 𝟭 D₂ :=
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft F α ≫
      (Functor.associator _ _ _).inv ≫ Functor.whiskerRight adj.counit L₂ ≫
      L₂.leftUnitor.hom ≫ L₂.rightUnitor.inv
  haveI : IsIso γ := by dsimp [γ]; infer_instance
  letI : (𝟭 D₂).IsRightDerivedFunctor γ W₂ :=
    Functor.isRightDerivedFunctor_of_inverts W₂ (𝟭 D₂) (asIso γ).symm
  change IsIso ((F' ⋙ G').rightDerivedDesc
    (Functor.whiskerRight β G' ≫ (Functor.associator _ _ _).hom) W₂ (𝟭 D₂) γ)
  exact ((F' ⋙ G').isRightDerivedFunctor_iff_isIso_rightDerivedDesc
    (Functor.whiskerRight β G' ≫ (Functor.associator _ _ _).hom) W₂ (𝟭 D₂) γ).mp
      inferInstance
end


section ComposedMate
universe uA uB uC uD uE uF vA vB vC vD vE vF
variable {A : Type uA} {B : Type uB} {C : Type uC} {D : Type uD}
  {E : Type uE} {F : Type uF}
  [Category.{vA} A] [Category.{vB} B] [Category.{vC} C]
  [Category.{vD} D] [Category.{vE} E] [Category.{vF} F]
  {Ls : A ⥤ B} {Rs : B ⥤ A} {Le : C ⥤ D} {Re : D ⥤ C}
  {Lf : E ⥤ F} {Rf : F ⥤ E} {Ly : C ⥤ E} {Ry : E ⥤ C}
  {Lx : D ⥤ F} {Rx : F ⥤ D} {P : A ⥤ C} {Q : B ⥤ D}

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem composed_mate_unit
    (aSmall : Ls ⊣ Rs) (ae : Le ⊣ Re) (af : Lf ⊣ Rf)
    (ay : Ly ⊣ Ry) (ax : Lx ⊣ Rx)
    (s : P ⋙ Le ≅ Ls ⋙ Q) (t : Le ⋙ Lx ≅ Ly ⋙ Lf) (K : B) :
    let U := Functor.associator P Ly Lf ≪≫
      Functor.isoWhiskerLeft P t.symm ≪≫
      (Functor.associator P Le Lx).symm ≪≫
      Functor.isoWhiskerRight s Lx ≪≫ Functor.associator Ls Q Lx
    ay.unit.app (P.obj (Rs.obj K)) ≫
      Ry.map ((DerivedBaseChange.map aSmall af U).app K) ≫
      (conjugateIsoEquiv (ae.comp ax) (ay.comp af) t.symm).inv.app
        ((Q ⋙ Lx).obj K) =
      (DerivedBaseChange.map aSmall ae s).app K ≫ Re.map (ax.unit.app (Q.obj K)) := by
  dsimp only
  have h := unit_mate_conjugate ae af ay ax t (P.obj (Rs.obj K)) (Q.obj K)
    (s.hom.app (Rs.obj K) ≫ Q.map (aSmall.counit.app K))
  simpa only [DerivedBaseChange.map, DerivedBaseChange.mapExplicit,
    mateEquiv, Equiv.coe_fn_mk, TwoSquare.mk, TwoSquare.natTrans,
    Iso.trans_hom, Iso.symm_hom, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.comp_obj, Functor.id_obj, Functor.id_map,
    Functor.comp_map, Functor.map_comp, Functor.map_id, Category.assoc,
    Category.id_comp, Category.comp_id, Functor.rightUnitor_inv_app,
    Functor.leftUnitor_hom_app] using h
end ComposedMate

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The fppf mate after `Rε_*` is the étale small/big mate, compatibly with
both comparison units. This is the map-level equality used in Stacks 0DDS(5). -/
theorem derivedPushforwardComparison_epsilon {X Y : Scheme.{u}} (f : X ⟶ Y)
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})) :
    (Derived.Plus.unit
        (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) Y).app
        ((piInverseImagePlus Y).obj
          ((Adjunction.Derived.Plus.right (smallPushforwardAb f)).obj K)) ≫
      (Derived.Plus.pushforward
        (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) Y).map
          ((derivedPushforwardComparison f).app K) ≫
      (epsilonDerivedPushforwardIso f).inv.app ((aInverseAbPlus X).obj K) =
    (Etale.SmallToBig.plusSmallBigPushforwardHom_large f).app K ≫
      (Derived.Over.Plus.pushforward etaleTopology f).map
        ((Derived.Plus.unit
          (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) X).app
            ((piInverseImagePlus X).obj K)) := by
  let aSmall := Etale.SmallToBig.DerivedModels.adjunction X.smallEtaleTopology
    (Etale.SmallToBig.largeSmallPullbackExact f) (smallPushforwardAb f)
    (@smallEtalePullback_sheafAdjunction Y X f AddCommGrpCat.{u + 1} _
      (Etale.SmallToBig.largeSmallEtale_hasWeakSheafify X)
      (Etale.SmallToBig.smallEtalePullback_large_hasLeftKanExtension f))
  have h := composed_mate_unit aSmall
    (Derived.Over.Plus.adjunction etaleTopology f)
    (Derived.Over.Plus.adjunction fppfTopology f)
    (Derived.Plus.adjunction
      (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) Y)
    (Derived.Plus.adjunction
      (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) X)
    (Etale.SmallToBig.plusSmallBigInverseImageSquare_large f)
    (Derived.Plus.overMapPullbackComparisonIso
      (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) f) K
  simpa only [aSmall, derivedPushforwardComparison, derivedInverseImageSquare,
    Etale.SmallToBig.plusSmallBigPushforwardHom_large, epsilonDerivedPushforwardIso,
    Etale.SmallToBig.DerivedModels.right_eq,
    Etale.SmallToBig.DerivedModels.adjunction_eq,
    Derived.Plus.unit, Derived.Over.Plus.adjunction, Adjunction.Derived.Plus.left] using h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On bounded-below objects, `Rε_*` detects isomorphisms of arrows out of
small-étale inverse images. The exact left action and the fully faithful
underived right adjoint make the derived counit invertible. -/
theorem isIso_of_epsilon_map_isIso {Y : Scheme.{u}}
    (L : DerivedCategory.Plus (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}))
    (M : DerivedCategory.Plus (Sheaf (fppfTopology.over Y) AddCommGrpCat.{u + 1}))
    (α : (aInverseAbPlus Y).obj L ⟶ M)
    (hα : IsIso ((Derived.Plus.pushforward
      (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) Y).map α)) :
    IsIso α := by
  letI : HasWeakSheafify (fppfTopology.over Y) AddCommGrpCat.{u + 1} :=
    HasSheafify.isRightAdjoint
  letI : (epsilonPushforward Y).Full := {
    map_surjective := fun f => ⟨⟨f.hom⟩, rfl⟩ }
  letI : (epsilonPushforward Y).Faithful := {
    map_injective := by
      intro U V f g h
      apply (sheafToPresheaf (fppfTopology.over Y) AddCommGrpCat.{u + 1}).map_injective
      exact congrArg (fun k => k.hom) h }
  haveI : (epsilonPushforward Y).mapHomotopyCategoryPlus.Full := inferInstance
  haveI : (epsilonPushforward Y).mapHomotopyCategoryPlus.Faithful := inferInstance
  let a := Adjunction.mapHomotopyCategoryPlusAdjunction
    (comparisonTopologyAdjunction AddCommGrpCat.{u + 1}
      (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) Y)
  haveI : IsIso a.counit := Adjunction.counit_isIso_of_R_fully_faithful a
  let le := comparisonTopologyPullbackAbExact
    (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) Y
  letI : EnoughInjectives
      (Sheaf (fppfPrecoverage.toGrothendieck.over Y) AddCommGrpCat.{u + 1}) :=
    CategoryTheory.AbelianSheaf.enoughInjectives (fppfPrecoverage.toGrothendieck.over Y)
  letI : (epsilonPushforward Y).toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso
        (Sheaf (fppfPrecoverage.toGrothendieck.over Y) AddCommGrpCat.{u + 1})) :=
    epsilonComparisonPushforward_hasRightDerivedFunctor Y
  let pair := Adjunction.Derived.Plus.hasPair le (epsilonPushforward Y)
  letI := pair.rightLeft
  haveI : IsIso ((Derived.Plus.adjunction
      (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) Y).counit) :=
    derived_counit_isIso_of_isIso
      (L₁ := (DerivedCategory.Plus.Qh :
        HomotopyCategory.Plus (Sheaf (etaleTopology.over Y) AddCommGrpCat.{u + 1}) ⥤
          DerivedCategory.Plus (Sheaf (etaleTopology.over Y) AddCommGrpCat.{u + 1})))
      (L₂ := (DerivedCategory.Plus.Qh :
        HomotopyCategory.Plus (Sheaf (fppfTopology.over Y) AddCommGrpCat.{u + 1}) ⥤
          DerivedCategory.Plus (Sheaf (fppfTopology.over Y) AddCommGrpCat.{u + 1}))) a
      (HomotopyCategory.Plus.quasiIso
        (Sheaf (fppfTopology.over Y) AddCommGrpCat.{u + 1}))
      (Adjunction.Derived.Plus.leftFactor
        (comparisonTopologyPullbackAbExact
          (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) Y))
      (Adjunction.Derived.Plus.rightUnit (epsilonPushforward Y))
  let ff := (Derived.Plus.adjunction
    (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) Y).fullyFaithfulROfIsIsoCounit
  letI := ff.full
  letI := ff.faithful
  letI := hα
  exact isIso_of_reflects_iso α (Derived.Plus.pushforward
    (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) Y)

set_option backward.isDefEq.respectTransparency false in
/-- For a proper morphism, the canonical derived base-change mate is an
isomorphism on bounded-below complexes with locally torsion cohomology sheaves. -/
@[stacks 0DDS]
theorem proper_torsion_derivedPushforward_isIso {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsProper f]
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}))
    (hK : DerivedCategory.Plus.cohomologyIn
      (Sheaf.torsion X.smallEtaleTopology) K) :
    IsIso ((derivedPushforwardComparison f).app K) := by
  letI : IsIso ((Derived.Plus.unit
      (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) X).app
        ((piInverseImagePlus X).obj K)) := derivedUnit_isIso K
  letI := derivedUnit_isIso ((Adjunction.Derived.Plus.right (smallPushforwardAb f)).obj K)
  have hRight : IsIso ((Derived.Over.Plus.pushforward etaleTopology f).map
      ((Derived.Plus.unit
        (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) X).app
          ((piInverseImagePlus X).obj K))) :=
    ((Derived.Over.Plus.pushforward etaleTopology f).mapIso
      (asIso ((Derived.Plus.unit
        (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) X).app
          ((piInverseImagePlus X).obj K)))).isIso_hom
  have hComp := IsIso.comp_isIso'
    (Etale.SmallToBig.proper_smallBigDerivedPushforward_plus_isIso_large f K hK) hRight
  rw [← derivedPushforwardComparison_epsilon f K] at hComp
  letI := hComp
  letI : IsIso ((epsilonDerivedPushforwardIso f).inv.app ((aInverseAbPlus X).obj K)) :=
    ((epsilonDerivedPushforwardIso f).symm.app ((aInverseAbPlus X).obj K)).isIso_hom
  letI := IsIso.of_isIso_comp_left
    ((Derived.Plus.unit
      (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) Y).app
        ((piInverseImagePlus Y).obj
          ((Adjunction.Derived.Plus.right (smallPushforwardAb f)).obj K)))
    ((Derived.Plus.pushforward
        (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) Y).map
          ((derivedPushforwardComparison f).app K) ≫
      (epsilonDerivedPushforwardIso f).inv.app ((aInverseAbPlus X).obj K))
  have hMap := IsIso.of_isIso_comp_right
    ((Derived.Plus.pushforward
      (Precoverage.toGrothendieck_mono etalePrecoverage_le_fppfPrecoverage) Y).map
        ((derivedPushforwardComparison f).app K))
    ((epsilonDerivedPushforwardIso f).inv.app ((aInverseAbPlus X).obj K))
  exact isIso_of_epsilon_map_isIso
    ((Adjunction.Derived.Plus.right (smallPushforwardAb f)).obj K)
    ((Derived.Over.Plus.pushforward fppfTopology f).obj ((aInverseAbPlus X).obj K))
    ((derivedPushforwardComparison f).app K) hMap

/-- For a proper morphism `f : X ⟶ Y` and `K` in `D⁺(X_étale)`
with locally torsion cohomology sheaves, inverse image along `a` identifies
`Rf_small,* K` with `Rf_big,fppf,* (a_X⁻¹ K)` via the canonical base-change mate. -/
@[stacks 0DDS]
theorem proper_torsion_derivedPushforward {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}))
    (hK : DerivedCategory.Plus.cohomologyIn
      (Sheaf.torsion X.smallEtaleTopology) K) :
    IsIsomorphic
      ((aInverseAbPlus Y).obj
        ((Adjunction.Derived.Plus.right (smallPushforwardAb f)).obj K))
      ((Derived.Over.Plus.pushforward fppfTopology f).obj
        ((aInverseAbPlus X).obj K)) := by
  rcases (proper_torsion_derivedPushforward_isIso f K hK).out with ⟨g, hg, gh⟩
  exact ⟨⟨(derivedPushforwardComparison f).app K, g, hg, gh⟩⟩

end AlgebraicGeometry.Scheme.FppfEtale

end
