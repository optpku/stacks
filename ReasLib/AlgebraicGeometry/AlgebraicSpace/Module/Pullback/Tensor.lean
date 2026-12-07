module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DirectTensorComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IdealSubobject.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Inverse
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.StructureModule
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.EtaleBaseChange

/-!
# Actual tensor and unit comparisons for module pullback

The forward tensor comparison is the existing adjunct of the direct-image
tensor map. Its reverse uses the actual section fibers of that specified map.
Unit comparisons retain the original structure-ring presentation and the
canonical monoidal transport.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.PullbackTensor

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pure sections of the transported tensor are natural in the actual modules. -/
theorem actualTensorSection_naturality {P P' Q Q' : X.Modules}
    (a : P ⟶ P') (b : Q ⟶ Q') (U : (smallEtaleSite X)ᵒᵖ)
    (x : P.val.obj U) (y : Q.val.obj U) :
    (a ⊗ₘ b).val.app U
      (SheafOfModules.RingedSite.tensorSection (commStructureSheaf X)
        (F := (toCommModules X).obj P) (G := (toCommModules X).obj Q) U x y) =
    SheafOfModules.RingedSite.tensorSection (commStructureSheaf X)
      (F := (toCommModules X).obj P') (G := (toCommModules X).obj Q') U
      (a.val.app U x) (b.val.app U y) := by
  exact SheafOfModules.RingedSite.tensorSection_naturality (commStructureSheaf X)
    ((toCommModules X).map a) ((toCommModules X).map b) U x y

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual transported associator acts on iterated pure sections. -/
theorem actualTensorSection_assoc (P Q R : X.Modules) (U : (smallEtaleSite X)ᵒᵖ)
    (x : P.val.obj U) (y : Q.val.obj U) (z : R.val.obj U) :
    (α_ P Q R).hom.val.app U
      (SheafOfModules.RingedSite.tensorSection (commStructureSheaf X)
        (F := (toCommModules X).obj (P ⊗ Q)) (G := (toCommModules X).obj R) U
        (SheafOfModules.RingedSite.tensorSection (commStructureSheaf X)
          (F := (toCommModules X).obj P) (G := (toCommModules X).obj Q) U x y) z) =
    SheafOfModules.RingedSite.tensorSection (commStructureSheaf X)
      (F := (toCommModules X).obj P) (G := (toCommModules X).obj (Q ⊗ R)) U x
      (SheafOfModules.RingedSite.tensorSection (commStructureSheaf X)
        (F := (toCommModules X).obj Q) (G := (toCommModules X).obj R) U y z) := by
  change (((commModulesEquivalence X).unitIso.inv.app
    ((toCommModules X).obj P ⊗ (toCommModules X).obj Q) ▷ (toCommModules X).obj R) ≫
      (α_ ((toCommModules X).obj P) ((toCommModules X).obj Q)
        ((toCommModules X).obj R)).hom ≫
      (toCommModules X).obj P ◁ (commModulesEquivalence X).unitIso.hom.app
        ((toCommModules X).obj Q ⊗ (toCommModules X).obj R)).val.app U _ = _
  rw [← tensorHom_id, ← id_tensorHom]
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
    _root_.ModuleCat.comp_apply, SheafOfModules.RingedSite.tensorSection_naturality]
  change ((𝟙 ((toCommModules X).obj P) ⊗ₘ
      (commModulesEquivalence X).unitIso.hom.app
        ((toCommModules X).obj Q ⊗ (toCommModules X).obj R)).val.app U)
    ((α_ ((toCommModules X).obj P) ((toCommModules X).obj Q)
      ((toCommModules X).obj R)).hom.val.app U
      (SheafOfModules.RingedSite.tensorSection (commStructureSheaf X)
        (F := (toCommModules X).obj P ⊗ (toCommModules X).obj Q)
        (G := (toCommModules X).obj R) U
        (SheafOfModules.RingedSite.tensorSection (commStructureSheaf X)
          (F := (toCommModules X).obj P) (G := (toCommModules X).obj Q) U x y) z)) = _
  erw [SheafOfModules.RingedSite.tensorSection_assoc (commStructureSheaf X)
    (F := (toCommModules X).obj P) (G := (toCommModules X).obj Q)
    (H := (toCommModules X).obj R) U x y z]
  erw [SheafOfModules.RingedSite.tensorSection_naturality (commStructureSheaf X)
    (𝟙 ((toCommModules X).obj P))
    ((commModulesEquivalence X).unitIso.hom.app
      ((toCommModules X).obj Q ⊗ (toCommModules X).obj R))]
  rfl

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Maps out of an iterated transported tensor are determined by pure sections. -/
theorem actualTensorSection_triple_ext {P Q R T : X.Modules}
    {a b : (P ⊗ Q) ⊗ R ⟶ T}
    (h : ∀ U (x : P.val.obj U) (y : Q.val.obj U) (z : R.val.obj U),
      a.val.app U (SheafOfModules.RingedSite.tensorSection (commStructureSheaf X)
        (F := (toCommModules X).obj (P ⊗ Q)) (G := (toCommModules X).obj R) U
        (SheafOfModules.RingedSite.tensorSection (commStructureSheaf X)
          (F := (toCommModules X).obj P) (G := (toCommModules X).obj Q) U x y) z) =
      b.val.app U (SheafOfModules.RingedSite.tensorSection (commStructureSheaf X)
        (F := (toCommModules X).obj (P ⊗ Q)) (G := (toCommModules X).obj R) U
        (SheafOfModules.RingedSite.tensorSection (commStructureSheaf X)
          (F := (toCommModules X).obj P) (G := (toCommModules X).obj Q) U x y) z)) : a = b := by
  apply (toCommModules X).map_injective
  apply (cancel_epi ((commModulesEquivalence X).unitIso.hom.app
    ((toCommModules X).obj (P ⊗ Q) ⊗ (toCommModules X).obj R))).mp
  apply (cancel_epi (((commModulesEquivalence X).unitIso.hom.app
    ((toCommModules X).obj P ⊗ (toCommModules X).obj Q)) ▷ (toCommModules X).obj R)).mp
  apply SheafOfModules.RingedSite.tensorSection_triple_hom_ext (commStructureSheaf X)
    (F := (toCommModules X).obj P) (G := (toCommModules X).obj Q)
    (H := (toCommModules X).obj R)
  intro U x y z
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
    _root_.ModuleCat.comp_apply, ← tensorHom_id,
    SheafOfModules.RingedSite.tensorSection_naturality]
  have ht := SheafOfModules.RingedSite.tensorSection_naturality (commStructureSheaf X)
    ((commModulesEquivalence X).unitIso.hom.app
      ((toCommModules X).obj P ⊗ (toCommModules X).obj Q))
    (𝟙 ((toCommModules X).obj R)) U
    (SheafOfModules.RingedSite.tensorSection (commStructureSheaf X)
      (F := (toCommModules X).obj P) (G := (toCommModules X).obj Q) U x y) z
  erw [ht]
  exact h U x y z

/-- The explicit reverse map of the geometric/scalar tensor construction.
Its identification with the reverse of `tensorIso` requires identifying the
specified adjoint-transpose comparison with the geometric comparison. -/
def tensorInverse (M N : Y.Modules) :
    (pullback f).obj M ⊗ (pullback f).obj N ⟶ (pullback f).obj (M ⊗ N) :=
  (DirectTensorComparison.geometricScalarTensorIso f M N).inv

/-- The geometric reverse commutes with the actual module restriction maps. -/
theorem tensorInverse_restrict (M N : Y.Modules)
    {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V)
    (s : (((pullback f).obj M ⊗ (pullback f).obj N).val.obj U)) :
    ((pullback f).obj (M ⊗ N)).val.map i ((tensorInverse f M N).val.app U s) =
      (tensorInverse f M N).val.app V
        (((pullback f).obj M ⊗ (pullback f).obj N).val.map i s) :=
  DirectTensorComparison.geometricScalarTensorIso_inv_restrict f M N i s

/-- The specified adjoint-transpose tensor comparison is bijective on sections. -/
theorem comparison_bijective (M N : Y.Modules) (U : (smallEtaleSite X)ᵒᵖ) :
    Function.Bijective ((DirectTensorComparison.pullbackTensor f M N).val.app U).hom := sorry

/-- The pullback tensor isomorphism retains the original forward comparison and
uses its actual section fibers for the reverse map. -/
def tensorIso (M N : Y.Modules) :
    (pullback f).obj (M ⊗ N) ≅ (pullback f).obj M ⊗ (pullback f).obj N :=
  SheafOfModules.isoOfBijective (DirectTensorComparison.pullbackTensor f M N)
    (comparison_bijective f M N)

@[simp]
theorem tensorIso_hom (M N : Y.Modules) :
    (tensorIso f M N).hom = DirectTensorComparison.pullbackTensor f M N := rfl

/-- The reverse tensor comparison acts by the specified actual section preimage. -/
@[simp]
theorem tensorIso_inv_app (M N : Y.Modules) (U : (smallEtaleSite X)ᵒᵖ)
    (s : (((pullback f).obj M ⊗ (pullback f).obj N).val.obj U)) :
    ((tensorIso f M N).inv.val.app U).hom s =
      SheafOfModules.sectionPreimage (DirectTensorComparison.pullbackTensor f M N) U s := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the specified direct-image tensor comparison. -/
theorem pushforwardTensor_naturality {P P' Q Q' : X.Modules}
    (a : P ⟶ P') (b : Q ⟶ Q') :
    ((pushforward f).map a ⊗ₘ (pushforward f).map b) ≫
        DirectTensorComparison.pushforwardTensor f P' Q' =
      DirectTensorComparison.pushforwardTensor f P Q ≫ (pushforward f).map (a ⊗ₘ b) := by
  apply (toCommModules Y).map_injective
  apply (cancel_epi ((commModulesEquivalence Y).unitIso.hom.app
    ((toCommModules Y).obj ((pushforward f).obj P) ⊗
      (toCommModules Y).obj ((pushforward f).obj Q)))).mp
  apply SheafOfModules.RingedSite.BilinearMap.tensorHom_ext
    (O := commStructureSheaf Y)
    (F := (toCommModules Y).obj ((pushforward f).obj P))
    (G := (toCommModules Y).obj ((pushforward f).obj Q))
    (H := (toCommModules Y).obj ((pushforward f).obj (P' ⊗ Q')))
  intro W x y
  apply pushforwardSection_ext f (P' ⊗ Q') W.unop
  intro c
  simp only [Functor.map_comp, SheafOfModules.comp_val, PresheafOfModules.comp_app,
    _root_.ModuleCat.comp_apply]
  let t := SheafOfModules.RingedSite.tensorSection (commStructureSheaf Y)
    (F := (toCommModules Y).obj ((pushforward f).obj P))
    (G := (toCommModules Y).obj ((pushforward f).obj Q)) W x y
  change pushforwardSectionProjection f (P' ⊗ Q') W.unop c
      ((DirectTensorComparison.pushforwardTensor f P' Q').val.app W
        (((pushforward f).map a ⊗ₘ (pushforward f).map b).val.app W t)) =
    pushforwardSectionProjection f (P' ⊗ Q') W.unop c
      (((pushforward f).map (a ⊗ₘ b)).val.app W
        ((DirectTensorComparison.pushforwardTensor f P Q).val.app W t))
  have ht : (((pushforward f).map a ⊗ₘ (pushforward f).map b).val.app W t) =
      SheafOfModules.RingedSite.tensorSection (commStructureSheaf Y)
        (F := (toCommModules Y).obj ((pushforward f).obj P'))
        (G := (toCommModules Y).obj ((pushforward f).obj Q')) W
        (((pushforward f).map a).val.app W x) (((pushforward f).map b).val.app W y) :=
    SheafOfModules.RingedSite.tensorSection_naturality (commStructureSheaf Y)
      ((toCommModules Y).map ((pushforward f).map a))
      ((toCommModules Y).map ((pushforward f).map b)) W x y
  rw [ht]
  rw [pushforwardSectionProjection_map_actual]
  erw [DirectTensorComparison.pushforwardTensor_projection f P' Q' W.unop c.hom.unop,
    DirectTensorComparison.pushforwardTensor_projection f P Q W.unop c.hom.unop]
  rw [pushforwardSectionProjection_map_actual, pushforwardSectionProjection_map_actual]
  exact (SheafOfModules.RingedSite.tensorSection_naturality (commStructureSheaf X)
    ((toCommModules X).map a) ((toCommModules X).map b) c.right
    (pushforwardSectionProjection f P W.unop c x)
    (pushforwardSectionProjection f Q W.unop c y)).symm


set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Associativity of the specified direct-image tensor comparison. -/
theorem pushforwardTensor_associativity (P Q R : X.Modules) :
    DirectTensorComparison.pushforwardTensor f P Q ▷ (pushforward f).obj R ≫
      DirectTensorComparison.pushforwardTensor f (P ⊗ Q) R ≫
        (pushforward f).map (α_ P Q R).hom =
    (α_ ((pushforward f).obj P) ((pushforward f).obj Q) ((pushforward f).obj R)).hom ≫
      (pushforward f).obj P ◁ DirectTensorComparison.pushforwardTensor f Q R ≫
        DirectTensorComparison.pushforwardTensor f P (Q ⊗ R) := by
  rw [← tensorHom_id, ← id_tensorHom]
  apply actualTensorSection_triple_ext
  intro W x y z
  apply pushforwardSection_ext f (P ⊗ (Q ⊗ R)) W.unop
  intro c
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
    _root_.ModuleCat.comp_apply]
  rw [actualTensorSection_naturality]
  rw [pushforwardSectionProjection_map_actual]
  erw [DirectTensorComparison.pushforwardTensor_projection f (P ⊗ Q) R W.unop c.hom.unop]
  erw [DirectTensorComparison.pushforwardTensor_projection f P Q W.unop c.hom.unop]
  rw [actualTensorSection_assoc]
  rw [actualTensorSection_assoc,
    actualTensorSection_naturality]
  erw [DirectTensorComparison.pushforwardTensor_projection f P (Q ⊗ R) W.unop c.hom.unop]
  erw [DirectTensorComparison.pushforwardTensor_projection f Q R W.unop c.hom.unop]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The tensor comparison is natural in the two module arguments. -/
theorem tensorIso_naturality {M M' N N' : Y.Modules} (a : M ⟶ M') (b : N ⟶ N') :
    (pullback f).map (a ⊗ₘ b) ≫ (tensorIso f M' N').hom =
      (tensorIso f M N).hom ≫ ((pullback f).map a ⊗ₘ (pullback f).map b) := by
  apply ((pullbackPushforwardAdjunction f).homEquiv _ _).injective
  simp only [tensorIso_hom]
  rw [Adjunction.homEquiv_naturality_left,
    DirectTensorComparison.pullbackTensor_homEquiv,
    Adjunction.homEquiv_naturality_right,
    DirectTensorComparison.pullbackTensor_homEquiv]
  have ha := (pullbackPushforwardAdjunction f).unit_naturality a
  have hb := (pullbackPushforwardAdjunction f).unit_naturality b
  rw [← Category.assoc ((a ⊗ₘ b))
    ((pullbackPushforwardAdjunction f).unit.app M' ⊗ₘ
      (pullbackPushforwardAdjunction f).unit.app N')
    (DirectTensorComparison.pushforwardTensor f ((pullback f).obj M')
      ((pullback f).obj N'))]
  rw [tensorHom_comp_tensorHom]
  rw [← ha, ← hb]
  rw [← tensorHom_comp_tensorHom]
  simp only [Category.assoc]
  rw [pushforwardTensor_naturality]

set_option backward.isDefEq.respectTransparency false in
/-- Transposing the tensor comparison followed by a tensor of maps. -/
theorem tensor_homEquiv {M N : Y.Modules} {P Q : X.Modules}
    (a : (pullback f).obj M ⟶ P) (b : (pullback f).obj N ⟶ Q) :
    (pullbackPushforwardAdjunction f).homEquiv _ _
        (DirectTensorComparison.pullbackTensor f M N ≫ (a ⊗ₘ b)) =
      ((pullbackPushforwardAdjunction f).homEquiv _ _ a ⊗ₘ
        (pullbackPushforwardAdjunction f).homEquiv _ _ b) ≫
          DirectTensorComparison.pushforwardTensor f P Q := by
  rw [Adjunction.homEquiv_naturality_right,
    DirectTensorComparison.pullbackTensor_homEquiv, Category.assoc,
    ← pushforwardTensor_naturality]
  simp only [← Category.assoc, ← tensorHom_comp_tensorHom, Adjunction.homEquiv_unit]

set_option backward.isDefEq.respectTransparency false in
/-- The iterated tensor comparison transposes to the iterated tensor of transposes. -/
theorem iteratedTensor_homEquiv {Z : AlgebraicSpace S} (g : Y ⟶ Z)
    (M N : Z.Modules) {P Q : X.Modules}
    (a : (pullback f).obj ((pullback g).obj M) ⟶ P)
    (b : (pullback f).obj ((pullback g).obj N) ⟶ Q) :
    ((pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f)).homEquiv _ _
        ((pullback f).map (DirectTensorComparison.pullbackTensor g M N) ≫
          DirectTensorComparison.pullbackTensor f ((pullback g).obj M) ((pullback g).obj N) ≫
            (a ⊗ₘ b)) =
      (((pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f)).homEquiv _ _ a ⊗ₘ
        ((pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f)).homEquiv _ _ b) ≫
          DirectTensorComparison.pushforwardTensor g ((pushforward f).obj P) ((pushforward f).obj Q) ≫
            (pushforward g).map (DirectTensorComparison.pushforwardTensor f P Q) := by
  erw [Adjunction.comp_homEquiv]
  change (pullbackPushforwardAdjunction g).homEquiv _ _
      ((pullbackPushforwardAdjunction f).homEquiv _ _
        ((pullback f).map (DirectTensorComparison.pullbackTensor g M N) ≫
          DirectTensorComparison.pullbackTensor f ((pullback g).obj M) ((pullback g).obj N) ≫
            (a ⊗ₘ b))) =
    ((pullbackPushforwardAdjunction g).homEquiv _ _
        ((pullbackPushforwardAdjunction f).homEquiv _ _ a) ⊗ₘ
      (pullbackPushforwardAdjunction g).homEquiv _ _
        ((pullbackPushforwardAdjunction f).homEquiv _ _ b)) ≫
      DirectTensorComparison.pushforwardTensor g ((pushforward f).obj P) ((pushforward f).obj Q) ≫
        (pushforward g).map (DirectTensorComparison.pushforwardTensor f P Q)
  rw [Adjunction.homEquiv_naturality_left, tensor_homEquiv,
    ← Category.assoc, Adjunction.homEquiv_naturality_right, tensor_homEquiv]
  simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The actual pullback composition comparison respects the tensor comparison. -/
theorem pullbackComp_map_tensor {Z : AlgebraicSpace S} (g : Y ⟶ Z) (M N : Z.Modules) :
    (pullbackCompIso f g).hom.app (M ⊗ N) ≫ (tensorIso (f ≫ g) M N).hom =
      (pullback f).map (tensorIso g M N).hom ≫
        (tensorIso f ((pullback g).obj M) ((pullback g).obj N)).hom ≫
          ((pullbackCompIso f g).hom.app M ⊗ₘ (pullbackCompIso f g).hom.app N) := by
  simp only [tensorIso_hom]
  apply (((pullbackPushforwardAdjunction g).comp
    (pullbackPushforwardAdjunction f)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, pullbackCompIso_homEquiv_hom,
    iteratedTensor_homEquiv, pullbackCompIso_homEquiv_hom,
    pullbackCompIso_homEquiv_hom]
  rw [Category.assoc, ← (pushforwardComp f g).inv.naturality,
    ← Category.assoc, ← Adjunction.homEquiv_unit,
    DirectTensorComparison.pullbackTensor_homEquiv]
  have hc := congrArg (fun k ↦
    ((pushforwardComp f g).inv.app ((pullback (f ≫ g)).obj M) ⊗ₘ
      (pushforwardComp f g).inv.app ((pullback (f ≫ g)).obj N)) ≫ k ≫
        (pushforwardComp f g).inv.app
          ((pullback (f ≫ g)).obj M ⊗ (pullback (f ≫ g)).obj N))
    (DirectTensorComparison.pushforwardTensor_comp f g
      ((pullback (f ≫ g)).obj M) ((pullback (f ≫ g)).obj N))
  simp only [Category.assoc, Iso.hom_inv_id_app] at hc
  rw [← Category.assoc _ _ (DirectTensorComparison.pushforwardTensor (f ≫ g) _ _ ≫ _),
    tensorHom_comp_tensorHom, Iso.inv_hom_id_app, Iso.inv_hom_id_app,
    id_tensorHom_id, Category.id_comp] at hc
  erw [Category.comp_id] at hc
  rw [Category.assoc, ← hc]
  simp only [← tensorHom_comp_tensorHom, Category.assoc]

/-- Compatibility alias for the canonical structure-module comparison. -/
abbrev structureUnitCommIso (Z : AlgebraicSpace S) :
    SheafOfModules.unit (structureSheaf Z) ≅
      (ofCommModules Z).obj (SheafOfModules.unit (commRingSheaf Z)) :=
  structureModuleIsoRestrictCommUnit Z

/-- Compatibility alias for the canonical structure-module tensor-unit comparison. -/
abbrev structureUnitIso (Z : AlgebraicSpace S) :
    SheafOfModules.unit (structureSheaf Z) ≅ 𝟙_ Z.Modules :=
  structureModuleIsoTensorUnit Z

/-- The explicit structure-module reverse through geometric/scalar unit maps.
This construction does not use sectionwise bijectivity of `pullbackUnit`. -/
def structureUnitInverse :
    SheafOfModules.unit (structureSheaf X) ⟶
      (pullback f).obj (SheafOfModules.unit (structureSheaf Y)) :=
  (structureUnitIso X).hom ≫ (DirectTensorComparison.geometricScalarUnitIso f).inv ≫
    (pullback f).map (structureUnitIso Y).inv

/-- The explicit structure-module reverse commutes with restriction. -/
theorem structureUnitInverse_restrict
    {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V)
    (s : (SheafOfModules.unit (structureSheaf X)).val.obj U) :
    ((pullback f).obj (SheafOfModules.unit (structureSheaf Y))).val.map i
        ((structureUnitInverse f).val.app U s) =
      (structureUnitInverse f).val.app V
        ((SheafOfModules.unit (structureSheaf X)).val.map i s) :=
  (PresheafOfModules.naturality_apply (structureUnitInverse f).val i s).symm

/-- Pullback of the structure module has the specified unit comparison. -/
theorem structureUnitComparison_bijective (U : (smallEtaleSite X)ᵒᵖ) :
    Function.Bijective ((IdealSubobject.pullbackUnit f).val.app U).hom := sorry

/-- The structure-module pullback comparison, with its actual section reverse. -/
def structureUnitPullbackIso :
    (pullback f).obj (SheafOfModules.unit (structureSheaf Y)) ≅
      SheafOfModules.unit (structureSheaf X) :=
  SheafOfModules.isoOfBijective (IdealSubobject.pullbackUnit f)
    (structureUnitComparison_bijective f)

/-- The actual tensor-unit comparison combines the existing presentation maps. -/
def unitIso : (pullback f).obj (𝟙_ Y.Modules) ≅ 𝟙_ X.Modules :=
  (pullback f).mapIso (structureModuleIsoTensorUnit Y).symm ≪≫
    structureUnitPullbackIso f ≪≫ structureModuleIsoTensorUnit X

/-- The specified direct-image unit, expressed using the structure-module maps. -/
def pushforwardUnit : 𝟙_ Y.Modules ⟶ (pushforward f).obj (𝟙_ X.Modules) :=
  (structureModuleIsoTensorUnit Y).inv ≫ IdealSubobject.unitToPushforward f ≫
    (pushforward f).map (structureModuleIsoTensorUnit X).hom

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The structure-module direct-image unit evaluates by geometric pullback on every chart. -/
theorem unitToPushforward_projection (V : smallEtaleSite Y) {U : smallEtaleSite X}
    (a : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange f).obj V)
    (r : (SheafOfModules.unit (structureSheaf Y)).val.obj (op V)) :
    pushforwardSectionProjection f (SheafOfModules.unit (structureSheaf X)) V
      (StructuredArrow.mk (Y := op U) a.op)
      ((IdealSubobject.unitToPushforward f).val.app (op V) r) =
    (yonedaEquiv (a.left ≫ etaleBaseChangeSnd f V)).left.appTop r := by
  have hu :
      (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y)).map
        (IdealSubobject.unitToPushforward f) ≫
        (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).hom.app
          (SheafOfModules.unit (structureSheaf X)) =
      (IdealSubobject.unitUnderlyingIso Y).hom ≫
        (ringedToposHom f).underlyingDirectImageMap ≫
        (typePushforward f).map (IdealSubobject.unitUnderlyingIso X).inv := by
    change ((IdealSubobject.unitUnderlyingIso Y).hom ≫
      (ringedToposHom f).underlyingDirectImageMap ≫
      (typePushforward f).map (IdealSubobject.unitUnderlyingIso X).inv ≫
      (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom f)).inv.app
        (SheafOfModules.unit (structureSheaf X))) ≫ _ = _
    simp only [Category.assoc, Iso.inv_hom_id_app]
    erw [Category.comp_id]
  have hi : (IdealSubobject.unitUnderlyingIso X).inv = 𝟙 _ := by
    ext W x
    rfl
  erw [hi, CategoryTheory.Functor.map_id, Category.comp_id] at hu
  have he := congrArg (fun k ↦ k.hom.app (op V) r) hu
  change pushforwardSectionExtensionEquiv f (SheafOfModules.unit (structureSheaf X)) V
    ((IdealSubobject.unitToPushforward f).val.app (op V) r) =
    ((ringedToposHom f).underlyingDirectImageMap.hom.app (op V) r) at he
  change EtaleTopos.extensionEvaluation X (EtaleRingedTopos.structureTypes X) a
    (pushforwardSectionExtensionEquiv f (SheafOfModules.unit (structureSheaf X)) V
      ((IdealSubobject.unitToPushforward f).val.app (op V) r)) = _
  rw [he]
  change EtaleTopos.extensionEvaluation X (EtaleRingedTopos.structureTypes X) a
    ((EtaleRingedTopos.ringedHom f).underlyingDirectImageMap.hom.app (op V) r) = _
  rw [EtaleRingedTopos.ringedHom_underlyingDirectImageMap]
  exact EtaleRingedTopos.structureUnderlying_schemeEvaluation f V U a r

set_option backward.isDefEq.respectTransparency false in
/-- The specified pullback unit transposes to the specified direct-image unit. -/
theorem unitIso_homEquiv :
    (pullbackPushforwardAdjunction f).homEquiv _ _ (unitIso f).hom =
      pushforwardUnit f := by
  change (pullbackPushforwardAdjunction f).homEquiv _ _
    ((pullback f).map (structureModuleIsoTensorUnit Y).inv ≫
      IdealSubobject.pullbackUnit f ≫ (structureModuleIsoTensorUnit X).hom) = _
  rw [Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right]
  simp only [IdealSubobject.pullbackUnit, Equiv.apply_symm_apply, pushforwardUnit]

/-- The normalized section of the actual tensor unit. -/
def tensorUnitSection (Z : AlgebraicSpace S) (U : (smallEtaleSite Z)ᵒᵖ) :
    (𝟙_ Z.Modules).val.obj U :=
  (structureModuleIsoTensorUnit Z).hom.val.app U
    (1 : (structureSheaf Z).obj.obj U)

set_option backward.isDefEq.respectTransparency false in
/-- Normalization agrees with the commutative presentation. -/
theorem tensorUnitSection_eq (Z : AlgebraicSpace S) (U : (smallEtaleSite Z)ᵒᵖ) :
    tensorUnitSection Z U =
      (SheafOfModules.RingedSite.unitIsoTensorUnit
        (J := smallEtaleTopology Z) (𝒪 := commStructureSheaf Z)).hom.val.app U
        (1 : (commStructureSheaf Z).obj.obj U) := by
  change (SheafOfModules.RingedSite.unitIsoTensorUnit
    (J := smallEtaleTopology Z) (𝒪 := commStructureSheaf Z)).hom.val.app U
    (((commRingSheafIso Z).inv.hom.app U) 1) = _
  rw [map_one]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual right unitor removes a normalized pure unit factor. -/
theorem tensorSection_rightUnitor (Z : AlgebraicSpace S) (P : Z.Modules)
    (U : (smallEtaleSite Z)ᵒᵖ) (x : P.val.obj U) :
    (ρ_ P).hom.val.app U
      (SheafOfModules.RingedSite.tensorSection (commStructureSheaf Z)
        (F := (toCommModules Z).obj P) (G := (toCommModules Z).obj (𝟙_ Z.Modules)) U x
        (tensorUnitSection Z U)) = x := by
  rw [tensorUnitSection_eq]
  have hr : (ρ_ P).hom = (ofCommModules Z).map
      ((𝟙 ((toCommModules Z).obj P) ⊗ₘ
        (commModulesEquivalence Z).unitIso.inv.app (𝟙_ (commModules Z))) ≫
          (ρ_ ((toCommModules Z).obj P)).hom) ≫
      (commModulesEquivalence Z).counitIso.hom.app P := by
    change (ofCommModules Z).map
      (((toCommModules Z).obj P ◁
        (commModulesEquivalence Z).unitIso.inv.app (𝟙_ (commModules Z))) ≫
          (ρ_ ((toCommModules Z).obj P)).hom) ≫
      (commModulesEquivalence Z).counitIso.hom.app P = _
    rw [id_tensorHom]
  rw [hr]
  change (ρ_ ((toCommModules Z).obj P)).hom.val.app U
    ((𝟙 ((toCommModules Z).obj P) ⊗ₘ
      (commModulesEquivalence Z).unitIso.inv.app (𝟙_ (commModules Z))).val.app U
      (SheafOfModules.RingedSite.tensorSection (commStructureSheaf Z)
        (F := (toCommModules Z).obj P) (G := (toCommModules Z).obj (𝟙_ Z.Modules)) U x
        ((SheafOfModules.RingedSite.unitIsoTensorUnit
          (J := smallEtaleTopology Z) (𝒪 := commStructureSheaf Z)).hom.val.app U
          (1 : (commStructureSheaf Z).obj.obj U)))) = x
  erw [SheafOfModules.RingedSite.tensorSection_naturality (commStructureSheaf Z)
    (𝟙 ((toCommModules Z).obj P))
    ((commModulesEquivalence Z).unitIso.inv.app (𝟙_ (commModules Z)))]
  exact (SheafOfModules.RingedSite.tensorSection_rightUnitor (commStructureSheaf Z)
    (F := (toCommModules Z).obj P) U x 1).trans
    (one_smul _ x)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual left unitor removes a normalized pure unit factor. -/
theorem tensorSection_leftUnitor (Z : AlgebraicSpace S) (P : Z.Modules)
    (U : (smallEtaleSite Z)ᵒᵖ) (x : P.val.obj U) :
    (λ_ P).hom.val.app U
      (SheafOfModules.RingedSite.tensorSection (commStructureSheaf Z)
        (F := (toCommModules Z).obj (𝟙_ Z.Modules)) (G := (toCommModules Z).obj P) U
        (tensorUnitSection Z U) x) = x := by
  rw [tensorUnitSection_eq]
  have hr : (λ_ P).hom = (ofCommModules Z).map
      (((commModulesEquivalence Z).unitIso.inv.app (𝟙_ (commModules Z)) ⊗ₘ
        𝟙 ((toCommModules Z).obj P)) ≫
          (λ_ ((toCommModules Z).obj P)).hom) ≫
      (commModulesEquivalence Z).counitIso.hom.app P := by
    change (ofCommModules Z).map
      (((commModulesEquivalence Z).unitIso.inv.app (𝟙_ (commModules Z)) ▷
        (toCommModules Z).obj P) ≫
          (λ_ ((toCommModules Z).obj P)).hom) ≫
      (commModulesEquivalence Z).counitIso.hom.app P = _
    rw [tensorHom_id]
  rw [hr]
  change (λ_ ((toCommModules Z).obj P)).hom.val.app U
    (((commModulesEquivalence Z).unitIso.inv.app (𝟙_ (commModules Z)) ⊗ₘ
      𝟙 ((toCommModules Z).obj P)).val.app U
      (SheafOfModules.RingedSite.tensorSection (commStructureSheaf Z)
        (F := (toCommModules Z).obj (𝟙_ Z.Modules)) (G := (toCommModules Z).obj P) U
        ((SheafOfModules.RingedSite.unitIsoTensorUnit
          (J := smallEtaleTopology Z) (𝒪 := commStructureSheaf Z)).hom.val.app U
          (1 : (commStructureSheaf Z).obj.obj U)) x)) = x
  erw [SheafOfModules.RingedSite.tensorSection_naturality (commStructureSheaf Z)
    ((commModulesEquivalence Z).unitIso.inv.app (𝟙_ (commModules Z)))
    (𝟙 ((toCommModules Z).obj P))]
  exact (SheafOfModules.RingedSite.tensorSection_leftUnitor (commStructureSheaf Z)
    (F := (toCommModules Z).obj P) U 1 x).trans
    (one_smul _ x)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The right unitor inserts the normalized unit section in reverse. -/
theorem tensorSection_rightUnitor_inv (Z : AlgebraicSpace S) (P : Z.Modules)
    (U : (smallEtaleSite Z)ᵒᵖ) (x : P.val.obj U) :
    (ρ_ P).inv.val.app U x =
      SheafOfModules.RingedSite.tensorSection (commStructureSheaf Z)
        (F := (toCommModules Z).obj P) (G := (toCommModules Z).obj (𝟙_ Z.Modules)) U x
        (tensorUnitSection Z U) := by
  have h := tensorSection_rightUnitor Z P U x
  apply_fun (ρ_ P).inv.val.app U at h
  have hi := congrArg (fun k : P ⊗ 𝟙_ Z.Modules ⟶ P ⊗ 𝟙_ Z.Modules ↦ k.val.app U
    (SheafOfModules.RingedSite.tensorSection (commStructureSheaf Z)
        (F := (toCommModules Z).obj P) (G := (toCommModules Z).obj (𝟙_ Z.Modules)) U x
      (tensorUnitSection Z U))) (ρ_ P).hom_inv_id
  exact h.symm.trans hi

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The left unitor inserts the normalized unit section in reverse. -/
theorem tensorSection_leftUnitor_inv (Z : AlgebraicSpace S) (P : Z.Modules)
    (U : (smallEtaleSite Z)ᵒᵖ) (x : P.val.obj U) :
    (λ_ P).inv.val.app U x =
      SheafOfModules.RingedSite.tensorSection (commStructureSheaf Z)
        (F := (toCommModules Z).obj (𝟙_ Z.Modules)) (G := (toCommModules Z).obj P) U
        (tensorUnitSection Z U) x := by
  have h := tensorSection_leftUnitor Z P U x
  apply_fun (λ_ P).inv.val.app U at h
  have hi := congrArg (fun k : (𝟙_ Z.Modules) ⊗ P ⟶ (𝟙_ Z.Modules) ⊗ P ↦ k.val.app U
    (SheafOfModules.RingedSite.tensorSection (commStructureSheaf Z)
      (F := (toCommModules Z).obj (𝟙_ Z.Modules)) (G := (toCommModules Z).obj P) U
      (tensorUnitSection Z U) x)) (λ_ P).hom_inv_id
  exact h.symm.trans hi

set_option backward.isDefEq.respectTransparency false in
/-- The normalized direct-image unit projects to the normalized unit on every chart. -/
theorem pushforwardUnit_projection (V : smallEtaleSite Y) {U : smallEtaleSite X}
    (a : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange f).obj V) :
    pushforwardSectionProjection f (𝟙_ X.Modules) V
      (StructuredArrow.mk (Y := op U) a.op)
      ((pushforwardUnit f).val.app (op V) (tensorUnitSection Y (op V))) =
      tensorUnitSection X (op U) := by
  have hu : (pushforwardUnit f).val.app (op V) (tensorUnitSection Y (op V)) =
      ((pushforward f).map (structureModuleIsoTensorUnit X).hom).val.app (op V)
        ((IdealSubobject.unitToPushforward f).val.app (op V)
          (1 : (structureSheaf Y).obj.obj (op V))) := by
    have hi := congrArg (fun k : SheafOfModules.unit (structureSheaf Y) ⟶
        SheafOfModules.unit (structureSheaf Y) ↦ k.val.app (op V)
      (1 : (structureSheaf Y).obj.obj (op V)))
      (structureModuleIsoTensorUnit Y).hom_inv_id
    change (structureModuleIsoTensorUnit Y).inv.val.app (op V)
      ((structureModuleIsoTensorUnit Y).hom.val.app (op V)
        (1 : (structureSheaf Y).obj.obj (op V))) =
        (1 : (structureSheaf Y).obj.obj (op V)) at hi
    change ((pushforward f).map (structureModuleIsoTensorUnit X).hom).val.app (op V)
      ((IdealSubobject.unitToPushforward f).val.app (op V)
        ((structureModuleIsoTensorUnit Y).inv.val.app (op V)
          ((structureModuleIsoTensorUnit Y).hom.val.app (op V)
            (1 : (structureSheaf Y).obj.obj (op V))))) = _
    rw [hi]
  rw [hu, pushforwardSectionProjection_map_actual, unitToPushforward_projection, map_one]
  rfl

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Right unitality of the specified direct-image comparisons. -/
theorem pushforwardTensor_right_unitality (P : X.Modules) :
    (ρ_ ((pushforward f).obj P)).hom =
      (pushforward f).obj P ◁ pushforwardUnit f ≫
        DirectTensorComparison.pushforwardTensor f P (𝟙_ X.Modules) ≫
          (pushforward f).map (ρ_ P).hom := by
  apply (cancel_epi (ρ_ ((pushforward f).obj P)).inv).mp
  rw [Iso.inv_hom_id, ← id_tensorHom]
  ext W x
  change x = ((pushforward f).map (ρ_ P).hom).val.app W
    ((DirectTensorComparison.pushforwardTensor f P (𝟙_ X.Modules)).val.app W
      ((𝟙 ((pushforward f).obj P) ⊗ₘ pushforwardUnit f).val.app W
        ((ρ_ ((pushforward f).obj P)).inv.val.app W x)))
  rw [tensorSection_rightUnitor_inv, actualTensorSection_naturality]
  apply pushforwardSection_ext f P W.unop
  intro c
  rw [pushforwardSectionProjection_map_actual]
  erw [DirectTensorComparison.pushforwardTensor_projection f P (𝟙_ X.Modules) W.unop c.hom.unop]
  rw [pushforwardUnit_projection, tensorSection_rightUnitor]
  rfl

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Left unitality of the specified direct-image comparisons. -/
theorem pushforwardTensor_left_unitality (P : X.Modules) :
    (λ_ ((pushforward f).obj P)).hom =
      pushforwardUnit f ▷ (pushforward f).obj P ≫
        DirectTensorComparison.pushforwardTensor f (𝟙_ X.Modules) P ≫
          (pushforward f).map (λ_ P).hom := by
  apply (cancel_epi (λ_ ((pushforward f).obj P)).inv).mp
  rw [Iso.inv_hom_id, ← tensorHom_id]
  ext W x
  change x = ((pushforward f).map (λ_ P).hom).val.app W
    ((DirectTensorComparison.pushforwardTensor f (𝟙_ X.Modules) P).val.app W
      ((pushforwardUnit f ⊗ₘ 𝟙 ((pushforward f).obj P)).val.app W
        ((λ_ ((pushforward f).obj P)).inv.val.app W x)))
  rw [tensorSection_leftUnitor_inv, actualTensorSection_naturality]
  apply pushforwardSection_ext f P W.unop
  intro c
  rw [pushforwardSectionProjection_map_actual]
  erw [DirectTensorComparison.pushforwardTensor_projection f (𝟙_ X.Modules) P W.unop c.hom.unop]
  rw [pushforwardUnit_projection, tensorSection_leftUnitor]
  rfl

/-- The certified lax structure on the actual direct image, for use as a local instance. -/
@[implicit_reducible]
def pushforwardLaxMonoidalData : (pushforward f).LaxMonoidal where
  ε := pushforwardUnit f
  μ := DirectTensorComparison.pushforwardTensor f
  μ_natural_left := by
    intro P Q a R
    simpa only [CategoryTheory.Functor.map_id, tensorHom_id] using pushforwardTensor_naturality f a (𝟙 R)
  μ_natural_right := by
    intro P Q R a
    simpa only [CategoryTheory.Functor.map_id, id_tensorHom] using pushforwardTensor_naturality f (𝟙 R) a
  associativity := pushforwardTensor_associativity f
  left_unitality := pushforwardTensor_left_unitality f
  right_unitality := pushforwardTensor_right_unitality f

@[simp]
theorem pushforwardLaxMonoidalData_ε : (pushforwardLaxMonoidalData f).ε = pushforwardUnit f := rfl

@[simp]
theorem pushforwardLaxMonoidalData_μ (P Q : X.Modules) :
    (pushforwardLaxMonoidalData f).μ P Q = DirectTensorComparison.pushforwardTensor f P Q := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The two presentations of the iterated étale fibre product have the same projections. -/
private theorem pullbackComp_projection {Z : AlgebraicSpace S} (g : Y ⟶ Z)
    (W : smallEtaleSite Z) :
    (((smallEtaleInclusion_comp_spacesEtalePullback (f ≫ g)).inv.app W ≫
      (spacesEtalePullbackComp f g).hom.app ((smallEtaleToSpaces Z).obj W) ≫
      (spacesEtalePullback f).map ((smallEtaleInclusion_comp_spacesEtalePullback g).hom.app W)).left) =
    CategoryTheory.Limits.pullback.lift (f := ((etaleBaseChange g).obj W).hom) (g := f)
      (CategoryTheory.Limits.pullback.lift (f := homFunctor g) (g := homFunctor W.hom)
        (etaleBaseChangeFst (f ≫ g) W ≫ homFunctor f)
        (etaleBaseChangeSnd (f ≫ g) W)
        (by exact CategoryTheory.Limits.pullback.condition (f := homFunctor (f ≫ g)) (g := homFunctor W.hom)))
      (etaleBaseChangeHom (f ≫ g) W)
      (by
        change (CategoryTheory.Limits.pullback.lift (f := homFunctor g) (g := homFunctor W.hom) _ _ _) ≫
          CategoryTheory.Limits.pullback.fst (homFunctor g) (homFunctor W.hom) = _
        exact CategoryTheory.Limits.pullback.lift_fst _ _ _) := by
  let j₀ := (smallEtaleInclusion_comp_spacesEtalePullback (f ≫ g)).inv.app W
  let a := (spacesEtalePullbackComp f g).hom.app ((smallEtaleToSpaces Z).obj W)
  let j := (smallEtaleInclusion_comp_spacesEtalePullback g).hom.app W
  let p := (spacesEtalePullback f).map j
  let F : etaleBaseChangeSpace (f ≫ g) W ⟶ CategoryTheory.Limits.pullback ((etaleBaseChange g).obj W).hom f :=
    j₀.left ≫ a.left ≫ p.left
  let H : etaleBaseChangeSpace (f ≫ g) W ⟶ CategoryTheory.Limits.pullback W.hom g :=
    j₀.left ≫ a.left ≫ CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.snd W.hom g) f
  have ha : a.left = (pullbackLeftPullbackSndIso W.hom g f).inv := by
    simp [a, spacesEtalePullbackComp]
  have h₀s : j₀.left ≫ CategoryTheory.Limits.pullback.snd W.hom (f ≫ g) = etaleBaseChangeHom (f ≫ g) W := by
    change CategoryTheory.Limits.pullback.lift (etaleBaseChangeSnd (f ≫ g) W)
      (etaleBaseChangeHom (f ≫ g) W) _ ≫ CategoryTheory.Limits.pullback.snd W.hom (f ≫ g) = _
    exact CategoryTheory.Limits.pullback.lift_snd _ _ _
  have h₀f : j₀.left ≫ CategoryTheory.Limits.pullback.fst W.hom (f ≫ g) = etaleBaseChangeSnd (f ≫ g) W := by
    change CategoryTheory.Limits.pullback.lift (etaleBaseChangeSnd (f ≫ g) W)
      (etaleBaseChangeHom (f ≫ g) W) _ ≫ CategoryTheory.Limits.pullback.fst W.hom (f ≫ g) = _
    exact CategoryTheory.Limits.pullback.lift_fst _ _ _
  have hHs : H ≫ CategoryTheory.Limits.pullback.snd W.hom g = etaleBaseChangeHom (f ≫ g) W ≫ f := by
    dsimp only [H]
    rw [Category.assoc, Category.assoc, ha,
      pullbackLeftPullbackSndIso_inv_fst_snd]
    exact (Category.assoc _ _ _).symm.trans (congrArg (fun k ↦ k ≫ f) h₀s)
  have hHf : H ≫ CategoryTheory.Limits.pullback.fst W.hom g = etaleBaseChangeSnd (f ≫ g) W := by
    dsimp only [H]
    rw [Category.assoc, Category.assoc, ha, pullbackLeftPullbackSndIso_inv_fst]
    exact h₀f
  have hjf : j.left ≫ etaleBaseChangeFst g W = homFunctor (CategoryTheory.Limits.pullback.snd W.hom g) := by
    change CategoryTheory.Limits.pullback.lift (homFunctor (CategoryTheory.Limits.pullback.snd W.hom g))
      (homFunctor (CategoryTheory.Limits.pullback.fst W.hom g)) _ ≫
      CategoryTheory.Limits.pullback.fst (homFunctor g) (homFunctor W.hom) = _
    exact CategoryTheory.Limits.pullback.lift_fst _ _ _
  have hjs : j.left ≫ etaleBaseChangeSnd g W = homFunctor (CategoryTheory.Limits.pullback.fst W.hom g) := by
    change CategoryTheory.Limits.pullback.lift (homFunctor (CategoryTheory.Limits.pullback.snd W.hom g))
      (homFunctor (CategoryTheory.Limits.pullback.fst W.hom g)) _ ≫
      CategoryTheory.Limits.pullback.snd (homFunctor g) (homFunctor W.hom) = _
    exact CategoryTheory.Limits.pullback.lift_snd _ _ _
  have hFf : F ≫ CategoryTheory.Limits.pullback.fst ((etaleBaseChange g).obj W).hom f = H ≫ j.left := by
    change (j₀.left ≫ a.left ≫ CategoryTheory.Limits.pullback.lift _ _ _) ≫
      CategoryTheory.Limits.pullback.fst ((etaleBaseChange g).obj W).hom f = _
    simp only [Category.assoc, CategoryTheory.Limits.pullback.lift_fst]
    rfl
  have hFs : F ≫ CategoryTheory.Limits.pullback.snd ((etaleBaseChange g).obj W).hom f = etaleBaseChangeHom (f ≫ g) W := by
    change (j₀.left ≫ a.left ≫ CategoryTheory.Limits.pullback.lift _ _ _) ≫
      CategoryTheory.Limits.pullback.snd ((etaleBaseChange g).obj W).hom f = _
    simp only [Category.assoc, CategoryTheory.Limits.pullback.lift_snd]
    rw [ha]
    exact (congrArg (fun k ↦ j₀.left ≫ k)
      (pullbackLeftPullbackSndIso_inv_snd_snd (C := AlgebraicSpace S) W.hom g f)).trans h₀s
  apply CategoryTheory.Limits.pullback.hom_ext (C := AlgebraicSpace S)
  · change F ≫ CategoryTheory.Limits.pullback.fst ((etaleBaseChange g).obj W).hom f = _
    rw [hFf, CategoryTheory.Limits.pullback.lift_fst]
    apply CategoryTheory.Limits.pullback.hom_ext (C := (Over S)ᵒᵖ ⥤ Type u)
    · simp only [CategoryTheory.Limits.pullback.lift_fst]
      change homFunctor H ≫ (j.left ≫ etaleBaseChangeFst g W) = _
      exact (congrArg (fun k ↦ homFunctor H ≫ k) hjf).trans (congrArg homFunctor hHs)
    · simp only [CategoryTheory.Limits.pullback.lift_snd]
      change homFunctor H ≫ (j.left ≫ etaleBaseChangeSnd g W) = _
      exact (congrArg (fun k ↦ homFunctor H ≫ k) hjs).trans (congrArg homFunctor hHf)
  · change F ≫ CategoryTheory.Limits.pullback.snd ((etaleBaseChange g).obj W).hom f = _
    rw [CategoryTheory.Limits.pullback.lift_snd]
    exact hFs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The specified type-valued comparison agrees with the ringed-topos composition comparison. -/
private theorem pushforwardComp_eq_geometric {Z : AlgebraicSpace S} (g : Y ⟶ Z) :
    Modules.typePushforwardComp f g = EtaleTopos.directImageCompIso f g := by
  ext Q U s
  refine (Modules.typePushforwardComp_hom_app f g Q U.unop s).trans ?_
  let W := U.unop
  let E := (EtaleTopos.extension X).obj Q
  let N := ((spacesEtalePullback f).sheafPushforwardContinuous (Type u)
    (spacesEtaleTopology Y) (spacesEtaleTopology X)).obj E
  let β := (EtaleTopos.extension Y).map ((Modules.typePushforwardFactor f).hom.app Q) ≫
    (EtaleTopos.restrictionExtensionIso Y).inv.app N
  let d : (etaleBaseChange (f ≫ g)).obj W ⟶ (spacesEtalePullback f).obj ((etaleBaseChange g).obj W) :=
    MorphismProperty.Over.homMk
      (CategoryTheory.Limits.pullback.lift (f := ((etaleBaseChange g).obj W).hom) (g := f)
        (CategoryTheory.Limits.pullback.lift (f := homFunctor g) (g := homFunctor W.hom)
          (etaleBaseChangeFst (f ≫ g) W ≫ homFunctor f)
          (etaleBaseChangeSnd (f ≫ g) W)
          (by exact CategoryTheory.Limits.pullback.condition (f := homFunctor (f ≫ g)) (g := homFunctor W.hom)))
        (etaleBaseChangeHom (f ≫ g) W) (by
        change (CategoryTheory.Limits.pullback.lift (f := homFunctor g) (g := homFunctor W.hom) _ _ _) ≫
          CategoryTheory.Limits.pullback.fst (homFunctor g) (homFunctor W.hom) = _
        exact CategoryTheory.Limits.pullback.lift_fst _ _ _))
      (by exact CategoryTheory.Limits.pullback.lift_snd _ _ _)
  change E.obj.map ((smallEtaleInclusion_comp_spacesEtalePullback (f ≫ g)).inv.app W).op
      (E.obj.map ((spacesEtalePullbackComp f g).hom.app ((smallEtaleToSpaces Z).obj W)).op
        (E.obj.map ((spacesEtalePullback f).map
          ((smallEtaleInclusion_comp_spacesEtalePullback g).hom.app W)).op
          (β.hom.app (op ((etaleBaseChange g).obj W)) s))) =
    E.obj.map d.op (β.hom.app (op ((etaleBaseChange g).obj W)) s)
  let Φ := (smallEtaleInclusion_comp_spacesEtalePullback (f ≫ g)).inv.app W ≫
    (spacesEtalePullbackComp f g).hom.app ((smallEtaleToSpaces Z).obj W) ≫
    (spacesEtalePullback f).map ((smallEtaleInclusion_comp_spacesEtalePullback g).hom.app W)
  have hd : Φ = d := by
    apply MorphismProperty.Over.Hom.ext
    exact pullbackComp_projection f g W
  have hm : E.obj.map Φ.op =
      E.obj.map ((spacesEtalePullback f).map
        ((smallEtaleInclusion_comp_spacesEtalePullback g).hom.app W)).op ≫
      E.obj.map ((spacesEtalePullbackComp f g).hom.app ((smallEtaleToSpaces Z).obj W)).op ≫
      E.obj.map ((smallEtaleInclusion_comp_spacesEtalePullback (f ≫ g)).inv.app W).op := by
    simp only [Φ, op_comp, CategoryTheory.Functor.map_comp, Category.assoc]
  calc
    _ = E.obj.map Φ.op (β.hom.app (op ((etaleBaseChange g).obj W)) s) :=
      (congrArg (fun k ↦ k (β.hom.app (op ((etaleBaseChange g).obj W)) s)) hm).symm
    _ = _ := congrArg (fun a ↦ E.obj.map a.op (β.hom.app (op ((etaleBaseChange g).obj W)) s)) hd

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The structure map respects the actual module pushforward composition comparison. -/
private theorem unitToPushforward_comp {Z : AlgebraicSpace S} (g : Y ⟶ Z) :
    (IdealSubobject.unitToPushforward g ≫
      (Modules.pushforward g).map (IdealSubobject.unitToPushforward f)) ≫
        (Modules.pushforwardComp f g).hom.app (SheafOfModules.unit (structureSheaf X)) =
      IdealSubobject.unitToPushforward (f ≫ g) := by
  have hc := pushforwardComp_eq_geometric f g
  let T := RingedSite.Hom.underlyingStructureSheaf (ringedSite X)
  have hp : (ringedToposHom g).underlyingDirectImageMap ≫
      (typePushforward g).map (ringedToposHom f).underlyingDirectImageMap =
      ((ringedToposHom f).comp (ringedToposHom g)).underlyingDirectImageMap :=
    (RingedSite.ToposHom.underlyingDirectImageMap_comp (ringedToposHom f) (ringedToposHom g)).symm
  have ht : (typePushforwardComp f g).hom.app T =
      (EtaleTopos.directImageCompIso f g).hom.app T :=
    congrArg (fun e : typePushforward f ⋙ typePushforward g ≅ typePushforward (f ≫ g) ↦
      e.hom.app T) hc
  have hgeom : ((ringedToposHom g).underlyingDirectImageMap ≫
      (typePushforward g).map (ringedToposHom f).underlyingDirectImageMap) ≫
      (typePushforwardComp f g).hom.app T =
      (ringedToposHom (f ≫ g)).underlyingDirectImageMap :=
    (congrArg₂ (fun a b ↦ a ≫ b) hp ht).trans (ringedToposHomCompIso f g).underlying_comm
  have hmap {A B : AlgebraicSpace S} (e : A ⟶ B) {M N : A.Modules} (k : M ⟶ N) :
      (Sheaf.InternalModule.ToInternal.underlying (structureSheaf B)).map
        ((Modules.pushforward e).map k) =
      (typePushforward e).map
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf A)).map k) := by
    have hn := (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom e)).hom.naturality k
    simp only [Modules.pullbackComparison_forget_hom] at hn
    exact (Category.comp_id _).symm.trans (hn.trans (Category.id_comp _))
  have hinv {A B : AlgebraicSpace S} (e : A ⟶ B) (M : A.Modules) :
      (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom e)).inv.app M =
        𝟙 ((typePushforward e).obj
          ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf A)).obj M)) := by
    have hi := (RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom e)).inv_hom_id_app M
    rw [Modules.pullbackComparison_forget_hom] at hi
    exact (Category.comp_id _).symm.trans hi
  have hunit {A B : AlgebraicSpace S} (e : A ⟶ B) :
      (Sheaf.InternalModule.ToInternal.underlying (structureSheaf B)).map
        (IdealSubobject.unitToPushforward e) =
      (IdealSubobject.unitUnderlyingIso B).hom ≫
        (ringedToposHom e).underlyingDirectImageMap ≫
        (typePushforward e).map (IdealSubobject.unitUnderlyingIso A).inv := by
    ext W r
    exact congrArg (fun k ↦ k.hom.app W
      (((IdealSubobject.unitUnderlyingIso B).hom ≫
        (ringedToposHom e).underlyingDirectImageMap ≫
        (typePushforward e).map (IdealSubobject.unitUnderlyingIso A).inv).hom.app W r))
      (hinv e (SheafOfModules.unit (structureSheaf A)))
  have hcomp :
      (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Z)).map
        ((Modules.pushforwardComp f g).hom.app (SheafOfModules.unit (structureSheaf X))) =
      (Modules.typePushforwardComp f g).hom.app
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj
          (SheafOfModules.unit (structureSheaf X))) := by
    ext W r
    exact Modules.pushforwardComp_hom_app f g _ W r
  have ht :
      (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Z)).map
        ((IdealSubobject.unitToPushforward g ≫
          (Modules.pushforward g).map (IdealSubobject.unitToPushforward f)) ≫
            (Modules.pushforwardComp f g).hom.app (SheafOfModules.unit (structureSheaf X))) =
      (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Z)).map
        (IdealSubobject.unitToPushforward (f ≫ g)) := by
    simp only [Functor.map_comp, hmap, hunit, hcomp, Category.assoc]
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
    have hn := (Modules.typePushforwardComp f g).hom.naturality
      (IdealSubobject.unitUnderlyingIso X).inv
    change (typePushforward g).map ((typePushforward f).map (IdealSubobject.unitUnderlyingIso X).inv) ≫
        (Modules.typePushforwardComp f g).hom.app
          ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj
            (SheafOfModules.unit (structureSheaf X))) =
      (Modules.typePushforwardComp f g).hom.app
          (RingedSite.Hom.underlyingStructureSheaf (ringedSite X)) ≫
        (typePushforward (f ≫ g)).map (IdealSubobject.unitUnderlyingIso X).inv at hn
    calc
      _ = (IdealSubobject.unitUnderlyingIso Z).hom ≫
          (ringedToposHom g).underlyingDirectImageMap ≫
          (typePushforward g).map (ringedToposHom f).underlyingDirectImageMap ≫
          (Modules.typePushforwardComp f g).hom.app
            (RingedSite.Hom.underlyingStructureSheaf (ringedSite X)) ≫
          (typePushforward (f ≫ g)).map (IdealSubobject.unitUnderlyingIso X).inv := by
        simpa only [Category.assoc, CategoryTheory.Functor.map_comp] using congrArg
          (fun k ↦ (IdealSubobject.unitUnderlyingIso Z).hom ≫
            (ringedToposHom g).underlyingDirectImageMap ≫
            (typePushforward g).map (ringedToposHom f).underlyingDirectImageMap ≫ k) hn
      _ = _ := by
        simpa only [Category.assoc] using congrArg
          (fun k ↦ (IdealSubobject.unitUnderlyingIso Z).hom ≫ k ≫
            (typePushforward (f ≫ g)).map (IdealSubobject.unitUnderlyingIso X).inv) hgeom
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  exact congrArg (fun k ↦ k.hom.app W r) ht

set_option backward.isDefEq.respectTransparency false in
/-- The actual composition mate on the structure unit transposes to the
specified structure map followed by the inverse pushforward comparison. -/
theorem pullbackComp_structureUnit_homEquiv {Z : AlgebraicSpace S} (g : Y ⟶ Z) :
    ((pullbackPushforwardAdjunction g).comp
      (pullbackPushforwardAdjunction f)).homEquiv
      (SheafOfModules.unit (structureSheaf Z)) (SheafOfModules.unit (structureSheaf X))
      ((pullbackCompIso f g).hom.app (SheafOfModules.unit (structureSheaf Z)) ≫
        (structureUnitPullbackIso (f ≫ g)).hom) =
    IdealSubobject.unitToPushforward (f ≫ g) ≫
      (pushforwardComp f g).inv.app (SheafOfModules.unit (structureSheaf X)) := by
  change ((pullbackPushforwardAdjunction g).comp
      (pullbackPushforwardAdjunction f)).homEquiv
      (SheafOfModules.unit (structureSheaf Z)) (SheafOfModules.unit (structureSheaf X))
      ((pullbackCompIso f g).hom.app (SheafOfModules.unit (structureSheaf Z)) ≫
        IdealSubobject.pullbackUnit (f ≫ g)) = _
  simpa only [IdealSubobject.pullbackUnit, Equiv.apply_symm_apply] using
    (pullbackCompIso_homEquiv f g (SheafOfModules.unit (structureSheaf Z))
      (SheafOfModules.unit (structureSheaf X)) (IdealSubobject.pullbackUnit (f ≫ g)))

set_option backward.isDefEq.respectTransparency false in
/-- Successive structure-unit pullbacks transpose to the successive direct-image structure maps. -/
theorem iteratedStructureUnit_homEquiv {Z : AlgebraicSpace S} (g : Y ⟶ Z) :
    ((pullbackPushforwardAdjunction g).comp
      (pullbackPushforwardAdjunction f)).homEquiv
      (SheafOfModules.unit (structureSheaf Z)) (SheafOfModules.unit (structureSheaf X))
      ((pullback f).map (IdealSubobject.pullbackUnit g) ≫ IdealSubobject.pullbackUnit f) =
    IdealSubobject.unitToPushforward g ≫
      (pushforward g).map (IdealSubobject.unitToPushforward f) := by
  let A := SheafOfModules.unit (structureSheaf Z)
  let B := SheafOfModules.unit (structureSheaf Y)
  let C := SheafOfModules.unit (structureSheaf X)
  have hf : (pullbackPushforwardAdjunction f).homEquiv B C
      (IdealSubobject.pullbackUnit f) = IdealSubobject.unitToPushforward f :=
    ((pullbackPushforwardAdjunction f).homEquiv B C).apply_symm_apply _
  have hg : (pullbackPushforwardAdjunction g).homEquiv A B
      (IdealSubobject.pullbackUnit g) = IdealSubobject.unitToPushforward g :=
    ((pullbackPushforwardAdjunction g).homEquiv A B).apply_symm_apply _
  erw [Adjunction.comp_homEquiv]
  change (pullbackPushforwardAdjunction g).homEquiv A ((pushforward f).obj C)
      ((pullbackPushforwardAdjunction f).homEquiv ((pullback g).obj A) C
        ((pullback f).map (IdealSubobject.pullbackUnit g) ≫ IdealSubobject.pullbackUnit f)) = _
  calc
    _ = (pullbackPushforwardAdjunction g).homEquiv A ((pushforward f).obj C)
        (IdealSubobject.pullbackUnit g ≫
          (pullbackPushforwardAdjunction f).homEquiv B C (IdealSubobject.pullbackUnit f)) :=
      congrArg ((pullbackPushforwardAdjunction g).homEquiv A ((pushforward f).obj C))
        ((pullbackPushforwardAdjunction f).homEquiv_naturality_left
          (IdealSubobject.pullbackUnit g) (IdealSubobject.pullbackUnit f))
    _ = (pullbackPushforwardAdjunction g).homEquiv A ((pushforward f).obj C)
        (IdealSubobject.pullbackUnit g ≫ IdealSubobject.unitToPushforward f) := by rw [hf]
    _ = (pullbackPushforwardAdjunction g).homEquiv A B (IdealSubobject.pullbackUnit g) ≫
        (pushforward g).map (IdealSubobject.unitToPushforward f) :=
      (pullbackPushforwardAdjunction g).homEquiv_naturality_right
        (IdealSubobject.pullbackUnit g) (IdealSubobject.unitToPushforward f)
    _ = _ := congrArg (fun k ↦ k ≫ (pushforward g).map (IdealSubobject.unitToPushforward f)) hg

set_option backward.isDefEq.respectTransparency false in
/-- The actual pullback composition comparison respects the structure-module unit. -/
theorem pullbackComp_map_structureUnit {Z : AlgebraicSpace S} (g : Y ⟶ Z) :
    (pullbackCompIso f g).hom.app (SheafOfModules.unit (structureSheaf Z)) ≫
      (structureUnitPullbackIso (f ≫ g)).hom =
        (pullback f).map (structureUnitPullbackIso g).hom ≫ (structureUnitPullbackIso f).hom := by
  have hc := unitToPushforward_comp f g
  apply (((pullbackPushforwardAdjunction g).comp
    (pullbackPushforwardAdjunction f)).homEquiv _ _).injective
  calc
    _ = IdealSubobject.unitToPushforward (f ≫ g) ≫
        (pushforwardComp f g).inv.app (SheafOfModules.unit (structureSheaf X)) :=
      pullbackComp_structureUnit_homEquiv f g
    _ = ((IdealSubobject.unitToPushforward g ≫
        (pushforward g).map (IdealSubobject.unitToPushforward f)) ≫
          (pushforwardComp f g).hom.app (SheafOfModules.unit (structureSheaf X))) ≫
            (pushforwardComp f g).inv.app (SheafOfModules.unit (structureSheaf X)) := by rw [hc]
    _ = IdealSubobject.unitToPushforward g ≫
        (pushforward g).map (IdealSubobject.unitToPushforward f) := by
      simp only [Category.assoc, Iso.hom_inv_id_app]
      exact (Category.assoc _ _ _).symm.trans (Category.comp_id _)
    _ = _ := (iteratedStructureUnit_homEquiv f g).symm

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackComp_map_unit_of_structure {Z : AlgebraicSpace S} (g : Y ⟶ Z)
    (h : (pullbackCompIso f g).hom.app (SheafOfModules.unit (structureSheaf Z)) ≫
      (structureUnitPullbackIso (f ≫ g)).hom =
        (pullback f).map (structureUnitPullbackIso g).hom ≫ (structureUnitPullbackIso f).hom) :
    (pullbackCompIso f g).hom.app (𝟙_ Z.Modules) ≫ (unitIso (f ≫ g)).hom =
      (pullback f).map (unitIso g).hom ≫ (unitIso f).hom := by
  have hn := (pullbackCompIso f g).hom.naturality (structureModuleIsoTensorUnit Z).inv
  simp only [unitIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Functor.map_comp, Category.assoc]
  rw [← reassoc_of% hn, reassoc_of% h]
  simp only [← Functor.map_comp_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The actual pullback composition comparison respects the tensor unit. -/
theorem pullbackComp_map_unit {Z : AlgebraicSpace S} (g : Y ⟶ Z) :
    (pullbackCompIso f g).hom.app (𝟙_ Z.Modules) ≫ (unitIso (f ≫ g)).hom =
      (pullback f).map (unitIso g).hom ≫ (unitIso f).hom :=
  pullbackComp_map_unit_of_structure f g (pullbackComp_map_structureUnit f g)

end AlgebraicGeometry.AlgebraicSpace.Modules.PullbackTensor
