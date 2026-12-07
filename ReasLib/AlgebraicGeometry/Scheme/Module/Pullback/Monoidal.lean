module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorPower.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Tensor
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Monoidal pullback of scheme modules

The pullback functor on scheme modules is the specialization of the strong-monoidal pullback
constructed for commutative ringed sites.  This file is the scheme-level owner and
exposes the unit and tensor comparisons without duplicating their data.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The presheaf-level monoidal core used to construct pullback of scheme modules. -/
abbrev pullbackPresheafCore (f : X ⟶ Y) :=
  RingedSpace.Hom.presheafCore f.toLRSHom.toShHom

/-- Construct the strong-monoidal structure on scheme-module pullback from an explicit
presheaf-level core. -/
@[implicit_reducible]
noncomputable def pullbackMonoidalOf (m : pullbackPresheafCore f) :
    (Scheme.Modules.pullback f).Monoidal :=
  RingedSpace.Hom.pullbackMonoidalOf f.toLRSHom.toShHom m

/-- Pullback of scheme modules is canonically strong monoidal. -/
@[stacks 01CD "monoidal pullback of scheme modules", implicit_reducible]
noncomputable def pullbackMonoidal :
    (Scheme.Modules.pullback f).Monoidal :=
  RingedSpace.Hom.pullbackMonoidal f.toLRSHom.toShHom

/-- Pullback identifies the tensor unit on scheme modules with the tensor unit. -/
@[stacks 01CD "pullback of the scheme-module tensor unit"]
noncomputable abbrev pullbackUnitIso :
    (Scheme.Modules.pullback f).obj (𝟙_ Y.Modules) ≅ 𝟙_ X.Modules :=
  (@Functor.Monoidal.εIso _ _ _ _ _ _ (Scheme.Modules.pullback f)
    (pullbackMonoidal f)).symm

/-- Normalizing the specified monoidal unit comparison by the structure modules
gives the canonical adjunct of the structure-sheaf map. -/
theorem pullbackUnitIso_hom_structure :
    (pullback f).map (RingedSpace.unitIsoTensorUnit Y.toRingedSpace).hom ≫
      (pullbackUnitIso f).hom ≫ (RingedSpace.unitIsoTensorUnit X.toRingedSpace).inv =
    SheafOfModules.pullbackObjUnitToUnit
      (RingedSpace.Hom.toRingCatSheafHom f.toLRSHom.toShHom) :=
  RingedSpace.Hom.pullbackUnitIso_hom_structure f.toLRSHom.toShHom

/-- The canonical structure-module unit comparison transposes to the actual
structure-sheaf map under the specified scheme adjunction. -/
theorem pullbackObjUnitToUnit_homEquiv :
    (pullbackPushforwardAdjunction f).homEquiv _ _
      (SheafOfModules.pullbackObjUnitToUnit
        (RingedSpace.Hom.toRingCatSheafHom f.toLRSHom.toShHom)) =
    SheafOfModules.unitToPushforwardObjUnit
      (RingedSpace.Hom.toRingCatSheafHom f.toLRSHom.toShHom) :=
  SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _

/-- The natural tensor comparison isomorphism for pullback of scheme modules. -/
@[stacks 01CD "natural pullback-tensor comparison for scheme modules"]
noncomputable abbrev pullbackTensorNatIso :
    MonoidalCategory.tensor Y.Modules ⋙ Scheme.Modules.pullback f ≅
      Functor.prod (Scheme.Modules.pullback f) (Scheme.Modules.pullback f) ⋙
        MonoidalCategory.tensor X.Modules :=
  (@Functor.Monoidal.μNatIso _ _ _ _ _ _ (Scheme.Modules.pullback f)
    (pullbackMonoidal f)).symm

/-- Pullback along a scheme morphism commutes with tensor products of module sheaves. -/
@[stacks 01CD "pullback-tensor comparison for scheme modules"]
noncomputable abbrev pullbackTensorIso (M N : Y.Modules) :
    (Scheme.Modules.pullback f).obj (M ⊗ N) ≅
      (Scheme.Modules.pullback f).obj M ⊗ (Scheme.Modules.pullback f).obj N :=
  (pullbackTensorNatIso f).app (M, N)

/-- The prescribed composition comparison preserves the monoidal unit.
This is an equation for the native adjoint-uniqueness comparison, for arbitrary morphisms. -/
theorem pullbackComp_ε {Z : Scheme.{u}} (g : Y ⟶ Z) :
    (pullbackUnitIso f).inv ≫
      (pullback f).map (pullbackUnitIso g).inv ≫
      (pullbackComp f g).hom.app (𝟙_ Z.Modules) =
        (pullbackUnitIso (f ≫ g)).inv := by
  sorry

set_option maxHeartbeats 1600000 in
/-- The prescribed composition comparison preserves the tensor comparison. -/
theorem pullbackComp_μ {Z : Scheme.{u}} (g : Y ⟶ Z) (M N : Z.Modules) :
    (pullbackTensorIso f ((pullback g).obj M) ((pullback g).obj N)).inv ≫
      (pullback f).map (pullbackTensorIso g M N).inv ≫
      (pullbackComp f g).hom.app (M ⊗ N) =
    ((pullbackComp f g).hom.app M ⊗ₘ (pullbackComp f g).hom.app N) ≫
      (pullbackTensorIso (f ≫ g) M N).inv := by
  exact RingedSpace.Hom.pullbackComp_μ f.toLRSHom.toShHom g.toLRSHom.toShHom M N

/-- The forward morphism of the pullback-tensor comparison for scheme modules. -/
noncomputable abbrev pullbackTensorComparison (M N : Y.Modules) :
    (Scheme.Modules.pullback f).obj (M ⊗ N) ⟶
      (Scheme.Modules.pullback f).obj M ⊗ (Scheme.Modules.pullback f).obj N :=
  (pullbackTensorIso f M N).hom

/-- The canonical tensor-unit comparison computes pullback on degree-zero sections. -/
theorem pullbackUnitIso_hom_unitSection (r : Y.ringCatSheaf.obj.obj (Opposite.op ⊤)) :
    SheafOfModules.sectionsMap (pullbackUnitIso f).hom
      (sectionsPullback f (𝟙_ Y.Modules)
        (SheafOfModules.sectionsMap (RingedSpace.unitIsoTensorUnit Y.toRingedSpace).hom
          (RingedSpace.unitSectionFromTop Y.toRingedSpace r))) =
    SheafOfModules.sectionsMap (RingedSpace.unitIsoTensorUnit X.toRingedSpace).hom
      (RingedSpace.unitSectionFromTop X.toRingedSpace (f.appTop r)) := by
  exact RingedSpace.Hom.pullbackUnitIso_hom_unitSection f.toLRSHom.toShHom r

/-- Restrict the degree-zero comparison formula to any open of the source scheme. -/
theorem pullbackUnitIso_hom_unitSection_app
    (r : Y.ringCatSheaf.obj.obj (Opposite.op ⊤)) (W : X.Opens) :
    (pullbackUnitIso f).hom.val.app (Opposite.op W)
      ((sectionsPullback f (𝟙_ Y.Modules)
        (SheafOfModules.sectionsMap (RingedSpace.unitIsoTensorUnit Y.toRingedSpace).hom
          (RingedSpace.unitSectionFromTop Y.toRingedSpace r))).1 (Opposite.op W)) =
      (RingedSpace.unitIsoTensorUnit X.toRingedSpace).hom.val.app (Opposite.op W)
        ((RingedSpace.unitSectionFromTop X.toRingedSpace (f.appTop r)).1
          (Opposite.op W)) := by
  exact RingedSpace.Hom.pullbackUnitIso_hom_unitSection_app f.toLRSHom.toShHom r W

/-- The distinguished degree-zero unit section pulls back to the unit section. -/
theorem pullbackUnitIso_hom_unitSection_one :
    SheafOfModules.sectionsMap (pullbackUnitIso f).hom
      (sectionsPullback f (𝟙_ Y.Modules)
        (SheafOfModules.sectionsMap (RingedSpace.unitIsoTensorUnit Y.toRingedSpace).hom
          (RingedSpace.unitSectionFromTop Y.toRingedSpace 1))) =
    SheafOfModules.sectionsMap (RingedSpace.unitIsoTensorUnit X.toRingedSpace).hom
      (RingedSpace.unitSectionFromTop X.toRingedSpace 1) := by
  exact RingedSpace.Hom.pullbackUnitIso_hom_unitSection_one f.toLRSHom.toShHom

@[stacks 01CD "scheme pullback tensor comparison on pure global sections"]
theorem pullbackTensorIso_inv_tensorSection
    (M N : Y.Modules) (s : M.sections) (t : N.sections) :
    SheafOfModules.sectionsMap (pullbackTensorIso f M N).inv
        (RingedSpace.tensorSection
          (Scheme.Modules.sectionsPullback f M s)
          (Scheme.Modules.sectionsPullback f N t)) =
      Scheme.Modules.sectionsPullback f (M ⊗ N)
        (RingedSpace.tensorSection s t) := by
  exact RingedSpace.Hom.pullbackTensorIso_inv_tensorSection f.toLRSHom.toShHom M N s t

/-- Pull back a morphism out of a tensor product, using the canonical strong-monoidal
comparison to identify the tensor product of the two pullbacks with the pullback of the tensor
product. -/
noncomputable def pullbackTensorMap {M N P : Y.Modules} (φ : M ⊗ N ⟶ P) :
    (Scheme.Modules.pullback f).obj M ⊗ (Scheme.Modules.pullback f).obj N ⟶
      (Scheme.Modules.pullback f).obj P :=
  (pullbackTensorIso f M N).inv ≫ (Scheme.Modules.pullback f).map φ

/-- Evaluate the canonical inverse tensor comparison on any open of the source scheme. -/
theorem pullbackTensorIso_inv_tensorSection_app
    (M N : Y.Modules) (s : M.sections) (t : N.sections) (W : X.Opens) :
    (pullbackTensorIso f M N).inv.val.app (Opposite.op W)
        (SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op W)
          ((sectionsPullback f M s).1 (Opposite.op W))
          ((sectionsPullback f N t).1 (Opposite.op W))) =
      (sectionsPullback f (M ⊗ N) (RingedSpace.tensorSection s t)).1 (Opposite.op W) := by
  exact RingedSpace.Hom.pullbackTensorIso_inv_tensorSection_app f.toLRSHom.toShHom M N s t W

/-- Pulling back a bilinear operation preserves its value on two global sections. -/
theorem pullbackTensorMap_tensorSection
    {M N P : Y.Modules} (φ : M ⊗ N ⟶ P) (s : M.sections) (t : N.sections) :
    SheafOfModules.sectionsMap (pullbackTensorMap f φ)
        (RingedSpace.tensorSection (sectionsPullback f M s) (sectionsPullback f N t)) =
      sectionsPullback f P (SheafOfModules.sectionsMap φ (RingedSpace.tensorSection s t)) := by
  exact RingedSpace.Hom.pullbackTensorIso_inv_comp_map_tensorSection f.toLRSHom.toShHom φ s t

/-- The section formula for a pulled-back bilinear operation on an arbitrary open. -/
theorem pullbackTensorMap_tensorSection_app
    {M N P : Y.Modules} (φ : M ⊗ N ⟶ P) (s : M.sections) (t : N.sections) (W : X.Opens) :
    (pullbackTensorMap f φ).val.app (Opposite.op W)
        (SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op W)
          ((sectionsPullback f M s).1 (Opposite.op W))
          ((sectionsPullback f N t).1 (Opposite.op W))) =
      (sectionsPullback f P
        (SheafOfModules.sectionsMap φ (RingedSpace.tensorSection s t))).1 (Opposite.op W) := by
  exact RingedSpace.Hom.pullbackTensorIso_inv_comp_map_tensorSection_app
    f.toLRSHom.toShHom φ s t W

/-- Pullback along a scheme morphism commutes canonically with every nonnegative tensor power. -/
noncomputable def pullbackTensorPowerIso (L : Y.Modules) (n : ℕ) :
    (Scheme.Modules.pullback f).obj (RingedSpace.TensorPower.sheaf L n) ≅
      RingedSpace.TensorPower.sheaf ((Scheme.Modules.pullback f).obj L) n :=
  (Scheme.Modules.pullback f).mapIso
      (RingedSpace.TensorPower.monoidalComparison.iso L n).symm ≪≫
    (@Functor.Monoidal.tensorPowerIso
      Y.Modules X.Modules _ _ _ _ (Scheme.Modules.pullback f)
      (pullbackMonoidal f) L n).symm ≪≫
      RingedSpace.TensorPower.monoidalComparison.iso
        ((Scheme.Modules.pullback f).obj L) n

/-- In degree zero, the tensor-power comparison is the normalized canonical unit comparison. -/
theorem pullbackTensorPowerIso_zero (L : Y.Modules) :
    pullbackTensorPowerIso f L 0 =
      (pullback f).mapIso (RingedSpace.unitIsoTensorUnit Y.toRingedSpace) ≪≫
        pullbackUnitIso f ≪≫ (RingedSpace.unitIsoTensorUnit X.toRingedSpace).symm := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual degree-zero tensor-power comparison computes on pulled-back ring sections. -/
theorem pullbackTensorPowerIso_zero_unitSection (L : Y.Modules)
    (r : Y.ringCatSheaf.obj.obj (Opposite.op ⊤)) :
    SheafOfModules.sectionsMap (pullbackTensorPowerIso f L 0).hom
      (sectionsPullback f (RingedSpace.TensorPower.sheaf L 0)
        (RingedSpace.unitSectionFromTop Y.toRingedSpace r)) =
      RingedSpace.unitSectionFromTop X.toRingedSpace (f.appTop r) := by
  rw (config := { transparency := .all }) [pullbackTensorPowerIso_zero]
  change SheafOfModules.sectionsMap
      ((RingedSpace.Hom.pullback f.toLRSHom.toShHom).map
          (RingedSpace.unitIsoTensorUnit Y.toRingedSpace).hom ≫
        (RingedSpace.Hom.pullbackUnitIso f.toLRSHom.toShHom).hom ≫
          (RingedSpace.unitIsoTensorUnit X.toRingedSpace).inv) _ = _
  rw (config := { transparency := .all }) [RingedSpace.Hom.pullbackUnitIso_hom_structure]
  exact RingedSpace.Hom.pullback_structureModule_section f.toLRSHom.toShHom r

/-- Scheme-module pullback has its canonical strong monoidal structure. -/
noncomputable instance instPullbackMonoidal :
    (Scheme.Modules.pullback f).Monoidal := pullbackMonoidal f

end AlgebraicGeometry.Scheme.Modules
