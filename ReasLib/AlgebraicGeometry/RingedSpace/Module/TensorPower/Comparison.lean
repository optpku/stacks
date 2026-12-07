module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorPower.Multiplication
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Sections

/-!
# Comparisons for tensor powers of module sheaves

This leaf owns the canonical recursive comparisons between nonnegative tensor powers and
their pullback transport. The section calculations use the canonical pullback and sheafification
presentations; no invertibility or graded construction is required.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.TensorPower

variable {X : RingedSpace.{u}}

/-- An isomorphism of module sheaves induces canonical isomorphisms on all nonnegative tensor
powers. -/
@[stacks 01CK "isomorphism of ringed-space tensor powers"]
noncomputable abbrev mapIso {L L' : X.Modules} (e : L ≅ L') (n : ℕ) :
    sheaf L n ≅ sheaf L' n :=
  (functor X n).mapIso e

/-- Transport a module-sheaf isomorphism across the canonical degree-one tensor-power
identifications. -/
@[stacks 01CK "transport across first tensor powers"]
noncomputable def oneIsoCongr {L L' : X.Modules} (e : L ≅ L') :
    sheaf L 1 ≅ sheaf L' 1 :=
  oneIso L ≪≫ e ≪≫ (oneIso L').symm

/-- The canonical rebracketing
`TensorPower.sheaf (TensorPower.sheaf L a) m ≅ TensorPower.sheaf L (m * a)`. -/
@[stacks 01CK "multiplication of tensor-power degrees"]
noncomputable def mulIso (L : X.Modules) :
    (a m : ℕ) → sheaf (sheaf L a) m ≅ sheaf L (m * a)
  | a, 0 =>
      eqToIso (congrArg (sheaf L) (Nat.zero_mul a)).symm
  | a, m + 1 =>
      (Iso.refl _ ⊗ᵢ mulIso L a m) ≪≫
        addIso L a (m * a) ≪≫
          eqToIso
            (congrArg (sheaf L)
              ((Nat.add_comm a (m * a)).trans (Nat.succ_mul m a).symm))

end AlgebraicGeometry.RingedSpace.TensorPower

namespace AlgebraicGeometry.RingedSpace.Hom

variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)

/-- The specified comparison with the sheafified presheaf pullback preserves the
actual pullback adjunction unit. This fixes the transport of sections, rather
than merely identifying the two pullback objects. -/
theorem pullbackIso_unit (M : Y.Modules) :
    (pullbackPushforwardAdjunction f).unit.app M ≫
        (pushforward f).map
          ((SheafOfModules.pullbackIso (toRingCatSheafHom f)).hom.app M) =
      (SheafOfModules.PullbackConstruction.adjunction
        (toRingCatSheafHom f)).unit.app M := by
  exact CategoryTheory.Adjunction.unit_leftAdjointUniq_hom_app
    (pullbackPushforwardAdjunction f)
    (SheafOfModules.PullbackConstruction.adjunction
      (toRingCatSheafHom f)) M

/-- The actual global-section pullback, transported to the specified sheafified
presheaf model, is computed by that model's adjunction unit. -/
theorem globalSectionsPullback_pullbackIso (M : Y.Modules)
    (s : M.val.obj (Opposite.op ⊤)) :
    ((SheafOfModules.pullbackIso (toRingCatSheafHom f)).hom.app M).val.app
        (Opposite.op ⊤) ((globalSectionsPullback f M).hom s) =
      ((SheafOfModules.PullbackConstruction.adjunction
        (toRingCatSheafHom f)).unit.app M).val.app (Opposite.op ⊤) s := by
  exact congrArg (fun k => k.val.app (Opposite.op ⊤) s) (pullbackIso_unit f M)

end AlgebraicGeometry.RingedSpace.Hom

namespace AlgebraicGeometry.RingedSpace.Hom

open TopologicalSpace

variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Sheafifying the specified presheaf tensor comparison preserves its
adjunction-unit computation. Both occurrences of the sheafification unit are
explicit, so this formula also specifies the sections used in the transport. -/
theorem sheafifiedPullbackTensorComparison_unit (M N : Y.Modules) :
    let F := Opens.map f.hom.base
    let b := commRingSheafPushforwardMap f
    let P := PresheafOfModules.pullback
      (PresheafOfModules.Pullback.ringMap F b.hom)
    let Q := PresheafOfModules.pushforward
      (PresheafOfModules.Pullback.ringMap F b.hom)
    let S := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
    let η := (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit
    let ε := (PresheafOfModules.pullbackPushforwardAdjunction
      (PresheafOfModules.Pullback.ringMap F b.hom)).unit
    ε.app (M.val ⊗ N.val) ≫
        Q.map (η.app (P.obj (M.val ⊗ N.val)) ≫
          (S.map (PresheafOfModules.Pullback.tensorComparison F b.hom M.val N.val)).val) =
      (ε.app M.val ⊗ₘ ε.app N.val) ≫
        PresheafOfModules.Pushforward.tensorComparison F b.hom
          (P.obj M.val) (P.obj N.val) ≫
        Q.map (η.app (P.obj M.val ⊗ P.obj N.val)) := by
  dsimp only
  let c := PresheafOfModules.Pullback.tensorComparison
    (Opens.map f.hom.base) (commRingSheafPushforwardMap f).hom M.val N.val
  have h := (PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.obj)).unit.naturality c
  have hc :
      (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app _ ≫
          ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map c).val =
        c ≫ (PresheafOfModules.sheafificationAdjunction
          (𝟙 X.ringCatSheaf.obj)).unit.app _ := by
    ext U x
    exact congrArg (fun k => k.app U x) h.symm
  rw (config := { transparency := .all }) [hc, Functor.map_comp, ← Category.assoc,
    PresheafOfModules.Pullback.tensorComparison_unit, Category.assoc]

end AlgebraicGeometry.RingedSpace.Hom

namespace AlgebraicGeometry.RingedSpace.TensorPower

open scoped TensorProduct
open SheafOfModules.RingedSite

set_option backward.isDefEq.respectTransparency false in
/-- The specified sheafification tensor comparison sends a pure tensor in the
sheafification unit to the pure tensor of the two unit sections. -/
theorem sheafificationTensorComparison_unit_tensorSection
    {X : RingedSpace.{u}}
    (M N : PresheafOfModules.{u} X.ringCatSheaf.obj)
    (U : (TopologicalSpace.Opens X)ᵒᵖ) (x : M.obj U) (y : N.obj U) :
    (Functor.OplaxMonoidal.δ (_root_.moduleSheafification X.sheaf) M N).val.app U
        ((moduleSheafificationUnitToVal X.sheaf (M ⊗ N)).app U
          (x ⊗ₜ[X.sheaf.obj.obj U] y)) =
      SheafOfModules.RingedSite.tensorSection X.sheaf U
        ((moduleSheafificationUnitToVal X.sheaf M).app U x)
        ((moduleSheafificationUnitToVal X.sheaf N).app U y) := by
  let adj := (moduleSheafificationAdjunction X.sheaf).ofNatIsoRight
    (SheafOfModules.RingedSite.ValRestriction.natIso X.sheaf).symm
  letI := adj.rightAdjointLaxMonoidal
  have h := adj.unit_app_tensor_comp_map_δ M N
  exact congrArg (fun k => k.app U (x ⊗ₜ[X.sheaf.obj.obj U] y)) h

end AlgebraicGeometry.RingedSpace.TensorPower
