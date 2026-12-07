module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Tensor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Monoidal pullback of module sheaves on ringed spaces

The explicit `CoreMonoidal` boundary specializes the commutative ringed-site pullback owner to a
ringed-space morphism. Inverse image of opens is representably flat, which also supplies the
canonical monoidal pullback structure.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom

variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)

/- The explicit core is the ringed-space specialization of the ringed-site owner. -/
/-- The presheaf-level core consumed by the ringed-space pullback constructors. -/
@[stacks 01CD "explicit monoidal pullback core"]
abbrev presheafCore (f : X ⟶ Y) :=
  SheafOfModules.Pullback.presheafCore.{u, u, u, u, u}
    (J := Opens.grothendieckTopology Y.carrier)
    (K := Opens.grothendieckTopology X.carrier)
    (O := Y.sheaf) (O' := X.sheaf)
    (Opens.map f.hom.base) (commRingSheafPushforwardMap f)

/-- The explicit strong-monoidal core for module pullback on ringed spaces. -/
@[stacks 01CD "explicit monoidal pullback core"]
noncomputable def pullbackCoreMonoidalOf
    (m : presheafCore f) :
    (pullback f).CoreMonoidal :=
  SheafOfModules.Pullback.coreMonoidalOf.{u, u, u, u, u}
    (J := Opens.grothendieckTopology Y.carrier)
    (K := Opens.grothendieckTopology X.carrier)
    (O := Y.sheaf) (O' := X.sheaf)
    (Opens.map f.hom.base) (commRingSheafPushforwardMap f)
    m

/-- The class-shaped strong-monoidal structure obtained from the explicit pullback core. -/
@[stacks 01CD "explicit monoidal pullback structure", implicit_reducible]
noncomputable def pullbackMonoidalOf (m : presheafCore f) :
    (pullback f).Monoidal :=
  (pullbackCoreMonoidalOf f m).toMonoidal

/-- The unit isomorphism obtained from the explicit pullback core. -/
@[stacks 01CD "explicit pullback unit isomorphism"]
noncomputable def pullbackUnitIsoOf (m : presheafCore f) :
    (pullback f).obj (𝟙_ Y.Modules) ≅ 𝟙_ X.Modules :=
  SheafOfModules.Pullback.unitIsoOf.{u, u, u, u, u}
    (J := Opens.grothendieckTopology Y.carrier)
    (K := Opens.grothendieckTopology X.carrier)
    (O := Y.sheaf) (O' := X.sheaf)
    (Opens.map f.hom.base) (commRingSheafPushforwardMap f)
    m

/-- The forward unit comparison obtained from the explicit pullback core. -/
@[stacks 01CD "explicit pullback unit comparison"]
noncomputable abbrev pullbackUnitComparisonOf (m : presheafCore f) :
    (pullback f).obj (𝟙_ Y.Modules) ⟶ 𝟙_ X.Modules :=
  (pullbackUnitIsoOf f m).hom

/-- The tensor natural isomorphism obtained from the explicit pullback core. -/
@[stacks 01CD "explicit pullback tensor comparison"]
noncomputable def pullbackTensorNatIsoOf (m : presheafCore f) :
    MonoidalCategory.tensor Y.Modules ⋙ pullback f ≅
      Functor.prod (pullback f) (pullback f) ⋙ MonoidalCategory.tensor X.Modules :=
  SheafOfModules.Pullback.tensorNatIsoOf.{u, u, u, u, u}
    (J := Opens.grothendieckTopology Y.carrier)
    (K := Opens.grothendieckTopology X.carrier)
    (O := Y.sheaf) (O' := X.sheaf)
    (Opens.map f.hom.base) (commRingSheafPushforwardMap f)
    m

/-- The objectwise tensor isomorphism obtained from the explicit pullback core. -/
@[stacks 01CD "explicit pullback tensor isomorphism"]
noncomputable def pullbackTensorIsoOf (m : presheafCore f) (M N : Y.Modules) :
    (pullback f).obj (M ⊗ N) ≅ (pullback f).obj M ⊗ (pullback f).obj N :=
  SheafOfModules.Pullback.tensorIsoOf.{u, u, u, u, u}
    (J := Opens.grothendieckTopology Y.carrier)
    (K := Opens.grothendieckTopology X.carrier)
    (O := Y.sheaf) (O' := X.sheaf)
    (Opens.map f.hom.base) (commRingSheafPushforwardMap f)
    m M N

/-- The forward tensor comparison obtained from the explicit pullback core. -/
@[stacks 01CD "explicit pullback tensor comparison morphism"]
noncomputable abbrev pullbackTensorComparisonOf (m : presheafCore f) (M N : Y.Modules) :
    (pullback f).obj (M ⊗ N) ⟶ (pullback f).obj M ⊗ (pullback f).obj N :=
  (pullbackTensorIsoOf f m M N).hom

/-- The component of the named tensor natural isomorphism is the named objectwise isomorphism. -/
@[simp, stacks 01CD "pullback tensor comparison component"]
theorem pullbackTensorNatIsoOf_app (m : presheafCore f) (M N : Y.Modules) :
    (pullbackTensorNatIsoOf f m).app (M, N) = pullbackTensorIsoOf f m M N :=
  SheafOfModules.Pullback.tensorNatIsoOf_app
    (Opens.map f.hom.base) (commRingSheafPushforwardMap f) m M N

section Compatibility

/-- The canonical presheaf core assembled from representable flatness. -/
@[stacks 01CD "representably flat ringed-space presheaf core"]
noncomputable def presheafCoreMonoidal : presheafCore f :=
  PresheafOfModules.Pullback.pullbackCoreMonoidalOfLocallySmall
    (Opens.map f.hom.base) (commRingSheafPushforwardMap f).hom

/-- The canonical strong-monoidal core for ringed-space pullback. -/
@[stacks 01CD "representably flat ringed-space pullback core"]
noncomputable def pullbackCoreMonoidal : (pullback f).CoreMonoidal :=
  pullbackCoreMonoidalOf f (presheafCoreMonoidal f)

/-- Pullback of module sheaves along a morphism of a ringed space is canonically strong monoidal. -/
@[stacks 01CD "monoidal module pullback", implicit_reducible]
noncomputable instance pullbackMonoidal :
    (pullback f).Monoidal :=
  (pullbackCoreMonoidal f).toMonoidal

/-- Pullback identifies the structure module with the structure module. -/
@[stacks 01CD "pullback of the tensor unit"]
noncomputable abbrev pullbackUnitIso :
    (pullback f).obj (𝟙_ Y.Modules) ≅ 𝟙_ X.Modules :=
  pullbackUnitIsoOf f (presheafCoreMonoidal f)

/-- The natural tensor comparison isomorphism for pullback of module sheaves on ringed spaces. -/
@[stacks 01CD "natural pullback-tensor comparison"]
noncomputable abbrev pullbackTensorNatIso :
    MonoidalCategory.tensor Y.Modules ⋙ pullback f ≅
      Functor.prod (pullback f) (pullback f) ⋙ MonoidalCategory.tensor X.Modules :=
  pullbackTensorNatIsoOf f (presheafCoreMonoidal f)

/-- Pullback commutes with tensor products of module sheaves. -/
@[stacks 01CD "pullback-tensor comparison"]
noncomputable abbrev pullbackTensorIso (M N : Y.Modules) :
    (pullback f).obj (M ⊗ N) ≅ (pullback f).obj M ⊗ (pullback f).obj N :=
  pullbackTensorIsoOf f (presheafCoreMonoidal f) M N

/-- The forward morphism of the pullback-tensor comparison. -/
@[stacks 01CD "pullback-tensor comparison morphism"]
noncomputable abbrev pullbackTensorComparison (M N : Y.Modules) :
    (pullback f).obj (M ⊗ N) ⟶ (pullback f).obj M ⊗ (pullback f).obj N :=
  (pullbackTensorIso f M N).hom

/-- The specified ringed-space tensor comparison is the full sheafified composite. -/
theorem pullbackTensorIso_hom_eq_sheafTensorComparison (M N : Y.Modules) :
    (pullbackTensorIso f M N).hom =
      SheafOfModules.Pullback.Construction.sheafTensorComparison
        (Opens.map f.hom.base) (commRingSheafPushforwardMap f) M N :=
  SheafOfModules.Pullback.tensorIsoOf_presheafCoreMonoidal_hom
    (Opens.map f.hom.base) (commRingSheafPushforwardMap f) M N

/-- The ringed-space pullback tensor is the actual adjunction transpose of the
two pullback units followed by the specified pushforward tensor comparison. -/
theorem pullbackTensorIso_hom_eq_adjunctionTranspose (M N : Y.Modules) :
    (pullbackTensorIso f M N).hom =
      ((SheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom f)).homEquiv _ _).symm
        (((SheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom f)).unit.app M ⊗ₘ
          (SheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom f)).unit.app N) ≫
          SheafOfModules.RingedSite.ModuleSheafification.pushforwardTensorComparison
            (toRingCatSheafHom f)
            ((SheafOfModules.pullback (toRingCatSheafHom f)).obj M)
            ((SheafOfModules.pullback (toRingCatSheafHom f)).obj N)) := by
  rw [pullbackTensorIso_hom_eq_sheafTensorComparison]
  exact SheafOfModules.Pullback.Construction.sheafTensorComparison_eq_adjunctionTranspose
    (Opens.map f.hom.base) (commRingSheafPushforwardMap f) M N

section Composition

variable {Z : RingedSpace.{u}} (g : Y ⟶ Z)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The native adjoint-uniqueness comparison identifies the composite and direct units. -/
theorem pullbackComp_unit (M : Z.Modules) :
    (SheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom g)).unit.app M ≫
      (pushforward g).map
        ((SheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom f)).unit.app
          ((pullback g).obj M)) ≫
      (SheafOfModules.pushforwardComp (toRingCatSheafHom g)
        (toRingCatSheafHom f)).hom.app ((pullback f).obj ((pullback g).obj M)) ≫
      (pushforward (f ≫ g)).map
        ((SheafOfModules.pullbackComp (toRingCatSheafHom g)
          (toRingCatSheafHom f)).hom.app M) =
    (SheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom (f ≫ g))).unit.app M := by
  have h := unit_conjugateEquiv
    ((SheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom g)).comp
      (SheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom f)))
    (SheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom (f ≫ g)))
    (SheafOfModules.pullbackComp (toRingCatSheafHom g) (toRingCatSheafHom f)).inv M
  rw (config := { transparency := .all })
    [SheafOfModules.conjugateEquiv_pullbackComp_inv, Adjunction.comp_unit_app] at h
  have h' := congrArg (fun k ↦ k ≫ (pushforward (f ≫ g)).map
    ((SheafOfModules.pullbackComp (toRingCatSheafHom g)
      (toRingCatSheafHom f)).hom.app M)) h
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app] at h'
  erw (config := { transparency := .all }) [(pushforward (f ≫ g)).map_id, Category.comp_id] at h'
  exact h'

private theorem nativeTensorSection_map (S : RingedSpace.{u})
    {A B C D : S.Modules} (a : A ⟶ B) (b : C ⟶ D)
    (U : (Opens S)ᵒᵖ) (x : A.val.obj U) (y : C.val.obj U) :
    (a ⊗ₘ b).val.app U (SheafOfModules.RingedSite.tensorSection S.sheaf U x y) =
      SheafOfModules.RingedSite.tensorSection S.sheaf U (a.val.app U x) (b.val.app U y) := by
  exact SheafOfModules.RingedSite.tensorSection_naturality S.sheaf a b U x y

private theorem nativePushforward_tensorSection (M N : X.Modules) (U : (Opens Y)ᵒᵖ)
    (x : ((pushforward f).obj M).val.obj U)
    (y : ((pushforward f).obj N).val.obj U) :
    (SheafOfModules.RingedSite.ModuleSheafification.pushforwardTensorComparison
      (toRingCatSheafHom f) M N).val.app U
        (SheafOfModules.RingedSite.tensorSection Y.sheaf U x y) =
      SheafOfModules.RingedSite.tensorSection X.sheaf ((Opens.map f.hom.base).op.obj U) x y := by
  exact SheafOfModules.RingedSite.ModuleSheafification.pushforwardTensorComparison_tensorSection
    (O := Y.sheaf) (O' := X.sheaf) (toRingCatSheafHom f) M N U x y

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The native direct-image composition comparison preserves the specified tensor maps. -/
theorem pushforwardComp_tensorComparison (M N : X.Modules) :
    SheafOfModules.RingedSite.ModuleSheafification.pushforwardTensorComparison
        (toRingCatSheafHom g) ((pushforward f).obj M) ((pushforward f).obj N) ≫
      (pushforward g).map
        (SheafOfModules.RingedSite.ModuleSheafification.pushforwardTensorComparison
          (toRingCatSheafHom f) M N) ≫
      (SheafOfModules.pushforwardComp (toRingCatSheafHom g)
        (toRingCatSheafHom f)).hom.app (M ⊗ N) =
    ((SheafOfModules.pushforwardComp (toRingCatSheafHom g)
        (toRingCatSheafHom f)).hom.app M ⊗ₘ
      (SheafOfModules.pushforwardComp (toRingCatSheafHom g)
        (toRingCatSheafHom f)).hom.app N) ≫
      SheafOfModules.RingedSite.ModuleSheafification.pushforwardTensorComparison
        (toRingCatSheafHom (f ≫ g)) M N := by
  apply SheafOfModules.RingedSite.tensorSection_hom_ext Z.sheaf
  intro U x y
  let V := (Opens.map g.hom.base).op.obj U
  let pf := (SheafOfModules.RingedSite.ModuleSheafification.pushforwardTensorComparison
    (toRingCatSheafHom f) M N).val.app V
  let pg := (SheafOfModules.RingedSite.ModuleSheafification.pushforwardTensorComparison
    (toRingCatSheafHom g) ((pushforward f).obj M) ((pushforward f).obj N)).val.app U
  let ph := (SheafOfModules.RingedSite.ModuleSheafification.pushforwardTensorComparison
    (toRingCatSheafHom (f ≫ g)) M N).val.app U
  let c := SheafOfModules.pushforwardComp (toRingCatSheafHom g) (toRingCatSheafHom f)
  change pf (pg (SheafOfModules.RingedSite.tensorSection Z.sheaf U x y)) =
    ph ((c.hom.app M ⊗ₘ c.hom.app N).val.app U
      (SheafOfModules.RingedSite.tensorSection Z.sheaf U x y))
  have hl := (congrArg (fun z ↦ pf z)
    (nativePushforward_tensorSection g ((pushforward f).obj M) ((pushforward f).obj N) U x y)).trans
      (nativePushforward_tensorSection f M N V x y)
  have hr := (congrArg (fun z ↦ ph z)
    (nativeTensorSection_map Z (c.hom.app M) (c.hom.app N) U x y)).trans
      (nativePushforward_tensorSection (f ≫ g) M N U x y)
  exact hl.trans hr.symm

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The adjunction transpose formula evaluates the specified tensor comparison on local sections. -/
theorem pullbackTensorIso_hom_unit_tensorSection (M N : Y.Modules)
    (U : (Opens Y)ᵒᵖ) (x : M.val.obj U) (y : N.val.obj U) :
    (pullbackTensorIso f M N).hom.val.app ((Opens.map f.hom.base).op.obj U)
      (((SheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom f)).unit.app
        (M ⊗ N)).val.app U (SheafOfModules.RingedSite.tensorSection Y.sheaf U x y)) =
    SheafOfModules.RingedSite.tensorSection X.sheaf ((Opens.map f.hom.base).op.obj U)
      (((SheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom f)).unit.app M).val.app U x)
      (((SheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom f)).unit.app N).val.app U y) := by
  let adj := SheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom f)
  have h := congrArg (adj.homEquiv _ _)
    (pullbackTensorIso_hom_eq_adjunctionTranspose f M N)
  rw (config := { transparency := .all })
    [Equiv.apply_symm_apply, Adjunction.homEquiv_unit] at h
  have h' := congrArg (fun k ↦ k.val.app U
    (SheafOfModules.RingedSite.tensorSection Y.sheaf U x y)) h
  let p := (SheafOfModules.RingedSite.ModuleSheafification.pushforwardTensorComparison
    (toRingCatSheafHom f) ((pullback f).obj M) ((pullback f).obj N)).val.app U
  change _ = p ((adj.unit.app M ⊗ₘ adj.unit.app N).val.app U
    (SheafOfModules.RingedSite.tensorSection Y.sheaf U x y)) at h'
  exact h'.trans ((congrArg (fun z ↦ p z)
    (nativeTensorSection_map Y (adj.unit.app M) (adj.unit.app N) U x y)).trans
      (nativePushforward_tensorSection f ((pullback f).obj M) ((pullback f).obj N) U
        ((adj.unit.app M).val.app U x) ((adj.unit.app N).val.app U y)))

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The transpose of the iterated tensor comparison is the composite-unit tensor map.
The direct-image composition square is checked on native pure local tensors. -/
theorem pullbackComp_tensor_transpose (M N : Z.Modules) :
    ((SheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom g)).comp
      (SheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom f))).homEquiv _ _
      ((pullback f).map (pullbackTensorIso g M N).hom ≫
        (pullbackTensorIso f ((pullback g).obj M) ((pullback g).obj N)).hom) =
    ((((SheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom g)).comp
      (SheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom f))).unit.app M) ⊗ₘ
     (((SheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom g)).comp
      (SheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom f))).unit.app N)) ≫
      SheafOfModules.RingedSite.ModuleSheafification.pushforwardTensorComparison
        (toRingCatSheafHom (f ≫ g))
        ((pullback f).obj ((pullback g).obj M))
        ((pullback f).obj ((pullback g).obj N)) := by
  let af := SheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom f)
  let ag := SheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom g)
  let P := (pullback f).obj ((pullback g).obj M)
  let Q := (pullback f).obj ((pullback g).obj N)
  have hψ := pushforwardComp_tensorComparison f g P Q
  change _ ≫ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ at hψ
  rw (config := { transparency := .all })
    [id_tensorHom_id, Category.id_comp, Category.comp_id] at hψ
  rw (config := { transparency := .all }) [← hψ, Adjunction.homEquiv_unit]
  apply SheafOfModules.RingedSite.tensorSection_hom_ext Z.sheaf
  intro U x y
  let V := (Opens.map g.hom.base).op.obj U
  let W := (Opens.map f.hom.base).op.obj V
  let sg := (ag.unit.app M).val.app U x
  let tg := (ag.unit.app N).val.app U y
  let sf := (af.unit.app ((pullback g).obj M)).val.app V sg
  let tf := (af.unit.app ((pullback g).obj N)).val.app V tg
  let d := (pullbackTensorIso f ((pullback g).obj M) ((pullback g).obj N)).hom.val.app W
  let pf := (SheafOfModules.RingedSite.ModuleSheafification.pushforwardTensorComparison
    (toRingCatSheafHom f) P Q).val.app V
  let pg := (SheafOfModules.RingedSite.ModuleSheafification.pushforwardTensorComparison
    (toRingCatSheafHom g) ((pushforward f).obj P) ((pushforward f).obj Q)).val.app U
  have hn := congrArg (fun k ↦ k.val.app V
    ((ag.unit.app (M ⊗ N)).val.app U
      (SheafOfModules.RingedSite.tensorSection Z.sheaf U x y)))
    (af.unit.naturality (pullbackTensorIso g M N).hom)
  change (af.unit.app _).val.app V
      ((pullbackTensorIso g M N).hom.val.app V
        ((ag.unit.app (M ⊗ N)).val.app U
          (SheafOfModules.RingedSite.tensorSection Z.sheaf U x y))) =
    ((pullback f).map (pullbackTensorIso g M N).hom).val.app W
      ((af.unit.app _).val.app V
        ((ag.unit.app (M ⊗ N)).val.app U
          (SheafOfModules.RingedSite.tensorSection Z.sheaf U x y))) at hn
  change d (((pullback f).map (pullbackTensorIso g M N).hom).val.app W
    ((af.unit.app _).val.app V ((ag.unit.app (M ⊗ N)).val.app U
      (SheafOfModules.RingedSite.tensorSection Z.sheaf U x y)))) =
    pf (pg (((ag.comp af).unit.app M ⊗ₘ (ag.comp af).unit.app N).val.app U
      (SheafOfModules.RingedSite.tensorSection Z.sheaf U x y)))
  have hl := (congrArg (fun z ↦ d z) hn.symm).trans
    ((congrArg (fun z ↦ d ((af.unit.app _).val.app V z))
      (pullbackTensorIso_hom_unit_tensorSection g M N U x y)).trans
        (pullbackTensorIso_hom_unit_tensorSection f ((pullback g).obj M)
          ((pullback g).obj N) V sg tg))
  have hr := (congrArg (fun z ↦ pf (pg z))
    (nativeTensorSection_map Z ((ag.comp af).unit.app M) ((ag.comp af).unit.app N) U x y)).trans
      ((congrArg (fun z ↦ pf z)
        (nativePushforward_tensorSection g ((pushforward f).obj P) ((pushforward f).obj Q)
          U sf tf)).trans (nativePushforward_tensorSection f P Q V sf tf))
  exact hl.trans hr.symm

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The native pullback-composition comparison preserves the forward tensor comparison. -/
theorem pullbackComp_tensor_hom (M N : Z.Modules) :
    (SheafOfModules.pullbackComp (toRingCatSheafHom g)
      (toRingCatSheafHom f)).hom.app (M ⊗ N) ≫
        (pullbackTensorIso (f ≫ g) M N).hom =
    (pullback f).map (pullbackTensorIso g M N).hom ≫
      (pullbackTensorIso f ((pullback g).obj M) ((pullback g).obj N)).hom ≫
      ((SheafOfModules.pullbackComp (toRingCatSheafHom g)
          (toRingCatSheafHom f)).hom.app M ⊗ₘ
        (SheafOfModules.pullbackComp (toRingCatSheafHom g)
          (toRingCatSheafHom f)).hom.app N) := by
  let af := SheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom f)
  let ag := SheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom g)
  let ah := SheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom (f ≫ g))
  let ac := ag.comp af
  let e := SheafOfModules.pullbackComp (toRingCatSheafHom g) (toRingCatSheafHom f)
  let R := pushforward (f ≫ g)
  let dh := (pullbackTensorIso (f ≫ g) M N).hom
  let d := (pullback f).map (pullbackTensorIso g M N).hom ≫
    (pullbackTensorIso f ((pullback g).obj M) ((pullback g).obj N)).hom
  let t := e.hom.app M ⊗ₘ e.hom.app N
  let qh := (ah.unit.app M ⊗ₘ ah.unit.app N) ≫
    SheafOfModules.RingedSite.ModuleSheafification.pushforwardTensorComparison
      (toRingCatSheafHom (f ≫ g)) ((pullback (f ≫ g)).obj M) ((pullback (f ≫ g)).obj N)
  let qt := (ac.unit.app M ⊗ₘ ac.unit.app N) ≫
    SheafOfModules.RingedSite.ModuleSheafification.pushforwardTensorComparison
      (toRingCatSheafHom (f ≫ g)) ((pullback f).obj ((pullback g).obj M))
        ((pullback f).obj ((pullback g).obj N))
  have hu (K : Z.Modules) : ac.unit.app K ≫ R.map (e.hom.app K) = ah.unit.app K := by
    have h := pullbackComp_unit f g K
    change ag.unit.app K ≫
      (pushforward g).map (af.unit.app ((pullback g).obj K)) ≫ 𝟙 _ ≫
        R.map (e.hom.app K) = ah.unit.app K at h
    rw (config := { transparency := .all }) [Category.id_comp] at h
    calc
      ac.unit.app K ≫ R.map (e.hom.app K) =
          (ag.unit.app K ≫ (pushforward g).map (af.unit.app ((pullback g).obj K))) ≫
            R.map (e.hom.app K) :=
        congrArg (fun k ↦ k ≫ R.map (e.hom.app K)) (Adjunction.comp_unit_app ag af K)
      _ = _ := (Category.assoc _ _ _).trans h
  have hl : ac.homEquiv _ _ (e.hom.app (M ⊗ N) ≫ dh) = ah.homEquiv _ _ dh := by
    change ac.unit.app (M ⊗ N) ≫ R.map (e.hom.app (M ⊗ N) ≫ dh) =
      ah.unit.app (M ⊗ N) ≫ R.map dh
    calc
      _ = ac.unit.app (M ⊗ N) ≫ (R.map (e.hom.app (M ⊗ N)) ≫ R.map dh) :=
        congrArg (fun k ↦ ac.unit.app (M ⊗ N) ≫ k) (R.map_comp _ _)
      _ = (ac.unit.app (M ⊗ N) ≫ R.map (e.hom.app (M ⊗ N))) ≫ R.map dh :=
        (Category.assoc _ _ _).symm
      _ = _ := congrArg (fun k ↦ k ≫ R.map dh) (hu (M ⊗ N))
  have hh : ah.homEquiv _ _ dh = qh := by
    have h := congrArg (ah.homEquiv _ _)
      (pullbackTensorIso_hom_eq_adjunctionTranspose (f ≫ g) M N)
    exact h.trans ((ah.homEquiv _ _).apply_symm_apply qh)
  have hd : ac.homEquiv _ _ d = qt := pullbackComp_tensor_transpose f g M N
  have hqt : qh = qt ≫ R.map t := by
    apply SheafOfModules.RingedSite.tensorSection_hom_ext Z.sheaf
    intro U x y
    let W := (Opens.map (f ≫ g).hom.base).op.obj U
    let ph := (SheafOfModules.RingedSite.ModuleSheafification.pushforwardTensorComparison
      (toRingCatSheafHom (f ≫ g)) ((pullback (f ≫ g)).obj M)
        ((pullback (f ≫ g)).obj N)).val.app U
    let pt := (SheafOfModules.RingedSite.ModuleSheafification.pushforwardTensorComparison
      (toRingCatSheafHom (f ≫ g)) ((pullback f).obj ((pullback g).obj M))
        ((pullback f).obj ((pullback g).obj N))).val.app U
    change ph ((ah.unit.app M ⊗ₘ ah.unit.app N).val.app U
      (SheafOfModules.RingedSite.tensorSection Z.sheaf U x y)) =
      t.val.app W (pt ((ac.unit.app M ⊗ₘ ac.unit.app N).val.app U
        (SheafOfModules.RingedSite.tensorSection Z.sheaf U x y)))
    have hleft := (congrArg (fun z ↦ ph z)
      (nativeTensorSection_map Z (ah.unit.app M) (ah.unit.app N) U x y)).trans
        (nativePushforward_tensorSection (f ≫ g) ((pullback (f ≫ g)).obj M)
          ((pullback (f ≫ g)).obj N) U
          ((ah.unit.app M).val.app U x) ((ah.unit.app N).val.app U y))
    have hright := (congrArg (fun z ↦ t.val.app W (pt z))
      (nativeTensorSection_map Z (ac.unit.app M) (ac.unit.app N) U x y)).trans
        ((congrArg (fun z ↦ t.val.app W z)
          (nativePushforward_tensorSection (f ≫ g) ((pullback f).obj ((pullback g).obj M))
            ((pullback f).obj ((pullback g).obj N)) U
            ((ac.unit.app M).val.app U x) ((ac.unit.app N).val.app U y))).trans
          (nativeTensorSection_map X (e.hom.app M) (e.hom.app N) W
            ((ac.unit.app M).val.app U x) ((ac.unit.app N).val.app U y)))
    have hx := congrArg (fun k ↦ k.val.app U x) (hu M)
    have hy := congrArg (fun k ↦ k.val.app U y) (hu N)
    exact hleft.trans ((congrArg₂ (SheafOfModules.RingedSite.tensorSection X.sheaf W)
      hx.symm hy.symm).trans hright.symm)
  apply (ac.homEquiv _ _).injective
  have hr := (ac.homEquiv_naturality_right d t).trans
    (congrArg (fun k ↦ k ≫ R.map t) hd)
  exact (hl.trans (hh.trans (hqt.trans hr.symm))).trans
    (congrArg (ac.homEquiv _ _) (Category.assoc _ _ _))

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The native pullback-composition comparison preserves the original inverse tensor comparison. -/
theorem pullbackComp_μ (M N : Z.Modules) :
    (pullbackTensorIso f ((pullback g).obj M) ((pullback g).obj N)).inv ≫
      (pullback f).map (pullbackTensorIso g M N).inv ≫
      (SheafOfModules.pullbackComp (toRingCatSheafHom g)
        (toRingCatSheafHom f)).hom.app (M ⊗ N) =
    ((SheafOfModules.pullbackComp (toRingCatSheafHom g)
        (toRingCatSheafHom f)).hom.app M ⊗ₘ
      (SheafOfModules.pullbackComp (toRingCatSheafHom g)
        (toRingCatSheafHom f)).hom.app N) ≫
      (pullbackTensorIso (f ≫ g) M N).inv := by
  apply (cancel_mono (pullbackTensorIso (f ≫ g) M N).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw (config := { transparency := .all }) [pullbackComp_tensor_hom f g M N]
  rw (config := { transparency := .all }) [← (pullback f).map_comp_assoc,
    (pullbackTensorIso g M N).inv_hom_id, (pullback f).map_id,
    Category.id_comp, Iso.inv_hom_id_assoc]

end Composition

/-- The specified ringed-space unit comparison is the full sheafified composite. -/
theorem pullbackUnitIso_hom_eq_sheafUnitComparison :
    (pullbackUnitIso f).hom =
      SheafOfModules.Pullback.Construction.sheafUnitComparison
        (Opens.map f.hom.base) (commRingSheafPushforwardMap f) :=
  SheafOfModules.Pullback.unitIsoOf_presheafCoreMonoidal_hom
    (Opens.map f.hom.base) (commRingSheafPushforwardMap f)

/-- The specified tensor comparison computes the actual pullback of a pure global tensor. -/
theorem pullbackTensorIso_hom_globalSections_tensorSection (M N : Y.Modules)
    (s : M.val.obj (Opposite.op ⊤)) (t : N.val.obj (Opposite.op ⊤)) :
    (pullbackTensorIso f M N).hom.val.app (Opposite.op ⊤)
      ((globalSectionsPullback f (M ⊗ N)).hom
        (SheafOfModules.RingedSite.tensorSection Y.sheaf (Opposite.op ⊤) s t)) =
      SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op ⊤)
        ((globalSectionsPullback f M).hom s) ((globalSectionsPullback f N).hom t) := by
  rw [pullbackTensorIso_hom_eq_sheafTensorComparison]
  exact SheafOfModules.Pullback.Construction.sheafTensorComparison_unit_tensorSection
    (Opens.map f.hom.base) (commRingSheafPushforwardMap f) M N (Opposite.op ⊤) s t

/-- The inverse of the specified tensor comparison sends the tensor of two actual
pulled-back global sections to the actual pullback of their tensor. -/
theorem pullbackTensorIso_inv_globalSections_tensorSection (M N : Y.Modules)
    (s : M.val.obj (Opposite.op ⊤)) (t : N.val.obj (Opposite.op ⊤)) :
    (pullbackTensorIso f M N).inv.val.app (Opposite.op ⊤)
      (SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op ⊤)
        ((globalSectionsPullback f M).hom s) ((globalSectionsPullback f N).hom t)) =
      (globalSectionsPullback f (M ⊗ N)).hom
        (SheafOfModules.RingedSite.tensorSection Y.sheaf (Opposite.op ⊤) s t) := by
  exact (congrArg ((pullbackTensorIso f M N).inv.val.app (Opposite.op ⊤))
    (pullbackTensorIso_hom_globalSections_tensorSection f M N s t)).symm.trans
    (congrArg (fun k ↦ k.val.app (Opposite.op ⊤)
      ((globalSectionsPullback f (M ⊗ N)).hom
        (SheafOfModules.RingedSite.tensorSection Y.sheaf (Opposite.op ⊤) s t)))
      (pullbackTensorIso f M N).hom_inv_id)

/-- The actual global-section tensor formula restricts to every open of the source. -/
theorem pullbackTensorIso_inv_globalSections_tensorSection_restrict (M N : Y.Modules)
    (s : M.val.obj (Opposite.op ⊤)) (t : N.val.obj (Opposite.op ⊤))
    (U : (Opens X)ᵒᵖ) :
    (pullbackTensorIso f M N).inv.val.app U
      (SheafOfModules.RingedSite.tensorSection X.sheaf U
        (((pullback f).obj M).val.map (RingedSpace.topOpenRestriction U)
          ((globalSectionsPullback f M).hom s))
        (((pullback f).obj N).val.map (RingedSpace.topOpenRestriction U)
          ((globalSectionsPullback f N).hom t))) =
      ((pullback f).obj (M ⊗ N)).val.map (RingedSpace.topOpenRestriction U)
        ((globalSectionsPullback f (M ⊗ N)).hom
          (SheafOfModules.RingedSite.tensorSection Y.sheaf (Opposite.op ⊤) s t)) := by
  have h := PresheafOfModules.naturality_apply (pullbackTensorIso f M N).inv.val
    (RingedSpace.topOpenRestriction U)
    (SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op ⊤)
      ((globalSectionsPullback f M).hom s) ((globalSectionsPullback f N).hom t))
  have hr := SheafOfModules.RingedSite.tensorSection_map X.sheaf
    (RingedSpace.topOpenRestriction U)
    ((globalSectionsPullback f M).hom s) ((globalSectionsPullback f N).hom t)
  exact (congrArg ((pullbackTensorIso f M N).inv.val.app U) hr).symm.trans
    (h.trans (congrArg
      (fun z ↦ ((pullback f).obj (M ⊗ N)).val.map (RingedSpace.topOpenRestriction U) z)
      (pullbackTensorIso_inv_globalSections_tensorSection f M N s t)))

/-- Pullback of compatible global sections preserves their tensor under the
inverse of the specified tensor comparison. -/
theorem pullbackSections_tensorSection {M N : Y.Modules}
    (s : M.sections) (t : N.sections) :
    SheafOfModules.sectionsMap (pullbackTensorIso f M N).inv
        (RingedSpace.tensorSection (pullbackSections f s) (pullbackSections f t)) =
      pullbackSections f (RingedSpace.tensorSection s t) := by
  apply (RingedSpace.sectionsEquivTop _).injective
  change (pullbackTensorIso f M N).inv.val.app (Opposite.op ⊤)
    (SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op ⊤)
      ((pullbackSections f s).1 (Opposite.op ⊤))
      ((pullbackSections f t).1 (Opposite.op ⊤))) =
    (pullbackSections f (RingedSpace.tensorSection s t)).1 (Opposite.op ⊤)
  rw [pullbackSections_apply_top, pullbackSections_apply_top, pullbackSections_apply_top]
  exact pullbackTensorIso_inv_globalSections_tensorSection f M N
    (s.1 (Opposite.op ⊤)) (t.1 (Opposite.op ⊤))

/-- The compatible-section tensor formula can be evaluated on every open. -/
theorem pullbackSections_tensorSection_apply {M N : Y.Modules}
    (s : M.sections) (t : N.sections) (U : (Opens X)ᵒᵖ) :
    (pullbackTensorIso f M N).inv.val.app U
      (SheafOfModules.RingedSite.tensorSection X.sheaf U
        ((pullbackSections f s).1 U) ((pullbackSections f t).1 U)) =
      (pullbackSections f (RingedSpace.tensorSection s t)).1 U :=
  congrArg (fun z ↦ z.1 U) (pullbackSections_tensorSection f s t)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The forward specified unit comparison sends the actual pulled-back unit section
to one, in the canonical structure-module coordinates. -/
theorem pullbackUnitIso_hom_globalSections_one :
    ((pullbackUnitIso f).hom ≫ (RingedSpace.unitIsoTensorUnit X).inv).val.app
      (Opposite.op ⊤)
      ((globalSectionsPullback f (𝟙_ Y.Modules)).hom
        ((RingedSpace.unitIsoTensorUnit Y).hom.val.app (Opposite.op ⊤)
          (1 : Y.ringCatSheaf.obj.obj (Opposite.op ⊤)))) =
      (1 : X.ringCatSheaf.obj.obj (Opposite.op ⊤)) := by
  have h : (pullbackUnitIso f).hom.val.app (Opposite.op ⊤)
      ((globalSectionsPullback f (𝟙_ Y.Modules)).hom
        ((RingedSpace.unitIsoTensorUnit Y).hom.val.app (Opposite.op ⊤)
          (1 : Y.ringCatSheaf.obj.obj (Opposite.op ⊤)))) =
      (RingedSpace.unitIsoTensorUnit X).hom.val.app (Opposite.op ⊤)
        (1 : X.ringCatSheaf.obj.obj (Opposite.op ⊤)) := by
    rw [pullbackUnitIso_hom_eq_sheafUnitComparison]
    have hi := SheafOfModules.Pullback.Construction.sheafUnitComparison_unitSection
      (Opens.map f.hom.base) (commRingSheafPushforwardMap f)
      (Opposite.op ⊤) (1 : Y.sheaf.obj.obj (Opposite.op ⊤))
    exact hi.trans (congrArg
      ((SheafOfModules.RingedSite.unitIsoTensorUnit
        (J := Opens.grothendieckTopology X) (𝒪 := X.sheaf)).hom.val.app (Opposite.op ⊤))
      (map_one ((commRingSheafPushforwardMap f).hom.app (Opposite.op ⊤)).hom))
  exact (congrArg ((RingedSpace.unitIsoTensorUnit X).inv.val.app (Opposite.op ⊤)) h).trans
    (congrArg (fun k ↦ k.val.app (Opposite.op ⊤)
      (1 : X.ringCatSheaf.obj.obj (Opposite.op ⊤)))
      (RingedSpace.unitIsoTensorUnit X).hom_inv_id)

/-- The specified unit formula holds after restriction to every open, including
empty opens and ringed spaces with the zero structure sheaf. -/
theorem pullbackUnitIso_hom_globalSections_one_restrict (U : (Opens X)ᵒᵖ) :
    ((pullbackUnitIso f).hom ≫ (RingedSpace.unitIsoTensorUnit X).inv).val.app U
      (((pullback f).obj (𝟙_ Y.Modules)).val.map (RingedSpace.topOpenRestriction U)
        ((globalSectionsPullback f (𝟙_ Y.Modules)).hom
          ((RingedSpace.unitIsoTensorUnit Y).hom.val.app (Opposite.op ⊤)
            (1 : Y.ringCatSheaf.obj.obj (Opposite.op ⊤))))) =
      (1 : X.ringCatSheaf.obj.obj U) := by
  have h := PresheafOfModules.naturality_apply
    ((pullbackUnitIso f).hom ≫ (RingedSpace.unitIsoTensorUnit X).inv).val
    (RingedSpace.topOpenRestriction U)
    ((globalSectionsPullback f (𝟙_ Y.Modules)).hom
      ((RingedSpace.unitIsoTensorUnit Y).hom.val.app (Opposite.op ⊤)
        (1 : Y.ringCatSheaf.obj.obj (Opposite.op ⊤))))
  have hr := congrArg
    (fun z ↦ (SheafOfModules.unit X.ringCatSheaf).val.map
      (RingedSpace.topOpenRestriction U) z) (pullbackUnitIso_hom_globalSections_one f)
  exact h.trans (hr.trans (map_one
    (X.ringCatSheaf.obj.map (RingedSpace.topOpenRestriction U)).hom))


section Sections

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- The unit comparison of the prescribed monoidal core, in its sheafification presentation. -/
private theorem pullbackUnitIso_hom_sheafification :
    (pullbackUnitIso f).hom =
      SheafOfModules.Pullback.Construction.sheafUnitComparison
        (Opens.map f.hom.base) (commRingSheafPushforwardMap f) := by
  letI : (RingedSpace.moduleSheafification Y).Monoidal :=
    SheafOfModules.RingedSite.Tensor.sheafificationMonoidal Y.sheaf
  letI : (RingedSpace.moduleSheafification X).Monoidal :=
    SheafOfModules.RingedSite.Tensor.sheafificationMonoidal X.sheaf
  change ((pullback f).map
      (Functor.Monoidal.εIso (RingedSpace.moduleSheafification Y)).hom ≫
      (SheafOfModules.sheafificationCompPullback (toRingCatSheafHom f)).hom.app _) ≫
    ((RingedSpace.moduleSheafification X).map
      (PresheafOfModules.Pullback.unitComparison
        (Opens.map f.hom.base) (commRingSheafPushforwardMap f).hom) ≫
      (Functor.Monoidal.εIso (RingedSpace.moduleSheafification X)).inv) = _
  dsimp only [SheafOfModules.Pullback.Construction.sheafUnitComparison]
  simp only [Category.assoc]

set_option maxHeartbeats 800000 in
/-- Normalizing the monoidal unit comparison by the structure modules gives the canonical
adjunction transpose of the structure-sheaf map. -/
theorem pullbackUnitIso_hom_structure :
    (pullback f).map (RingedSpace.unitIsoTensorUnit Y).hom ≫
      (pullbackUnitIso f).hom ≫ (RingedSpace.unitIsoTensorUnit X).inv =
        SheafOfModules.pullbackObjUnitToUnit (toRingCatSheafHom f) := by
  let S := RingedSpace.moduleSheafification Y
  let T := RingedSpace.moduleSheafification X
  letI : S.Monoidal := SheafOfModules.RingedSite.Tensor.sheafificationMonoidal Y.sheaf
  letI : T.Monoidal := SheafOfModules.RingedSite.Tensor.sheafificationMonoidal X.sheaf
  let aY := PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)
  let aX := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let RY := SheafOfModules.forget Y.ringCatSheaf ⋙
    PresheafOfModules.restrictScalars (𝟙 Y.ringCatSheaf.obj)
  let a := pullbackPushforwardAdjunction f
  let p := PresheafOfModules.pullbackPushforwardAdjunction (toRingCatSheafHom f).hom
  let d := PresheafOfModules.Pullback.unitComparison
    (Opens.map f.hom.base) (commRingSheafPushforwardMap f).hom
  let cY := aY.counit.app (SheafOfModules.unit Y.ringCatSheaf)
  let cX := aX.counit.app (SheafOfModules.unit X.ringCatSheaf)
  let e := SheafOfModules.sheafificationCompPullback (toRingCatSheafHom f)
  let k := SheafOfModules.pullbackObjUnitToUnit (toRingCatSheafHom f)
  have hcy : aY.homEquiv _ _ cY = 𝟙 _ :=
    (congrArg (aY.homEquiv _ _) (aY.homEquiv_symm_id _).symm).trans
      ((aY.homEquiv _ _).apply_symm_apply _)
  have hcx : aX.homEquiv _ _ cX = 𝟙 _ :=
    (congrArg (aX.homEquiv _ _) (aX.homEquiv_symm_id _).symm).trans
      ((aX.homEquiv _ _).apply_symm_apply _)
  have hk' : a.homEquiv _ _ k =
      SheafOfModules.unitToPushforwardObjUnit (toRingCatSheafHom f) :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  have hd : p.homEquiv _ _ d =
      PresheafOfModules.Pushforward.unitComparison
        (Opens.map f.hom.base) (commRingSheafPushforwardMap f).hom := by
    change p.homEquiv _ _ ((p.homEquiv _ _).symm _) = _
    exact Equiv.apply_symm_apply _ _
  have he : (aY.comp a).homEquiv _ _
      (e.hom.app (PresheafOfModules.unit Y.ringCatSheaf.obj) ≫ T.map d ≫ cX) =
      (p.comp aX).homEquiv _ _ (T.map d ≫ cX) := by
    change (aY.comp a).homEquiv _ _
      ((Adjunction.leftAdjointUniq (aY.comp a) (p.comp aX)).hom.app _ ≫ _) = _
    rw [Adjunction.homEquiv_naturality_right,
      Adjunction.homEquiv_leftAdjointUniq_hom_app, Adjunction.homEquiv_unit]
    ext U
    rfl
  have hk : (pullback f).map cY ≫ k =
      e.hom.app (PresheafOfModules.unit Y.ringCatSheaf.obj) ≫ T.map d ≫ cX := by
    apply ((aY.comp a).homEquiv (PresheafOfModules.unit Y.ringCatSheaf.obj)
      (SheafOfModules.unit X.ringCatSheaf)).injective
    rw (config := { transparency := .all }) [he]
    simp only [Adjunction.comp_homEquiv]
    change aY.homEquiv _ _ (a.homEquiv _ _ ((pullback f).map cY ≫ k)) =
      p.homEquiv _ _ (aX.homEquiv _ _ (T.map d ≫ cX))
    calc
      _ = aY.homEquiv _ _ (cY ≫ a.homEquiv _ _ k) :=
        congrArg (aY.homEquiv _ _) (a.homEquiv_naturality_left cY k)
      _ = aY.homEquiv _ _ cY ≫ RY.map (a.homEquiv _ _ k) :=
        aY.homEquiv_naturality_right cY _
      _ = RY.map (SheafOfModules.unitToPushforwardObjUnit (toRingCatSheafHom f)) := by
        rw (config := { transparency := .all }) [hcy, hk', Category.id_comp]
      _ = p.homEquiv _ _ d := by
        rw (config := { transparency := .all }) [hd]
        ext U : 1
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro r
        change (f.hom.c.app U) r =
          Functor.LaxMonoidal.ε (ModuleCat.restrictScalars (f.hom.c.app U).hom) r
        exact (ModuleCat.restrictScalars_η (f.hom.c.app U).hom r).symm
      _ = p.homEquiv _ _ (d ≫ aX.homEquiv _ _ cX) := by
        rw (config := { transparency := .all }) [hcx, Category.comp_id] <;> rfl
      _ = _ := congrArg (p.homEquiv _ _) (aX.homEquiv_naturality_left d cX).symm
  have hY : (RingedSpace.unitIsoTensorUnit Y).hom ≫ (Functor.Monoidal.εIso S).hom =
      inv cY := by
    change (inv cY ≫ (Functor.Monoidal.εIso S).inv) ≫
      (Functor.Monoidal.εIso S).hom = inv cY
    simp <;> rfl
  have hX : (Functor.Monoidal.εIso T).inv ≫ (RingedSpace.unitIsoTensorUnit X).inv = cX := by
    change (Functor.Monoidal.εIso T).inv ≫ (Functor.Monoidal.εIso T).hom ≫ cX = cX
    simp
  rw [pullbackUnitIso_hom_sheafification]
  dsimp only [SheafOfModules.Pullback.Construction.sheafUnitComparison]
  simp only [Category.assoc]
  rw [← (pullback f).map_comp_assoc, hY, hX]
  change (pullback f).map (inv cY) ≫
    e.hom.app (PresheafOfModules.unit Y.ringCatSheaf.obj) ≫ T.map d ≫ cX = k
  rw (config := { transparency := .all }) [← hk]
  simp only [← (pullback f).map_comp_assoc, IsIso.inv_hom_id]
  rw (config := { transparency := .all }) [CategoryTheory.Functor.map_id, Category.id_comp]

private theorem pullbackSections_map {M N : Y.Modules} (φ : M ⟶ N) (s : M.sections) :
    SheafOfModules.sectionsMap ((pullback f).map φ) (pullbackSections f s) =
      pullbackSections f (SheafOfModules.sectionsMap φ s) := by
  unfold pullbackSections
  rw (config := { transparency := .all }) [RingedSpace.sectionsMap_sectionFromTop]
  apply congrArg (RingedSpace.sectionFromTop ((pullback f).obj N))
  change ((pullback f).map φ).val.app (Opposite.op ⊤)
      (((pullbackPushforwardAdjunction f).unit.app M).val.app (Opposite.op ⊤)
        (s.1 (Opposite.op ⊤))) =
    ((pullbackPushforwardAdjunction f).unit.app N).val.app (Opposite.op ⊤)
      (φ.val.app (Opposite.op ⊤) (s.1 (Opposite.op ⊤)))
  exact (congrArg (fun k ↦ k.val.app (Opposite.op ⊤) (s.1 (Opposite.op ⊤)))
    ((pullbackPushforwardAdjunction f).unit.naturality φ)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The actual adjunction-unit pullback of a structure-module section is the structure-sheaf
map on its top-open value. This includes the degree-zero sections of tensor powers. -/
theorem pullback_structureModule_section (r : Y.ringCatSheaf.obj.obj (Opposite.op ⊤)) :
    SheafOfModules.sectionsMap
      (SheafOfModules.pullbackObjUnitToUnit (toRingCatSheafHom f))
      (pullbackSections f (RingedSpace.unitSectionFromTop Y r)) =
    RingedSpace.unitSectionFromTop X (f.hom.c.app (Opposite.op ⊤) r) := by
  unfold pullbackSections
  rw (config := { transparency := .all }) [RingedSpace.sectionsMap_sectionFromTop]
  unfold RingedSpace.unitSectionFromTop
  rw (config := { transparency := .all }) [RingedSpace.sectionFromTop_eval_top]
  apply congrArg (RingedSpace.sectionFromTop (SheafOfModules.unit X.ringCatSheaf))
  change (SheafOfModules.pullbackObjUnitToUnit (toRingCatSheafHom f)).val.app (Opposite.op ⊤)
    (((pullbackPushforwardAdjunction f).unit.app
      (SheafOfModules.unit Y.ringCatSheaf)).val.app (Opposite.op ⊤) r) =
    (f.hom.c.app (Opposite.op ⊤)) r
  have h := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    (toRingCatSheafHom f)
  rw (config := { transparency := .all }) [Adjunction.homEquiv_unit] at h
  exact congrArg (fun k ↦ k.val.app (Opposite.op ⊤) r) h

/-- The degree-zero pullback comparison sends a structure-sheaf value to its actual image
under the structure-sheaf map, with both tensor units canonically normalized. -/
theorem pullbackUnitIso_hom_unitSection (r : Y.ringCatSheaf.obj.obj (Opposite.op ⊤)) :
    SheafOfModules.sectionsMap (pullbackUnitIso f).hom
      (pullbackSections f (SheafOfModules.sectionsMap (RingedSpace.unitIsoTensorUnit Y).hom
        (RingedSpace.unitSectionFromTop Y r))) =
    SheafOfModules.sectionsMap (RingedSpace.unitIsoTensorUnit X).hom
      (RingedSpace.unitSectionFromTop X (f.hom.c.app (Opposite.op ⊤) r)) := by
  have h := pullback_structureModule_section f r
  rw [← pullbackUnitIso_hom_structure f, SheafOfModules.sectionsMap_comp,
    SheafOfModules.sectionsMap_comp, pullbackSections_map] at h
  have h' := congrArg
    (SheafOfModules.sectionsMap (RingedSpace.unitIsoTensorUnit X).hom) h
  rw [← SheafOfModules.sectionsMap_comp, Iso.inv_hom_id, SheafOfModules.sectionsMap_id] at h'
  exact h'

/-- Evaluate the degree-zero unit formula after restriction to any open. -/
theorem pullbackUnitIso_hom_unitSection_app
    (r : Y.ringCatSheaf.obj.obj (Opposite.op ⊤)) (W : Opens X.carrier) :
    (pullbackUnitIso f).hom.val.app (Opposite.op W)
      ((pullbackSections f
        (SheafOfModules.sectionsMap (RingedSpace.unitIsoTensorUnit Y).hom
          (RingedSpace.unitSectionFromTop Y r))).1 (Opposite.op W)) =
      (RingedSpace.unitIsoTensorUnit X).hom.val.app (Opposite.op W)
        ((RingedSpace.unitSectionFromTop X
          (f.hom.c.app (Opposite.op ⊤) r)).1 (Opposite.op W)) := by
  exact congrArg (fun z ↦ z.1 (Opposite.op W))
    (pullbackUnitIso_hom_unitSection f r)

/-- In particular, the canonical zero-degree unit section pulls back to the unit section. -/
theorem pullbackUnitIso_hom_unitSection_one :
    SheafOfModules.sectionsMap (pullbackUnitIso f).hom
      (pullbackSections f (SheafOfModules.sectionsMap (RingedSpace.unitIsoTensorUnit Y).hom
        (RingedSpace.unitSectionFromTop Y 1))) =
    SheafOfModules.sectionsMap (RingedSpace.unitIsoTensorUnit X).hom
      (RingedSpace.unitSectionFromTop X 1) := by
  simpa only [map_one] using pullbackUnitIso_hom_unitSection f 1

private theorem pullbackSections_eq_unitHomEquiv (M : Y.Modules) (s : M.sections) :
    pullbackSections f s =
      ((pullback f).obj M).unitHomEquiv
        ((asIso (SheafOfModules.pullbackObjUnitToUnit (toRingCatSheafHom f))).inv ≫
          (pullback f).map (M.unitHomEquiv.symm s)) := by
  let φ := toRingCatSheafHom f
  let adj := SheafOfModules.pullbackPushforwardAdjunction φ
  let e := asIso (SheafOfModules.pullbackObjUnitToUnit φ)
  let t := M.unitHomEquiv.symm s
  have hs : SheafOfModules.pushforwardSections φ (pullbackSections f s) =
      SheafOfModules.sectionsMap (adj.unit.app M) s := by
    apply (RingedSpace.sectionsEquivTop _).injective
    change (((pullback f).obj M).val.presheaf.map (𝟙 _)) _ = _
    simp
    rfl
  apply (SheafOfModules.bijective_pushforwardSections φ _).injective
  rw [hs, SheafOfModules.pushforwardSections_unitHomEquiv]
  change SheafOfModules.sectionsMap (adj.unit.app M) s =
    ((pushforward f).obj ((pullback f).obj M)).unitHomEquiv
      (SheafOfModules.unitToPushforwardObjUnit φ ≫
        (SheafOfModules.pushforward φ).map (e.inv ≫ (SheafOfModules.pullback φ).map t))
  have h : SheafOfModules.unitToPushforwardObjUnit φ ≫
      (SheafOfModules.pushforward φ).map (e.inv ≫ (SheafOfModules.pullback φ).map t) =
      t ≫ adj.unit.app M := by
    calc
      _ = adj.homEquiv _ _ (e.hom ≫ e.inv ≫ (SheafOfModules.pullback φ).map t) := by
        rw [Adjunction.homEquiv_naturality_right]
        change _ = (SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv _ _
          (SheafOfModules.pullbackObjUnitToUnit φ) ≫ _
        rw [SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit]
      _ = t ≫ adj.unit.app M := by
        simp only [Iso.hom_inv_id_assoc]
        rw [Adjunction.homEquiv_unit, ← adj.unit_naturality]
  rw [h, SheafOfModules.unitHomEquiv_comp_apply, Equiv.apply_symm_apply]

/-- The unit morphism classifying the actual pulled-back section, expressed through the
prescribed monoidal core. -/
theorem pullbackSections_unitMorphism (M : Y.Modules) (s : M.sections) :
    ((pullback f).obj M).unitHomEquiv.symm (pullbackSections f s) =
      (RingedSpace.unitIsoTensorUnit X).hom ≫ (pullbackUnitIso f).inv ≫
        (pullback f).map
          ((RingedSpace.unitIsoTensorUnit Y).inv ≫ M.unitHomEquiv.symm s) := by
  have hk :
      (asIso (SheafOfModules.pullbackObjUnitToUnit (toRingCatSheafHom f))).inv =
        (RingedSpace.unitIsoTensorUnit X).hom ≫ (pullbackUnitIso f).inv ≫
          (pullback f).map (RingedSpace.unitIsoTensorUnit Y).inv := by
    let e := asIso (SheafOfModules.pullbackObjUnitToUnit (toRingCatSheafHom f))
    apply (cancel_epi e.hom).mp
    change e.hom ≫ e.inv = _
    rw [e.hom_inv_id]
    change 𝟙 _ = SheafOfModules.pullbackObjUnitToUnit (toRingCatSheafHom f) ≫ _
    rw (config := { transparency := .all }) [← pullbackUnitIso_hom_structure f]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
      ← (pullback f).map_comp, Iso.hom_inv_id]
    exact ((pullback f).map_id _).symm
  rw [pullbackSections_eq_unitHomEquiv, Equiv.symm_apply_apply, hk]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]

private theorem tensorSection_unitMorphism
    {Z : RingedSpace.{u}} {M N : Z.Modules} (s : M.sections) (t : N.sections) :
    (M ⊗ N).unitHomEquiv.symm (RingedSpace.tensorSection s t) =
      (RingedSpace.unitIsoTensorUnit Z).hom ≫ (λ_ (𝟙_ Z.Modules)).inv ≫
        (((RingedSpace.unitIsoTensorUnit Z).inv ≫ M.unitHomEquiv.symm s) ⊗ₘ
          ((RingedSpace.unitIsoTensorUnit Z).inv ≫ N.unitHomEquiv.symm t)) := by
  simpa only [RingedSpace.topSectionMorphism_sectionsEquivTop] using
    (RingedSpace.topSectionMorphism_tensorSection s t)

private theorem monoidal_unit_pairing
    {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal]
    {M N : C} (s : 𝟙_ C ⟶ M) (t : 𝟙_ C ⟶ N) :
    (λ_ (𝟙_ D)).inv ≫
      ((Functor.LaxMonoidal.ε F ≫ F.map s) ⊗ₘ
        (Functor.LaxMonoidal.ε F ≫ F.map t)) ≫ Functor.LaxMonoidal.μ F M N =
      Functor.LaxMonoidal.ε F ≫ F.map ((λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ t)) := by
  rw [← tensorHom_comp_tensorHom]
  simp only [Category.assoc, Functor.LaxMonoidal.μ_natural]
  rw [leftUnitor_inv_comp_tensorHom_assoc, Functor.LaxMonoidal.left_unitality_inv_assoc,
    ← F.map_comp]

/-- The inverse canonical tensor comparison sends the tensor of the two pulled-back sections
to the pullback of their tensor. -/
@[stacks 01CD "pullback tensor comparison on pure global sections"]
theorem pullbackTensorIso_inv_tensorSection
    (M N : Y.Modules) (s : M.sections) (t : N.sections) :
    SheafOfModules.sectionsMap (pullbackTensorIso f M N).inv
        (RingedSpace.tensorSection
          (pullbackSections f s) (pullbackSections f t)) =
      pullbackSections f (RingedSpace.tensorSection s t) := by
  letI : (pullback f).Monoidal := pullbackMonoidal f
  letI : (pullback f).LaxMonoidal := (pullbackMonoidal f).toLaxMonoidal
  apply ((pullback f).obj (M ⊗ N)).unitHomEquiv.symm.injective
  rw [← SheafOfModules.unitHomEquiv_symm_comp, tensorSection_unitMorphism,
    pullbackSections_unitMorphism, pullbackSections_unitMorphism,
    pullbackSections_unitMorphism, tensorSection_unitMorphism]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hε : @Functor.LaxMonoidal.ε _ _ _ _ _ _ (pullback f)
      (pullbackMonoidal f).toLaxMonoidal = (pullbackUnitIso f).inv := by
    rfl
  have hμ : @Functor.LaxMonoidal.μ _ _ _ _ _ _ (pullback f)
      (pullbackMonoidal f).toLaxMonoidal M N = (pullbackTensorIso f M N).inv := by
    rfl
  have h := @monoidal_unit_pairing Y.Modules X.Modules _ _ _ _ (pullback f)
    (pullbackMonoidal f).toLaxMonoidal M N
    ((RingedSpace.unitIsoTensorUnit Y).inv ≫ M.unitHomEquiv.symm s)
    ((RingedSpace.unitIsoTensorUnit Y).inv ≫ N.unitHomEquiv.symm t)
  rw (config := { transparency := .all }) [hε, hμ] at h
  simpa only [Category.assoc] using
    congrArg (fun k ↦ (RingedSpace.unitIsoTensorUnit X).hom ≫ k)
      h

/-- The tensor of the actual pulled-back sections is evaluated pointwise. -/
@[simp, stacks 01CD "restriction of pulled-back pure tensor sections"]
theorem pullbackTensorSection_apply
    (M N : Y.Modules) (s : M.sections) (t : N.sections)
    (W : Opens X.carrier) :
    (RingedSpace.tensorSection
      (pullbackSections f s) (pullbackSections f t)).1 (Opposite.op W) =
      SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op W)
        ((pullbackSections f s).1 (Opposite.op W))
        ((pullbackSections f t).1 (Opposite.op W)) := by
  rfl

/-- The pure-tensor pullback formula evaluated on any open of the source. -/
theorem pullbackTensorIso_inv_tensorSection_app
    (M N : Y.Modules) (s : M.sections) (t : N.sections) (W : Opens X.carrier) :
    (pullbackTensorIso f M N).inv.val.app (Opposite.op W)
        (SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op W)
          ((pullbackSections f s).1 (Opposite.op W))
          ((pullbackSections f t).1 (Opposite.op W))) =
      (pullbackSections f (RingedSpace.tensorSection s t)).1 (Opposite.op W) := by
  exact congrArg (fun z ↦ z.1 (Opposite.op W))
    (pullbackTensorIso_inv_tensorSection f M N s t)

/-- A pulled-back bilinear operation computes on the two actual pulled-back sections. -/
theorem pullbackTensorIso_inv_comp_map_tensorSection
    {M N P : Y.Modules} (φ : M ⊗ N ⟶ P) (s : M.sections) (t : N.sections) :
    SheafOfModules.sectionsMap ((pullbackTensorIso f M N).inv ≫ (pullback f).map φ)
        (RingedSpace.tensorSection (pullbackSections f s) (pullbackSections f t)) =
      pullbackSections f (SheafOfModules.sectionsMap φ (RingedSpace.tensorSection s t)) := by
  rw [SheafOfModules.sectionsMap_comp, pullbackTensorIso_inv_tensorSection,
    pullbackSections_map]

/-- The pulled-back operation on pure tensors, after restriction to any open. -/
theorem pullbackTensorIso_inv_comp_map_tensorSection_app
    {M N P : Y.Modules} (φ : M ⊗ N ⟶ P) (s : M.sections) (t : N.sections)
    (W : Opens X.carrier) :
    ((pullbackTensorIso f M N).inv ≫ (pullback f).map φ).val.app (Opposite.op W)
        (SheafOfModules.RingedSite.tensorSection X.sheaf (Opposite.op W)
          ((pullbackSections f s).1 (Opposite.op W))
          ((pullbackSections f t).1 (Opposite.op W))) =
      (pullbackSections f
        (SheafOfModules.sectionsMap φ (RingedSpace.tensorSection s t))).1 (Opposite.op W) := by
  exact congrArg (fun z ↦ z.1 (Opposite.op W))
    (pullbackTensorIso_inv_comp_map_tensorSection f φ s t)

end Sections

end Compatibility

end AlgebraicGeometry.RingedSpace.Hom
