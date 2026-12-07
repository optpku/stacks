module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- On native sections, restricting the structure module transports coefficients
by the specified open-immersion ring isomorphism. -/
theorem restrictUnitIso_hom_app_apply {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsOpenImmersion f] (U : X.Opens)
    (r : Γ(Y, f ''ᵁ U)) :
    ((restrictUnitIso f).hom.app U) r = (f.appIso U).hom r := by
  rfl

/-- The inverse native unit comparison uses the inverse coefficient transport. -/
theorem restrictUnitIso_inv_app_apply {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsOpenImmersion f] (U : X.Opens) (r : Γ(X, U)) :
    ((restrictUnitIso f).inv.app U) r = (f.appIso U).inv r := by
  rfl

/-- Scalar multiplication on native restricted sections uses `f.appIso`, including
for a source coefficient which is not presented as a global section. -/
theorem restrictAppIso_hom_smul_apply {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsOpenImmersion f] (M : Y.Modules) (U : X.Opens)
    (r : Γ(X, U)) (s : Γ(M.restrict f, U)) :
    (restrictAppIso f M U).hom (r • s) =
      (f.appIso U).inv r • (restrictAppIso f M U).hom s := by
  rfl

/-- Restriction of module sheaves along an open immersion is additive. -/
instance restrictFunctor_additive {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    (restrictFunctor f).Additive :=
  Functor.additive_of_iso (restrictFunctorIsoPullback f).symm

/-- The canonical restriction comparison identifies the two adjunction units. -/
@[reassoc]
theorem restrictFunctorIsoPullback_unit_app {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsOpenImmersion f] (M : Y.Modules) :
    (restrictAdjunction f).unit.app M ≫
      (pushforward f).map ((restrictFunctorIsoPullback f).hom.app M) =
        (pullbackPushforwardAdjunction f).unit.app M := by
  exact Adjunction.unit_leftAdjointUniq_hom_app
    (restrictAdjunction f) (pullbackPushforwardAdjunction f) M

set_option backward.isDefEq.respectTransparency false in
/-- The inverse comparison returns the pullback unit to the restriction unit. -/
@[reassoc]
theorem restrictFunctorIsoPullback_inv_unit_app {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsOpenImmersion f] (M : Y.Modules) :
    (pullbackPushforwardAdjunction f).unit.app M ≫
      (pushforward f).map ((restrictFunctorIsoPullback f).inv.app M) =
        (restrictAdjunction f).unit.app M := by
  rw [← restrictFunctorIsoPullback_unit_app f M, Category.assoc,
    ← Functor.map_comp, Iso.hom_inv_id_app, (pushforward f).map_id]
  rfl

/-- Restriction and pullback comparisons respect equality of open immersions. -/
theorem restrictFunctorIsoPullback_congr {X Y : Scheme.{u}}
    (f g : X ⟶ Y) [IsOpenImmersion f] [IsOpenImmersion g] (e : f = g) :
    (restrictFunctorCongr e).hom ≫ (restrictFunctorIsoPullback g).hom =
      (restrictFunctorIsoPullback f).hom ≫ (pullbackCongr e).hom := by
  subst g
  have h : (restrictFunctorCongr (rfl : f = f)).hom = 𝟙 _ := by
    ext M U x
    simp [restrictFunctorCongr_hom_app_app]
    rfl
  simpa only [pullbackCongr, eqToIso_refl, Iso.refl_hom, Category.comp_id,
    h, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The pullback-composition comparison identifies the composite and direct units. -/
theorem pullbackComp_unit_app {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : Z.Modules) :
    (pullbackPushforwardAdjunction g).unit.app M ≫
      (pushforward g).map ((pullbackPushforwardAdjunction f).unit.app ((pullback g).obj M)) ≫
      (pushforwardComp f g).hom.app ((pullback f).obj ((pullback g).obj M)) ≫
      (pushforward (f ≫ g)).map ((pullbackComp f g).hom.app M) =
      (pullbackPushforwardAdjunction (f ≫ g)).unit.app M := by
  have h := unit_conjugateEquiv
    ((pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f))
    (pullbackPushforwardAdjunction (f ≫ g)) (pullbackComp f g).inv M
  rw [conjugateEquiv_pullbackComp_inv, Adjunction.comp_unit_app] at h
  have h' := congrArg (fun k ↦ k ≫
    (pushforward (f ≫ g)).map ((pullbackComp f g).hom.app M)) h
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app] at h'
  erw [(pushforward (f ≫ g)).map_id, Category.comp_id] at h'
  exact h'


set_option backward.isDefEq.respectTransparency false in
/-- Restriction along a composite identifies the composite and direct units. -/
theorem restrictFunctorComp_unit_app {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsOpenImmersion f] [IsOpenImmersion g]
    (M : Z.Modules) :
    (restrictAdjunction g).unit.app M ≫
      (pushforward g).map ((restrictAdjunction f).unit.app ((restrictFunctor g).obj M)) ≫
      (pushforwardComp f g).hom.app ((restrictFunctor f).obj ((restrictFunctor g).obj M)) ≫
      (pushforward (f ≫ g)).map ((restrictFunctorComp f g).inv.app M) =
      (restrictAdjunction (f ≫ g)).unit.app M := by
  ext U x
  simp only [Hom.comp_app, pushforward_map_app, pushforwardComp_hom_app_app,
    restrictAdjunction_unit_app_app, restrictFunctorComp_inv_app_app]
  change (M.presheaf.map _ ≫ M.presheaf.map _ ≫ M.presheaf.map _) x =
    (M.presheaf.map _) x
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction/pullback comparison commutes with composition of open immersions. -/
theorem restrictFunctorComp_pullback {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsOpenImmersion f] [IsOpenImmersion g]
    (M : Z.Modules) :
    (pullbackComp f g).hom.app M ≫ (restrictFunctorIsoPullback (f ≫ g)).inv.app M =
      (pullback f).map ((restrictFunctorIsoPullback g).inv.app M) ≫
        (restrictFunctorIsoPullback f).inv.app ((restrictFunctor g).obj M) ≫
          (restrictFunctorComp f g).inv.app M := by
  apply (((pullbackPushforwardAdjunction g).comp
    (pullbackPushforwardAdjunction f)).homEquiv _ _).injective
  apply (cancel_mono ((pushforwardComp f g).hom.app
    ((restrictFunctor (f ≫ g)).obj M))).mp
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  have hl : ((pullbackPushforwardAdjunction g).comp
      (pullbackPushforwardAdjunction f)).unit.app M ≫
      (pushforward f ⋙ pushforward g).map
        ((pullbackComp f g).hom.app M ≫ (restrictFunctorIsoPullback (f ≫ g)).inv.app M) ≫
      (pushforwardComp f g).hom.app ((restrictFunctor (f ≫ g)).obj M) =
      (restrictAdjunction (f ≫ g)).unit.app M := by
    change ((pullbackPushforwardAdjunction g).comp
      (pullbackPushforwardAdjunction f)).unit.app M ≫
      (pushforward f ⋙ pushforward g).map ((pullbackComp f g).hom.app M) ≫
      ((pushforward f ⋙ pushforward g).map ((restrictFunctorIsoPullback (f ≫ g)).inv.app M) ≫
        (pushforwardComp f g).hom.app ((restrictFunctor (f ≫ g)).obj M)) = _
    erw [(pushforwardComp f g).hom.naturality
      ((restrictFunctorIsoPullback (f ≫ g)).inv.app M)]
    change (((pullbackPushforwardAdjunction g).comp
      (pullbackPushforwardAdjunction f)).unit.app M ≫
      ((pushforward f ⋙ pushforward g).map ((pullbackComp f g).hom.app M) ≫
        (pushforwardComp f g).hom.app ((pullback (f ≫ g)).obj M))) ≫
      (pushforward (f ≫ g)).map ((restrictFunctorIsoPullback (f ≫ g)).inv.app M) = _
    erw [(pushforwardComp f g).hom.naturality ((pullbackComp f g).hom.app M)]
    change ((pullbackPushforwardAdjunction g).unit.app M ≫
      (pushforward g).map ((pullbackPushforwardAdjunction f).unit.app ((pullback g).obj M)) ≫
      (pushforwardComp f g).hom.app ((pullback f).obj ((pullback g).obj M)) ≫
      (pushforward (f ≫ g)).map ((pullbackComp f g).hom.app M)) ≫
      (pushforward (f ≫ g)).map ((restrictFunctorIsoPullback (f ≫ g)).inv.app M) = _
    rw [pullbackComp_unit_app, restrictFunctorIsoPullback_inv_unit_app]
  rw [Category.assoc, hl]
  symm
  change ((pullbackPushforwardAdjunction g).unit.app M ≫
    (pushforward g).map
      ((pullbackPushforwardAdjunction f).unit.app ((pullback g).obj M) ≫
        (pushforward f).map ((pullback f).map ((restrictFunctorIsoPullback g).inv.app M)) ≫
        (pushforward f).map ((restrictFunctorIsoPullback f).inv.app ((restrictFunctor g).obj M)) ≫
        (pushforward f).map ((restrictFunctorComp f g).inv.app M))) ≫
    (pushforwardComp f g).hom.app ((restrictFunctor (f ≫ g)).obj M) = _
  erw [← (pullbackPushforwardAdjunction f).unit.naturality_assoc
    ((restrictFunctorIsoPullback g).inv.app M)]
  simp only [Functor.id_map]
  change ((pullbackPushforwardAdjunction g).unit.app M ≫
      (pushforward g).map ((restrictFunctorIsoPullback g).inv.app M)) ≫
    (pushforward g).map
      (((pullbackPushforwardAdjunction f).unit.app ((restrictFunctor g).obj M) ≫
        (pushforward f).map ((restrictFunctorIsoPullback f).inv.app ((restrictFunctor g).obj M))) ≫
        (pushforward f).map ((restrictFunctorComp f g).inv.app M)) ≫
      (pushforwardComp f g).hom.app ((restrictFunctor (f ≫ g)).obj M) = _
  erw [restrictFunctorIsoPullback_inv_unit_app g M,
    restrictFunctorIsoPullback_inv_unit_app f ((restrictFunctor g).obj M)]
  change ((restrictAdjunction g).unit.app M ≫
      (pushforward g).map ((restrictAdjunction f).unit.app ((restrictFunctor g).obj M))) ≫
    ((pushforward f ⋙ pushforward g).map ((restrictFunctorComp f g).inv.app M) ≫
      (pushforwardComp f g).hom.app ((restrictFunctor (f ≫ g)).obj M)) = _
  erw [(pushforwardComp f g).hom.naturality ((restrictFunctorComp f g).inv.app M)]
  exact restrictFunctorComp_unit_app f g M

set_option backward.isDefEq.respectTransparency false in
/-- The inverse restriction/pullback comparison commutes with equality of open immersions. -/
theorem restrictFunctorIsoPullback_inv_congr {X Y : Scheme.{u}}
    (f g : X ⟶ Y) [IsOpenImmersion f] [IsOpenImmersion g] (e : f = g) :
    (pullbackCongr e).hom ≫ (restrictFunctorIsoPullback g).inv =
      (restrictFunctorIsoPullback f).inv ≫ (restrictFunctorCongr e).hom := by
  apply (cancel_epi (restrictFunctorIsoPullback f).hom).mp
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [← restrictFunctorIsoPullback_congr f g e, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Returning pullback sections to the image open commutes with refinement of open charts. -/
theorem restrictFunctorIsoPullback_top_naturality {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion h]
    (e : f ≫ g = h) (hle : h ''ᵁ ⊤ ≤ g ''ᵁ ⊤) (M : Z.Modules)
    (s : Γ((pullback g).obj M, ⊤)) :
    (((restrictFunctorIsoPullback h).inv.app M).app ⊤)
      ((((pullbackCongr e).hom.app M).app ⊤)
        ((((pullbackComp f g).hom.app M).app ⊤)
          ((((pullbackPushforwardAdjunction f).unit.app ((pullback g).obj M)).app ⊤) s))) =
      M.presheaf.map (homOfLE hle).op
        ((((restrictFunctorIsoPullback g).inv.app M).app ⊤) s) := by
  have he := congrArg (fun t ↦ t.app M)
    (restrictFunctorIsoPullback_inv_congr (f ≫ g) h e)
  simp only [NatTrans.comp_app] at he
  have hc : (pullbackComp f g).hom.app M ≫ (pullbackCongr e).hom.app M ≫
      (restrictFunctorIsoPullback h).inv.app M =
    (pullback f).map ((restrictFunctorIsoPullback g).inv.app M) ≫
      (restrictFunctorIsoPullback f).inv.app ((restrictFunctor g).obj M) ≫
      (restrictFunctorComp f g).inv.app M ≫ (restrictFunctorCongr e).hom.app M := by
    rw [he, ← Category.assoc, restrictFunctorComp_pullback]
    simp only [Category.assoc]
  have hn := congrArg (fun k ↦ (k.app ⊤).hom s)
    ((pullbackPushforwardAdjunction f).unit.naturality
      ((restrictFunctorIsoPullback g).inv.app M))
  have hu := congrArg (fun k ↦ (k.app ⊤).hom
      ((((restrictFunctorIsoPullback g).inv.app M).app ⊤) s))
    (restrictFunctorIsoPullback_inv_unit_app f ((restrictFunctor g).obj M))
  have hc' := congrArg (fun k ↦ (k.app ⊤).hom
    ((((pullbackPushforwardAdjunction f).unit.app ((pullback g).obj M)).app ⊤) s)) hc
  simp only [Hom.comp_app, CategoryTheory.comp_apply] at hc' hn hu
  simp only [Functor.id_map, Functor.comp_map, pushforward_map_app,
    Scheme.Hom.preimage_top] at hn hu
  erw [← hn, hu] at hc'
  rw [hc']
  simp only [restrictFunctorComp_inv_app_app, restrictFunctorCongr_hom_app_app,
    restrictAdjunction_unit_app_app]
  change (M.presheaf.map _ ≫ M.presheaf.map _ ≫ M.presheaf.map _) _ =
    M.presheaf.map (homOfLE hle).op _
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl


set_option backward.isDefEq.respectTransparency false in
/-- Equality of open immersions transports the inverse comparison by the image-open equality. -/
theorem restrictFunctorIsoPullback_inv_congr_apply {X Y : Scheme.{u}}
    (f g : X ⟶ Y) [IsOpenImmersion f] [IsOpenImmersion g] (e : f = g)
    (M : Y.Modules) (U : X.Opens) (hImage : f ''ᵁ U = g ''ᵁ U)
    (s : Γ((pullback f).obj M, U)) :
    (((restrictFunctorIsoPullback g).inv.app M).app U)
      ((((pullbackCongr e).hom.app M).app U) s) =
      M.presheaf.map (eqToHom hImage.symm).op
        ((((restrictFunctorIsoPullback f).inv.app M).app U) s) := by
  subst g
  have he : (eqToHom hImage.symm).op = 𝟙 (Opposite.op (f ''ᵁ U)) := Subsingleton.elim _ _
  erw [he, M.presheaf.map_id]; rfl

/-- Pulling back a restriction over a composite open immersion is restriction along
that composite. The equality fixes the map to the ambient scheme; no isomorphism is
supplied by the caller. -/
noncomputable def overPullbackIso {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion h]
    (e : f ≫ g = h) (M : Z.Modules) :
    (pullback f).obj ((restrictFunctor g).obj M) ≅ (restrictFunctor h).obj M :=
  (restrictFunctorIsoPullback f).symm.app ((restrictFunctor g).obj M) ≪≫
    (restrictFunctorComp f g).symm.app M ≪≫ (restrictFunctorCongr e).app M

set_option backward.isDefEq.respectTransparency false in
/-- The restriction construction of `overPullbackIso` equals its pullback-composition
construction, including transport along the specified equality of ambient maps. -/
theorem overPullbackIso_hom_pullbackComp {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion h]
    (e : f ≫ g = h) (M : Z.Modules) :
    (pullback f).map ((restrictFunctorIsoPullback g).hom.app M) ≫
      (pullbackComp f g).hom.app M ≫ (pullbackCongr e).hom.app M ≫
      (restrictFunctorIsoPullback h).inv.app M =
        (overPullbackIso f g h e M).hom := by
  have he := congrArg (fun t ↦ t.app M)
    (restrictFunctorIsoPullback_inv_congr (f ≫ g) h e)
  simp only [NatTrans.comp_app] at he
  rw [he, ← Category.assoc ((pullbackComp f g).hom.app M)
    ((restrictFunctorIsoPullback (f ≫ g)).inv.app M)
    ((restrictFunctorCongr e).hom.app M), restrictFunctorComp_pullback]
  change _ = (restrictFunctorIsoPullback f).inv.app ((restrictFunctor g).obj M) ≫
    (restrictFunctorComp f g).inv.app M ≫ (restrictFunctorCongr e).hom.app M
  simp only [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
  erw [(pullback f).map_id, Category.id_comp]

/-- The comparison is natural in the ambient module. -/
@[reassoc]
theorem overPullbackIso_naturality {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion h]
    (e : f ≫ g = h) {M N : Z.Modules} (a : M ⟶ N) :
    (pullback f).map ((restrictFunctor g).map a) ≫
      (overPullbackIso f g h e N).hom =
    (overPullbackIso f g h e M).hom ≫ (restrictFunctor h).map a := by
  exact ((Functor.isoWhiskerLeft (restrictFunctor g) (restrictFunctorIsoPullback f).symm ≪≫
    (restrictFunctorComp f g).symm ≪≫ restrictFunctorCongr e).hom.naturality a)

set_option backward.isDefEq.respectTransparency false in
/-- The adjunct of a map on a composite pullback is computed by the composite adjunction. -/
theorem pullbackComp_homEquiv {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : Z.Modules) (N : X.Modules)
    (a : (pullback f).obj ((pullback g).obj M) ⟶ N) :
    (pullbackPushforwardAdjunction (f ≫ g)).homEquiv _ _
        ((pullbackComp f g).inv.app M ≫ a) =
      (pullbackPushforwardAdjunction g).homEquiv _ _
        ((pullbackPushforwardAdjunction f).homEquiv _ _ a) ≫
          (pushforwardComp f g).hom.app N := by
  have hu := unit_conjugateEquiv
    ((pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f))
    (pullbackPushforwardAdjunction (f ≫ g)) (pullbackComp f g).inv M
  rw [conjugateEquiv_pullbackComp_inv] at hu
  have hc : ((pullbackPushforwardAdjunction g).comp
      (pullbackPushforwardAdjunction f)).homEquiv M N a =
      (pullbackPushforwardAdjunction g).homEquiv _ _
        ((pullbackPushforwardAdjunction f).homEquiv _ _ a) := by
    rw [Adjunction.comp_homEquiv]
    rfl
  rw [← hc]
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    Functor.map_comp, ← Category.assoc, ← hu, Category.assoc]
  erw [← (pushforwardComp f g).hom.naturality a]
  exact (Category.assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The adjunct of target transport uses the actual restriction unit. -/
theorem overPullbackIso_homEquiv {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion h]
    (e : f ≫ g = h) (M : Z.Modules) :
    (pullbackPushforwardAdjunction f).homEquiv _ _ (overPullbackIso f g h e M).hom =
      (restrictAdjunction f).unit.app ((restrictFunctor g).obj M) ≫
        (pushforward f).map ((restrictFunctorComp f g).inv.app M ≫
          (restrictFunctorCongr e).hom.app M) := by
  rw [Adjunction.homEquiv_unit]
  change (pullbackPushforwardAdjunction f).unit.app _ ≫
    (pushforward f).map ((restrictFunctorIsoPullback f).inv.app _ ≫ _) = _
  rw [Functor.map_comp, ← Category.assoc, restrictFunctorIsoPullback_inv_unit_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- On sections, restricting a pullback morphism and taking its adjunct is the
ordinary restriction of its adjunct. This includes both canonical comparison paths. -/
theorem pullbackHom_restrict_adjunct {X Y Z B : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ B) (h : Y ⟶ Z) (k : X ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion h] [IsOpenImmersion k]
    (e : f ≫ h = k) (M : B.Modules) (N : Z.Modules)
    (a : (pullback g).obj M ⟶ (restrictFunctor h).obj N)
    (U : B.Opens)
    (hle : k ''ᵁ ((f ≫ g) ⁻¹ᵁ U) ≤ h ''ᵁ (g ⁻¹ᵁ U)) :
    ((pullbackPushforwardAdjunction (f ≫ g)).homEquiv _ _
      ((pullbackComp f g).inv.app M ≫ (pullback f).map a ≫
        (overPullbackIso f h k e N).hom)).app U =
      ((pullbackPushforwardAdjunction g).homEquiv _ _ a).app U ≫
        N.presheaf.map (homOfLE hle).op := by
  rw [pullbackComp_homEquiv, Adjunction.homEquiv_naturality_left,
    overPullbackIso_homEquiv, Adjunction.homEquiv_naturality_right]
  simp only [Hom.comp_app, pushforward_map_app, pushforwardComp_hom_app_app,
    restrictAdjunction_unit_app_app, restrictFunctorComp_inv_app_app,
    restrictFunctorCongr_hom_app_app]
  ext x
  change (N.presheaf.map _ ≫ N.presheaf.map _ ≫ N.presheaf.map _) _ =
    N.presheaf.map (homOfLE hle).op _
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- Equality of scheme maps transports adjuncts by the equality of inverse-image opens. -/
theorem pullbackCongr_homEquiv_app {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (e : f = g) (M : Y.Modules) (N : X.Modules)
    (a : (pullback g).obj M ⟶ N) (U : Y.Opens) :
    ((pullbackPushforwardAdjunction f).homEquiv _ _
      ((pullbackCongr e).hom.app M ≫ a)).app U =
      ((pullbackPushforwardAdjunction g).homEquiv _ _ a).app U ≫
        N.presheaf.map (eqToHom (show f ⁻¹ᵁ U = g ⁻¹ᵁ U by rw [e])).op := by
  subst g
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    eqToHom_refl, op_id]
  erw [Category.id_comp, N.presheaf.map_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of adjuncts along a common source refinement, allowing its specified local map. -/
theorem pullbackHom_restrict_adjunct_of_eq {X Y Z B : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ B) (g' : X ⟶ B) (h : Y ⟶ Z) (k : X ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion h] [IsOpenImmersion k]
    (eg : g' = f ≫ g) (e : f ≫ h = k) (M : B.Modules) (N : Z.Modules)
    (a : (pullback g).obj M ⟶ (restrictFunctor h).obj N)
    (b : (pullback g').obj M ⟶ (restrictFunctor k).obj N)
    (hb : (pullbackCongr eg).hom.app M ≫ (pullbackComp f g).inv.app M ≫
      (pullback f).map a ≫ (overPullbackIso f h k e N).hom = b)
    (U : B.Opens) (hle : k ''ᵁ (g' ⁻¹ᵁ U) ≤ h ''ᵁ (g ⁻¹ᵁ U)) :
    ((pullbackPushforwardAdjunction g').homEquiv _ _ b).app U =
      ((pullbackPushforwardAdjunction g).homEquiv _ _ a).app U ≫
        N.presheaf.map (homOfLE hle).op := by
  subst g'
  have heq : (pullbackComp f g).inv.app M ≫ (pullback f).map a ≫
      (overPullbackIso f h k e N).hom = b := by
    simpa [pullbackCongr] using hb
  rw [← heq]
  exact pullbackHom_restrict_adjunct f g h k e M N a U hle

set_option backward.isDefEq.respectTransparency false in
/-- Restrict a morphism on a global pullback: its adjunct is ordinary restriction of sections. -/
theorem pullbackComp_restrict_adjunct_app {X Y Z : Scheme.{u}}
    (j : X ⟶ Y) [IsOpenImmersion j] (f : Y ⟶ Z)
    (M : Z.Modules) (N : Y.Modules) (a : (pullback f).obj M ⟶ N) (U : Z.Opens) :
    ((pullbackPushforwardAdjunction (j ≫ f)).homEquiv _ _
      ((pullbackComp j f).inv.app M ≫ (pullback j).map a ≫
        (restrictFunctorIsoPullback j).inv.app N)).app U =
    ((pullbackPushforwardAdjunction f).homEquiv _ _ a).app U ≫
      N.presheaf.map (homOfLE (j.image_preimage_le (f ⁻¹ᵁ U))).op := by
  rw [pullbackComp_homEquiv, Adjunction.homEquiv_naturality_left]
  have hj : (pullbackPushforwardAdjunction j).homEquiv _ _
      ((restrictFunctorIsoPullback j).inv.app N) = (restrictAdjunction j).unit.app N := by
    rw [Adjunction.homEquiv_unit, restrictFunctorIsoPullback_inv_unit_app]
  rw [hj, Adjunction.homEquiv_naturality_right]
  simp only [Hom.comp_app, pushforward_map_app, pushforwardComp_hom_app_app,
    restrictAdjunction_unit_app_app]
  erw [Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The scalar on a chart is the restriction of the scalar along the global map.
The chart map equality is eliminated together with its dependent inverse-image open. -/
theorem openImmersion_appIso_inv_comp {X Y Z : Scheme.{u}}
    (j : X ⟶ Y) [IsOpenImmersion j] (f : Y ⟶ Z) (m : X ⟶ Z) (e : j ≫ f = m)
    (U : Z.Opens) (hle : j ''ᵁ (m ⁻¹ᵁ U) ≤ f ⁻¹ᵁ U) (r : Γ(Z, U)) :
    (j.appIso (m ⁻¹ᵁ U)).inv (m.app U r) =
      Y.presheaf.map (homOfLE hle).op (f.app U r) := by
  subst m
  convert congrArg (fun a ↦ a (f.app U r)) (j.app_appIso_inv (f ⁻¹ᵁ U)) using 1 <;> rfl

/-- Equal open immersions have the same image open, including their immersion certificates. -/
theorem openImmersion_image_congr {X Y : Scheme.{u}}
    (f g : X ⟶ Y) [IsOpenImmersion f] [IsOpenImmersion g]
    (e : f = g) (U : X.Opens) : f ''ᵁ U = g ''ᵁ U := by
  subst g
  rfl

namespace OpenHomGluing

set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits Opposite

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (𝒰 : X.OpenCover)
    (M : Y.Modules) (N : X.Modules)
    (m : ∀ i, 𝒰.X i ⟶ Y) (hm : ∀ i, 𝒰.f i ≫ f = m i)
    (t : ∀ i, M ⟶ (pushforward (m i)).obj (N.restrict (𝒰.f i)))

/-- Image opens on which the prescribed local adjunct is evaluated. -/
noncomputable def localOpen (U : Y.Opens) (i : 𝒰.I₀) : X.Opens :=
  (𝒰.f i) ''ᵁ (m i ⁻¹ᵁ U)

/-- The actual local adjunct, viewed as an additive section map into the fixed target. -/
noncomputable def localApp (U : Y.Opens) (i : 𝒰.I₀) :
    M.presheaf.obj (op U) ⟶ N.presheaf.obj (op (localOpen 𝒰 m U i)) :=
  (t i).app U

include hm in
/-- The local image opens cover the inverse image of the source open. -/
theorem localOpen_iSup (U : Y.Opens) : ⨆ i, localOpen 𝒰 m U i = f ⁻¹ᵁ U := by
  simp only [localOpen, ← hm, Scheme.Hom.comp_preimage]
  apply le_antisymm
  · exact iSup_le fun i ↦ (𝒰.f i).image_preimage_le _
  · intro x hx
    obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
    exact (le_iSup (fun i ↦ (𝒰.f i) ''ᵁ ((𝒰.f i) ⁻¹ᵁ (f ⁻¹ᵁ U))) i)
      ⟨y, hx, rfl⟩

include hm in
/-- Each local image open lies in the inverse image of the source open. -/
theorem localOpen_le (U : Y.Opens) (i : 𝒰.I₀) :
    localOpen 𝒰 m U i ≤ f ⁻¹ᵁ U := by
  rw [← localOpen_iSup f 𝒰 m hm U]
  exact le_iSup _ i

/-- Compatibility is an equality of actual local section maps on their full intersections. -/
def Compatible : Prop := ∀ (U : Y.Opens) (i j : 𝒰.I₀),
  localApp 𝒰 M N m t U i ≫ N.presheaf.map (homOfLE
    (show localOpen 𝒰 m U i ⊓ localOpen 𝒰 m U j ≤ localOpen 𝒰 m U i from inf_le_left)).op =
  localApp 𝒰 M N m t U j ≫ N.presheaf.map (homOfLE
    (show localOpen 𝒰 m U i ⊓ localOpen 𝒰 m U j ≤ localOpen 𝒰 m U j from inf_le_right)).op

variable (ht : Compatible 𝒰 M N m t)

/-- Extend the local maps to the canonical pairwise-intersection diagram. -/
noncomputable def pairwiseApp (U : Y.Opens) : ∀ j,
    M.presheaf.obj (op U) ⟶
      ((Pairwise.diagram (localOpen 𝒰 m U)).op ⋙ N.presheaf).obj j
  | ⟨.single i⟩ => localApp 𝒰 M N m t U i
  | ⟨.pair i j⟩ => localApp 𝒰 M N m t U i ≫ N.presheaf.map
      (homOfLE (show localOpen 𝒰 m U i ⊓ localOpen 𝒰 m U j ≤ localOpen 𝒰 m U i
        from inf_le_left)).op

include ht in
/-- Compatibility supplies the cone naturality, with no selected gluing. -/
theorem pairwiseApp_naturality (U : Y.Opens)
    {a b : (Pairwise 𝒰.I₀)ᵒᵖ} (v : a ⟶ b) :
    pairwiseApp 𝒰 M N m t U a ≫
        ((Pairwise.diagram (localOpen 𝒰 m U)).op ⋙ N.presheaf).map v =
      pairwiseApp 𝒰 M N m t U b := by
  cases a with | op a =>
    cases b with | op b =>
      change pairwiseApp 𝒰 M N m t U (op a) ≫
        N.presheaf.map ((Pairwise.diagram (localOpen 𝒰 m U)).map v.unop).op = _
      generalize v.unop = g
      cases g with
      | id_single i =>
          change _ ≫ N.presheaf.map (𝟙 (op (localOpen 𝒰 m U i))) = _
          erw [N.presheaf.map_id, Category.comp_id]
      | id_pair i j =>
          change _ ≫ N.presheaf.map (𝟙 (op (localOpen 𝒰 m U i ⊓ localOpen 𝒰 m U j))) = _
          erw [N.presheaf.map_id, Category.comp_id]
      | left i j => rfl
      | right i j => exact (ht U i j).symm

/-- The target sheaf's proved limit constructs the global additive map. -/
noncomputable def app (U : Y.Opens) :
    M.presheaf.obj (op U) ⟶ N.presheaf.obj (op (f ⁻¹ᵁ U)) :=
  letI := N.isSheaf.isSheafPreservesLimitPairwiseIntersections (U := localOpen 𝒰 m U)
  (isLimitOfPreserves N.presheaf (Pairwise.coconeIsColimit (localOpen 𝒰 m U)).op).lift
    { pt := M.presheaf.obj (op U)
      π := { app := pairwiseApp 𝒰 M N m t U
             naturality := fun {_ _} v ↦ by
               change 𝟙 _ ≫ _ = _
               rw [Category.id_comp]
               exact (pairwiseApp_naturality 𝒰 M N m t ht U v).symm } } ≫
    N.presheaf.map (eqToHom (localOpen_iSup f 𝒰 m hm U).symm).op

/-- Restriction of the limit lift recovers the prescribed local adjunct. -/
theorem app_restrict (U : Y.Opens) (i : 𝒰.I₀) :
    app f 𝒰 M N m hm t ht U ≫
      N.presheaf.map (homOfLE (localOpen_le f 𝒰 m hm U i)).op =
        localApp 𝒰 M N m t U i := by
  letI := N.isSheaf.isSheafPreservesLimitPairwiseIntersections (U := localOpen 𝒰 m U)
  simp only [app, Category.assoc, ← Functor.map_comp, ← op_comp]
  exact (isLimitOfPreserves N.presheaf
    (Pairwise.coconeIsColimit (localOpen 𝒰 m U)).op).fac _ (op (.single i))

include hm in
/-- The local adjunct is linear over the scalar restricted from the global target. -/
theorem localApp_smul (U : Y.Opens) (i : 𝒰.I₀) (r : Γ(Y, U)) (s : Γ(M, U)) :
    localApp 𝒰 M N m t U i (r • s) =
      (show Γ(X, localOpen 𝒰 m U i) from
        X.presheaf.map (homOfLE (localOpen_le f 𝒰 m hm U i)).op (f.app U r)) •
          localApp 𝒰 M N m t U i s := by
  change (t i).app U (r • s) = _
  rw [Hom.app_smul]
  have h := smul_restrictAppIso_hom_apply (𝒰.f i) N
    (m i ⁻¹ᵁ U) ((m i).app U r) ((t i).app U s)
  change (restrictAppIso (𝒰.f i) N (m i ⁻¹ᵁ U)).hom
    (((m i).app U r) •
      (show Γ(N.restrict (𝒰.f i), m i ⁻¹ᵁ U) from (t i).app U s)) = _
  refine h.trans ?_
  congr 1
  exact openImmersion_appIso_inv_comp (𝒰.f i) f (m i) (hm i) U _ r

/-- Naturality of the prescribed adjuncts on source opens. -/
theorem localApp_naturality {U V : Y.Opensᵒᵖ} (v : U ⟶ V) (i : 𝒰.I₀) :
    M.presheaf.map v ≫ localApp 𝒰 M N m t V.unop i =
      localApp 𝒰 M N m t U.unop i ≫ N.presheaf.map
        (homOfLE ((𝒰.f i).image_mono ((m i).preimage_mono (leOfHom v.unop)))).op := by
  exact congrArg (fun a ↦ (forget₂ _ AddCommGrpCat).map a) ((t i).val.naturality v)

/-- Linearity follows by checking the actual cover and using separatedness. -/
theorem app_smul (U : Y.Opens) (r : Γ(Y, U)) (s : Γ(M, U)) :
    app f 𝒰 M N m hm t ht U (r • s) =
      f.app U r • app f 𝒰 M N m hm t ht U s := by
  apply (show TopCat.Sheaf AddCommGrpCat X from ⟨N.presheaf, N.isSheaf⟩).eq_of_locally_eq'
    (localOpen 𝒰 m U) (f ⁻¹ᵁ U) (fun i ↦ homOfLE (localOpen_le f 𝒰 m hm U i))
    (le_of_eq (localOpen_iSup f 𝒰 m hm U).symm)
  intro i
  have hi := congrArg (fun a ↦ a (r • s)) (app_restrict f 𝒰 M N m hm t ht U i)
  have hs := congrArg (fun a ↦ a s) (app_restrict f 𝒰 M N m hm t ht U i)
  simp only [ConcreteCategory.comp_apply] at hi hs
  rw [hi, localApp_smul f 𝒰 M N m hm t U i, map_smul, hs]

/-- Naturality of the glued map follows from naturality on each member of the cover. -/
theorem app_naturality {U V : Y.Opensᵒᵖ} (v : U ⟶ V) :
    M.presheaf.map v ≫ app f 𝒰 M N m hm t ht V.unop =
      app f 𝒰 M N m hm t ht U.unop ≫ N.presheaf.map (homOfLE (f.preimage_mono (leOfHom v.unop))).op := by
  ext s
  apply (show TopCat.Sheaf AddCommGrpCat X from ⟨N.presheaf, N.isSheaf⟩).eq_of_locally_eq'
    (localOpen 𝒰 m V.unop) (f ⁻¹ᵁ V.unop)
    (fun i ↦ homOfLE (localOpen_le f 𝒰 m hm V.unop i))
    (le_of_eq (localOpen_iSup f 𝒰 m hm V.unop).symm)
  intro i
  have h := localApp_naturality 𝒰 M N m t v i
  have h' : N.presheaf.map (homOfLE (f.preimage_mono (leOfHom v.unop))).op ≫
      N.presheaf.map (homOfLE (localOpen_le f 𝒰 m hm V.unop i)).op =
    N.presheaf.map (homOfLE (localOpen_le f 𝒰 m hm U.unop i)).op ≫
      N.presheaf.map (homOfLE
        ((𝒰.f i).image_mono ((m i).preimage_mono (leOfHom v.unop)))).op := by
    simp only [← Functor.map_comp]
    congr 1
  have hh := calc
    (M.presheaf.map v ≫ app f 𝒰 M N m hm t ht V.unop) ≫
        N.presheaf.map (homOfLE (localOpen_le f 𝒰 m hm V.unop i)).op =
      M.presheaf.map v ≫ localApp 𝒰 M N m t V.unop i := by
        rw [Category.assoc, app_restrict]
    _ = (app f 𝒰 M N m hm t ht U.unop ≫
        N.presheaf.map (homOfLE (f.preimage_mono (leOfHom v.unop))).op) ≫
      N.presheaf.map (homOfLE (localOpen_le f 𝒰 m hm V.unop i)).op := by
        rw [h, Category.assoc, h', ← Category.assoc, app_restrict]
  exact congrArg (fun a ↦ a s) hh

/-- Glue prescribed local adjuncts between fixed modules. -/
noncomputable def hom : M ⟶ (pushforward f).obj N :=
  ⟨PresheafOfModules.homMk
    { app := fun U ↦ app f 𝒰 M N m hm t ht U.unop
      naturality := fun {_ _} v ↦ app_naturality f 𝒰 M N m hm t ht v }
    (fun U r s ↦ app_smul f 𝒰 M N m hm t ht U.unop r s)⟩

/-- The actual global morphism on the fixed pullback, obtained by the native adjunction. -/
noncomputable def pullbackHom : (pullback f).obj M ⟶ N :=
  ((pullbackPushforwardAdjunction f).homEquiv _ _).symm (hom f 𝒰 M N m hm t ht)

/-- The adjunct of the global pullback morphism is the constructed sheaf gluing. -/
theorem adjunct_pullbackHom :
    (pullbackPushforwardAdjunction f).homEquiv _ _ (pullbackHom f 𝒰 M N m hm t ht) =
      hom f 𝒰 M N m hm t ht :=
  Equiv.apply_symm_apply _ _

/-- The global adjunct has the prescribed restriction on every chart. -/
theorem hom_local (U : Y.Opens) (i : 𝒰.I₀) :
    (hom f 𝒰 M N m hm t ht).app U ≫
      N.presheaf.map (homOfLE (localOpen_le f 𝒰 m hm U i)).op = (t i).app U :=
  app_restrict f 𝒰 M N m hm t ht U i

/-- The prescribed chart restrictions determine a morphism into the fixed pushforward uniquely. -/
theorem hom_ext (a b : M ⟶ (pushforward f).obj N)
    (h : ∀ (U : Y.Opens) (i : 𝒰.I₀),
      a.app U ≫ N.presheaf.map (homOfLE (localOpen_le f 𝒰 m hm U i)).op =
        b.app U ≫ N.presheaf.map (homOfLE (localOpen_le f 𝒰 m hm U i)).op) : a = b := by
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  apply (show TopCat.Sheaf AddCommGrpCat X from ⟨N.presheaf, N.isSheaf⟩).eq_of_locally_eq'
    (localOpen 𝒰 m U) (f ⁻¹ᵁ U) (fun i ↦ homOfLE (localOpen_le f 𝒰 m hm U i))
    (le_of_eq (localOpen_iSup f 𝒰 m hm U).symm)
  intro i
  exact congrArg (fun a ↦ a s) (h U i)

/-- The global pullback morphism is uniquely determined by its actual local adjuncts. -/
theorem pullbackHom_unique (a : (pullback f).obj M ⟶ N)
    (ha : ∀ (U : Y.Opens) (i : 𝒰.I₀),
      ((pullbackPushforwardAdjunction f).homEquiv _ _ a).app U ≫
        N.presheaf.map (homOfLE (localOpen_le f 𝒰 m hm U i)).op = (t i).app U) :
    a = pullbackHom f 𝒰 M N m hm t ht := by
  apply ((pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [adjunct_pullbackHom]
  apply hom_ext f 𝒰 M N m hm
  intro U i
  exact (ha U i).trans (hom_local f 𝒰 M N m hm t ht U i).symm

/-- Pulling back the actual global morphism to a chart gives its specified local
component, with the native composition and equality comparisons on the source. -/
theorem pullbackHom_local (i : 𝒰.I₀)
    (a : (pullback (m i)).obj M ⟶ N.restrict (𝒰.f i))
    (ha : (pullbackPushforwardAdjunction (m i)).homEquiv _ _ a = t i) :
    (pullbackComp (𝒰.f i) f).hom.app M ≫ (pullbackCongr (hm i)).hom.app M ≫ a =
      (pullback (𝒰.f i)).map (pullbackHom f 𝒰 M N m hm t ht) ≫
        (restrictFunctorIsoPullback (𝒰.f i)).inv.app N := by
  apply (cancel_epi ((pullbackComp (𝒰.f i) f).inv.app M)).mp
  simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  simp only [Category.assoc]
  apply ((pullbackPushforwardAdjunction (𝒰.f i ≫ f)).homEquiv _ _).injective
  apply Scheme.Modules.hom_ext
  intro U
  rw [pullbackCongr_homEquiv_app, pullbackComp_restrict_adjunct_app,
    adjunct_pullbackHom, ha]
  change (t i).app U ≫ N.presheaf.map _ = _
  rw [← hom_local f 𝒰 M N m hm t ht U i, Category.assoc, ← Functor.map_comp]
  rfl

end OpenHomGluing

end AlgebraicGeometry.Scheme.Modules
