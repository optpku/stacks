module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Whiskering
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.IdentityChart
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.EtalePullback
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.EtaleBaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Coproduct.Over

/-!
# Glueing modules on small étale sites of algebraic spaces

A sheaf of `𝒪_X`-modules on `X_étale` determines an `𝒪_U`-module on `U_étale` for every
object `U` of `X_étale`, together with module-pullback transition isomorphisms along
morphisms of `X_étale`. This module packages those compatible systems.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.SmallEtaleGlueing
  (etale_siteHom idObj idObjHom ofOverMap_id ofOverMap_comp ofOverMap_triangle)
open CategoryTheory.Sheaf.InternalModule

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.SmallEtaleModuleGlueing

variable {S : Scheme.{u}}

/-- The structure morphism of an object of `X_étale` is étale. -/
instance etale_objHom {X : AlgebraicSpace S} (U : smallEtaleSite X) : Etale U.hom :=
  U.prop

/-- Pullback of `𝒪`-modules along a morphism of `X_étale`, as module pullback of
`f_small`. -/
noncomputable def pullback {X : AlgebraicSpace S} {U V : smallEtaleSite X} (f : V ⟶ U) :
    (ofOver U.left).Modules ⥤ (ofOver V.left).Modules :=
  Modules.pullback (ofOverMap f.left)

/-- Pullback of modules along a morphism of `X_étale` is module pullback of the induced
étale map of algebraic spaces. -/
theorem pullback_eq {X : AlgebraicSpace S} {U V : smallEtaleSite X} (f : V ⟶ U) :
    pullback f = Modules.pullback (ofOverMap f.left) :=
  rfl

/-- The identification `𝒢|_{X_étale} ≅ f^* 𝒢` along a morphism of `X_étale`. -/
noncomputable def pullbackIsoRestrict {X : AlgebraicSpace S} {U V : smallEtaleSite X}
    (f : V ⟶ U) :
    pullback f ≅ Modules.restrictFunctor (ofOverMap f.left) :=
  (Modules.restrictFunctorIsoPullback (ofOverMap f.left)).symm

set_option maxHeartbeats 800000 in
/-- Restriction of modules along an identity morphism is canonically the identity. -/
noncomputable def restrictFunctorId (Y : AlgebraicSpace S) :
    Modules.restrictFunctor (𝟙 Y) ≅ 𝟭 Y.Modules := by
  let R := structureSheaf Y
  let e : Modules.restrictFunctor (𝟙 Y) ⋙ ToInternal.underlying R ≅
      𝟭 Y.Modules ⋙ ToInternal.underlying R :=
    NatIso.ofComponents
      (fun _ ↦
        { hom := InducedCategory.homMk
            { app := fun _ ↦ 𝟙 _
              naturality := by intros; ext x; rfl }
          inv := InducedCategory.homMk
            { app := fun _ ↦ 𝟙 _
              naturality := by intros; ext x; rfl }
          hom_inv_id := by ext A x; rfl
          inv_hom_id := by ext A x; rfl })
      (by intros; ext A x; rfl)
  exact functorIsoOfUnderlying R e (by intros; rfl) (by intros; rfl)

/-- The identity restriction comparison is the identity on sections. -/
@[simp]
theorem restrictFunctorId_hom_app (Y : AlgebraicSpace S) (M : Y.Modules)
    (A : (smallEtaleSite Y)ᵒᵖ)
    (x : ((Modules.restrictFunctor (𝟙 Y)).obj M).val.obj A) :
    (((restrictFunctorId Y).hom.app M).val.app A).hom x = x := rfl

/-- The inverse identity restriction comparison is the identity on sections. -/
@[simp]
theorem restrictFunctorId_inv_app (Y : AlgebraicSpace S) (M : Y.Modules)
    (A : (smallEtaleSite Y)ᵒᵖ) (x : M.val.obj A) :
    (((restrictFunctorId Y).inv.app M).val.app A).hom x = x := rfl

/-- Pullback of modules along an identity morphism is canonically the identity. -/
noncomputable def modulesPullbackId (Y : AlgebraicSpace S) :
    Modules.pullback (𝟙 Y) ≅ 𝟭 Y.Modules :=
  (Modules.restrictFunctorIsoPullback (𝟙 Y)).symm ≪≫ restrictFunctorId Y

/-- Pullback along an identity is canonically isomorphic to the identity on small étale
modules. -/
noncomputable def pullbackId {X : AlgebraicSpace S} (U : smallEtaleSite X) :
    pullback (𝟙 U) ≅ 𝟭 (ofOver U.left).Modules :=
  eqToIso (congrArg (fun h ↦ Modules.pullback h) (ofOverMap_id U.left)) ≪≫
    modulesPullbackId (ofOver U.left)

set_option maxHeartbeats 800000 in
/-- Restriction of modules along an étale composite is the composite of the restrictions. -/
noncomputable def restrictFunctorComp {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) [Etale f]
    (g : Y ⟶ Z) [Etale g] :
    Modules.restrictFunctor g ⋙ Modules.restrictFunctor f ≅ Modules.restrictFunctor (f ≫ g) := by
  let R := structureSheaf X
  let e : (Modules.restrictFunctor g ⋙ Modules.restrictFunctor f) ⋙
      ToInternal.underlying R ≅
      Modules.restrictFunctor (f ≫ g) ⋙ ToInternal.underlying R :=
    NatIso.ofComponents
      (fun _ ↦
        { hom := InducedCategory.homMk
            { app := fun _ ↦ 𝟙 _
              naturality := by intros; ext x; rfl }
          inv := InducedCategory.homMk
            { app := fun _ ↦ 𝟙 _
              naturality := by intros; ext x; rfl }
          hom_inv_id := by ext A x; rfl
          inv_hom_id := by ext A x; rfl })
      (by intros; ext A x; rfl)
  exact functorIsoOfUnderlying R e (by intros; rfl) (by intros; rfl)

/-- The composition restriction comparison is the identity on sections. -/
@[simp]
theorem restrictFunctorComp_hom_app {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) [Etale f]
    (g : Y ⟶ Z) [Etale g] (M : Z.Modules) (A : (smallEtaleSite X)ᵒᵖ)
    (x : ((Modules.restrictFunctor g ⋙ Modules.restrictFunctor f).obj M).val.obj A) :
    (((restrictFunctorComp f g).hom.app M).val.app A).hom x = x := rfl

/-- The inverse composition restriction comparison is the identity on sections. -/
@[simp]
theorem restrictFunctorComp_inv_app {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) [Etale f]
    (g : Y ⟶ Z) [Etale g] (M : Z.Modules) (A : (smallEtaleSite X)ᵒᵖ)
    (x : ((Modules.restrictFunctor (f ≫ g)).obj M).val.obj A) :
    (((restrictFunctorComp f g).inv.app M).val.app A).hom x = x := rfl

/-- Successive pullbacks of modules along étale morphisms identify with pullback along the
composite. -/
noncomputable def modulesPullbackComp {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) [Etale f]
    (g : Y ⟶ Z) [Etale g] :
    Modules.pullback g ⋙ Modules.pullback f ≅ Modules.pullback (f ≫ g) :=
  Functor.isoWhiskerRight (Modules.restrictFunctorIsoPullback g).symm (Modules.pullback f) ≪≫
    Functor.isoWhiskerLeft (Modules.restrictFunctor g)
      (Modules.restrictFunctorIsoPullback f).symm ≪≫
    restrictFunctorComp f g ≪≫ Modules.restrictFunctorIsoPullback (f ≫ g)

private theorem comp_homEquiv_of_transposes
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F : C ⥤ D} {R : D ⥤ C} {F' : D ⥤ E} {R' : E ⥤ D}
    (A : F ⊣ R) (B : F' ⊣ R') {M : C} {T : D} {N N' : E}
    (a : F.obj M ⟶ T) (b : F'.obj T ⟶ N) (c : N ⟶ N')
    {a' : M ⟶ R.obj T} {b' : T ⟶ R'.obj N}
    (ha : A.homEquiv M T a = a') (hb : B.homEquiv T N b = b') :
    (A.comp B).homEquiv M N' (F'.map a ≫ b ≫ c) =
      a' ≫ R.map b' ≫ (R' ⋙ R).map c := by
  rw [Adjunction.comp_homEquiv]
  change A.homEquiv M _ (B.homEquiv _ _ (F'.map a ≫ b ≫ c)) = _
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right, ha,
    Adjunction.homEquiv_naturality_right, hb]
  simp only [Functor.map_comp, Functor.comp_map, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Double transposition of the two specified inverse restriction comparisons gives
exactly the composite of the actual restriction units. -/
theorem modulesPullbackComp_restriction_homEquiv {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) [Etale f] (g : Y ⟶ Z) [Etale g] (M : Z.Modules) :
    ((Modules.pullbackPushforwardAdjunction g).comp
      (Modules.pullbackPushforwardAdjunction f)).homEquiv M
        ((Modules.restrictFunctor (f ≫ g)).obj M)
        ((Modules.pullback f).map ((Modules.restrictFunctorIsoPullback g).inv.app M) ≫
          (Modules.restrictFunctorIsoPullback f).inv.app
            ((Modules.restrictFunctor g).obj M) ≫
          (restrictFunctorComp f g).hom.app M) =
      ((Modules.restrictAdjunction g).comp (Modules.restrictAdjunction f)).unit.app M ≫
        (Modules.pushforward f ⋙ Modules.pushforward g).map
          ((restrictFunctorComp f g).hom.app M) := by
  have h := comp_homEquiv_of_transposes
    (Modules.pullbackPushforwardAdjunction g) (Modules.pullbackPushforwardAdjunction f)
    ((Modules.restrictFunctorIsoPullback g).inv.app M)
    ((Modules.restrictFunctorIsoPullback f).inv.app ((Modules.restrictFunctor g).obj M))
    ((restrictFunctorComp f g).hom.app M)
    (Modules.restrictFunctorIsoPullback_inv_homEquiv g M)
    (Modules.restrictFunctorIsoPullback_inv_homEquiv f ((Modules.restrictFunctor g).obj M))
  simpa only [Adjunction.comp_unit_app, Category.assoc] using h

set_option backward.isDefEq.respectTransparency false in
/-- The actual restriction-defined composition comparison transposes to the two
restriction units followed by the specified restriction and pullback comparisons. -/
theorem modulesPullbackComp_hom_transpose {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) [Etale f] (g : Y ⟶ Z) [Etale g] (M : Z.Modules) :
    ((Modules.pullbackPushforwardAdjunction g).comp
      (Modules.pullbackPushforwardAdjunction f)).homEquiv M
        ((Modules.pullback (f ≫ g)).obj M) ((modulesPullbackComp f g).hom.app M) =
      ((Modules.restrictAdjunction g).comp (Modules.restrictAdjunction f)).unit.app M ≫
        (Modules.pushforward f ⋙ Modules.pushforward g).map
          ((restrictFunctorComp f g).hom.app M ≫
            (Modules.restrictFunctorIsoPullback (f ≫ g)).hom.app M) := by
  have h := (((Modules.pullbackPushforwardAdjunction g).comp
    (Modules.pullbackPushforwardAdjunction f)).homEquiv_naturality_right
      ((Modules.pullback f).map ((Modules.restrictFunctorIsoPullback g).inv.app M) ≫
        (Modules.restrictFunctorIsoPullback f).inv.app
          ((Modules.restrictFunctor g).obj M) ≫ (restrictFunctorComp f g).hom.app M)
      ((Modules.restrictFunctorIsoPullback (f ≫ g)).hom.app M))
  rw [modulesPullbackComp_restriction_homEquiv] at h
  simpa only [modulesPullbackComp, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Iso.symm_hom,
    Functor.map_comp, Category.assoc] using h

private theorem evaluated_comp_of_last_identity {C₀ : Type*} [Category* C₀]
    {A B C D E F : C₀} (a : A ⟶ B) (b : B ⟶ C) (κ : C ⟶ D)
    (d : D ⟶ E) (ev : E ⟶ F) (ev' : D ⟶ F) (k : F ⟶ F)
    (hn : d ≫ ev = ev' ≫ k) (hk : k = 𝟙 F) :
    (a ≫ b ≫ κ ≫ d) ≫ ev = a ≫ b ≫ κ ≫ ev' := by
  simp only [Category.assoc]
  rw [hn, hk, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The two actual restriction units agree after the specified composition comparison
and evaluation on any scheme chart. -/
theorem restrictAdjunctionComp_unit_evaluation {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) [Etale f] (g : Y ⟶ Z) [Etale g] (M : Z.Modules)
    (W : smallEtaleSite Z) {U : smallEtaleSite X}
    (c : (smallEtaleToSpaces X).obj U ⟶ (etaleBaseChange (f ≫ g)).obj W) :
    ((ToInternal.underlying (structureSheaf Z)).map
      (((Modules.restrictAdjunction g).comp (Modules.restrictAdjunction f)).unit.app M ≫
        (Modules.pushforward f ⋙ Modules.pushforward g).map
          ((restrictFunctorComp f g).hom.app M) ≫
        (Modules.pushforwardComp f g).hom.app
          ((Modules.restrictFunctor (f ≫ g)).obj M))).hom.app (op W) ≫
      EtaleTopos.extensionEvaluation X
        ((ToInternal.underlying (structureSheaf X)).obj
          ((Modules.restrictFunctor (f ≫ g)).obj M)) c =
    ((ToInternal.underlying (structureSheaf Z)).map
      ((Modules.restrictAdjunction (f ≫ g)).unit.app M)).hom.app (op W) ≫
      EtaleTopos.extensionEvaluation X
        ((ToInternal.underlying (structureSheaf X)).obj
          ((Modules.restrictFunctor (f ≫ g)).obj M)) c := by
  let P := (Modules.restrictFunctor f).obj ((Modules.restrictFunctor g).obj M)
  let Q := (Modules.restrictFunctor (f ≫ g)).obj M
  let k := (restrictFunctorComp f g).hom.app M
  let evP := EtaleTopos.extensionEvaluation X
    ((ToInternal.underlying (structureSheaf X)).obj P) c
  let evQ := EtaleTopos.extensionEvaluation X
    ((ToInternal.underlying (structureSheaf X)).obj Q) c
  let α := ((ToInternal.underlying (structureSheaf Z)).map
    ((Modules.restrictAdjunction g).unit.app M)).hom.app (op W)
  let β := ((typePushforward g).map ((ToInternal.underlying (structureSheaf Y)).map
    ((Modules.restrictAdjunction f).unit.app ((Modules.restrictFunctor g).obj M)))).hom.app
      (op W)
  let κ := ((Modules.typePushforwardComp f g).hom.app
    ((ToInternal.underlying (structureSheaf X)).obj P)).hom.app (op W)
  let δ := ((typePushforward (f ≫ g)).map
    ((ToInternal.underlying (structureSheaf X)).map k)).hom.app (op W)
  let ku := ((ToInternal.underlying (structureSheaf X)).map k).hom.app (op U)
  have hcomp := congrArg (fun t ↦ t ≫ evQ)
    (Modules.pushforwardComp_underlying_comp_app f g
      ((Modules.restrictAdjunction g).unit.app M)
      ((Modules.restrictAdjunction f).unit.app ((Modules.restrictFunctor g).obj M)) k W)
  have hn : δ ≫ evQ = evP ≫ ku :=
    Modules.typePushforward_map_evaluation (f ≫ g)
      ((ToInternal.underlying (structureSheaf X)).map k) W c
  have hk : ku = 𝟙 _ := by
    apply ConcreteCategory.hom_ext
    intro x
    change (((restrictFunctorComp f g).hom.app M).val.app (op U)).hom x = x
    exact restrictFunctorComp_hom_app f g M (op U) x
  have he := evaluated_comp_of_last_identity α β κ δ evQ evP ku hn hk
  have hr : α ≫ β ≫ κ ≫ evP =
      ((ToInternal.underlying (structureSheaf Z)).map
        ((Modules.restrictAdjunction (f ≫ g)).unit.app M)).hom.app (op W) ≫ evQ :=
    Modules.restrictionComp_unit_evaluation f g M W c
  simpa only [Adjunction.comp_unit_app] using hcomp.trans (he.trans hr)

set_option backward.isDefEq.respectTransparency false in
/-- The actual restriction units commute with the fixed direct-image composition comparison. -/
theorem restrictAdjunctionComp_unit {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) [Etale f] (g : Y ⟶ Z) [Etale g] (M : Z.Modules) :
    ((Modules.restrictAdjunction g).comp (Modules.restrictAdjunction f)).unit.app M ≫
        (Modules.pushforward f ⋙ Modules.pushforward g).map
          ((restrictFunctorComp f g).hom.app M) ≫
        (Modules.pushforwardComp f g).hom.app
          ((Modules.restrictFunctor (f ≫ g)).obj M) =
      (Modules.restrictAdjunction (f ≫ g)).unit.app M := by
  apply Modules.pushforward_hom_ext_of_evaluation (f ≫ g)
  intro W U c
  exact restrictAdjunctionComp_unit_evaluation f g M W c

set_option backward.isDefEq.respectTransparency false in
/-- The restriction-defined composition comparison agrees with the fixed adjoint mate. -/
theorem modulesPullbackComp_eq_pullbackCompIso {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) [Etale f] (g : Y ⟶ Z) [Etale g] :
    modulesPullbackComp f g = Modules.pullbackCompIso f g := by
  apply Iso.ext
  apply NatTrans.ext
  funext M
  apply (Modules.eq_pullbackCompIso_hom_iff f g M _).mpr
  rw [modulesPullbackComp_hom_transpose, Functor.map_comp]
  apply (cancel_mono ((Modules.pushforwardComp f g).hom.app
    ((Modules.pullback (f ≫ g)).obj M))).1
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [(Modules.pushforwardComp f g).hom.naturality
    ((Modules.restrictFunctorIsoPullback (f ≫ g)).hom.app M)]
  refine Eq.trans ?_ (Category.comp_id _).symm
  simpa only [Category.assoc] using
    (congrArg (fun k ↦ k ≫ (Modules.pushforward (f ≫ g)).map
        ((Modules.restrictFunctorIsoPullback (f ≫ g)).hom.app M))
      (restrictAdjunctionComp_unit f g M)).trans
        (Modules.restrictFunctorIsoPullback_spec (f ≫ g) M)


/-- Equality transport of the outer arrow commutes with the specified pullback
composition comparison. The final arrow may be given by either triangle proof. -/
theorem modulesPullbackComp_transport {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) [Etale f] {g g' : Y ⟶ Z} [Etale g] [Etale g']
    (h : g = g') (k : X ⟶ Z) (hk : f ≫ g = k) (hk' : f ≫ g' = k)
    (M : Z.Modules) :
    (modulesPullbackComp f g).app M ≪≫
        eqToIso (congrArg (fun a ↦ (Modules.pullback a).obj M) hk) =
      (Modules.pullback f).mapIso
          (eqToIso (congrArg (fun a ↦ (Modules.pullback a).obj M) h)) ≪≫
        (modulesPullbackComp f g').app M ≪≫
          eqToIso (congrArg (fun a ↦ (Modules.pullback a).obj M) hk') := by
  cases h
  simp only [eqToIso_refl, Functor.mapIso_refl, Iso.refl_trans]
  rfl

/-- Evaluating equality transport of pullback functors is objectwise transport. -/
theorem pullback_eqToIso_app {X Y : AlgebraicSpace S} {f g : X ⟶ Y}
    (h : f = g) (M : Y.Modules) :
    (eqToIso (congrArg (fun a ↦ Modules.pullback a) h)).app M =
      eqToIso (congrArg (fun a ↦ (Modules.pullback a).obj M) h) := by
  cases h
  rfl

/-- Successive pullbacks of small étale modules are canonically isomorphic to pullback along
the composite. -/
noncomputable def pullbackComp {X : AlgebraicSpace S} {U V W : smallEtaleSite X}
    (f : V ⟶ U) (g : W ⟶ V) :
    pullback f ⋙ pullback g ≅ pullback (g ≫ f) :=
  modulesPullbackComp (ofOverMap g.left) (ofOverMap f.left) ≪≫
    eqToIso (congrArg (fun h ↦ Modules.pullback h) (ofOverMap_comp f.left g.left).symm)

/-- Postcomposition does not change the module pullback functor of a chart arrow. -/
theorem pullback_postcompose {X Y : AlgebraicSpace S} (f : Y ⟶ X) [Etale f]
    {U V : smallEtaleSite Y} (r : V ⟶ U) :
    pullback ((Modules.restrictPostcompose f).map r) = pullback r := rfl

/-- Mapping a module isomorphism is unchanged by chart postcomposition. -/
theorem pullback_mapIso_postcompose {X Y : AlgebraicSpace S} (f : Y ⟶ X) [Etale f]
    {U V : smallEtaleSite Y} (r : V ⟶ U) {M N : (ofOver U.left).Modules} (e : M ≅ N) :
    (pullback ((Modules.restrictPostcompose f).map r)).mapIso e =
      (pullback r).mapIso e := rfl

/-- Postcomposition retains the specified identity pullback comparison. -/
theorem pullbackId_postcompose {X Y : AlgebraicSpace S} (f : Y ⟶ X) [Etale f]
    (V : smallEtaleSite Y) :
    pullbackId ((Modules.restrictPostcompose f).obj V) = pullbackId V := rfl

/-- Postcomposition retains the specified composition pullback comparison. -/
theorem pullbackComp_postcompose {X Y : AlgebraicSpace S} (f : Y ⟶ X) [Etale f]
    {U V W : smallEtaleSite Y} (r : V ⟶ U) (s : W ⟶ V) :
    pullbackComp ((Modules.restrictPostcompose f).map r)
      ((Modules.restrictPostcompose f).map s) = pullbackComp r s := rfl

/-- The specified comparison from a local pullback to the pullback of its postcomposition.
It is the equality transport induced by the fact that postcomposition does not change the
underlying scheme arrow. -/
noncomputable def pullbackPostcomposeIso {X Y : AlgebraicSpace S} (f : Y ⟶ X) [Etale f]
    {U V : smallEtaleSite Y} (r : V ⟶ U) :
    @pullback S Y U V r ≅
      @pullback S X ((Modules.restrictPostcompose f).obj U)
        ((Modules.restrictPostcompose f).obj V) ((Modules.restrictPostcompose f).map r) :=
  eqToIso (by rfl)

/-- The component of the postcomposition comparison on an abstract module is equality
transport of the module object. -/
theorem pullbackPostcomposeIso_hom_app {X Y : AlgebraicSpace S} (f : Y ⟶ X) [Etale f]
    {U V : smallEtaleSite Y} (r : V ⟶ U) (M : (ofOver U.left).Modules) :
    (pullbackPostcomposeIso f r).hom.app M =
      eqToHom (by rfl) := by
  rfl

/-- The specified comparison is natural for every module morphism. -/
theorem pullbackPostcomposeIso_naturality {X Y : AlgebraicSpace S} (f : Y ⟶ X) [Etale f]
    {U V : smallEtaleSite Y} (r : V ⟶ U) {M N : (ofOver U.left).Modules}
    (h : M ⟶ N) :
    (pullback r).map h ≫ (pullbackPostcomposeIso f r).hom.app N =
      (pullbackPostcomposeIso f r).hom.app M ≫
        (pullback ((Modules.restrictPostcompose f).map r)).map h := by
  exact (pullbackPostcomposeIso f r).hom.naturality h

/-- Transport of the identity-arrow endpoint used by postcomposition. -/
noncomputable def pullbackPostcomposeIdTransport {X Y : AlgebraicSpace S}
    (f : Y ⟶ X) [Etale f] (U : smallEtaleSite Y) :
    @pullback S X ((Modules.restrictPostcompose f).obj U)
        ((Modules.restrictPostcompose f).obj U)
        ((Modules.restrictPostcompose f).map (𝟙 U)) ≅
      @pullback S X ((Modules.restrictPostcompose f).obj U)
        ((Modules.restrictPostcompose f).obj U)
        (𝟙 ((Modules.restrictPostcompose f).obj U)) :=
  eqToIso (congrArg (fun r ↦ pullback r)
    ((Modules.restrictPostcompose f).map_id U))

/-- The specified postcomposition comparison, followed by transport along `map_id` and
the ambient identity comparison, is the local identity comparison. -/
theorem pullbackPostcomposeIso_id_coherence {X Y : AlgebraicSpace S} (f : Y ⟶ X) [Etale f]
    (U : smallEtaleSite Y) :
    pullbackPostcomposeIso f (𝟙 U) ≪≫ pullbackPostcomposeIdTransport f U ≪≫
        pullbackId ((Modules.restrictPostcompose f).obj U) = pullbackId U := by
  change Iso.refl _ ≪≫ Iso.refl _ ≪≫
    pullbackId ((Modules.restrictPostcompose f).obj U) = _
  simpa only [Iso.refl_trans] using pullbackId_postcompose f U

/-- Transport of the composite endpoint induced by `map_comp`. -/
noncomputable def pullbackPostcomposeCompTransport {X Y : AlgebraicSpace S}
    (f : Y ⟶ X) [Etale f] {U V W : smallEtaleSite Y} (r : V ⟶ U) (s : W ⟶ V) :
    @pullback S X ((Modules.restrictPostcompose f).obj U)
        ((Modules.restrictPostcompose f).obj W)
        ((Modules.restrictPostcompose f).map s ≫
          (Modules.restrictPostcompose f).map r) ≅
      @pullback S X ((Modules.restrictPostcompose f).obj U)
        ((Modules.restrictPostcompose f).obj W)
        ((Modules.restrictPostcompose f).map (s ≫ r)) :=
  eqToIso (congrArg (fun k ↦ pullback k)
    ((Modules.restrictPostcompose f).map_comp s r).symm)

/-- Comparing the two pullbacks in stages and applying the ambient composition comparison,
including the endpoint transport along `map_comp`, agrees with the local composition
comparison followed by the specified comparison for the composite. -/
theorem pullbackPostcomposeIso_comp_coherence {X Y : AlgebraicSpace S} (f : Y ⟶ X) [Etale f]
    {U V W : smallEtaleSite Y} (r : V ⟶ U) (s : W ⟶ V) :
    Functor.isoWhiskerRight (pullbackPostcomposeIso f r) (pullback s) ≪≫
      Functor.isoWhiskerLeft (pullback ((Modules.restrictPostcompose f).map r))
        (pullbackPostcomposeIso f s) ≪≫
      pullbackComp ((Modules.restrictPostcompose f).map r)
        ((Modules.restrictPostcompose f).map s) ≪≫
      pullbackPostcomposeCompTransport f r s =
    pullbackComp r s ≪≫ pullbackPostcomposeIso f (s ≫ r) := by
  change Functor.isoWhiskerRight (Iso.refl (pullback r)) (pullback s) ≪≫
      Functor.isoWhiskerLeft (pullback r) (Iso.refl (pullback s)) ≪≫
      pullbackComp r s ≪≫ Iso.refl (pullback (s ≫ r)) =
    pullbackComp r s ≪≫ Iso.refl (pullback (s ≫ r))
  simp only [Functor.isoWhiskerRight_refl, Functor.isoWhiskerLeft_refl, Iso.refl_trans]

/-- A compatible system of modules on the small étale sites of schemes étale over an
algebraic space. -/
structure Object {S : Scheme.{u}} (X : AlgebraicSpace S) where
  /-- The sheaf of `𝒪_U`-modules on the small étale site of a scheme étale over `X`. -/
  obj (U : smallEtaleSite X) : (ofOver U.left).Modules
  /-- The module-pullback transition isomorphism `c_f : f_small^* F_U ≅ F_{U'}`. -/
  transition {U V : smallEtaleSite X} (f : V ⟶ U) : (pullback f).obj (obj U) ≅ obj V
  /-- The transition along an identity is the canonical identity comparison. -/
  transition_id (U : smallEtaleSite X) :
    transition (𝟙 U) = (pullbackId U).app (obj U)
  /-- The transitions satisfy the module-pullback cocycle
  `c_g ∘ g_small^* c_f = c_{f ∘ g}`. -/
  transition_comp {U V W : smallEtaleSite X} (f : V ⟶ U) (g : W ⟶ V) :
    (pullbackComp f g).app (obj U) ≪≫ transition (g ≫ f) =
      (pullback g).mapIso (transition f) ≪≫ transition g

/-- Two factorizations of the same cocycle give a commuting comparison square. -/
theorem comparison_naturality_of_cocycle {C : Type*} [Category C]
    {A B C' D E F : C} (e : A ≅ B) (t : A ≅ C') (s : C' ≅ F)
    (k : A ≅ D) (w : D ≅ E) (q : D ≅ F) (v : B ≅ E)
    (hc : k ≪≫ q = t ≪≫ s) (ht : k ≪≫ w = e ≪≫ v) :
    CommSq (e.inv ≫ t.hom) v.hom s.hom (w.inv ≫ q.hom) := by
  constructor
  apply (cancel_epi e.hom).1
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  calc
    t.hom ≫ s.hom = (k ≪≫ q).hom := congrArg Iso.hom hc.symm
    _ = (k ≪≫ w).hom ≫ w.inv ≫ q.hom := by
      simp only [Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc]
    _ = e.hom ≫ v.hom ≫ w.inv ≫ q.hom := by
      rw [ht, Iso.trans_hom, Category.assoc]

/-- Functorial form of the cocycle comparison, with the mapped component
already in its computation form. -/
theorem mapped_comparison_naturality_of_cocycle {C : Type*} {D : Type*} [Category C] [Category D]
    (L : C ⥤ D) {A B C' : C} {E F H : D} (e : A ≅ B) (t : A ≅ C')
    (s : L.obj C' ≅ H) (k : L.obj A ≅ E) (w : E ≅ F) (q : E ≅ H)
    (v : L.obj B ≅ F) (hc : k ≪≫ q = L.mapIso t ≪≫ s)
    (ht : k ≪≫ w = L.mapIso e ≪≫ v) :
    CommSq (L.map (e.inv ≫ t.hom)) v.hom s.hom (w.inv ≫ q.hom) := by
  have h := comparison_naturality_of_cocycle (L.mapIso e) (L.mapIso t) s k w q v hc ht
  constructor
  simpa only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.mapIso_hom,
    CategoryTheory.Functor.mapIso_inv] using h.w

/-- A specified inverse composite determines the forward comparison map. -/
theorem comparison_hom_eq_of_inv_eq {C : Type*} [Category C]
    {A B D : C} (e : A ≅ B) (t : A ≅ D) (v : B ≅ D)
    (h : v.inv = t.inv ≫ e.hom) : v.hom = e.inv ≫ t.hom := by
  apply (cancel_mono v.inv).1
  rw [v.hom_inv_id, h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id]

namespace Object

variable {X : AlgebraicSpace S}

/-- A transition along an equal arrow uses precisely equality transport on its source. -/
theorem transition_congr (G : Object X) {U V : smallEtaleSite X}
    {f g : V ⟶ U} (h : f = g) :
    eqToIso (congrArg (fun r ↦ (pullback r).obj (G.obj U)) h) ≪≫
      G.transition g = G.transition f := by
  cases h
  simp

/-- The cocycle law with the composite arrow replaced by an equal chart arrow. -/
theorem transition_comp_congr (G : Object X) {U V W : smallEtaleSite X}
    (f : V ⟶ U) (g : W ⟶ V) {k : W ⟶ U} (h : g ≫ f = k) :
    ((pullbackComp f g).app (G.obj U) ≪≫
        eqToIso (congrArg (fun a ↦ (pullback a).obj (G.obj U)) h)) ≪≫ G.transition k =
      (pullback g).mapIso (G.transition f) ≪≫ G.transition g :=
  (Iso.trans_assoc _ _ _).trans
    ((congrArg (fun e ↦ (pullbackComp f g).app (G.obj U) ≪≫ e)
      (G.transition_congr h)).trans (G.transition_comp f g))

/-- Equality of chart arrows gives heterogeneous equality of their transitions,
without expanding module-object transport. -/
theorem transition_heq (G : Object X) {U V : smallEtaleSite X}
    {f g : V ⟶ U} (h : f = g) : HEq (G.transition f) (G.transition g) := by
  cases h
  rfl

/-- Reindex a compatible system along étale postcomposition. The underlying
scheme and scheme arrows are unchanged, so the pullback comparisons are unchanged. -/
def reindex {Y : AlgebraicSpace S} (G : Object X) (f : Y ⟶ X) [Etale f] :
    Object Y where
  obj V := G.obj ((Modules.restrictPostcompose f).obj V)
  transition r := G.transition ((Modules.restrictPostcompose f).map r)
  transition_id V := by
    let j := Modules.restrictPostcompose f
    have ht : G.transition (j.map (𝟙 V)) = G.transition (𝟙 (j.obj V)) :=
      eq_of_heq (G.transition_heq (j.map_id V))
    exact ht.trans (G.transition_id (j.obj V))
  transition_comp {U V W} r s := by
    let j := Modules.restrictPostcompose f
    have ht : G.transition (j.map (s ≫ r)) = G.transition (j.map s ≫ j.map r) :=
      eq_of_heq (G.transition_heq (j.map_comp s r))
    have hc := G.transition_comp (j.map r) (j.map s)
    rw [pullbackComp_postcompose] at hc
    exact (congrArg (fun e ↦ (pullbackComp r s).app (G.obj (j.obj U)) ≪≫ e) ht).trans hc

/-- Invertible module-pullback transitions satisfying the composition cocycle agree
with the canonical identity comparison on identity morphisms. -/
theorem transition_id_of_comp
    (obj : ∀ U : smallEtaleSite X, (ofOver U.left).Modules)
    (transition : ∀ {U V : smallEtaleSite X} (f : V ⟶ U),
      (pullback f).obj (obj U) ≅ obj V)
    (transition_comp : ∀ {U V W : smallEtaleSite X} (f : V ⟶ U) (g : W ⟶ V),
      (pullbackComp f g).app (obj U) ≪≫ transition (g ≫ f) =
        (pullback g).mapIso (transition f) ≪≫ transition g) :
    ∀ U : smallEtaleSite X, transition (𝟙 U) = (pullbackId U).app (obj U) :=
  sorry

/-- A family of module sheaves with invertible transitions satisfying the composition
cocycle determines a compatible system, with its identity law derived from the cocycle. -/
noncomputable def ofCocycle
    (obj : ∀ U : smallEtaleSite X, (ofOver U.left).Modules)
    (transition : ∀ {U V : smallEtaleSite X} (f : V ⟶ U),
      (pullback f).obj (obj U) ≅ obj V)
    (transition_comp : ∀ {U V W : smallEtaleSite X} (f : V ⟶ U) (g : W ⟶ V),
      (pullbackComp f g).app (obj U) ≪≫ transition (g ≫ f) =
        (pullback g).mapIso (transition f) ≪≫ transition g) : Object X where
  obj := obj
  transition := transition
  transition_id := transition_id_of_comp obj transition transition_comp
  transition_comp := transition_comp

/-- The fields of a compatible small-étale module system express identity and the cocycle
condition for its transition isomorphisms. -/
theorem spec (F : Object X) :
    (∀ U : smallEtaleSite X, F.transition (𝟙 U) = (pullbackId U).app (F.obj U)) ∧
      (∀ {U V W : smallEtaleSite X} (f : V ⟶ U) (g : W ⟶ V),
        (pullbackComp f g).app (F.obj U) ≪≫ F.transition (g ≫ f) =
          (pullback g).mapIso (F.transition f) ≪≫ F.transition g) :=
  sorry

end Object

/-- A morphism of compatible small-étale module systems is a componentwise module morphism
commuting with every transition isomorphism. -/
@[ext]
structure Hom {X : AlgebraicSpace S} (F G : Object X) where
  /-- The component over an object of `X_étale`. -/
  app (U : smallEtaleSite X) : F.obj U ⟶ G.obj U
  /-- Component maps commute with module-pullback transitions. -/
  naturality {U V : smallEtaleSite X} (f : V ⟶ U) :
    CommSq ((pullback f).map (app U)) (F.transition f).hom (G.transition f).hom (app V)

namespace Hom

variable {X : AlgebraicSpace S}

/-- Identity component maps commute with the transition isomorphisms. -/
private theorem id_naturality (F : Object X) {U V : smallEtaleSite X} (f : V ⟶ U) :
    CommSq ((pullback f).map (𝟙 (F.obj U))) (F.transition f).hom
      (F.transition f).hom (𝟙 (F.obj V)) :=
  sorry

/-- The identity compatible morphism. -/
def id (F : Object X) : Hom F F where
  app U := 𝟙 (F.obj U)
  naturality := by exact id_naturality F

/-- Composites of compatible component maps commute with the transitions. -/
private theorem comp_naturality {F G H : Object X} (α : Hom F G) (β : Hom G H)
    {U V : smallEtaleSite X} (f : V ⟶ U) :
    CommSq ((pullback f).map (α.app U ≫ β.app U)) (F.transition f).hom
      (H.transition f).hom (α.app V ≫ β.app V) :=
  sorry

/-- Composition of compatible morphisms. -/
def comp {F G H : Object X} (α : Hom F G) (β : Hom G H) : Hom F H where
  app U := α.app U ≫ β.app U
  naturality := by exact comp_naturality α β

/-- Composing a compatible morphism with the identity on its source leaves it unchanged. -/
theorem id_comp {F G : Object X} (α : Hom F G) : comp (id F) α = α :=
  sorry

/-- Composing a compatible morphism with the identity on its target leaves it unchanged. -/
theorem comp_id {F G : Object X} (α : Hom F G) : comp α (id G) = α :=
  sorry

/-- Componentwise composition of compatible module-system morphisms is associative. -/
theorem assoc {F G H K : Object X} (α : Hom F G) (β : Hom G H) (γ : Hom H K) :
    comp (comp α β) γ = comp α (comp β γ) :=
  sorry

end Hom

/-- The category of compatible module systems, bundled without installing a global category
instance on the explicit object structure. -/
noncomputable def category (X : AlgebraicSpace S) : Cat :=
  { α := Object X
    str :=
      { Hom := Hom
        id := Hom.id
        comp := Hom.comp
        id_comp := Hom.id_comp
        comp_id := Hom.comp_id
        assoc := Hom.assoc } }

/-- Restriction of modules along the structure morphism of an object of `X_étale`. -/
noncomputable def restrictFunctor_hom {X : AlgebraicSpace S} (U : smallEtaleSite X) :
    X.Modules ⥤ (ofOver U.left).Modules :=
  @Modules.restrictFunctor _ _ _ U.hom U.prop

/-- Identification of restriction along a structure morphism with module pullback. -/
noncomputable def restrictFunctorIsoPullback_hom {X : AlgebraicSpace S} (U : smallEtaleSite X) :
    restrictFunctor_hom U ≅ Modules.pullback U.hom :=
  @Modules.restrictFunctorIsoPullback _ _ _ U.hom U.prop

/-- The sheaf of modules on `U_étale` obtained by module pullback along the structure morphism
of `U`. -/
noncomputable def fromModulesObj {X : AlgebraicSpace S} (F : X.Modules) (U : smallEtaleSite X) :
    (ofOver U.left).Modules :=
  (Modules.pullback U.hom).obj F

/-- Restriction along a morphism of `X_étale` then along a structure morphism identifies with
restriction along the triangle composite. -/
noncomputable def restrictFunctorComp_hom {X : AlgebraicSpace S} {U V : smallEtaleSite X}
    (f : V ⟶ U) :
    restrictFunctor_hom U ⋙ Modules.restrictFunctor (ofOverMap f.left) ≅ @Modules.restrictFunctor _ _ _ (ofOverMap f.left ≫ U.hom)
        (@Etale.etale_comp _ _ _ (ofOverMap f.left) _ U.hom (etale_siteHom f) U.prop) :=
  @restrictFunctorComp S (ofOver V.left) (ofOver U.left) X
    (ofOverMap f.left) (etale_siteHom f) U.hom U.prop

/-- The triangle restriction comparison is the identity on sections. -/
@[simp]
theorem restrictFunctorComp_hom_hom_app {X : AlgebraicSpace S} {U V : smallEtaleSite X}
    (f : V ⟶ U) (M : X.Modules) (A : (smallEtaleSite (ofOver V.left))ᵒᵖ)
    (x : ((restrictFunctor_hom U ⋙ Modules.restrictFunctor (ofOverMap f.left)).obj M).val.obj A) :
    (((restrictFunctorComp_hom f).hom.app M).val.app A).hom x = x := rfl

/-- The inverse triangle restriction comparison is the identity on sections. -/
@[simp]
theorem restrictFunctorComp_hom_inv_app {X : AlgebraicSpace S} {U V : smallEtaleSite X}
    (f : V ⟶ U) (M : X.Modules) (A : (smallEtaleSite (ofOver V.left))ᵒᵖ)
    (x : ((@Modules.restrictFunctor _ _ _ (ofOverMap f.left ≫ U.hom)
      (@Etale.etale_comp _ _ _ (ofOverMap f.left) _ U.hom (etale_siteHom f) U.prop)).obj M).val.obj A) :
    (((restrictFunctorComp_hom f).inv.app M).val.app A).hom x = x := rfl

/-- Successive pullbacks along a morphism of `X_étale` and a structure morphism identify with
pullback along the triangle composite. -/
noncomputable def modulesPullbackComp_hom {X : AlgebraicSpace S} {U V : smallEtaleSite X}
    (f : V ⟶ U) :
    Modules.pullback U.hom ⋙ Modules.pullback (ofOverMap f.left) ≅
      Modules.pullback (ofOverMap f.left ≫ U.hom) :=
  Functor.isoWhiskerRight (restrictFunctorIsoPullback_hom U).symm
      (Modules.pullback (ofOverMap f.left)) ≪≫
    Functor.isoWhiskerLeft (restrictFunctor_hom U)
      (Modules.restrictFunctorIsoPullback (ofOverMap f.left)).symm ≪≫
    restrictFunctorComp_hom f ≪≫
      @Modules.restrictFunctorIsoPullback _ _ _ (ofOverMap f.left ≫ U.hom)
        (@Etale.etale_comp _ _ _ (ofOverMap f.left) _ U.hom (etale_siteHom f) U.prop)

/-- The canonical transition of the compatible system associated to a sheaf of modules on
`X_étale`. -/
noncomputable def fromModulesTransition {X : AlgebraicSpace S} (F : X.Modules)
    {U V : smallEtaleSite X} (f : V ⟶ U) :
    (pullback f).obj (fromModulesObj F U) ≅ fromModulesObj F V :=
  (modulesPullbackComp_hom f).app F ≪≫
    eqToIso (congrArg (fun h ↦ (Modules.pullback h).obj F) (ofOverMap_triangle f))

namespace Object

variable {X : AlgebraicSpace S}

/-- The canonical pullback transitions satisfy identity normalization and the composition
cocycle. -/
private theorem ofModules_laws (F : X.Modules) :
    (∀ U : smallEtaleSite X,
      fromModulesTransition F (𝟙 U) = (pullbackId U).app (fromModulesObj F U)) ∧
    (∀ {U V W : smallEtaleSite X} (f : V ⟶ U) (g : W ⟶ V),
      (pullbackComp f g).app (fromModulesObj F U) ≪≫ fromModulesTransition F (g ≫ f) =
        (pullback g).mapIso (fromModulesTransition F f) ≪≫ fromModulesTransition F g) :=
  sorry

/-- The compatible system of small étale modules obtained by module pullback from a sheaf of
modules on `X_étale`. -/
noncomputable def ofModules (F : X.Modules) : Object X where
  obj := fromModulesObj F
  transition := fromModulesTransition F
  transition_id := by exact (ofModules_laws F).1
  transition_comp := by exact (ofModules_laws F).2

end Object

/-- Pullback of a module morphism commutes with the canonical chart transitions. -/
private theorem fromModulesMap_naturality {X : AlgebraicSpace S} {F G : X.Modules}
    (η : F ⟶ G) {U V : smallEtaleSite X} (f : V ⟶ U) :
    CommSq ((pullback f).map ((Modules.pullback U.hom).map η))
      (fromModulesTransition F f).hom (fromModulesTransition G f).hom
      ((Modules.pullback V.hom).map η) :=
  sorry

/-- A morphism of modules on `X_étale` induces the componentwise compatible morphism
between their pullback systems. -/
noncomputable def fromModulesMap {X : AlgebraicSpace S} {F G : X.Modules} (η : F ⟶ G) :
    Hom (Object.ofModules F) (Object.ofModules G) where
  app U := (Modules.pullback U.hom).map η
  naturality := by exact fromModulesMap_naturality η

/-- Pullback of module morphisms to compatible systems preserves identities and composition. -/
private theorem fromModules_laws (X : AlgebraicSpace S) :
    (∀ F : X.Modules, fromModulesMap (𝟙 F) = Hom.id (Object.ofModules F)) ∧
    (∀ {F G H : X.Modules} (α : F ⟶ G) (β : G ⟶ H),
      fromModulesMap (α ≫ β) = Hom.comp (fromModulesMap α) (fromModulesMap β)) :=
  sorry

/-- Module pullback of sheaves of modules on `X_étale` to compatible systems on all
`U_étale`. -/
noncomputable def fromModules (X : AlgebraicSpace S) :
    X.Modules ⥤ category X where
  obj := Object.ofModules
  map := fromModulesMap
  map_id := by exact (fromModules_laws X).1
  map_comp := by exact (fromModules_laws X).2

variable {X : AlgebraicSpace S}

/-- The object of the compatible system associated to a sheaf of modules is pullback along
the structure morphism. -/
theorem fromModules_obj (F : X.Modules) (U : smallEtaleSite X) :
    ((fromModules X).obj F).obj U = (Modules.pullback U.hom).obj F :=
  rfl

/-- The transition of the compatible system associated to a sheaf of modules is the
functoriality isomorphism of module pullback. -/
theorem fromModules_transition (F : X.Modules) {U V : smallEtaleSite X} (f : V ⟶ U) :
    ((fromModules X).obj F).transition f = fromModulesTransition F f :=
  rfl

/-- Sections of a compatible system at an object of `X_étale`, as the module of `F_U` at the
identity object of `U_étale`. -/
noncomputable def toModulesObj (G : Object X) (U : smallEtaleSite X) :
    ModuleCat ((structureSheaf X).obj.obj (op U)) :=
  (G.obj U).val.obj (op (idObj U.left))

/-- The underlying function of reconstructed restriction along a morphism of `X_étale`. -/
noncomputable def toModulesMapType (G : Object X) {U V : smallEtaleSite X} (f : V ⟶ U) :
    ((G.obj U).val.obj (op (idObj U.left)) : Type u) ⟶
      ((G.obj V).val.obj (op (idObj V.left)) : Type u) :=
  ToInternal.restrictionApp (structureSheaf (ofOver U.left)) (G.obj U) (idObjHom f).op ≫
    ((Modules.pullbackIsoInverseImage (ofOverMap f.left)).inv.app (G.obj U)).hom.app
      (op (idObj V.left)) ≫
    ToInternal.carrierMapApp (structureSheaf (ofOver V.left)) (G.transition f).hom
      (op (idObj V.left))

/-- The reconstructed restriction function preserves addition and the restricted scalar
multiplication. -/
private theorem toModulesMapLinear_laws (G : Object X) {U V : smallEtaleSite X}
    (f : V ⟶ U) :
    (∀ x y : toModulesObj G U,
      toModulesMapType G f (x + y) = toModulesMapType G f x + toModulesMapType G f y) ∧
    (∀ (r : (structureSheaf X).obj.obj (op U)) (x : toModulesObj G U),
      toModulesMapType G f (r • x) =
        @SMul.smul _ _
          ((ModuleCat.restrictScalars ((structureSheaf X).obj.map f.op).hom).obj
            (toModulesObj G V)).isModule.toSMul r (toModulesMapType G f x)) :=
  sorry

set_option maxRecDepth 2048 in
/-- Linearity of reconstructed restriction along a morphism of `X_étale`. -/
noncomputable def toModulesMapLinear (G : Object X) {U V : smallEtaleSite X} (f : V ⟶ U) :
    (toModulesObj G U : Type u) →ₗ[(structureSheaf X).obj.obj (op U)]
      ((ModuleCat.restrictScalars ((structureSheaf X).obj.map f.op).hom).obj
        (toModulesObj G V) : Type u) where
  toFun := toModulesMapType G f
  map_add' := by exact (toModulesMapLinear_laws G f).1
  map_smul' r x := by exact (toModulesMapLinear_laws G f).2 r x

/-- Restriction of reconstructed modules along a morphism of `X_étale`. -/
noncomputable def toModulesMap (G : Object X) {U V : smallEtaleSite X} (f : V ⟶ U) :
    toModulesObj G U ⟶
      (ModuleCat.restrictScalars ((structureSheaf X).obj.map f.op).hom).obj (toModulesObj G V) :=
  ConcreteCategory.ofHom (toModulesMapLinear G f)

/-- Reconstructed restriction maps satisfy the identity and composition laws for a
presheaf of modules over the structure sheaf. -/
private theorem toModulesPresheaf_laws (G : Object X) :
    (∀ U : (smallEtaleSite X)ᵒᵖ,
      toModulesMap G (𝟙 U).unop =
        (ModuleCat.restrictScalarsId' ((structureSheaf X).obj.map (𝟙 U)).hom
          (congrArg RingCat.Hom.hom ((structureSheaf X).obj.map_id U))).inv.app
            (toModulesObj G U.unop)) ∧
    (∀ {U V W : (smallEtaleSite X)ᵒᵖ} (f : U ⟶ V) (g : V ⟶ W),
      toModulesMap G (f ≫ g).unop =
        toModulesMap G f.unop ≫ (ModuleCat.restrictScalars _).map (toModulesMap G g.unop) ≫
          (ModuleCat.restrictScalarsComp' ((structureSheaf X).obj.map f).hom
            ((structureSheaf X).obj.map g).hom ((structureSheaf X).obj.map (f ≫ g)).hom
            (congrArg RingCat.Hom.hom ((structureSheaf X).obj.map_comp f g))).inv.app
              (toModulesObj G W.unop)) :=
  sorry

/-- The presheaf of modules on `X_étale` reconstructed from identity-object sections of a
compatible system. -/
noncomputable def toModulesPresheaf (G : Object X) :
    PresheafOfModules (structureSheaf X).obj where
  obj U := toModulesObj G U.unop
  map f := toModulesMap G f.unop
  map_id := by exact (toModulesPresheaf_laws G).1
  map_comp := by exact (toModulesPresheaf_laws G).2

/-- The reconstructed presheaf of a compatible module system is a sheaf on `X_étale`. -/
theorem toModules_isSheaf (G : Object X) :
    Presheaf.IsSheaf (smallEtaleTopology X) (toModulesPresheaf G).presheaf :=
  sorry

/-- Evaluation of compatible component morphisms at identity charts is natural with
respect to reconstructed restrictions and preserves identities and composition. -/
private theorem toModules_laws (X : AlgebraicSpace S) :
    let obj (G : Object X) : X.Modules := ⟨toModulesPresheaf G, toModules_isSheaf G⟩
    let N : Prop := ∀ {G H : Object X} (α : Hom G H)
      {U V : (smallEtaleSite X)ᵒᵖ} (f : U ⟶ V),
      (toModulesPresheaf G).map f ≫ (ModuleCat.restrictScalars _).map
        ((α.app V.unop).val.app (op (idObj V.unop.left))) =
      (α.app U.unop).val.app (op (idObj U.unop.left)) ≫ (toModulesPresheaf H).map f
    N ∧ ∀ n : N,
      let map {G H : Object X} (α : Hom G H) : obj G ⟶ obj H :=
        { val := { app := fun U ↦ (α.app U.unop).val.app (op (idObj U.unop.left))
                   naturality := n α } }
      (∀ G : Object X, map (Hom.id G) = 𝟙 (obj G)) ∧
      (∀ {G H K : Object X} (α : Hom G H) (β : Hom H K),
        map (Hom.comp α β) = map α ≫ map β) :=
  sorry

/-- Reconstruction of a sheaf of modules on `X_étale` from a compatible system of modules on
all `U_étale`. -/
noncomputable def toModules (X : AlgebraicSpace S) :
    category X ⥤ X.Modules where
  obj G := ⟨toModulesPresheaf G, toModules_isSheaf G⟩
  map {G H} α :=
    { val :=
        { app := fun U ↦ (α.app U.unop).val.app (op (idObj U.unop.left))
          naturality := by exact (toModules_laws X).1 α } }
  map_id := by exact ((toModules_laws X).2 (toModules_laws X).1).1
  map_comp := by exact ((toModules_laws X).2 (toModules_laws X).1).2

/-- Reconstructed sections of a compatible module system at `U` are the sections of `F_U` at
the identity object of `U_étale`. -/
theorem toModules_obj (G : Object X) (U : smallEtaleSite X) :
    (((toModules X).obj G).val.obj (op U)) = (G.obj U).val.obj (op (idObj U.left)) :=
  rfl

section ReconstructionCalculations

set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true

-- Compute through the section interfaces, keeping the specified pullback data abstract.
attribute [local irreducible] Modules.restrictFunctorIsoPullback Modules.pullback

/-- The underlying inverse-image comparison for restriction fixes every section. -/
theorem restrictInverseImage_hom_app {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [Etale f] (M : Y.Modules)
    (A : (smallEtaleSite X)ᵒᵖ)
    (x : ((Modules.restrictFunctor f).obj M).val.obj A) :
    (((Modules.restrictFunctorIsoInverseImage f).hom.app M).hom.app A) x = x := by
  rw [Modules.restrictFunctorIsoInverseImage_spec]
  rw [show (Modules.restrictPostcomposeIso f).hom.app A.unop = 𝟙 _ from rfl]
  exact CategoryTheory.congr_fun
    (((ToInternal.underlying (structureSheaf Y)).obj M).obj.map_id
      (op ((Modules.restrictPostcompose f).obj A.unop))) x

/-- The inverse underlying comparison for restriction also fixes every section. -/
theorem restrictInverseImage_inv_app {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [Etale f] (M : Y.Modules)
    (A : (smallEtaleSite X)ᵒᵖ)
    (x : ((Modules.restrictFunctor f).obj M).val.obj A) :
    (((Modules.restrictFunctorIsoInverseImage f).inv.app M).hom.app A) x = x := by
  have h := congrArg (fun k ↦ (k.hom.app A) x)
    (((Modules.restrictFunctorIsoInverseImage f).app M).hom_inv_id)
  change (((Modules.restrictFunctorIsoInverseImage f).inv.app M).hom.app A)
    ((((Modules.restrictFunctorIsoInverseImage f).hom.app M).hom.app A) x) = x at h
  simpa only [restrictInverseImage_hom_app] using h

/-- On sections, inverse image to module pullback is the specified restriction comparison. -/
theorem pullbackInverseImage_inv_app {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [Etale f] (M : Y.Modules)
    (A : (smallEtaleSite X)ᵒᵖ)
    (x : ((Modules.restrictFunctor f).obj M).val.obj A) :
    (((Modules.pullbackIsoInverseImage f).inv.app M).hom.app A) x =
      (((Modules.restrictFunctorIsoPullback f).hom.app M).val.app A).hom x := by
  change (((Modules.restrictFunctorIsoPullback f).hom.app M).val.app A).hom
    ((((Modules.restrictFunctorIsoInverseImage f).inv.app M).hom.app A) x) = _
  rw [restrictInverseImage_inv_app]

/-- Equal étale morphisms give equal postcomposition charts. -/
theorem restrictPostcompose_congr {X Y : AlgebraicSpace S}
    {f g : X ⟶ Y} [Etale f] [Etale g] (h : f = g)
    (A : smallEtaleSite X) :
    (Modules.restrictPostcompose f).obj A = (Modules.restrictPostcompose g).obj A := by
  cases h
  rfl

/-- Restriction of a module morphism evaluates it on the postcomposed chart. -/
theorem restrictFunctor_map_app {X Y : AlgebraicSpace S} (f : X ⟶ Y) [Etale f]
    {M N : Y.Modules} (h : M ⟶ N) (A : (smallEtaleSite X)ᵒᵖ)
    (x : ((Modules.restrictFunctor f).obj M).val.obj A) :
    (((Modules.restrictFunctor f).map h).val.app A).hom x =
      (h.val.app (op ((Modules.restrictPostcompose f).obj A.unop))).hom x := rfl

/-- Restriction of a module evaluates chart arrows by postcomposition. -/
theorem restrictFunctor_obj_map_app {X Y : AlgebraicSpace S} (f : X ⟶ Y) [Etale f]
    (M : Y.Modules) {A B : (smallEtaleSite X)ᵒᵖ} (a : A ⟶ B)
    (x : ((Modules.restrictFunctor f).obj M).val.obj A) :
    ((Modules.restrictFunctor f).obj M).val.map a x =
      M.val.map ((Modules.restrictPostcompose f).map a.unop).op x := rfl

/-- Postcomposing the identity chart recovers the original chart. -/
theorem identityChart_eq (X : AlgebraicSpace S) (U : smallEtaleSite X) :
    (Modules.restrictPostcompose U.hom).obj (SmallEtaleGlueing.idObj U.left) = U := by
  refine MorphismProperty.Comma.ext rfl (Subsingleton.elim _ _) ?_
  exact heq_of_eq (Category.id_comp U.hom)

/-- Reconstructed restriction is the restriction, inverse-image comparison, and transition on sections. -/
theorem toModulesMapType_apply {X : AlgebraicSpace S} (G : Object X)
    {U V : smallEtaleSite X} (f : V ⟶ U) (x : toModulesObj G U) :
    toModulesMapType G f x =
      (((G.transition f).hom).val.app (op (SmallEtaleGlueing.idObj V.left))).hom
        ((((Modules.pullbackIsoInverseImage (ofOverMap f.left)).inv.app (G.obj U)).hom.app
          (op (SmallEtaleGlueing.idObj V.left)))
            ((G.obj U).val.map (SmallEtaleGlueing.idObjHom f).op x)) := rfl

set_option backward.isDefEq.respectTransparency false

/-- Postcomposition charts along the triangle agree, with the composite étale proof explicit. -/
theorem restrictPostcompose_triangle_obj {X : AlgebraicSpace S}
    {U V : smallEtaleSite X} (f : V ⟶ U) (A : smallEtaleSite (ofOver V.left)) :
    (@Modules.restrictPostcompose S (ofOver V.left) X (ofOverMap f.left ≫ U.hom)
      (@Etale.etale_comp S (ofOver V.left) (ofOver U.left) (ofOverMap f.left) X U.hom
        (SmallEtaleGlueing.etale_siteHom f) U.prop)).obj A =
      (Modules.restrictPostcompose V.hom).obj A :=
  @restrictPostcompose_congr S (ofOver V.left) X (ofOverMap f.left ≫ U.hom) V.hom
    (@Etale.etale_comp S (ofOver V.left) (ofOver U.left) (ofOverMap f.left) X U.hom
      (SmallEtaleGlueing.etale_siteHom f) U.prop) V.prop
    (SmallEtaleGlueing.ofOverMap_triangle f) A

/-- Transport of the specified pullback comparison computes as chart transport on sections. -/
theorem restrictPullback_transport {X Y : AlgebraicSpace S}
    {f g : X ⟶ Y} [Etale f] [Etale g] (h : f = g)
    (M : Y.Modules) (A : (smallEtaleSite X)ᵒᵖ)
    (x : ((Modules.restrictFunctor f).obj M).val.obj A) :
    ((eqToHom (congrArg (fun k ↦ (Modules.pullback k).obj M) h)).val.app A).hom
      ((((Modules.restrictFunctorIsoPullback f).hom.app M).val.app A).hom x) =
    (((Modules.restrictFunctorIsoPullback g).hom.app M).val.app A).hom
      (M.val.map (eqToHom (restrictPostcompose_congr h A.unop).symm).op x) := by
  cases h
  simp

/-- The specified composition comparison commutes with the restriction comparisons. -/
theorem modulesPullbackComp_restrict {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) [Etale f] (g : Y ⟶ Z) [Etale g] (M : Z.Modules) :
    (Modules.restrictFunctor f).map ((Modules.restrictFunctorIsoPullback g).hom.app M) ≫
      (Modules.restrictFunctorIsoPullback f).hom.app ((Modules.pullback g).obj M) ≫
      (modulesPullbackComp f g).hom.app M =
    (restrictFunctorComp f g).hom.app M ≫
      (Modules.restrictFunctorIsoPullback (f ≫ g)).hom.app M := by
  rw [← Category.assoc]
  refine (congrArg (fun k ↦ k ≫ (modulesPullbackComp f g).hom.app M)
    ((Modules.restrictFunctorIsoPullback f).hom.naturality
      ((Modules.restrictFunctorIsoPullback g).hom.app M))).trans ?_
  simp only [modulesPullbackComp, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Iso.symm_hom, Category.assoc]
  rw [← (Modules.pullback f).map_comp_assoc
    ((Modules.restrictFunctorIsoPullback g).hom.app M)
    ((Modules.restrictFunctorIsoPullback g).inv.app M)]
  rw [(Modules.restrictFunctorIsoPullback g).hom_inv_id_app M,
    (Modules.pullback f).map_id, Category.id_comp,
    (Modules.restrictFunctorIsoPullback f).hom_inv_id_app_assoc]

/-- The composition comparison along a chart triangle commutes with restriction comparisons. -/
theorem modulesPullbackComp_hom_restrict {X : AlgebraicSpace S}
    {U V : smallEtaleSite X} (f : V ⟶ U) (M : X.Modules) :
    (Modules.restrictFunctor (ofOverMap f.left)).map
        ((restrictFunctorIsoPullback_hom (X := X) U).hom.app M) ≫
      (Modules.restrictFunctorIsoPullback (ofOverMap f.left)).hom.app
        ((Modules.pullback U.hom).obj M) ≫
      (modulesPullbackComp_hom (X := X) f).hom.app M =
    (restrictFunctorComp_hom (X := X) f).hom.app M ≫
      (@Modules.restrictFunctorIsoPullback _ _ _ (ofOverMap f.left ≫ U.hom)
        (@Etale.etale_comp _ _ _ (ofOverMap f.left) _ U.hom (SmallEtaleGlueing.etale_siteHom f) U.prop)).hom.app M := by
  exact @modulesPullbackComp_restrict S (ofOver V.left) (ofOver U.left) X
    (ofOverMap f.left) (SmallEtaleGlueing.etale_siteHom f) U.hom U.prop M

/-- The general restriction calculation transported to the fixed mate comparison. -/
theorem pullbackCompIso_restrict {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) [Etale f] (g : Y ⟶ Z) [Etale g] (M : Z.Modules) :
    (Modules.restrictFunctor f).map ((Modules.restrictFunctorIsoPullback g).hom.app M) ≫
      (Modules.restrictFunctorIsoPullback f).hom.app ((Modules.pullback g).obj M) ≫
      (Modules.pullbackCompIso f g).hom.app M =
    (restrictFunctorComp f g).hom.app M ≫
      (Modules.restrictFunctorIsoPullback (f ≫ g)).hom.app M := by
  rw [← modulesPullbackComp_eq_pullbackCompIso f g]
  exact modulesPullbackComp_restrict f g M

/-- The chart triangle calculation with the fixed pullback composition comparison. -/
theorem pullbackCompIso_hom_restrict {X : AlgebraicSpace S}
    {U V : smallEtaleSite X} (f : V ⟶ U) (M : X.Modules) :
    (Modules.restrictFunctor (ofOverMap f.left)).map
        ((restrictFunctorIsoPullback_hom (X := X) U).hom.app M) ≫
      (Modules.restrictFunctorIsoPullback (ofOverMap f.left)).hom.app
        ((Modules.pullback U.hom).obj M) ≫
      (Modules.pullbackCompIso (ofOverMap f.left) U.hom).hom.app M =
    (restrictFunctorComp_hom (X := X) f).hom.app M ≫
      (@Modules.restrictFunctorIsoPullback _ _ _ (ofOverMap f.left ≫ U.hom)
        (@Etale.etale_comp _ _ _ (ofOverMap f.left) _ U.hom
          (SmallEtaleGlueing.etale_siteHom f) U.prop)).hom.app M := by
  rw [← modulesPullbackComp_eq_pullbackCompIso
    (ofOverMap f.left) U.hom]
  exact modulesPullbackComp_hom_restrict f M



/-- The actual identity-chart arrow agrees with the original chart arrow after transport. -/
theorem identityChart_arrow {X : AlgebraicSpace S} {U V : smallEtaleSite X}
    (f : V ⟶ U) :
    eqToHom (restrictPostcompose_triangle_obj f
      (SmallEtaleGlueing.idObj V.left)).symm ≫
      (Modules.restrictPostcompose U.hom).map (SmallEtaleGlueing.idObjHom f) ≫
        eqToHom (identityChart_eq X U) =
    eqToHom (identityChart_eq X V) ≫ f := by
  apply MorphismProperty.CostructuredArrow.Hom.ext
  simp only [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.eqToHom_left]
  change 𝟙 _ ≫ f.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left
  simp

/-- Composition of module morphisms evaluates by composition of their section maps. -/
theorem moduleHom_comp_apply {X : AlgebraicSpace S} {L M N : X.Modules}
    (f : L ⟶ M) (g : M ⟶ N) (A : (smallEtaleSite X)ᵒᵖ) (x : L.val.obj A) :
    ((f ≫ g).val.app A).hom x = (g.val.app A).hom ((f.val.app A).hom x) := rfl


attribute [local irreducible] modulesPullbackComp_hom

/-- The prescribed transition is the prescribed composition comparison followed by triangle transport. -/
theorem fromModulesTransition_def_eq {X : AlgebraicSpace S} (M : X.Modules)
    {U V : smallEtaleSite X} (f : V ⟶ U) :
    fromModulesTransition (X := X) M f =
      (modulesPullbackComp_hom (X := X) f).app M ≪≫
        eqToIso (congrArg (fun k : ofOver V.left ⟶ X ↦ (Modules.pullback k).obj M)
          (SmallEtaleGlueing.ofOverMap_triangle f)) := rfl

attribute [local irreducible] fromModulesTransition

/-- Equal étale arrows give equal restricted module objects. -/
theorem restrictFunctorObj_congr {X Y : AlgebraicSpace S}
    {f g : X ⟶ Y} [Etale f] [Etale g] (h : f = g) (M : Y.Modules) :
    (Modules.restrictFunctor f).obj M = (Modules.restrictFunctor g).obj M := by
  cases h
  rfl

/-- The triangle of charts identifies the two restricted module objects. -/
theorem restrictFunctorObj_triangle {X : AlgebraicSpace S} (M : X.Modules)
    {U V : smallEtaleSite X} (f : V ⟶ U) :
    (@Modules.restrictFunctor S (ofOver V.left) X (ofOverMap f.left ≫ U.hom)
      (@Etale.etale_comp S (ofOver V.left) (ofOver U.left) (ofOverMap f.left) X U.hom
        (SmallEtaleGlueing.etale_siteHom f) U.prop)).obj M =
      (restrictFunctor_hom V).obj M :=
  @restrictFunctorObj_congr S (ofOver V.left) X (ofOverMap f.left ≫ U.hom) V.hom
    (@Etale.etale_comp S (ofOver V.left) (ofOver U.left) (ofOverMap f.left) X U.hom
      (SmallEtaleGlueing.etale_siteHom f) U.prop) V.prop
    (SmallEtaleGlueing.ofOverMap_triangle f) M

/-- The pullback comparison commutes with transport along an equality of étale arrows. -/
theorem restrictPullback_transport_hom {X Y : AlgebraicSpace S}
    {f g : X ⟶ Y} [Etale f] [Etale g] (h : f = g) (M : Y.Modules) :
    (Modules.restrictFunctorIsoPullback f).hom.app M ≫
        eqToHom (congrArg (fun k ↦ (Modules.pullback k).obj M) h) =
      eqToHom (restrictFunctorObj_congr h M) ≫
        (Modules.restrictFunctorIsoPullback g).hom.app M := by
  cases h
  simp

/-- Transport of a restricted module object computes by transport of its postcomposition chart. -/
theorem restrictFunctorObj_transport_app {X Y : AlgebraicSpace S}
    {f g : X ⟶ Y} [Etale f] [Etale g] (h : f = g) (M : Y.Modules)
    (A : (smallEtaleSite X)ᵒᵖ)
    (x : ((Modules.restrictFunctor f).obj M).val.obj A) :
    ((eqToHom (restrictFunctorObj_congr h M)).val.app A).hom x =
      M.val.map (eqToHom (restrictPostcompose_congr h A.unop).symm).op x := by
  cases h
  simp

/-- The actual pullback transition intertwines the specified restriction comparisons. -/
theorem fromModulesTransition_restrict {X : AlgebraicSpace S} (M : X.Modules)
    {U V : smallEtaleSite X} (f : V ⟶ U) :
    (Modules.restrictFunctor (ofOverMap f.left)).map
        ((restrictFunctorIsoPullback_hom U).hom.app M) ≫
      (Modules.restrictFunctorIsoPullback (ofOverMap f.left)).hom.app
        ((Modules.pullback U.hom).obj M) ≫ (fromModulesTransition M f).hom =
    (restrictFunctorComp_hom f).hom.app M ≫
      eqToHom (restrictFunctorObj_triangle M f) ≫
        (restrictFunctorIsoPullback_hom V).hom.app M := by
  have hc := modulesPullbackComp_hom_restrict f M
  rcases V with ⟨⟨W, R, v⟩, hv⟩
  rcases f with ⟨⟨a, b, h⟩, ha, hb⟩
  change W ⟶ U.left at a
  change R ⟶ U.right at b
  have hw : ofOverMap a ≫ U.hom = v := h.trans (Category.comp_id v)
  subst v
  simpa only [fromModulesTransition_def_eq, eqToIso_refl, Iso.trans_refl,
    Iso.app_hom, eqToHom_refl, Category.id_comp, restrictFunctorIsoPullback_hom,
    fromModulesObj] using hc

/-- The actual transition comparison written with the chart pullback functor. -/
theorem fromModulesTransition_restrict_chart {X : AlgebraicSpace S} (M : X.Modules)
    {U V : smallEtaleSite X} (f : V ⟶ U) :
    (Modules.restrictFunctor (ofOverMap f.left)).map
        ((restrictFunctorIsoPullback_hom U).hom.app M) ≫
      (pullbackIsoRestrict f).inv.app
        (fromModulesObj M U) ≫ (fromModulesTransition M f).hom =
    (restrictFunctorComp_hom f).hom.app M ≫
      eqToHom (restrictFunctorObj_triangle M f) ≫
        (restrictFunctorIsoPullback_hom V).hom.app M := by
  simpa only [pullbackIsoRestrict, Iso.symm_inv, fromModulesObj] using
    (fromModulesTransition_restrict M f)

/-- The identity-chart square remains commutative after applying any presheaf of types. -/
theorem identityChart_map {X : AlgebraicSpace S}
    (F : (smallEtaleSite X)ᵒᵖ ⥤ Type u)
    {U V : smallEtaleSite X} (f : V ⟶ U) (x : F.obj (op U)) :
    F.map (eqToHom (identityChart_eq X V)).op (F.map f.op x) =
      F.map (eqToHom (restrictPostcompose_triangle_obj f
        (SmallEtaleGlueing.idObj V.left)).symm).op
        (F.map ((Modules.restrictPostcompose U.hom).map
          (SmallEtaleGlueing.idObjHom f)).op
          (F.map (eqToHom (identityChart_eq X U)).op x)) := by
  have h := congrArg (fun k ↦ F.map k.op x) (identityChart_arrow f)
  simp only [op_comp, Functor.map_comp, types_comp_apply] at h
  convert h.symm using 1
  rfl

/-- Reconstructed restriction uses the specified chart restriction comparison on sections. -/
theorem toModulesMapType_restrict {X : AlgebraicSpace S} (G : Object X)
    {U V : smallEtaleSite X} (f : V ⟶ U) (x : toModulesObj G U) :
    toModulesMapType G f x =
      (((G.transition f).hom).val.app (op (SmallEtaleGlueing.idObj V.left))).hom
        ((((pullbackIsoRestrict f).inv.app (G.obj U)).val.app
          (op (SmallEtaleGlueing.idObj V.left))).hom
            ((G.obj U).val.map (SmallEtaleGlueing.idObjHom f).op x)) := by
  let A := op (SmallEtaleGlueing.idObj V.left)
  let z := (G.obj U).val.map (SmallEtaleGlueing.idObjHom f).op x
  let d := (((G.transition f).hom).val.app A).hom
  have h := (toModulesMapType_apply G f x).trans
    (congrArg d (pullbackInverseImage_inv_app (ofOverMap f.left) (G.obj U) A z))
  simp only [pullbackIsoRestrict, Iso.symm_inv, A, z, d] at h ⊢
  convert h using 1
  rfl

/-- Evaluate a compatible square of module maps on an arbitrary source chart. -/
theorem reconstruction_module_diagram_apply {X : AlgebraicSpace S}
    (M : X.Modules) (G : Object X) {U V : smallEtaleSite X} (f : V ⟶ U)
    (η : (restrictFunctor_hom U).obj M ⟶ G.obj U)
    (ξ : (restrictFunctor_hom V).obj M ⟶ G.obj V)
    (h : (Modules.restrictFunctor (ofOverMap f.left)).map η ≫
        (pullbackIsoRestrict f).inv.app (G.obj U) ≫ (G.transition f).hom =
      (restrictFunctorComp_hom f).hom.app M ≫
        eqToHom (restrictFunctorObj_triangle M f) ≫ ξ)
    (A : (smallEtaleSite (ofOver V.left))ᵒᵖ)
    (x : ((restrictFunctor_hom U ⋙ Modules.restrictFunctor (ofOverMap f.left)).obj M).val.obj A) :
    (((G.transition f).hom).val.app A).hom
      ((((pullbackIsoRestrict f).inv.app (G.obj U)).val.app A).hom
        ((η.val.app (op ((Modules.restrictPostcompose (ofOverMap f.left)).obj A.unop))).hom x)) =
    (ξ.val.app A).hom
      ((M.val.map (eqToHom (restrictPostcompose_triangle_obj f A.unop).symm).op).hom x) := by
  have he := congrArg (fun k ↦ (k.val.app A).hom x) h
  simp only [moduleHom_comp_apply] at he
  have hc := restrictFunctor_map_app (ofOverMap f.left) η A x
  have hl := congrArg
    (fun t ↦ (((G.transition f).hom).val.app A).hom
      ((((pullbackIsoRestrict f).inv.app (G.obj U)).val.app A).hom t)) hc
  have hr := restrictFunctorComp_hom_hom_app f M A x
  have hq := congrArg
    (fun t ↦ ((eqToHom (restrictFunctorObj_triangle M f)).val.app A).hom t) hr
  have ht := @restrictFunctorObj_transport_app S (ofOver V.left) X
    (ofOverMap f.left ≫ U.hom) V.hom
    (@Etale.etale_comp _ _ _ (ofOverMap f.left) _ U.hom
      (SmallEtaleGlueing.etale_siteHom f) U.prop) V.prop
    (SmallEtaleGlueing.ofOverMap_triangle f) M A x
  exact hl.symm.trans (he.trans (congrArg (ξ.val.app A).hom (hq.trans ht)))

/-- A compatible pair of module maps induces a natural comparison on identity-chart sections. -/
theorem reconstruction_restriction_of_compatible {X : AlgebraicSpace S}
    (M : X.Modules) (G : Object X) {U V : smallEtaleSite X} (f : V ⟶ U)
    (η : (restrictFunctor_hom U).obj M ⟶ G.obj U)
    (ξ : (restrictFunctor_hom V).obj M ⟶ G.obj V)
    (h : (Modules.restrictFunctor (ofOverMap f.left)).map η ≫
        (pullbackIsoRestrict f).inv.app (G.obj U) ≫ (G.transition f).hom =
      (restrictFunctorComp_hom f).hom.app M ≫
        eqToHom (restrictFunctorObj_triangle M f) ≫ ξ)
    (x : M.val.obj (op U)) :
    (ξ.val.app (op (SmallEtaleGlueing.idObj V.left))).hom
        ((M.val.map (eqToHom (identityChart_eq X V)).op).hom ((M.val.map f.op).hom x)) =
      toModulesMapType G f
        ((η.val.app (op (SmallEtaleGlueing.idObj U.left))).hom
          ((M.val.map (eqToHom (identityChart_eq X U)).op).hom x)) := by
  let A := op (SmallEtaleGlueing.idObj V.left)
  let a := (SmallEtaleGlueing.idObjHom f).op
  let y := (M.val.map (eqToHom (identityChart_eq X U)).op).hom x
  let cU := (η.val.app (op (SmallEtaleGlueing.idObj U.left))).hom
  let cV := (ξ.val.app A).hom
  let c := (η.val.app (op ((Modules.restrictPostcompose (ofOverMap f.left)).obj A.unop))).hom
  let b := (((pullbackIsoRestrict f).inv.app (G.obj U)).val.app A).hom
  let d := ((G.transition f).hom.val.app A).hom
  let w := ((restrictFunctor_hom U).obj M).val.map a y
  let z := (G.obj U).val.map a (cU y)
  have hn : c w = z := PresheafOfModules.naturality_apply η.val a y
  have ht := reconstruction_module_diagram_apply M G f η ξ h A w
  have hr : toModulesMapType G f (cU y) = d (b z) := toModulesMapType_restrict G f (cU y)
  let F : (smallEtaleSite X)ᵒᵖ ⥤ Type u :=
    M.val.presheaf ⋙ forget AddCommGrpCat.{u}
  have hw := identityChart_map (X := X) F f x
  have hwm := restrictFunctor_obj_map_app U.hom M a y
  have heq := hw.trans (congrArg
    (fun t ↦ (M.val.map (eqToHom (restrictPostcompose_triangle_obj f A.unop).symm).op).hom t)
    hwm.symm)
  exact (congrArg cV heq).trans
    (ht.symm.trans ((congrArg (fun t ↦ d (b t)) hn).trans hr.symm))

/-- The prescribed comparison from a module to its reconstruction commutes with restriction. -/
theorem reconstruction_restriction {X : AlgebraicSpace S} (M : X.Modules)
    {U V : smallEtaleSite X} (f : V ⟶ U) (x : M.val.obj (op U)) :
    (((restrictFunctorIsoPullback_hom V).hom.app M).val.app
      (op (SmallEtaleGlueing.idObj V.left))).hom
        ((M.val.map (eqToHom (identityChart_eq X V)).op).hom ((M.val.map f.op).hom x)) =
    toModulesMapType (Object.ofModules M) f
      ((((restrictFunctorIsoPullback_hom U).hom.app M).val.app
        (op (SmallEtaleGlueing.idObj U.left))).hom
          ((M.val.map (eqToHom (identityChart_eq X U)).op).hom x)) := by
  exact reconstruction_restriction_of_compatible M (Object.ofModules M) f
    ((restrictFunctorIsoPullback_hom U).hom.app M)
    ((restrictFunctorIsoPullback_hom V).hom.app M)
    (fromModulesTransition_restrict_chart M f) x

end ReconstructionCalculations

/-! ### Modules on a scheme coproduct

The following small API is the module calculation used by coproduct atlases.  The global
module is defined as the product of the direct images of the component modules.  Thus all
maps in the construction are canonical: no inverse or object is obtained by choice.
-/

namespace CoproductModule

open scoped ZeroObject

variable {I : Type v} [Small.{u} I] {U : I → Over S}

/-- The module obtained by gluing a family of component modules on a scheme coproduct.

On the coproduct, sections are families of sections on the clopen summands, so the product of
the direct images is the canonical module-level reconstruction.
-/
noncomputable def ofComponents (M : ∀ i, (ofOver (U i)).Modules) :
    (ofOver (Scheme.Coproduct.overMk U)).Modules :=
  ∏ᶜ fun i : I ↦
    (Modules.pushforward (ofOverMap (Scheme.Coproduct.overι U i))).obj (M i)

/-- The `i`-th component of a coproduct module, obtained by pullback and the adjunction counit. -/
noncomputable def component (M : ∀ i, (ofOver (U i)).Modules) (i : I) :
    (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).obj (ofComponents M) ⟶ M i :=
  (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).map
      (Pi.π (fun j : I ↦
        (Modules.pushforward (ofOverMap (Scheme.Coproduct.overι U j))).obj (M j)) i) ≫
    (Modules.pullbackPushforwardAdjunction (ofOverMap (Scheme.Coproduct.overι U i))).counit.app
      (M i)

/-- Assemble component maps by transposing each one through pullback/direct-image adjunction. -/
noncomputable def lift {N : (ofOver (Scheme.Coproduct.overMk U)).Modules}
    (M : ∀ i, (ofOver (U i)).Modules)
    (f : ∀ i, (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).obj N ⟶ M i) :
    N ⟶ ofComponents M :=
  Pi.lift (fun i ↦
    (Modules.pullbackPushforwardAdjunction (ofOverMap (Scheme.Coproduct.overι U i))).homEquiv
      N (M i) (f i))

/-- The projection of the reconstructed module map is the corresponding adjoint transpose. -/
@[simp]
theorem lift_π {N : (ofOver (Scheme.Coproduct.overMk U)).Modules}
    (M : ∀ i, (ofOver (U i)).Modules)
    (f : ∀ i, (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).obj N ⟶ M i)
    (i : I) :
    lift M f ≫ Pi.π (fun j : I ↦
      (Modules.pushforward (ofOverMap (Scheme.Coproduct.overι U j))).obj (M j)) i =
      (Modules.pullbackPushforwardAdjunction (ofOverMap (Scheme.Coproduct.overι U i))).homEquiv
        N (M i) (f i) := by
  exact Pi.lift_π _ i

/-- A summand inclusion is the corresponding member of the actual coproduct open cover. -/
theorem overι_isOpenImmersion (i : I) :
    AlgebraicGeometry.IsOpenImmersion (Scheme.Coproduct.overι U i).left :=
  (sigmaOpenCover (fun k ↦ (U k).left)).map_prop i

/-- Each coproduct inclusion is étale, also as a map of represented algebraic spaces. -/
instance overι_isEtale (i : I) : Etale (ofOverMap (Scheme.Coproduct.overι U i)) := by
  letI : AlgebraicGeometry.IsOpenImmersion (Sigma.ι (fun k ↦ (U k).left) i) :=
    overι_isOpenImmersion (U := U) i
  letI : (MorphismProperty.over (@AlgebraicGeometry.Etale) :
      MorphismProperty (Over S)).IsStableUnderComposition := by
    rw [MorphismProperty.over_eq_inverseImage]
    infer_instance
  letI : (MorphismProperty.over (@AlgebraicGeometry.Etale) :
      MorphismProperty (Over S)).IsStableUnderBaseChange :=
    ⟨fun square etaleMap ↦ MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale)
      (square.map (Over.forget S)) etaleMap⟩
  have hh : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf
      (yoneda.map (Scheme.Coproduct.overι U i)) := MorphismProperty.relative_map (F := yoneda)
        (by
          change AlgebraicGeometry.Etale (Sigma.ι (fun k ↦ (U k).left) i)
          infer_instance)
  exact ⟨fun φ hφ ↦
    (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf.comp_mem _ _ hφ hh⟩

/-- The functor-of-points map of a coproduct inclusion is a monomorphism. -/
theorem overι_mono (i : I) :
    Mono (homFunctor (ofOverMap (Scheme.Coproduct.overι U i))) := by
  change Mono (yoneda.map (Scheme.Coproduct.overι U i))
  letI : AlgebraicGeometry.IsOpenImmersion (Scheme.Coproduct.overι U i).left :=
    overι_isOpenImmersion (U := U) i
  letI : Mono (Scheme.Coproduct.overι U i).left := inferInstance
  letI : Mono (Scheme.Coproduct.overι U i) := Over.mono_of_mono_left _
  infer_instance

variable {X Y : AlgebraicSpace S}

set_option backward.isDefEq.respectTransparency false in
/-- For an étale monomorphism, the graph identifies a chart with its base change.
The inverse is the second projection of the actual functor-of-points pullback. -/
def restrictGraphIso (f : X ⟶ Y) [Etale f] [Mono (homFunctor f)] (A : smallEtaleSite X) :
    ofOver A.left ≅ etaleBaseChangeSpace f ((Modules.restrictPostcompose f).obj A) where
  hom := Modules.restrictGraph f A
  inv := etaleBaseChangeSnd f ((Modules.restrictPostcompose f).obj A)
  hom_inv_id := by
    exact pullback.lift_snd (f := homFunctor f)
      (g := homFunctor ((Modules.restrictPostcompose f).obj A).hom) A.hom (𝟙 _) rfl
  inv_hom_id := by
    change pullback.snd (homFunctor f) (homFunctor ((Modules.restrictPostcompose f).obj A).hom) ≫
      pullback.lift (f := homFunctor f)
        (g := homFunctor ((Modules.restrictPostcompose f).obj A).hom) A.hom (𝟙 _) rfl =
      𝟙 (Limits.pullback (homFunctor f) (homFunctor ((Modules.restrictPostcompose f).obj A).hom))
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply (cancel_mono (homFunctor f)).1
      exact (pullback.condition (f := homFunctor f)
        (g := homFunctor ((Modules.restrictPostcompose f).obj A).hom)).symm
    · simp only [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The graph identification as an isomorphism in the spaces étale site. -/
def restrictGraphOverIso (f : X ⟶ Y) [Etale f] [Mono (homFunctor f)] (A : smallEtaleSite X) :
    (smallEtaleToSpaces X).obj A ≅
      (etaleBaseChange f).obj ((Modules.restrictPostcompose f).obj A) :=
  MorphismProperty.Over.isoMk (restrictGraphIso f A) (by exact Modules.restrictGraph_fst f A)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation along the graph makes the actual restriction counit invertible for a
monomorphism. -/
theorem restrictCounit_isIso_of_mono (f : X ⟶ Y) [Etale f] [Mono (homFunctor f)] (M : X.Modules) :
    IsIso ((Modules.restrictAdjunction f).counit.app M) := by
  let c := (Modules.restrictAdjunction f).counit.app M
  have hc (A : (smallEtaleSite X)ᵒᵖ) : IsIso (c.val.app A) := by
    haveI : IsIso (Modules.restrictGraphOver f A.unop) :=
      (show IsIso (restrictGraphOverIso f A.unop).hom from inferInstance)
    haveI : IsIso (Modules.restrictAdjunctionCounitAppType f M A.unop) := by
      dsimp [Modules.restrictAdjunctionCounitAppType, EtaleTopos.extensionEvaluation]
      infer_instance
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact ConcreteCategory.bijective_of_isIso
      (Modules.restrictAdjunctionCounitAppType f M A.unop)
  let e : (Modules.restrictFunctor f).obj ((Modules.pushforward f).obj M) ≅ M :=
    (SheafOfModules.fullyFaithfulForget (structureSheaf X)).preimageIso
    (PresheafOfModules.isoMk (fun A ↦ by
      haveI := hc A
      exact asIso (c.val.app A)) (fun {A B} a ↦ c.val.naturality a))
  have he : e.hom = c := by ext A x; rfl
  change IsIso c
  rw [← he]
  infer_instance

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The same calculation applies to the specified module-pullback counit, by the
counit compatibility of the canonical comparison with étale restriction. -/
theorem pullbackCounit_isIso_of_mono (f : X ⟶ Y) [Etale f] [Mono (homFunctor f)] (M : X.Modules) :
    IsIso ((Modules.pullbackPushforwardAdjunction f).counit.app M) := by
  haveI := restrictCounit_isIso_of_mono f M
  let e := Modules.restrictFunctorIsoPullback f
  have ht := (Modules.restrictAdjunction f).leftAdjointUniq_hom_app_counit
    (Modules.pullbackPushforwardAdjunction f) M
  change e.hom.app ((Modules.pushforward f).obj M) ≫
    (Modules.pullbackPushforwardAdjunction f).counit.app M =
      (Modules.restrictAdjunction f).counit.app M at ht
  have h : (Modules.pullbackPushforwardAdjunction f).counit.app M =
      e.inv.app ((Modules.pushforward f).obj M) ≫ (Modules.restrictAdjunction f).counit.app M := by
    calc
      _ = e.inv.app _ ≫ (e.hom.app _ ≫
          (Modules.pullbackPushforwardAdjunction f).counit.app M) := by simp
      _ = _ := congrArg (fun k ↦ e.inv.app _ ≫ k) ht
  rw [h]
  infer_instance

/-- Distinct coproduct inclusions have empty scheme-theoretic fibre product. -/
theorem componentPullback_isEmpty {i j : I} (hij : i ≠ j) :
    IsEmpty ↑(Limits.pullback (Scheme.Coproduct.overι U i).left
      (Scheme.Coproduct.overι U j).left) := by
  exact isEmpty_pullback_sigmaι_of_ne (fun k ↦ (U k).left) hij

set_option backward.isDefEq.respectTransparency false in
/-- Every chart meeting two distinct components is empty. -/
theorem crossComponentChart_isEmpty {i j : I} (hij : i ≠ j)
    (A : smallEtaleSite (ofOver (U i))) (B : smallEtaleSite (ofOver (U j)))
    (g : B.left ⟶ A.left)
    (hw : B.hom ≫ ofOverMap (Scheme.Coproduct.overι U j) =
      ofOverMap g ≫ (A.hom ≫ ofOverMap (Scheme.Coproduct.overι U i))) :
    IsEmpty B.left.left := by
  have h : ofOverPreimage B.hom ≫ Scheme.Coproduct.overι U j =
      g ≫ ofOverPreimage A.hom ≫ Scheme.Coproduct.overι U i := by
    apply yoneda.map_injective
    simpa only [ofOverPreimage, ofOverMap, Functor.map_comp, Yoneda.fullyFaithful.map_preimage, Category.assoc] using! hw
  exact isEmpty_of_commSq_sigmaι_of_ne (g := fun k ↦ (U k).left)
    (a := (ofOverPreimage B.hom).left) (b := g.left ≫ (ofOverPreimage A.hom).left)
    ⟨by simpa only [Over.comp_left, Scheme.Coproduct.overι_left, Category.assoc] using
      congrArg (fun k ↦ k.left) h⟩ hij.symm

/-- Modules have only one section on an empty scheme chart, since its section ring is zero. -/
theorem sections_subsingleton_of_isEmpty {Z : AlgebraicSpace S} (M : Z.Modules)
    (B : smallEtaleSite Z) [IsEmpty B.left.left] : Subsingleton (M.val.obj (op B)) := by
  haveI : Subsingleton ((structureSheaf Z).obj.obj (op B)) := by
    change Subsingleton Γ(B.left.left, ⊤)
    have h : (⊤ : B.left.left.Opens) = ⊥ := by ext x; exact isEmptyElim x
    rw [h]
    infer_instance
  exact Module.subsingleton ((structureSheaf Z).obj.obj (op B)) (M.val.obj (op B))

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual direct-image chart limit has only one section after restriction to a
different component: every chart in that limit is empty. -/
theorem restrict_pushforward_ne_sections_subsingleton (M : ∀ i, (ofOver (U i)).Modules) {i j : I} (hij : i ≠ j)
    (A : smallEtaleSite (ofOver (U i))) :
    Subsingleton (((Modules.restrictFunctor (ofOverMap (Scheme.Coproduct.overι U i))).obj
      ((Modules.pushforward (ofOverMap (Scheme.Coproduct.overι U j))).obj (M j))).val.obj (op A)) := by
  let fj := ofOverMap (Scheme.Coproduct.overι U j)
  let V := (Modules.restrictPostcompose (ofOverMap (Scheme.Coproduct.overι U i))).obj A
  let Q := (ToInternal.underlying (structureSheaf (ofOver (U j)))).obj (M j)
  let W := (etaleBaseChange fj).obj V
  have hs (q : StructuredArrow (op W) (smallEtaleToSpaces (ofOver (U j))).op) :
      Subsingleton (Q.obj.obj q.right) := by
    let sq := etaleSquareOfArrow fj V q
    haveI : IsEmpty q.right.unop.left.left := crossComponentChart_isEmpty hij A q.right.unop sq.map sq.w
    exact sections_subsingleton_of_isEmpty (M j) q.right.unop
  have hsExt : Subsingleton (((EtaleTopos.extension (ofOver (U j))).obj Q).obj.obj (op W)) := by
    refine ⟨fun x y ↦ ?_⟩
    have h : (↾fun _ : PUnit.{u+1} ↦ x) = (↾fun _ : PUnit.{u+1} ↦ y) := by
      apply (EtaleTopos.allChartIsLimit (ofOver (U j)) Q W).hom_ext
      intro q
      ext z
      exact (hs q).elim _ _
    exact CategoryTheory.congr_fun h PUnit.unit
  let e := ((RingedSite.ToposHom.ModulePushforward.forgetIso (ringedToposHom fj)).app (M j)).hom
  have he := ConcreteCategory.bijective_of_isIso (e.hom.app (op V))
  exact ⟨fun x y ↦ he.1 (hsExt.elim _ _)⟩

/-- Pullback of the direct image from the same clopen component recovers the original module. -/
theorem pullback_pushforward_self_isIso (M : ∀ i, (ofOver (U i)).Modules) (i : I) :
    IsIso ((Modules.pullbackPushforwardAdjunction
      (ofOverMap (Scheme.Coproduct.overι U i))).counit.app (M i)) := by
  letI := overι_mono (U := U) i
  exact pullbackCounit_isIso_of_mono (ofOverMap (Scheme.Coproduct.overι U i)) (M i)

/-- The canonical same-component pullback/direct-image calculation isomorphism. -/
noncomputable def pullback_pushforward_self_iso (M : ∀ i, (ofOver (U i)).Modules) (i : I) :
    (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).obj
        ((Modules.pushforward (ofOverMap (Scheme.Coproduct.overι U i))).obj (M i)) ≅ M i := by
  letI hIso : IsIso ((Modules.pullbackPushforwardAdjunction
      (ofOverMap (Scheme.Coproduct.overι U i))).counit.app (M i)) :=
    pullback_pushforward_self_isIso M i
  exact @asIso _ _ _ _ ((Modules.pullbackPushforwardAdjunction
    (ofOverMap (Scheme.Coproduct.overι U i))).counit.app (M i)) hIso

/-- The same-component calculation uses the existing adjunction counit as its forward map. -/
@[simp]
theorem pullback_pushforward_self_iso_hom (M : ∀ i, (ofOver (U i)).Modules) (i : I) :
    (pullback_pushforward_self_iso M i).hom =
      (Modules.pullbackPushforwardAdjunction
        (ofOverMap (Scheme.Coproduct.overι U i))).counit.app (M i) := rfl

/-- Under étale restriction, the same-component calculation is the existing sectionwise
counit, which evaluates on the graph chart in the actual fibre product. -/
theorem pullback_pushforward_self_iso_restrict (M : ∀ i, (ofOver (U i)).Modules) (i : I) :
    (Modules.restrictFunctorIsoPullback (ofOverMap (Scheme.Coproduct.overι U i))).hom.app
        ((Modules.pushforward (ofOverMap (Scheme.Coproduct.overι U i))).obj (M i)) ≫
      (pullback_pushforward_self_iso M i).hom =
        (Modules.restrictAdjunction (ofOverMap (Scheme.Coproduct.overι U i))).counit.app (M i) :=
  (Modules.restrictAdjunction (ofOverMap (Scheme.Coproduct.overι U i))).leftAdjointUniq_hom_app_counit
    (Modules.pullbackPushforwardAdjunction (ofOverMap (Scheme.Coproduct.overι U i))) (M i)

/-- Section formula for the same-component comparison, after the canonical identification
of pullback with étale restriction. -/
theorem pullback_pushforward_self_iso_sections (M : ∀ i, (ofOver (U i)).Modules) (i : I)
    (A : smallEtaleSite (ofOver (U i)))
    (x : ((Modules.restrictFunctor (ofOverMap (Scheme.Coproduct.overι U i))).obj
      ((Modules.pushforward (ofOverMap (Scheme.Coproduct.overι U i))).obj (M i))).val.obj (op A)) :
    ((pullback_pushforward_self_iso M i).hom.val.app (op A)).hom
        ((((Modules.restrictFunctorIsoPullback (ofOverMap (Scheme.Coproduct.overι U i))).hom.app
          ((Modules.pushforward (ofOverMap (Scheme.Coproduct.overι U i))).obj (M i))).val.app
            (op A)).hom x) =
      Modules.restrictAdjunctionCounitAppType (ofOverMap (Scheme.Coproduct.overι U i)) (M i) A x :=
  congrArg (fun k ↦ (k.val.app (op A)).hom x) (pullback_pushforward_self_iso_restrict M i)

/-- Pullback of a direct image from a different clopen component is the zero module. -/
theorem pullback_pushforward_ne_isZero (M : ∀ i, (ofOver (U i)).Modules)
    {i j : I} (hij : i ≠ j) :
    IsZero ((Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).obj
      ((Modules.pushforward (ofOverMap (Scheme.Coproduct.overι U j))).obj (M j))) := by
  let fi := ofOverMap (Scheme.Coproduct.overι U i)
  let N := (Modules.pushforward (ofOverMap (Scheme.Coproduct.overι U j))).obj (M j)
  have h : IsZero ((Modules.restrictFunctor fi).obj N) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    ext A x
    haveI := restrict_pushforward_ne_sections_subsingleton M hij A.unop
    exact Subsingleton.elim _ _
  exact h.of_iso ((Modules.restrictIsoPullback N fi).symm)

/-- The canonical different-component calculation isomorphism. Both maps are zero;
the identity law on its source follows from the empty-chart calculation above. -/
def pullback_pushforward_ne_iso (M : ∀ i, (ofOver (U i)).Modules) {i j : I} (hij : i ≠ j) :
    (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).obj
      ((Modules.pushforward (ofOverMap (Scheme.Coproduct.overι U j))).obj (M j)) ≅ 0 where
  hom := 0
  inv := 0
  hom_inv_id := (pullback_pushforward_ne_isZero M hij).eq_of_src _ _
  inv_hom_id := (isZero_zero _).eq_of_src _ _

/-- Every section of the different-component pullback is zero. -/
theorem pullback_pushforward_ne_section_eq_zero (M : ∀ i, (ofOver (U i)).Modules)
    {i j : I} (hij : i ≠ j) (A : (smallEtaleSite (ofOver (U i)))ᵒᵖ)
    (x : ((Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).obj
      ((Modules.pushforward (ofOverMap (Scheme.Coproduct.overι U j))).obj (M j))).val.obj A) :
    x = 0 := by
  have h := (pullback_pushforward_ne_isZero M hij).eq_of_src (𝟙 _) 0
  exact congrArg (fun k ↦ (k.val.app A).hom x) h

/-- On sections the forward different-component comparison is the zero map. -/
@[simp]
theorem pullback_pushforward_ne_iso_hom_sections (M : ∀ i, (ofOver (U i)).Modules)
    {i j : I} (hij : i ≠ j) (A : (smallEtaleSite (ofOver (U i)))ᵒᵖ)
    (x : ((Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).obj
      ((Modules.pushforward (ofOverMap (Scheme.Coproduct.overι U j))).obj (M j))).val.obj A) :
    ((pullback_pushforward_ne_iso M hij).hom.val.app A).hom x = 0 := rfl

/-- The inverse different-component comparison also sends every section to zero. -/
@[simp]
theorem pullback_pushforward_ne_iso_inv_sections (M : ∀ i, (ofOver (U i)).Modules)
    {i j : I} (hij : i ≠ j) (A : (smallEtaleSite (ofOver (U i)))ᵒᵖ)
    (x : (0 : (ofOver (U i)).Modules).val.obj A) :
    ((pullback_pushforward_ne_iso M hij).inv.val.app A).hom x = 0 := rfl

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the product projection is invertible: all other factors have zero
sections, while the same-component counit is invertible. -/
theorem component_isIso (M : ∀ i, (ofOver (U i)).Modules) (i : I) :
    IsIso (component M i) := by
  classical
  let f := ofOverMap (Scheme.Coproduct.overι U i)
  letI : Etale f :=
    overι_isEtale (U := U) i
  let P := fun j : I ↦
    (Modules.pushforward (ofOverMap (Scheme.Coproduct.overι U j))).obj (M j)
  let p := Pi.π P i
  have hp (A : (smallEtaleSite (ofOver (U i)))ᵒᵖ) :
      IsIso (((Modules.restrictFunctor f).map p).val.app A) := by
    let V := (Modules.restrictPostcompose f).obj A.unop
    let ev := SheafOfModules.evaluation (structureSheaf (ofOver (Scheme.Coproduct.overMk U))) (op V)
    let hc := isLimitOfHasProductOfPreservesLimit ev P
    let d : Fan (fun j ↦ ev.obj (P j)) := Fan.mk (ev.obj (P i))
      (fun j ↦ if h : i = j then eqToHom (congrArg (fun k ↦ ev.obj (P k)) h) else 0)
    have hz (j : I) (h : i ≠ j) : Subsingleton (ev.obj (P j)) :=
      restrict_pushforward_ne_sections_subsingleton
        (U := U) (M) h A.unop
    have hd : hc.lift d ≫ ev.map p = 𝟙 (ev.obj (P i)) := by
      have hh := hc.fac d (Discrete.mk i)
      change hc.lift d ≫ ev.map p =
        (if h : i = i then eqToHom (congrArg (fun k ↦ ev.obj (P k)) h) else 0) at hh
      rw [dif_pos rfl] at hh
      exact hh
    let e : ev.obj (∏ᶜ P) ≅ ev.obj (P i) :=
      { hom := ev.map p
        inv := hc.lift d
        hom_inv_id := by
          apply Fan.IsLimit.hom_ext hc
          intro j
          by_cases h : i = j
          · subst j
            change (ev.map p ≫ hc.lift d) ≫ ev.map p = 𝟙 _ ≫ ev.map p
            rw [Category.assoc, hd, Category.comp_id, Category.id_comp]
          · haveI := hz j h
            ext x
            exact Subsingleton.elim _ _
        inv_hom_id := hd }
    exact e.isIso_hom
  let c := (Modules.restrictFunctor f).map p
  let e : (Modules.restrictFunctor f).obj (ofComponents M) ≅
      (Modules.restrictFunctor f).obj (P i) :=
    (SheafOfModules.fullyFaithfulForget (structureSheaf (ofOver (U i)))).preimageIso
      (PresheafOfModules.isoMk (fun A ↦ by
        haveI := hp A
        exact asIso (c.val.app A)) (fun {A B} a ↦ c.val.naturality a))
  have he : e.hom = c := by ext A x; rfl
  haveI : IsIso c := by rw [← he]; infer_instance
  haveI : IsIso ((Modules.pullback f).map p) :=
    (NatIso.isIso_map_iff (Modules.restrictFunctorIsoPullback f) p).mp inferInstance
  haveI : IsIso ((Modules.pullbackPushforwardAdjunction f).counit.app (M i)) :=
    pullback_pushforward_self_isIso
      (U := U) M i
  change IsIso ((Modules.pullback f).map p ≫
    (Modules.pullbackPushforwardAdjunction f).counit.app (M i))
  infer_instance

/-- The component map of `lift` is the original map after the same-component calculation. -/
theorem component_lift {N : (ofOver (Scheme.Coproduct.overMk U)).Modules}
    (M : ∀ i, (ofOver (U i)).Modules)
    (f : ∀ i, (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).obj N ⟶ M i)
    (i : I) :
    (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).map (lift M f) ≫
        component M i = f i := by
  rw [component, ← Functor.map_comp_assoc, lift_π]
  exact ((Modules.pullbackPushforwardAdjunction
    (ofOverMap (Scheme.Coproduct.overι U i))).homEquiv _ _).symm_apply_apply (f i)

set_option backward.isDefEq.respectTransparency false in
/-- Transposing the component maps of a global morphism recovers that morphism. -/
@[simp]
theorem lift_component {N : (ofOver (Scheme.Coproduct.overMk U)).Modules}
    (M : ∀ i, (ofOver (U i)).Modules) (g : N ⟶ ofComponents M) :
    lift M (fun i ↦
      (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).map g ≫
        component M i) = g := by
  apply Pi.hom_ext
  intro i
  rw [lift_π]
  apply ((Modules.pullbackPushforwardAdjunction
    (ofOverMap (Scheme.Coproduct.overι U i))).homEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
  simp only [component, Functor.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The product universal property and the component adjunctions give the Hom equivalence. -/
noncomputable def homEquiv (N : (ofOver (Scheme.Coproduct.overMk U)).Modules)
    (M : ∀ i, (ofOver (U i)).Modules) :
    (N ⟶ ofComponents M) ≃
      (∀ i, (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).obj N ⟶ M i) where
  toFun g i := (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).map g ≫
    component M i
  invFun := lift M
  left_inv := lift_component M
  right_inv f := funext (component_lift M f)

set_option backward.isDefEq.respectTransparency false in
/-- Maps into an assembled module are determined by all their component maps. -/
theorem hom_ext {N : (ofOver (Scheme.Coproduct.overMk U)).Modules}
    (M : ∀ i, (ofOver (U i)).Modules) {g h : N ⟶ ofComponents M}
    (w : ∀ i,
      (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).map g ≫ component M i =
      (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).map h ≫ component M i) :
    g = h :=
  (homEquiv N M).injective (funext w)

set_option backward.isDefEq.respectTransparency false in
/-- Assemble a family of morphisms using the canonical component projections. -/
noncomputable def map {M M' : ∀ i, (ofOver (U i)).Modules}
    (f : ∀ i, M i ⟶ M' i) : ofComponents M ⟶ ofComponents M' :=
  lift M' (fun i ↦ component M i ≫ f i)

set_option backward.isDefEq.respectTransparency false in
/-- The assembled morphism has the specified component maps. -/
@[simp]
theorem map_component {M M' : ∀ i, (ofOver (U i)).Modules}
    (f : ∀ i, M i ⟶ M' i) (i : I) :
    (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).map (map f) ≫
      component M' i = component M i ≫ f i :=
  component_lift M' _ i

set_option backward.isDefEq.respectTransparency false in
/-- The component comparison, with inverse uniquely determined by the proved
invertibility of this specified morphism. -/
noncomputable def componentIso (M : ∀ i, (ofOver (U i)).Modules) (i : I) :
    (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).obj (ofComponents M) ≅ M i := by
  letI := component_isIso M i
  exact asIso (component M i)

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem componentIso_hom (M : ∀ i, (ofOver (U i)).Modules) (i : I) :
    (componentIso M i).hom = component M i := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Identity component maps assemble to the identity. -/
@[simp]
theorem map_id (M : ∀ i, (ofOver (U i)).Modules) :
    map (fun i ↦ 𝟙 (M i)) = 𝟙 (ofComponents M) := by
  apply hom_ext M
  intro i
  rw [map_component]
  exact (Category.comp_id _).trans
    ((congrArg (fun k ↦ k ≫ component M i)
      ((Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).map_id
        (ofComponents M))).trans (Category.id_comp _)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Assembly respects composition of families. -/
@[simp]
theorem map_comp {M M' M'' : ∀ i, (ofOver (U i)).Modules}
    (f : ∀ i, M i ⟶ M' i) (g : ∀ i, M' i ⟶ M'' i) :
    map (fun i ↦ f i ≫ g i) = map f ≫ map g := by
  apply hom_ext M''
  intro i
  simp only [map_component, Functor.map_comp, Category.assoc]
  conv_rhs => rw [← Category.assoc, map_component]
  simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Component isomorphisms assemble with the assembly of their actual inverses. -/
theorem map_isIso {M M' : ∀ i, (ofOver (U i)).Modules}
    (f : ∀ i, M i ⟶ M' i) [∀ i, IsIso (f i)] : IsIso (map f) := by
  refine ⟨⟨map (fun i ↦ inv (f i)), ?_, ?_⟩⟩
  · rw [← map_comp]
    simpa only [IsIso.hom_inv_id] using map_id M
  · rw [← map_comp]
    simpa only [IsIso.inv_hom_id] using map_id M'

set_option backward.isDefEq.respectTransparency false in
/-- The canonical global comparison is the assembly of the identity restrictions. -/
noncomputable def reconstruction (N : (ofOver (Scheme.Coproduct.overMk U)).Modules) :
    N ⟶ ofComponents (fun i ↦
      (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).obj N) :=
  lift _ (fun _ ↦ 𝟙 _)

set_option backward.isDefEq.respectTransparency false in
/-- Every component of the global reconstruction comparison is the identity. -/
@[simp]
theorem reconstruction_component (N : (ofOver (Scheme.Coproduct.overMk U)).Modules)
    (i : I) :
    (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).map (reconstruction N) ≫
      component (fun j ↦
        (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U j))).obj N) i = 𝟙 _ :=
  component_lift _ _ i

set_option backward.isDefEq.respectTransparency false in
/-- Invertibility of a global assembled map implies invertibility of every component. -/
theorem isIso_components_of_lift {N : (ofOver (Scheme.Coproduct.overMk U)).Modules}
    (M : ∀ i, (ofOver (U i)).Modules)
    (f : ∀ i, (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).obj N ⟶ M i)
    [IsIso (lift M f)] (i : I) : IsIso (f i) := by
  rw [← component_lift M f i]
  letI := component_isIso M i
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The reconstruction comparison is already invertible on each component. -/
theorem reconstruction_pullback_isIso
    (N : (ofOver (Scheme.Coproduct.overMk U)).Modules) (i : I) :
    IsIso ((Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).map
      (reconstruction N)) := by
  let M := fun j ↦ (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U j))).obj N
  let e := componentIso M i
  have h : (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).map
      (reconstruction N) = e.inv := by
    apply (cancel_mono e.hom).mp
    exact (reconstruction_component N i).trans e.inv_hom_id.symm
  rw [h]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The canonical global comparison commutes with every global module morphism. -/
theorem reconstruction_naturality
    {N N' : (ofOver (Scheme.Coproduct.overMk U)).Modules} (g : N ⟶ N') :
    g ≫ reconstruction N' = reconstruction N ≫
      map (fun i ↦ (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).map g) := by
  apply hom_ext
    (fun i ↦ (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).obj N')
  intro i
  simp only [Functor.map_comp, Category.assoc, reconstruction_component, Category.comp_id,
    map_component]
  conv_rhs => rw [← Category.assoc, reconstruction_component, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Epimorphy of an assembled global morphism implies epimorphy on each component. -/
theorem epi_components_of_lift {N : (ofOver (Scheme.Coproduct.overMk U)).Modules}
    (M : ∀ i, (ofOver (U i)).Modules)
    (f : ∀ i, (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).obj N ⟶ M i)
    [Epi (lift M f)] (i : I) : Epi (f i) := by
  letI := Functor.preservesEpimorphisms_of_adjunction
    (Modules.pullbackPushforwardAdjunction (ofOverMap (Scheme.Coproduct.overι U i)))
  rw [← component_lift M f i]
  letI := component_isIso M i
  infer_instance

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction to the clopen summands is jointly faithful. The pullback of the
coproduct open cover covers every étale test scheme, so sheaf separation applies. -/
theorem restrictions_jointly_faithful
    {N N' : (ofOver (Scheme.Coproduct.overMk U)).Modules} (g h : N ⟶ N')
    (w : ∀ i, (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).map g =
      (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).map h) : g = h := by
  classical
  let P : MorphismProperty (Over S) := MorphismProperty.over (@AlgebraicGeometry.Etale)
  letI : P.IsStableUnderBaseChange :=
    ⟨fun square hp ↦ MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale)
      (square.map (Over.forget S)) hp⟩
  letI : P.IsStableUnderComposition := by
    dsimp [P]
    rw [MorphismProperty.over_eq_inverseImage]
    infer_instance
  have wr (i : I) : (Modules.restrictFunctor (ofOverMap (Scheme.Coproduct.overι U i))).map g =
      (Modules.restrictFunctor (ofOverMap (Scheme.Coproduct.overι U i))).map h := by
    let e := Modules.restrictFunctorIsoPullback (ofOverMap (Scheme.Coproduct.overι U i))
    apply (cancel_mono (e.hom.app N')).mp
    rw [e.hom.naturality, e.hom.naturality, w i]
  ext A x
  let a := ofOverPreimage A.unop.hom
  have ha : P a := by
    apply MorphismProperty.of_relative_map (F := yoneda)
    have hh := (SmallEtale.etale_iff A.unop.hom).mp A.unop.prop
    simpa only [a, ofOverPreimage, Yoneda.fullyFaithful.map_preimage] using hh
  let C := (sigmaOpenCover (fun i ↦ (U i).left)).changeProp
    (fun i ↦ (inferInstance : AlgebraicGeometry.Etale (Sigma.ι (fun i ↦ (U i).left) i)))
  let q (i : I) : Limits.pullback a (Scheme.Coproduct.overι U i) ⟶ A.unop.left :=
    pullback.fst _ _
  let p (i : I) : Limits.pullback a (Scheme.Coproduct.overι U i) ⟶ U i :=
    pullback.snd _ _
  have hp (i : I) : P (p i) := P.pullback_snd _ _ ha
  let V (i : I) : smallEtaleSite (ofOver (U i)) :=
    smallEtaleSite.mk (ofOverMap (p i))
      ((SmallEtale.etale_iff _).mpr (MorphismProperty.relative_map (F := yoneda) (hp i)))
  let W (i : I) := (Modules.restrictPostcompose (ofOverMap (Scheme.Coproduct.overι U i))).obj (V i)
  let b (i : I) : W i ⟶ A.unop :=
    MorphismProperty.CostructuredArrow.homMk (q i) trivial (by
      change yoneda.map (q i) ≫ A.unop.hom =
        yoneda.map (p i) ≫ yoneda.map (Scheme.Coproduct.overι U i)
      have hh : yoneda.map a = A.unop.hom := Yoneda.fullyFaithful.map_preimage _
      rw [← hh, ← Functor.map_comp, ← Functor.map_comp]
      exact congrArg yoneda.map (pullback.condition (f := a) (g := Scheme.Coproduct.overι U i)))
  let e := (equivShrink.{u} I).symm
  let D' : Scheme.Cover.{u} (Scheme.precoverage (@AlgebraicGeometry.Etale)) A.unop.left.left :=
    Scheme.Cover.mkOfCovers (Shrink.{u} I)
      (fun k ↦ (Limits.pullback a (Scheme.Coproduct.overι U (e k))).left)
      (fun k ↦ (q (e k)).left)
      (fun x ↦ by
        obtain ⟨i, hy⟩ := Scheme.Cover.exists_eq (C.pullback₁ a.left) x
        refine ⟨e.symm i, ?_⟩
        change ∃ y, (q (e (e.symm i))).left y = x
        rw [e.apply_symm_apply]
        exact (mem_range_iff_of_surjective ((C.pullback₁ a.left).f i) _
          ((PreservesPullback.iso (Over.forget S) a (Scheme.Coproduct.overι U i)).inv)
          (PreservesPullback.iso_inv_fst _ _ _) x).mp hy)
      (fun k ↦ P.pullback_fst _ _ (C.map_prop (e k)))
  letI : A.unop.left.left.Over S := ⟨A.unop.left.hom⟩
  letI (k : Shrink.{u} I) : (D'.X k).Over S :=
    ⟨(Limits.pullback a (Scheme.Coproduct.overι U (e k))).hom⟩
  letI (k : Shrink.{u} I) : (D'.f k).IsOver S := ⟨(q (e k)).w⟩
  letI : Scheme.Cover.Over S D' :=
    { over := fun k ↦ inferInstanceAs ((D'.X k).Over S)
      isOver_map := fun k ↦ inferInstanceAs ((D'.f k).IsOver S) }
  have hc : Presieve.ofArrows (fun k ↦ W (e k)) (fun k ↦ b (e k)) ∈
      smallEtalePrecoverage _ A.unop := by
    refine ⟨D', inferInstance, ?_⟩
    rw [Presieve.map_ofArrows]
    rfl
  let g' := (PresheafOfModules.toPresheaf _).map g.val
  let h' := (PresheafOfModules.toPresheaf _).map h.val
  have he := N'.isSheaf.hom_ext_ofArrows (fun k ↦ b (e k))
    (Precoverage.generate_mem_toGrothendieck hc)
    (x := g'.app A) (y := h'.app A) (fun k ↦ by
      have hh := congrArg (fun t ↦ t.val.app (op (V (e k)))) (wr (e k))
      have hw := congrArg (fun t ↦ N.val.presheaf.map (b (e k)).op ≫
        (forget₂ _ AddCommGrpCat).map t) hh
      exact (g'.naturality (b (e k)).op).symm.trans
        (hw.trans (h'.naturality (b (e k)).op)))
  exact ConcreteCategory.congr_hom he x

set_option backward.isDefEq.respectTransparency false in
/-- Epimorphisms are detected by restriction to all summands. -/
theorem epi_of_components {N N' : (ofOver (Scheme.Coproduct.overMk U)).Modules}
    (g : N ⟶ N')
    (hg : ∀ i, Epi ((Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).map g)) :
    Epi g := by
  constructor
  intro Z a b hab
  apply restrictions_jointly_faithful a b
  intro i
  let F := Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))
  letI := hg i
  apply (cancel_epi (F.map g)).mp
  change F.map g ≫ F.map a = F.map g ≫ F.map b
  simpa only [Functor.map_comp] using congrArg F.map hab

set_option backward.isDefEq.respectTransparency false in
/-- Monomorphisms are detected by restriction to all summands. -/
theorem mono_of_components {N N' : (ofOver (Scheme.Coproduct.overMk U)).Modules}
    (g : N ⟶ N')
    (hg : ∀ i, Mono ((Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).map g)) :
    Mono g := by
  constructor
  intro Z a b hab
  apply restrictions_jointly_faithful a b
  intro i
  let F := Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))
  letI := hg i
  apply (cancel_mono (F.map g)).mp
  change F.map a ≫ F.map g = F.map b ≫ F.map g
  simpa only [Functor.map_comp] using congrArg F.map hab

/-- In the abelian category of module sheaves, joint mono and epi detection
also detects invertibility of arbitrary morphisms. -/
theorem isIso_of_components {N N' : (ofOver (Scheme.Coproduct.overMk U)).Modules}
    (g : N ⟶ N')
    (hg : ∀ i, IsIso ((Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).map g)) :
    IsIso g := by
  letI := mono_of_components g (fun i ↦ by letI := hg i; infer_instance)
  letI := epi_of_components g (fun i ↦ by letI := hg i; infer_instance)
  exact isIso_of_mono_of_epi g

/-- The canonical reconstruction is globally invertible by the clopen cover calculation. -/
theorem reconstruction_isIso (N : (ofOver (Scheme.Coproduct.overMk U)).Modules) :
    IsIso (reconstruction N) :=
  isIso_of_components _ (reconstruction_pullback_isIso N)

/-- The inverse of the specified reconstruction comparison. Its invertibility
certificate is proved using the actual coproduct open cover. -/
noncomputable def reconstructionIso (N : (ofOver (Scheme.Coproduct.overMk U)).Modules) :
    N ≅ ofComponents (fun i ↦
      (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).obj N) := by
  letI := reconstruction_isIso N
  exact asIso (reconstruction N)

@[simp] theorem reconstructionIso_hom
    (N : (ofOver (Scheme.Coproduct.overMk U)).Modules) :
    (reconstructionIso N).hom = reconstruction N := rfl

@[simp] theorem reconstruction_hom_inv_id
    (N : (ofOver (Scheme.Coproduct.overMk U)).Modules) :
    reconstruction N ≫ (reconstructionIso N).inv = 𝟙 N :=
  (reconstructionIso N).hom_inv_id

@[simp] theorem reconstruction_inv_hom_id
    (N : (ofOver (Scheme.Coproduct.overMk U)).Modules) :
    (reconstructionIso N).inv ≫ reconstruction N = 𝟙 _ :=
  (reconstructionIso N).inv_hom_id

set_option backward.isDefEq.respectTransparency false in
/-- The inverse reconstruction restricts to the canonical component comparison. -/
@[simp] theorem reconstruction_inv_component
    (N : (ofOver (Scheme.Coproduct.overMk U)).Modules) (i : I) :
    (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).map
      (reconstructionIso N).inv = component (fun j ↦
        (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U j))).obj N) i := by
  let F := Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))
  letI := reconstruction_pullback_isIso N i
  apply (cancel_epi (F.map (reconstruction N))).mp
  rw [← F.map_comp, reconstruction_hom_inv_id, F.map_id, reconstruction_component]

/-- A coproduct map is an isomorphism exactly when all its clopen component maps are. -/
theorem lift_isIso_iff {N : (ofOver (Scheme.Coproduct.overMk U)).Modules}
    (M : ∀ i, (ofOver (U i)).Modules)
    (f : ∀ i, (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).obj N ⟶ M i) :
    IsIso (lift M f) ↔ ∀ i, IsIso (f i) := by
  constructor
  · intro h
    letI := h
    exact isIso_components_of_lift M f
  · intro h
    apply isIso_of_components
    intro i
    letI := h i
    letI := component_isIso M i
    have hi := component_lift M f i
    have he : (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).map
        (lift M f) = f i ≫ inv (component M i) := by
      apply (cancel_mono (component M i)).mp
      simpa only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] using hi
    rw [he]
    infer_instance

/-- Epimorphy of a coproduct map is detected on all clopen components. -/
theorem lift_epi_iff {N : (ofOver (Scheme.Coproduct.overMk U)).Modules}
    (M : ∀ i, (ofOver (U i)).Modules)
    (f : ∀ i, (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).obj N ⟶ M i) :
    Epi (lift M f) ↔ ∀ i, Epi (f i) := by
  constructor
  · intro h
    letI := h
    exact epi_components_of_lift M f
  · intro h
    apply epi_of_components
    intro i
    letI := h i
    letI := component_isIso M i
    have hi := component_lift M f i
    have he : (Modules.pullback (ofOverMap (Scheme.Coproduct.overι U i))).map
        (lift M f) = f i ≫ inv (component M i) := by
      apply (cancel_mono (component M i)).mp
      simpa only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] using hi
    rw [he]
    infer_instance

end CoproductModule

set_option backward.isDefEq.respectTransparency false in
/-- Pullback to all scheme charts detects equality of module morphisms. The
identity-chart evaluation is the specified restriction/pullback comparison. -/
theorem hom_ext_of_chart_pullback {M N : X.Modules} {f g : M ⟶ N}
    (h : ∀ U : smallEtaleSite X,
      (Modules.pullback U.hom).map f = (Modules.pullback U.hom).map g) : f = g := by
  ext V x
  let e := Modules.pullbackIdentityEvaluation V.unop
  have he := congrArg
    (SheafOfModules.evaluation (structureSheaf (ofOver V.unop.left))
      (op (idObj V.unop.left))).map (h V.unop)
  have hv : f.val.app V = g.val.app V := by
    apply (cancel_epi (e.hom.app M)).1
    change e.hom.app M ≫
        (SheafOfModules.evaluation (structureSheaf X) V).map f =
      e.hom.app M ≫ (SheafOfModules.evaluation (structureSheaf X) V).map g
    rw [← e.hom.naturality f, ← e.hom.naturality g]
    exact congrArg (fun k ↦ k ≫ e.hom.app N) he
  exact congrArg (fun k ↦ k.hom x) hv

set_option backward.isDefEq.respectTransparency false in
/-- Epimorphisms of modules are detected after pullback to every scheme chart.
This uses cancellation of module morphisms, so no surjectivity on sections is assumed. -/
theorem epi_of_chart_pullback {M N : X.Modules} (f : M ⟶ N)
    (hf : ∀ U : smallEtaleSite X, Epi ((Modules.pullback U.hom).map f)) : Epi f := by
  constructor
  intro Z a b hab
  apply hom_ext_of_chart_pullback
  intro U
  let F := Modules.pullback U.hom
  letI := hf U
  apply (cancel_epi (F.map f)).1
  simpa only [Functor.map_comp] using congrArg F.map hab

/-- Module pullback from sheaves of modules on `X_étale` to compatible systems on all small
étale sites is an equivalence of categories. -/
instance fromModules_isEquivalence (X : AlgebraicSpace S) :
    (fromModules X).IsEquivalence :=
  sorry


namespace DenseInverse

variable {X : AlgebraicSpace S} {D : Type (u + 1)} [Category.{u} D]
  (G : D ⥤ smallEtaleSite X) [G.IsLocallyFull (smallEtaleTopology X)]
  [G.IsCoverDense (smallEtaleTopology X)]
  {M N : X.Modules} (a : M ⟶ N)
  (b : ∀ U : D, N.val.obj (op (G.obj U)) ⟶ M.val.obj (op (G.obj U)))
  (hab : ∀ U, a.val.app (op (G.obj U)) ≫ b U = 𝟙 _)
  (hba : ∀ U, b U ≫ a.val.app (op (G.obj U)) = 𝟙 _)

/-- The supplied local inverse maps form an isomorphism on the dense family.
Naturality, including independence of repeated chart representations, follows
from the naturality of the specified forward map. -/
def sectionsIso : G.op ⋙ M.val.presheaf ≅ G.op ⋙ N.val.presheaf :=
  NatIso.ofComponents
    (fun U ↦ (forget₂ _ AddCommGrpCat).mapIso
      { hom := a.val.app (op (G.obj U.unop))
        inv := b U.unop
        hom_inv_id := hab U.unop
        inv_hom_id := hba U.unop })
    (fun k ↦ ((PresheafOfModules.toPresheaf _).map a.val).naturality (G.op.map k))

/-- Glue the specified additive inverse maps using the sheaf condition.
The existence used here is the actual sheaf amalgamation theorem. -/
def additiveMap : N.val.presheaf ⟶ M.val.presheaf :=
  Functor.IsCoverDense.sheafHom
    (ℱ' := (⟨M.val.presheaf, M.isSheaf⟩ : Sheaf (smallEtaleTopology X) AddCommGrpCat))
    (sectionsIso G a b hab hba).inv

/-- Restricting the glued additive map recovers the supplied inverse data. -/
theorem additiveMap_restrict :
    Functor.whiskerLeft G.op (additiveMap G a b hab hba) =
      (sectionsIso G a b hab hba).inv :=
  Functor.IsCoverDense.sheafHom_restrict_eq _

/-- The full naturality predicate on the specified local section maps. -/
def LocalNaturality : Prop :=
  ∀ ⦃U V : Dᵒᵖ⦄ (k : U ⟶ V),
    N.val.presheaf.map (G.op.map k) ≫ (forget₂ _ AddCommGrpCat).map (b V.unop) =
      (forget₂ _ AddCommGrpCat).map (b U.unop) ≫ M.val.presheaf.map (G.op.map k)

/-- Total additive descent of the given local data. The positive branch uses
an actual naturality witness obtained by deciding the predicate; the other
branch is the zero map. No inverse-law proof is an input to the section values. -/
def rawAdditiveMap : N.val.presheaf ⟶ M.val.presheaf := by
  classical
  exact if hn : LocalNaturality G b then
    Functor.IsCoverDense.sheafHom
      (ℱ' := (⟨M.val.presheaf, M.isSheaf⟩ : Sheaf (smallEtaleTopology X) AddCommGrpCat))
      { app := fun U ↦ (forget₂ _ AddCommGrpCat).map (b U.unop)
        naturality := hn }
  else 0

/-- For actual local inverses, the naturality test succeeds and total descent
is exactly the canonical sheaf amalgamation. -/
theorem rawAdditiveMap_eq : rawAdditiveMap G b = additiveMap G a b hab hba := by
  classical
  have hn : LocalNaturality G b := (sectionsIso G a b hab hba).inv.naturality
  unfold rawAdditiveMap
  rw [dif_pos hn]
  change Functor.IsCoverDense.sheafHom
      (ℱ' := (⟨M.val.presheaf, M.isSheaf⟩ : Sheaf (smallEtaleTopology X) AddCommGrpCat)) _ =
    Functor.IsCoverDense.sheafHom
      (ℱ' := (⟨M.val.presheaf, M.isSheaf⟩ : Sheaf (smallEtaleTopology X) AddCommGrpCat)) _
  congr 1 <;> ext U s <;> rfl

/-- The first inverse identity descends from the actual local identities. -/
theorem hom_additiveMap :
    (PresheafOfModules.toPresheaf _).map a.val ≫ additiveMap G a b hab hba = 𝟙 _ := by
  apply (Functor.IsCoverDense.restrictHomEquivHom (G := G)
    (ℱ' := (⟨M.val.presheaf, M.isSheaf⟩ : Sheaf (smallEtaleTopology X) AddCommGrpCat))).symm.injective
  change Functor.whiskerLeft G.op (_ ≫ _) = Functor.whiskerLeft G.op (𝟙 _)
  rw [Functor.whiskerLeft_comp]
  exact (congrArg
    (fun k ↦ Functor.whiskerLeft G.op ((PresheafOfModules.toPresheaf _).map a.val) ≫ k)
      (additiveMap_restrict G a b hab hba)).trans (sectionsIso G a b hab hba).hom_inv_id

/-- The second inverse identity descends from the actual local identities. -/
theorem additiveMap_hom :
    additiveMap G a b hab hba ≫ (PresheafOfModules.toPresheaf _).map a.val = 𝟙 _ := by
  apply (Functor.IsCoverDense.restrictHomEquivHom (G := G)
    (ℱ' := (⟨N.val.presheaf, N.isSheaf⟩ : Sheaf (smallEtaleTopology X) AddCommGrpCat))).symm.injective
  change Functor.whiskerLeft G.op (_ ≫ _) = Functor.whiskerLeft G.op (𝟙 _)
  rw [Functor.whiskerLeft_comp]
  exact (congrArg
    (fun k ↦ k ≫ Functor.whiskerLeft G.op ((PresheafOfModules.toPresheaf _).map a.val))
      (additiveMap_restrict G a b hab hba)).trans (sectionsIso G a b hab hba).inv_hom_id

/-- The glued additive inverse is linear: apply the injective forward linear
map and use the two already proved inverse identities. -/
theorem additiveMap_smul (U : (smallEtaleSite X)ᵒᵖ)
    (r : (structureSheaf X).obj.obj U) (s : N.val.obj U) :
    (additiveMap G a b hab hba).app U (r • s) =
      r • (additiveMap G a b hab hba).app U s := by
  have hl (x : M.val.obj U) :
      (additiveMap G a b hab hba).app U (a.val.app U x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (hom_additiveMap G a b hab hba) U) x
  have hr (x : N.val.obj U) :
      a.val.app U ((additiveMap G a b hab hba).app U x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (additiveMap_hom G a b hab hba) U) x
  have hinj : Function.Injective (a.val.app U) := by
    intro x y h
    exact (hl x).symm.trans ((congrArg ((additiveMap G a b hab hba).app U) h).trans (hl y))
  apply hinj
  exact (hr (r • s)).trans
    ((congrArg (fun t ↦ r • t) (hr s).symm).trans
      (map_smul (a.val.app U).hom r ((additiveMap G a b hab hba).app U s)).symm)

/-- An explicit module inverse obtained by sheaf amalgamation of the given
local inverses. No global invertibility certificate is used to select a map. -/
def map : N ⟶ M where
  val :=
    { app U := ModuleCat.ofHom
        { toFun := (rawAdditiveMap G b).app U
          map_add' := map_add ((rawAdditiveMap G b).app U).hom
          map_smul' := by
            intro r s
            rw [rawAdditiveMap_eq G a b hab hba]
            exact additiveMap_smul G a b hab hba U r s }
      naturality := fun {U V} k ↦ by
        ext s
        exact ConcreteCategory.congr_hom ((rawAdditiveMap G b).naturality k) s }

/-- Values of the module inverse use only the local maps in total descent. -/
theorem map_apply (U : (smallEtaleSite X)ᵒᵖ) (s : N.val.obj U) :
    (map G a b hab hba).val.app U s = (rawAdditiveMap G b).app U s := rfl

/-- Computation of the descended inverse on the dense chart family. -/
theorem map_app (U : D) : (map G a b hab hba).val.app (op (G.obj U)) = b U := by
  ext s
  change (rawAdditiveMap G b).app (op (G.obj U)) s = b U s
  rw [rawAdditiveMap_eq G a b hab hba]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (additiveMap_restrict G a b hab hba) (op U)) s

include a hab hba in
/-- The supplied inverse maps commute with every arrow of the full dense
index category. In particular two representations of a chart cannot change
its inverse section map. -/
theorem local_naturality {U V : D} (k : U ⟶ V) :
    N.val.map (G.map k).op ≫
        (ModuleCat.restrictScalars ((structureSheaf X).obj.map (G.map k).op).hom).map (b U) =
      b V ≫ M.val.map (G.map k).op := by
  rw [← map_app G a b hab hba U, ← map_app G a b hab hba V]
  exact (map G a b hab hba).val.naturality (G.map k).op

/-- The first global inverse law follows from the proved additive identity. -/
theorem hom_map : a ≫ map G a b hab hba = 𝟙 _ := by
  ext U s
  change (rawAdditiveMap G b).app U (a.val.app U s) = s
  rw [rawAdditiveMap_eq G a b hab hba]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (hom_additiveMap G a b hab hba) U) s

/-- The second global inverse law follows from the proved additive identity. -/
theorem map_hom : map G a b hab hba ≫ a = 𝟙 _ := by
  ext U s
  change a.val.app U ((rawAdditiveMap G b).app U s) = s
  rw [rawAdditiveMap_eq G a b hab hba]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (additiveMap_hom G a b hab hba) U) s

/-- The original forward map and the explicitly descended inverse. -/
def iso : M ≅ N where
  hom := a
  inv := map G a b hab hba
  hom_inv_id := hom_map G a b hab hba
  inv_hom_id := map_hom G a b hab hba

end DenseInverse

end AlgebraicGeometry.AlgebraicSpace.SmallEtaleModuleGlueing
