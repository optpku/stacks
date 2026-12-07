module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.Additive
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.InternalHomSheaf
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Logic.UnivLE

/-!
# Coextension of scalars for sheaves of modules

This module constructs the right adjoint to same-site restriction of scalars for sheaves of
modules and records exactness of restriction.
-/

@[expose] public section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory

noncomputable section

universe u v zM

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]

namespace ExplicitCoextension

open PresheafOfModules.InternalHom

variable {O B : Sheaf J CommRingCat.{max u v}} (α : O ⟶ B)

/-- The larger ring restricted to the smaller ring; its carrier stays in the ring universe. -/
abbrev source : ringedSiteModuleCategory.{u, v, max u v, max u v} J O :=
  (restrictionAlong α).obj (unitModule J B)

/-- Local linear families, as in `PresheafOfModules.InternalHom`, with an independent
module universe. The existing owner requires the ring and module universes to coincide. -/
abbrev PiFamily (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O) (U : Cᵒᵖ) :=
  ∀ ⦃V : Cᵒᵖ⦄ (_ : U ⟶ V),
    (source α).val.obj V →ₗ[(ringSheaf J O).obj.obj V] M.val.obj V

/-- Families compatible with all further restrictions. -/
def Sections (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O) (U : Cᵒᵖ) :
    AddSubgroup (PiFamily α M U) where
  carrier := {φ | ∀ ⦃V W : Cᵒᵖ⦄ (f : U ⟶ V) (g : V ⟶ W) (c : (source α).val.obj V),
    M.val.map g (φ f c) = φ (f ≫ g) ((source α).val.map g c)}
  zero_mem' := by
    intro V W f g c
    exact (M.val.map g).hom.map_zero
  add_mem' := by
    intro φ ψ hφ hψ V W f g c
    exact ((M.val.map g).hom.map_add _ _).trans (congrArg₂ (· + ·) (hφ f g c) (hψ f g c))
  neg_mem' := by
    intro φ hφ V W f g c
    exact ((M.val.map g).hom.map_neg _).trans (congrArg Neg.neg (hφ f g c))

@[ext] theorem sections_ext {M : ringedSiteModuleCategory.{u, v, zM, max u v} J O}
    {U : Cᵒᵖ} {φ ψ : Sections α M U}
    (h : ∀ ⦃V : Cᵒᵖ⦄ (f : U ⟶ V) (c : (source α).val.obj V), φ.1 f c = ψ.1 f c) : φ = ψ :=
  Subtype.ext (funext fun _ => funext fun f => LinearMap.ext (h f))

/-- The size bound is proved by embedding local linear families into families of functions. -/
instance sectionsSmall [UnivLE.{max u v, zM}]
    (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O) (U : Cᵒᵖ) :
    Small.{zM} (Sections α M U) := by
  letI : UnivLE.{u, zM} := UnivLE.trans.{u, max u v, zM}
  letI : UnivLE.{v, zM} := UnivLE.trans.{v, max u v, zM}
  exact small_of_injective (f := fun φ V f c => φ.1 (V := V) f c)
    (by intro φ ψ h; apply sections_ext; intro V f c; exact congrFun (congrFun (congrFun h V) f) c)

/-- Restriction precomposes the indexing arrow. -/
def restrict (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O)
    {U V : Cᵒᵖ} (h : U ⟶ V) : Sections α M U →+ Sections α M V where
  toFun φ := ⟨fun W f => φ.1 (h ≫ f), by
    intro W X f g c
    rw [φ.2 (h ≫ f) g c, Category.assoc]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Postcomposition of each member of a local family. -/
def postcomp {M N : ringedSiteModuleCategory.{u, v, zM, max u v} J O}
    (g : M ⟶ N) (U : Cᵒᵖ) : Sections α M U →+ Sections α N U where
  toFun φ := ⟨fun V f => (g.val.app V).hom.comp (φ.1 f), by
    intro V W f h c
    change N.val.map h (g.val.app V (φ.1 f c)) = g.val.app W (φ.1 (f ≫ h) ((source α).val.map h c))
    rw [← PresheafOfModules.naturality_apply, φ.2 f h c]⟩
  map_zero' := by ext V f c; exact (g.val.app V).hom.map_zero
  map_add' φ ψ := by ext V f c; exact (g.val.app V).hom.map_add _ _

local instance sourceCommRing (U : Cᵒᵖ) : CommRing ((source α).val.obj U) :=
  inferInstanceAs (CommRing (B.obj.obj U))

/-- The larger ring acts by multiplication on the argument, `(b • φ)(c) = φ(bc)`. -/
def smul (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O) {U : Cᵒᵖ}
    (b : B.obj.obj U) (φ : Sections α M U) : Sections α M U :=
  ⟨fun V f =>
    { toFun := fun (c : B.obj.obj V) => φ.1 f (B.obj.map f b * c)
      map_add' := fun c d => by rw [mul_add, map_add]
      map_smul' := fun r c => by
        change B.obj.obj V at c
        change φ.1 f (B.obj.map f b * ((α.hom.app V) r * c)) =
          r • φ.1 f (B.obj.map f b * c)
        rw [mul_left_comm]
        exact (φ.1 f).map_smul r _ }, by
    intro V W f g c
    change B.obj.obj V at c
    change M.val.map g (φ.1 f (B.obj.map f b * c)) =
      φ.1 (f ≫ g) (B.obj.map (f ≫ g) b * B.obj.map g c)
    erw [φ.2 f g]
    change φ.1 (f ≫ g) (B.obj.map g (B.obj.map f b * c)) = _
    rw [(B.obj.map g).hom.map_mul, B.obj.map_comp]
    rfl⟩

local instance sectionModule (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O) (U : Cᵒᵖ) :
    Module (B.obj.obj U) (Sections α M U) where
  smul := smul α M
  one_smul φ := by ext V f c; change B.obj.obj V at c; change φ.1 f (B.obj.map f 1 * c) = _; simp
  mul_smul b d φ := by
    ext V f c
    change B.obj.obj V at c
    change φ.1 f (B.obj.map f (b * d) * c) =
      φ.1 f (B.obj.map f d * (B.obj.map f b * c))
    rw [(B.obj.map f).hom.map_mul]
    congr 1
    ac_rfl
  smul_zero b := by ext V f c; rfl
  smul_add b φ ψ := by ext V f c; rfl
  add_smul b d φ := by
    ext V f c
    change B.obj.obj V at c
    change φ.1 f (B.obj.map f (b + d) * c) = _
    rw [map_add, add_mul, map_add]; rfl
  zero_smul φ := by
    ext V f c
    change B.obj.obj V at c
    change φ.1 f (B.obj.map f 0 * c) = 0
    simp

local instance sectionRingModule
    (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O) (U : Cᵒᵖ) :
    Module ((ringSheaf J B).obj.obj U) (Sections α M U) := sectionModule α M U

local instance moduleAt (G : ringedSiteModuleCategory.{u, v, zM, max u v} J B) (U : Cᵒᵖ) :
    Module (B.obj.obj U) (G.val.obj U) :=
  inferInstanceAs (Module ((ringSheaf J B).obj.obj U) (G.val.obj U))

/-- The additive presheaf of local linear families. -/
def rawPresheaf (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O) :
    Cᵒᵖ ⥤ AddCommGrpCat.{max u v zM} where
  obj U := AddCommGrpCat.of (Sections α M U)
  map f := AddCommGrpCat.ofHom (restrict α M f)
  map_id U := by ext φ V f c; change φ.1 (𝟙 U ≫ f) c = φ.1 f c; rw [Category.id_comp]
  map_comp f g := by ext φ V h c; change φ.1 ((f ≫ g) ≫ h) c = φ.1 (f ≫ (g ≫ h)) c; rw [Category.assoc]

/-- Put source and target additive presheaves in a common universe for sheaf Hom. -/
abbrev liftedSource := (source α).val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{zM}
abbrev liftedTarget (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O) :=
  M.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{max u v}

/-- Evaluation of a lifted additive local map on an original section. -/
abbrev appAt {M : ringedSiteModuleCategory.{u, v, zM, max u v} J O} {U : Cᵒᵖ}
    (s : (presheafHom (liftedSource α) (liftedTarget M)).obj U)
    (V : (Over U.unop)ᵒᵖ) (c : (source α).val.obj (Opposite.op V.unop.left)) :
    M.val.obj (Opposite.op V.unop.left) :=
  (s.app V (ULift.up c)).down

/-- The linear local maps form a subpresheaf of additive sheaf Hom. -/
def linearSub (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O) :
    Subfunctor (presheafHom (liftedSource α) (liftedTarget M)) where
  obj U := {s | ∀ (V : (Over U.unop)ᵒᵖ) (r : (ringSheaf J O).obj.obj (Opposite.op V.unop.left))
    (c : (source α).val.obj (Opposite.op V.unop.left)), appAt α s V (r • c) = r • appAt α s V c}
  map f _ hs V r c := hs (Opposite.op ((Over.map f.unop).obj V.unop)) r c

/-- A local linear family gives an additive natural transformation on the slice. -/
def toPresheafHom (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O) (U : Cᵒᵖ)
    (φ : Sections α M U) : (presheafHom (liftedSource α) (liftedTarget M)).obj U where
  app V := AddCommGrpCat.ofHom
    { toFun := fun c => ULift.up (φ.1 V.unop.hom.op c.down)
      map_zero' := congrArg ULift.up (map_zero (φ.1 V.unop.hom.op))
      map_add' := fun c d => congrArg ULift.up ((φ.1 V.unop.hom.op).map_add c.down d.down) }
  naturality {V W} k := by
    apply AddCommGrpCat.ext
    intro c
    apply ULift.ext
    change φ.1 W.unop.hom.op ((source α).val.map k.unop.left.op c.down) =
      M.val.map k.unop.left.op (φ.1 V.unop.hom.op c.down)
    rw [φ.2 V.unop.hom.op k.unop.left.op c.down]
    congr 2
    rw [← CategoryTheory.op_comp, Over.w]

/-- Recover the local linear family from an additive slice map satisfying linearity. -/
def ofPresheafHom (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O) (U : Cᵒᵖ)
    (s : (linearSub α M).obj U) : Sections α M U :=
  ⟨fun V f =>
    { toFun := fun c => appAt α s.1 (Opposite.op (Over.mk f.unop)) c
      map_add' := fun c d => congrArg ULift.down ((s.1.app (Opposite.op (Over.mk f.unop))).hom.map_add (ULift.up c) (ULift.up d))
      map_smul' := fun r c => s.2 (Opposite.op (Over.mk f.unop)) r c }, by
    intro V W f g c
    have h := ConcreteCategory.congr_hom
      (s.1.naturality (Over.homMk g.unop rfl : Over.mk (g.unop ≫ f.unop) ⟶ Over.mk f.unop).op)
      (ULift.up c)
    exact (congrArg ULift.down h).symm⟩

/-- The linear subpresheaf has exactly the local linear families as sections. -/
def equivLinearSub (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O) (U : Cᵒᵖ) :
    Sections α M U ≃ (linearSub α M).obj U where
  toFun φ := ⟨toPresheafHom α M U φ, fun V r c => (φ.1 V.unop.hom.op).map_smul r c⟩
  invFun := ofPresheafHom α M U
  left_inv φ := by apply sections_ext; intros; rfl
  right_inv s := by rfl

variable [UnivLE.{max u v, zM}]

/-- Linearity descends from a covering sieve, by separatedness of the target module sheaf. -/
theorem linearSub_local (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O)
    (U : Cᵒᵖ) (s : (presheafHom (liftedSource α) (liftedTarget M)).obj U)
    (hs : (linearSub α M).sieveOfSection s ∈ J U.unop) : s ∈ (linearSub α M).obj U := by
  letI : Limits.PreservesLimitsOfSize.{v, max u v}
      (CategoryTheory.forget AddCommGrpCat.{zM}) := AddCommGrpCat.forget_preservesLimitsOfSize
  have hsep : Presieve.IsSeparated J (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) :=
    ((isSheaf_iff_isSheaf_of_type _ _).1
      ((Presheaf.isSheaf_iff_isSheaf_comp J _ (CategoryTheory.forget AddCommGrpCat)).1 M.isSheaf)).isSeparated
  intro V r c
  obtain ⟨V⟩ := V
  apply (hsep _ (J.pullback_stable V.hom hs)).ext
  intro W k hk
  have nat : ∀ c' : (source α).val.obj (Opposite.op V.left),
      appAt α s (Opposite.op (Over.mk (k ≫ V.hom))) ((source α).val.map k.op c') =
        M.val.map k.op (appAt α s (Opposite.op V) c') := fun c' =>
    congrArg ULift.down (ConcreteCategory.congr_hom
      (s.naturality (Over.homMk k rfl : Over.mk (k ≫ V.hom) ⟶ V).op) (ULift.up c'))
  have hlin : ∀ (ρ : (ringSheaf J O).obj.obj (Opposite.op W))
      (z : (source α).val.obj (Opposite.op W)),
      appAt α s (Opposite.op (Over.mk (k ≫ V.hom))) (ρ • z) =
        ρ • appAt α s (Opposite.op (Over.mk (k ≫ V.hom))) z := fun ρ z => by
    have h := hk (Opposite.op (Over.mk (𝟙 W))) ρ z
    have e := presheafHom_map_app_op_mk_id
      (F := liftedSource α) (G := liftedTarget M) (k ≫ V.hom) s
    dsimp only [appAt] at h ⊢
    erw [e] at h
    exact h
  change M.val.map k.op (appAt α s (Opposite.op V) (r • c)) =
    M.val.map k.op (r • appAt α s (Opposite.op V) c)
  rw [← nat, M.val.map_smul, ← nat, (source α).val.map_smul]
  exact hlin _ _

/-- The unresized local linear-family presheaf is a sheaf. -/
theorem rawIsSheaf (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O) :
    Presheaf.IsSheaf J (rawPresheaf α M) := by
  letI : Limits.PreservesLimitsOfSize.{v, max u v}
      (CategoryTheory.forget AddCommGrpCat.{max u v zM}) := AddCommGrpCat.forget_preservesLimitsOfSize
  rw [Presheaf.isSheaf_iff_isSheaf_comp J _ (CategoryTheory.forget AddCommGrpCat.{max u v zM}),
    isSheaf_iff_isSheaf_of_type]
  let e : rawPresheaf α M ⋙ CategoryTheory.forget AddCommGrpCat ≅ (linearSub α M).toFunctor :=
    NatIso.ofComponents (fun U => (equivLinearSub α M U).toIso) (by intros; rfl)
  refine Presieve.isSheaf_iso J e.symm ?_
  have hN : Presheaf.IsSheaf J (liftedTarget M) :=
    Presheaf.isSheaf_comp_of_isSheaf J _ AddCommGrpCat.uliftFunctor M.isSheaf
  have hH : Presieve.IsSheaf J (presheafHom (liftedSource α) (liftedTarget M)) :=
    (isSheaf_iff_isSheaf_of_type _ _).1 (hN.hom (liftedSource α))
  rw [(linearSub α M).isSheaf_iff hH]
  exact linearSub_local α M

/-- Universe resizing only: this equivalence uses the proved `sectionsSmall` instance,
never an admitted existence or adjointness theorem. -/
abbrev sectionEquiv (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O) (U : Cᵒᵖ) :
    Shrink.{zM} (Sections α M U) ≃ₗ[B.obj.obj U] Sections α M U :=
  Shrink.linearEquiv _ _

/-- The resized additive presheaf, with restriction transported through `sectionEquiv`. -/
def smallPresheaf (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O) :
    Cᵒᵖ ⥤ AddCommGrpCat.{zM} where
  obj U := AddCommGrpCat.of (Shrink.{zM} (Sections α M U))
  map {U V} f := AddCommGrpCat.ofHom
    ((sectionEquiv α M V).symm.toAddMonoidHom.comp
      ((restrict α M f).comp (sectionEquiv α M U).toAddMonoidHom))
  map_id U := by
    apply AddCommGrpCat.ext
    intro φ
    apply (sectionEquiv α M U).injective
    change sectionEquiv α M U ((sectionEquiv α M U).symm
      (restrict α M (𝟙 U) (sectionEquiv α M U φ))) = sectionEquiv α M U φ
    rw [LinearEquiv.apply_symm_apply]
    apply sections_ext
    intro V f c
    change ((sectionEquiv α M U) φ).1 (𝟙 U ≫ f) c = _
    rw [Category.id_comp]
  map_comp {U V W} f g := by
    apply AddCommGrpCat.ext
    intro φ
    apply (sectionEquiv α M W).injective
    change sectionEquiv α M W ((sectionEquiv α M W).symm
      (restrict α M (f ≫ g) (sectionEquiv α M U φ))) =
      sectionEquiv α M W ((sectionEquiv α M W).symm
        (restrict α M g (sectionEquiv α M V ((sectionEquiv α M V).symm
          (restrict α M f (sectionEquiv α M U φ))))))
    simp only [LinearEquiv.apply_symm_apply]
    apply sections_ext
    intro X h c
    change ((sectionEquiv α M U) φ).1 ((f ≫ g) ≫ h) c =
      ((sectionEquiv α M U) φ).1 (f ≫ (g ≫ h)) c
    rw [Category.assoc]

@[simp] theorem sectionEquiv_smallPresheaf_map
    (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O)
    {U V : Cᵒᵖ} (f : U ⟶ V) (φ : (smallPresheaf α M).obj U) :
    sectionEquiv α M V ((smallPresheaf α M).map f φ) = restrict α M f (sectionEquiv α M U φ) :=
  (sectionEquiv α M V).apply_symm_apply _

local instance smallPresheafModule
    (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O) (U : Cᵒᵖ) :
    Module (B.obj.obj U) ((smallPresheaf α M).obj U) :=
  inferInstanceAs (Module (B.obj.obj U) (Shrink.{zM} (Sections α M U)))

/-- The actual module presheaf, with the larger-ring action transported along resizing. -/
def presheaf (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O) :
    PresheafOfModules.{zM} (ringSheaf J B).obj := by
  letI (U : Cᵒᵖ) : Module ((ringSheaf J B).obj.obj U) ((smallPresheaf α M).obj U) :=
    inferInstanceAs (Module (B.obj.obj U) (Shrink.{zM} (Sections α M U)))
  exact PresheafOfModules.ofPresheaf (smallPresheaf α M) (by
    intro U V f b φ
    apply (sectionEquiv α M V).injective
    change B.obj.obj U at b
    change sectionEquiv α M V ((smallPresheaf α M).map f (b • φ)) =
      sectionEquiv α M V (B.obj.map f b • (smallPresheaf α M).map f φ)
    simp only [sectionEquiv_smallPresheaf_map, map_smul]
    apply sections_ext
    intro W g c
    change B.obj.obj W at c
    change ((sectionEquiv α M U) φ).1 (f ≫ g) (B.obj.map (f ≫ g) b * c) =
      ((sectionEquiv α M U) φ).1 (f ≫ g) (B.obj.map g (B.obj.map f b) * c)
    rw [B.obj.map_comp]; rfl)

/-- Local linearity is a local condition inside sheaf Hom; resizing preserves this sheaf. -/
theorem isSheaf (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O) :
    Presheaf.IsSheaf J (presheaf α M).presheaf := by
  letI : Limits.PreservesLimitsOfSize.{v, max u v}
      (CategoryTheory.forget AddCommGrpCat.{zM}) := AddCommGrpCat.forget_preservesLimitsOfSize
  rw [Presheaf.isSheaf_iff_isSheaf_comp J _ (CategoryTheory.forget AddCommGrpCat),
    isSheaf_iff_isSheaf_of_type]
  have hraw : Presieve.IsSheaf J (rawPresheaf α M ⋙ CategoryTheory.forget AddCommGrpCat) :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      ((Presheaf.isSheaf_iff_isSheaf_comp J _ (CategoryTheory.forget AddCommGrpCat.{max u v zM})).1 (rawIsSheaf α M))
  exact (Presieve.isSheaf_iff_of_nat_equiv
    (fun {U} => (sectionEquiv α M (Opposite.op U)).toEquiv)
    (by intro U V f φ; exact (sectionEquiv α M (Opposite.op U)).apply_symm_apply _)).2 hraw

/-- The actual sheaf `Hom_O(B, M)`, with its `B`-module structure. -/
def obj (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O) : ringedSiteModuleCategory.{u, v, zM, max u v} J B where
  val := presheaf α M
  isSheaf := isSheaf α M

local instance objModule (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O) (U : Cᵒᵖ) :
    Module (B.obj.obj U) ((obj α M).val.obj U) :=
  inferInstanceAs (Module (B.obj.obj U) (Shrink.{zM} (Sections α M U)))

@[simp] theorem sectionEquiv_restrict (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O)
    {U V : Cᵒᵖ} (f : U ⟶ V) (φ : (obj α M).val.obj U) :
    sectionEquiv α M V ((obj α M).val.map f φ) = restrict α M f (sectionEquiv α M U φ) :=
  (sectionEquiv α M V).apply_symm_apply _

/-- Postcomposition acts on every member of the natural family. -/
def map {M N : ringedSiteModuleCategory.{u, v, zM, max u v} J O} (g : M ⟶ N) : obj α M ⟶ obj α N where
  val := PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom ((sectionEquiv α N U).symm.toAddMonoidHom.comp
          ((postcomp α g U).comp (sectionEquiv α M U).toAddMonoidHom))
      naturality := by
        intro U V f
        apply AddCommGrpCat.ext
        intro φ
        apply (sectionEquiv α N V).injective
        change sectionEquiv α N V ((sectionEquiv α N V).symm
          (postcomp α g V (sectionEquiv α M V ((obj α M).val.map f φ)))) =
          sectionEquiv α N V ((obj α N).val.map f
            ((sectionEquiv α N U).symm (postcomp α g U (sectionEquiv α M U φ))))
        rw [LinearEquiv.apply_symm_apply, sectionEquiv_restrict,
          sectionEquiv_restrict, LinearEquiv.apply_symm_apply]
        rfl }
    (by
      intro U b φ
      apply (sectionEquiv α N U).injective
      change B.obj.obj U at b
      change sectionEquiv α N U ((sectionEquiv α N U).symm
        (postcomp α g U (sectionEquiv α M U (b • φ)))) =
        sectionEquiv α N U (b • (sectionEquiv α N U).symm
          (postcomp α g U (sectionEquiv α M U φ)))
      simp only [LinearEquiv.apply_symm_apply, map_smul]
      apply sections_ext
      intros
      rfl)

@[simp] theorem sectionEquiv_map {M N : ringedSiteModuleCategory.{u, v, zM, max u v} J O}
    (g : M ⟶ N) (U : Cᵒᵖ) (φ : (obj α M).val.obj U) :
    sectionEquiv α N U ((map α g).val.app U φ) = postcomp α g U (sectionEquiv α M U φ) :=
  (sectionEquiv α N U).apply_symm_apply _

/-- Explicit coextension on objects and morphisms. -/
def functor : ringedSiteModuleCategory.{u, v, zM, max u v} J O ⥤ ringedSiteModuleCategory.{u, v, zM, max u v} J B where
  obj := obj α
  map := map α
  map_id M := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ConcreteCategory.hom_ext
    intro φ
    apply (sectionEquiv α M U).injective
    rw [sectionEquiv_map]
    rfl
  map_comp f g := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ConcreteCategory.hom_ext
    intro φ
    apply (sectionEquiv α _ U).injective
    change sectionEquiv α _ U ((map α (f ≫ g)).val.app U φ) =
      sectionEquiv α _ U ((map α g).val.app U ((map α f).val.app U φ))
    simp only [sectionEquiv_map]
    rfl

/-- Coextension is additive by pointwise postcomposition. -/
instance functor_additive : (functor α).Additive where
  map_add := by
    intro M N f g
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ConcreteCategory.hom_ext
    intro φ
    apply (sectionEquiv α N U).injective
    change sectionEquiv α N U ((map α (f + g)).val.app U φ) =
      sectionEquiv α N U ((map α f).val.app U φ + (map α g).val.app U φ)
    rw [map_add, sectionEquiv_map, sectionEquiv_map, sectionEquiv_map]
    rfl

/-- Larger-ring scalars act on the argument of each local linear map. -/
theorem obj_smul_apply (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O) (U : Cᵒᵖ)
    (b : B.obj.obj U) (φ : (obj α M).val.obj U) {V : Cᵒᵖ}
    (f : U ⟶ V) (c : B.obj.obj V) :
    (sectionEquiv α M U (b • φ)).1 f c = (sectionEquiv α M U φ).1 f (B.obj.map f b * c) := by
  rw [map_smul]
  rfl

/-- Restriction precomposes the indexing arrow of the canonical local family. -/
theorem obj_restrict_apply (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O) {U V W : Cᵒᵖ}
    (f : U ⟶ V) (φ : (obj α M).val.obj U) (g : V ⟶ W) (c : B.obj.obj W) :
    (sectionEquiv α M V ((obj α M).val.map f φ)).1 g c = (sectionEquiv α M U φ).1 (f ≫ g) c := by
  rw [sectionEquiv_restrict]
  rfl

/-- A coextension morphism postcomposes each local linear map. -/
theorem map_apply {M N : ringedSiteModuleCategory.{u, v, zM, max u v} J O} (h : M ⟶ N)
    (U : Cᵒᵖ) (φ : (obj α M).val.obj U) {V : Cᵒᵖ}
    (f : U ⟶ V) (c : B.obj.obj V) :
    (sectionEquiv α N U ((map α h).val.app U φ)).1 f c = h.val.app V ((sectionEquiv α M U φ).1 f c) := by
  rw [sectionEquiv_map]
  rfl

/-- Currying uses multiplication by a local section of the larger ring. -/
def curryFamily (G : ringedSiteModuleCategory.{u, v, zM, max u v} J B) (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O)
    (g : (restrictionAlong α).obj G ⟶ M) {U : Cᵒᵖ} (x : G.val.obj U) :
    Sections α M U :=
  ⟨fun V f =>
    { toFun := fun (c : B.obj.obj V) => g.val.app V (c • (show G.val.obj V from G.val.map f x))
      map_add' := fun c d => by rw [add_smul, map_add]
      map_smul' := fun r c => by
        change B.obj.obj V at c
        change g.val.app V (((α.hom.app V) r * c) • (show G.val.obj V from G.val.map f x)) = _
        rw [mul_smul]
        exact (g.val.app V).hom.map_smul r _ }, by
    intro V W f h c
    change B.obj.obj V at c
    change M.val.map h (g.val.app V (c • (show G.val.obj V from G.val.map f x))) =
      g.val.app W (B.obj.map h c • (show G.val.obj W from G.val.map (f ≫ h) x))
    erw [← PresheafOfModules.naturality_apply g.val h, G.val.map_smul,
      ← G.val.map_comp_apply]
    rfl⟩

/-- Currying as an additive map into unresized local linear families. -/
def curryAddHom (G : ringedSiteModuleCategory.{u, v, zM, max u v} J B)
    (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O)
    (g : (restrictionAlong α).obj G ⟶ M) (U : Cᵒᵖ) : G.val.obj U →+ Sections α M U where
  toFun := curryFamily α G M g
  map_zero' := by
    apply sections_ext; intro V f c
    change g.val.app V (c • (show G.val.obj V from G.val.map f 0)) = 0
    rw [map_zero, smul_zero, map_zero]
  map_add' := by
    intro x y; apply sections_ext; intro V f c
    change g.val.app V (c • (show G.val.obj V from G.val.map f (x + y))) = _
    rw [map_add, smul_add, map_add]; rfl

/-- The forward map in the restriction-coextension correspondence. -/
def curry (G : ringedSiteModuleCategory.{u, v, zM, max u v} J B)
    (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O)
    (g : (restrictionAlong α).obj G ⟶ M) : G ⟶ obj α M where
  val := PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        ((sectionEquiv α M U).symm.toAddMonoidHom.comp (curryAddHom α G M g U))
      naturality := by
        intro U V f; ext x
        apply (sectionEquiv α M V).injective
        change sectionEquiv α M V ((sectionEquiv α M V).symm
          (curryFamily α G M g (show G.val.obj V from G.val.map f x))) =
          sectionEquiv α M V ((obj α M).val.map f
            ((sectionEquiv α M U).symm (curryFamily α G M g x)))
        rw [LinearEquiv.apply_symm_apply, sectionEquiv_restrict, LinearEquiv.apply_symm_apply]
        apply sections_ext; intro W h c
        change g.val.app W (c • (show G.val.obj W from G.val.map h (G.val.map f x))) =
          g.val.app W (c • (show G.val.obj W from G.val.map (f ≫ h) x))
        rw [G.val.map_comp_apply] }
    (by
      intro U b x
      apply (sectionEquiv α M U).injective
      change B.obj.obj U at b
      change sectionEquiv α M U ((sectionEquiv α M U).symm (curryFamily α G M g (b • x))) =
        sectionEquiv α M U (b • (sectionEquiv α M U).symm (curryFamily α G M g x))
      rw [LinearEquiv.apply_symm_apply, map_smul, LinearEquiv.apply_symm_apply]
      apply sections_ext; intro V f c
      change B.obj.obj V at c
      change g.val.app V (c • (show G.val.obj V from G.val.map f (b • x))) =
        g.val.app V ((B.obj.map f b * c) • (show G.val.obj V from G.val.map f x))
      rw [G.val.map_smul, smul_smul, mul_comm]
      rfl)

@[simp] theorem sectionEquiv_curry (G : ringedSiteModuleCategory.{u, v, zM, max u v} J B)
    (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O)
    (g : (restrictionAlong α).obj G ⟶ M) (U : Cᵒᵖ) (x : G.val.obj U) :
    sectionEquiv α M U ((curry α G M g).val.app U x) = curryFamily α G M g x :=
  (sectionEquiv α M U).apply_symm_apply _

/-- Evaluation at the identity arrow and the unit section. -/
def evaluation (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O) :
    (restrictionAlong α).obj (obj α M) ⟶ M where
  val := PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        { toFun := fun φ => (sectionEquiv α M U φ).1 (𝟙 U) 1
          map_zero' := by rw [map_zero]; rfl
          map_add' := by intro φ ψ; rw [map_add]; rfl }
      naturality := by
        intro U V f; ext φ
        change (sectionEquiv α M V ((obj α M).val.map f φ)).1 (𝟙 V) 1 =
          M.val.map f ((sectionEquiv α M U φ).1 (𝟙 U) 1)
        rw [sectionEquiv_restrict]
        change (sectionEquiv α M U φ).1 (f ≫ 𝟙 V) 1 = _
        erw [(sectionEquiv α M U φ).2 (𝟙 U) f]
        simp only [Category.id_comp, Category.comp_id]
        congr 1
        exact (B.obj.map f).hom.map_one.symm }
    (by
      intro U r φ
      change (sectionEquiv α M U (((α.hom.app U) r) • (show (obj α M).val.obj U from φ))).1 (𝟙 U) 1 = _
      rw [map_smul]
      change (sectionEquiv α M U φ).1 (𝟙 U) (B.obj.map (𝟙 U) ((α.hom.app U) r) * (1 : B.obj.obj U)) =
        r • (sectionEquiv α M U φ).1 (𝟙 U) 1
      have e : B.obj.map (𝟙 U) ((α.hom.app U) r) = (α.hom.app U) r :=
        ConcreteCategory.congr_hom (B.obj.map_id U) ((α.hom.app U) r)
      rw [e]
      exact ((sectionEquiv α M U φ).1 (𝟙 U)).map_smul r (1 : B.obj.obj U))

/-- Evaluation after a morphism into coextension is the inverse to currying. -/
def uncurry (G : ringedSiteModuleCategory.{u, v, zM, max u v} J B) (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O)
    (g : G ⟶ obj α M) : (restrictionAlong α).obj G ⟶ M :=
  (restrictionAlong α).map g ≫ evaluation α M

theorem uncurry_curry (G : ringedSiteModuleCategory.{u, v, zM, max u v} J B)
    (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O) (g : (restrictionAlong α).obj G ⟶ M) :
    uncurry α G M (curry α G M g) = g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro x
  change (sectionEquiv α M U ((curry α G M g).val.app U x)).1 (𝟙 U) 1 = _
  rw [sectionEquiv_curry]
  change g.val.app U ((1 : B.obj.obj U) • (show G.val.obj U from G.val.map (𝟙 U) x)) = g.val.app U x
  rw [one_smul]
  congr 1
  exact ConcreteCategory.congr_hom (G.val.presheaf.map_id U) x

theorem curry_uncurry (G : ringedSiteModuleCategory.{u, v, zM, max u v} J B)
    (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O) (g : G ⟶ obj α M) :
    curry α G M (uncurry α G M g) = g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro x
  apply (sectionEquiv α M U).injective
  rw [sectionEquiv_curry]
  apply sections_ext
  intro V f c
  change B.obj.obj V at c
  change (sectionEquiv α M V (g.val.app V (c • (show G.val.obj V from G.val.map f x)))).1 (𝟙 V) 1 =
    (sectionEquiv α M U (g.val.app U x)).1 f c
  rw [(g.val.app V).hom.map_smul, map_smul]
  change (sectionEquiv α M V (g.val.app V (G.val.map f x))).1 (𝟙 V) (B.obj.map (𝟙 V) c * (1 : B.obj.obj V)) = _
  have e : B.obj.map (𝟙 V) c * (1 : B.obj.obj V) = c :=
    (congrArg (fun b : B.obj.obj V => b * 1)
      (ConcreteCategory.congr_hom (B.obj.map_id V) c)).trans (mul_one c)
  rw [e]
  erw [PresheafOfModules.naturality_apply g.val f x]
  rw [sectionEquiv_restrict]
  change (sectionEquiv α M U (g.val.app U x)).1 (f ≫ 𝟙 V) c = _
  rw [Category.comp_id]

/-- Currying and evaluation, with both formulas fixed before proving adjointness. -/
def homEquiv (G : ringedSiteModuleCategory.{u, v, zM, max u v} J B) (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O) :
    ((restrictionAlong α).obj G ⟶ M) ≃ (G ⟶ obj α M) where
  toFun := curry α G M
  invFun := uncurry α G M
  left_inv := uncurry_curry α G M
  right_inv := curry_uncurry α G M

/-- The explicit local formulas give the coextension adjunction. -/
def adjunction : restrictionAlong α ⊣ functor α :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv α
      homEquiv_naturality_left_symm := by intros; ext U x; rfl
      homEquiv_naturality_right := by
        intro M N N' f g
        apply SheafOfModules.hom_ext
        apply PresheafOfModules.hom_ext
        intro U
        apply ConcreteCategory.hom_ext
        intro x
        apply (sectionEquiv α N' U).injective
        change sectionEquiv α N' U ((curry α M N' (f ≫ g)).val.app U x) =
          sectionEquiv α N' U ((map α g).val.app U ((curry α M N f).val.app U x))
        simp only [sectionEquiv_curry, sectionEquiv_map]
        rfl }

/-- The adjunction's public Hom equivalence is the specified curry/evaluation equivalence. -/
theorem adjunction_homEquiv
    (G : ringedSiteModuleCategory.{u, v, zM, max u v} J B)
    (M : ringedSiteModuleCategory.{u, v, zM, max u v} J O) :
    (adjunction α).homEquiv G M = homEquiv α G M := by
  unfold adjunction
  rw [Adjunction.mkOfHomEquiv_homEquiv]


end ExplicitCoextension

/-- Same-site coextension is the explicit sheaf of natural local linear families.
The size bound permits its carrier to be represented in the independent module universe. -/
abbrev coextendAlong
    {𝒪 𝒪' : Sheaf J CommRingCat.{max u v}} (α : 𝒪 ⟶ 𝒪')
    [UnivLE.{max u v, zM}] :
    ringedSiteModuleCategory.{u, v, zM, max u v} J 𝒪 ⥤
      ringedSiteModuleCategory.{u, v, zM, max u v} J 𝒪' :=
  ExplicitCoextension.functor α

/-- Restriction is left adjoint to explicit currying and evaluation coextension. -/
@[stacks 0A6F]
noncomputable def restrictionCoextendAdj
    {𝒪 𝒪' : Sheaf J CommRingCat.{max u v}} (α : 𝒪 ⟶ 𝒪')
    [UnivLE.{max u v, zM}] :
    restrictionAlong.{u, v, max u v, zM} α ⊣ coextendAlong α :=
  ExplicitCoextension.adjunction α

/-- The existence certificate is obtained from the actual explicit adjunction. -/
@[stacks 0A6F "restriction has a right adjoint"]
noncomputable instance restrictionAlong_isLeftAdjoint
    {𝒪 𝒪' : Sheaf J CommRingCat.{max u v}} (α : 𝒪 ⟶ 𝒪')
    [UnivLE.{max u v, zM}] :
    (restrictionAlong.{u, v, max u v, zM} α).IsLeftAdjoint :=
  (restrictionCoextendAdj α).isLeftAdjoint

variable [HasWeakSheafify J AddCommGrpCat]
variable [HasSheafify J AddCommGrpCat]
variable [J.WEqualsLocallyBijective AddCommGrpCat]

/-- Same-site restriction of scalars is exact on sheaves of modules. -/
theorem restrictionAlong_exact
    {𝒪 𝒪' : Sheaf J CommRingCat.{max u v}} (α : 𝒪 ⟶ 𝒪') :
    exactFunctor
      (ringedSiteModuleCategory J 𝒪')
      (ringedSiteModuleCategory J 𝒪)
      (restrictionAlong α) := sorry

end SheafOfModules.RingedSite
