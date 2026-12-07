module

public import Mathlib.CategoryTheory.Generator.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.AbelianDual.Functor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Evaluation into an abelian bidual

This file constructs the canonical map from a module sheaf to its double abelian dual. The
construction is explicit on every slice site: a section `x` is sent to the functional which
evaluates `q` on the restriction of `x`. It also isolates the exact separation hypothesis needed
for these evaluation maps to be monomorphisms.

As in `AbelianDual.Functor`, the coefficient sheaf may live in an independent universe, while
modules and the dual target live in a universe containing the site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v w z

namespace SheafOfModules.RingedSite.AbelianDual

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose
  (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasSheafify J AddCommGrpCat.{max u v z}]
variable (O : Sheaf J CommRingCat.{w})

/-- Double abelian dualization as a covariant endofunctor of module sheaves. -/
@[stacks 01DS "abelian bidual functor"]
abbrev bidualFunctor
    (𝒥 : Sheaf J AddCommGrpCat.{max u v z}) :
    ringedSiteModuleCategory.{u, v, max u v z, w} J O ⥤
      ringedSiteModuleCategory.{u, v, max u v z, w} J O :=
  (functor O 𝒥).rightOp ⋙ functor O 𝒥

/-- The double abelian dual of a module sheaf. -/
abbrev bidual
    (𝒥 : Sheaf J AddCommGrpCat.{max u v z})
    (F : ringedSiteModuleCategory.{u, v, max u v z, w} J O) :
    ringedSiteModuleCategory.{u, v, max u v z, w} J O :=
  (bidualFunctor O 𝒥).obj F

/-- A natural transformation to the bidual is the canonical evaluation when, locally,
it sends `x` to the functional `f ↦ f(x)`. -/
def IsEvaluation
    (𝒥 : Sheaf J AddCommGrpCat.{max u v z})
    (e : 𝟭 (ringedSiteModuleCategory.{u, v, max u v z, w} J O) ⟶
      bidualFunctor O 𝒥) : Prop :=
  ∀ (F : ringedSiteModuleCategory.{u, v, max u v z, w} J O) (U : Cᵒᵖ) (x : F.val.obj U)
      (f : LocalHom O 𝒥 F U),
    (((e.app F).val.app U).hom x).hom.app (op (Over.mk (𝟙 U.unop))) f =
      f.hom.app (op (Over.mk (𝟙 U.unop))) x

/-- Evaluate a local functional `q` on the restriction of `x` to an object of the slice site. -/
noncomputable def evalAppFun
    (𝒥 : Sheaf J AddCommGrpCat.{max u v z})
    (F : ringedSiteModuleCategory.{u, v, max u v z, w} J O) (U : Cᵒᵖ) (x : F.val.obj U)
    (V : (Over U.unop)ᵒᵖ) :
    ((SheafOfModules.toSheaf ((ringSheaf J O).over U.unop)).obj
      ((dual O 𝒥 F).over U.unop)).obj.obj V → (𝒥.over U.unop).obj.obj V :=
  fun q ↦
    q.hom.app (op (Over.mk (𝟙 V.unop.left)))
      (F.val.map V.unop.hom.op x)

/-- Local evaluation sends the zero functional to zero. -/
@[simp]
theorem evalAppFun_zero
    (𝒥 : Sheaf J AddCommGrpCat.{max u v z})
    (F : ringedSiteModuleCategory.{u, v, max u v z, w} J O) (U : Cᵒᵖ) (x : F.val.obj U)
    (V : (Over U.unop)ᵒᵖ) :
    evalAppFun O 𝒥 F U x V 0 = 0 := by
  rfl

/-- Local evaluation is additive in the functional. -/
theorem evalAppFun_add
    (𝒥 : Sheaf J AddCommGrpCat.{max u v z})
    (F : ringedSiteModuleCategory.{u, v, max u v z, w} J O) (U : Cᵒᵖ) (x : F.val.obj U)
    (V : (Over U.unop)ᵒᵖ)
    (q q' : ((SheafOfModules.toSheaf ((ringSheaf J O).over U.unop)).obj
      ((dual O 𝒥 F).over U.unop)).obj.obj V) :
    evalAppFun O 𝒥 F U x V (q + q') =
      evalAppFun O 𝒥 F U x V q + evalAppFun O 𝒥 F U x V q' := by
  rfl

/-- Evaluation at a restricted section as a morphism of abelian groups. -/
noncomputable def evalApp
    (𝒥 : Sheaf J AddCommGrpCat.{max u v z})
    (F : ringedSiteModuleCategory.{u, v, max u v z, w} J O) (U : Cᵒᵖ) (x : F.val.obj U)
    (V : (Over U.unop)ᵒᵖ) :
    ((SheafOfModules.toSheaf ((ringSheaf J O).over U.unop)).obj
      ((dual O 𝒥 F).over U.unop)).obj.obj V ⟶ (𝒥.over U.unop).obj.obj V :=
  AddCommGrpCat.ofHom
    { toFun := evalAppFun O 𝒥 F U x V
      map_zero' := evalAppFun_zero O 𝒥 F U x V
      map_add' := evalAppFun_add O 𝒥 F U x V }

/-- Evaluation at a restricted section is natural on the slice site. -/
theorem evalApp_naturality
    (𝒥 : Sheaf J AddCommGrpCat.{max u v z})
    (F : ringedSiteModuleCategory.{u, v, max u v z, w} J O) (U : Cᵒᵖ) (x : F.val.obj U)
    {V W : (Over U.unop)ᵒᵖ} (i : V ⟶ W) :
    ((SheafOfModules.toSheaf ((ringSheaf J O).over U.unop)).obj
          ((dual O 𝒥 F).over U.unop)).obj.map i ≫
        evalApp O 𝒥 F U x W =
      evalApp O 𝒥 F U x V ≫ (𝒥.over U.unop).obj.map i := by
  ext q
  change LocalHom O 𝒥 F (op V.unop.left) at q
  let j : Over.mk i.unop.left ⟶ Over.mk (𝟙 V.unop.left) :=
    Over.homMk i.unop.left (Category.comp_id _)
  have h := ConcreteCategory.congr_hom (q.hom.naturality j.op)
    (F.val.map V.unop.hom.op x)
  change q.hom.app (op (Over.mk ((𝟙 W.unop.left) ≫ i.unop.left)))
      (F.val.map W.unop.hom.op x) =
    (𝒥.obj.map i.unop.left.op) (q.hom.app (op (Over.mk (𝟙 V.unop.left)))
      (F.val.map V.unop.hom.op x))
  have hi : (𝟙 W.unop.left) ≫ i.unop.left = i.unop.left := Category.id_comp _
  rw [hi]
  change q.hom.app (op (Over.mk i.unop.left))
      (F.val.map i.unop.left.op (F.val.map V.unop.hom.op x)) =
    (𝒥.obj.map i.unop.left.op) (q.hom.app (op (Over.mk (𝟙 V.unop.left)))
      (F.val.map V.unop.hom.op x)) at h
  rw [← F.val.map_comp_apply, ← op_comp, Over.w i.unop] at h
  exact h

/-- A section of `F` over `U` evaluates local dual sections to a section of `𝒥|U`. -/
@[stacks 01DS "local bidual evaluation"]
noncomputable def evalLocal
    (𝒥 : Sheaf J AddCommGrpCat.{max u v z})
    (F : ringedSiteModuleCategory.{u, v, max u v z, w} J O) (U : Cᵒᵖ) (x : F.val.obj U) :
    LocalHom O 𝒥 (dual O 𝒥 F) U where
  hom :=
    { app V := evalApp O 𝒥 F U x V
      naturality := fun {_ _} i ↦ evalApp_naturality O 𝒥 F U x i }

/-- Local bidual evaluation is additive in the evaluated section. -/
theorem evalLocal_add
    (𝒥 : Sheaf J AddCommGrpCat.{max u v z})
    (F : ringedSiteModuleCategory.{u, v, max u v z, w} J O) (U : Cᵒᵖ) (x y : F.val.obj U) :
    evalLocal O 𝒥 F U (x + y) = evalLocal O 𝒥 F U x + evalLocal O 𝒥 F U y := by
  apply Sheaf.hom_ext
  ext V q
  change LocalHom O 𝒥 F (op V.unop.left) at q
  change q.hom.app (op (Over.mk (𝟙 V.unop.left)))
      (F.val.map V.unop.hom.op (x + y)) =
    q.hom.app (op (Over.mk (𝟙 V.unop.left))) (F.val.map V.unop.hom.op x) +
      q.hom.app (op (Over.mk (𝟙 V.unop.left))) (F.val.map V.unop.hom.op y)
  rw [map_add]
  exact (q.hom.app (op (Over.mk (𝟙 V.unop.left)))).hom.map_add _ _

/-- Local bidual evaluation is linear over local sections of `O`. -/
theorem evalLocal_smul
    (𝒥 : Sheaf J AddCommGrpCat.{max u v z})
    (F : ringedSiteModuleCategory.{u, v, max u v z, w} J O) (U : Cᵒᵖ)
    (r : O.obj.obj U) (x : F.val.obj U) :
    evalLocal O 𝒥 F U (r • x) = r • evalLocal O 𝒥 F U x := by
  apply Sheaf.hom_ext
  ext V q
  change LocalHom O 𝒥 F (op V.unop.left) at q
  change q.hom.app (op (Over.mk (𝟙 V.unop.left)))
      (F.val.map V.unop.hom.op (r • x)) =
    (O.obj.map V.unop.hom.op r • q).hom.app
      (op (Over.mk (𝟙 V.unop.left))) (F.val.map V.unop.hom.op x)
  rw [smul_eq_comp]
  change q.hom.app (op (Over.mk (𝟙 V.unop.left)))
      (F.val.map V.unop.hom.op (r • x)) =
    q.hom.app (op (Over.mk (𝟙 V.unop.left)))
      (@SMul.smul ((ringSheaf J O).obj.obj (op V.unop.left))
        (F.val.obj (op V.unop.left)) inferInstance
        (O.obj.map (𝟙 V.unop.left).op (O.obj.map V.unop.hom.op r))
        (F.val.map V.unop.hom.op x))
  simp only [op_id]
  rw [O.obj.map_id (op V.unop.left)]
  exact congrArg (fun t ↦ q.hom.app (op (Over.mk (𝟙 V.unop.left))) t)
    (F.val.map_smul V.unop.hom.op r x)

/-- The component on `U` of canonical evaluation into the double abelian dual. -/
@[stacks 01DS "bidual evaluation component"]
noncomputable def toBidualApp
    (𝒥 : Sheaf J AddCommGrpCat.{max u v z})
    (F : ringedSiteModuleCategory.{u, v, max u v z, w} J O) (U : Cᵒᵖ) :
    F.val.obj U ⟶ (dual O 𝒥 (dual O 𝒥 F)).val.obj U :=
  ModuleCat.ofHom
    (X := F.val.obj U)
    (Y := (dual O 𝒥 (dual O 𝒥 F)).val.obj U)
    { toFun := evalLocal O 𝒥 F U
      map_add' := evalLocal_add O 𝒥 F U
      map_smul' := evalLocal_smul O 𝒥 F U }

/-- Canonical evaluation into the bidual commutes with restriction on the base site. -/
theorem toBidualApp_naturality
    (𝒥 : Sheaf J AddCommGrpCat.{max u v z})
    (F : ringedSiteModuleCategory.{u, v, max u v z, w} J O) {U V : Cᵒᵖ} (i : U ⟶ V) :
    F.val.map i ≫
        (ModuleCat.restrictScalars (O.obj.map i).hom).map (toBidualApp O 𝒥 F V) =
      toBidualApp O 𝒥 F U ≫ (dual O 𝒥 (dual O 𝒥 F)).val.map i := by
  ext x
  apply Sheaf.hom_ext
  ext W q
  change q.hom.app (op (Over.mk (𝟙 W.unop.left)))
      (F.val.map W.unop.hom.op (F.val.map i x)) =
    q.hom.app (op (Over.mk (𝟙 W.unop.left)))
      (F.val.map (W.unop.hom ≫ i.unop).op x)
  rw [op_comp, F.val.map_comp_apply, Quiver.Hom.op_unop]

/-- Canonical evaluation of a module sheaf into its double abelian dual. -/
@[stacks 01DS "canonical bidual evaluation"]
noncomputable def toBidual
    (𝒥 : Sheaf J AddCommGrpCat.{max u v z})
    (F : ringedSiteModuleCategory.{u, v, max u v z, w} J O) : F ⟶ bidual O 𝒥 F where
  val :=
    { app U := toBidualApp O 𝒥 F U
      naturality := toBidualApp_naturality O 𝒥 F }

/-- Canonical bidual evaluation is natural in the module sheaf. -/
theorem toBidual_naturality
    (𝒥 : Sheaf J AddCommGrpCat.{max u v z})
    {F G : ringedSiteModuleCategory.{u, v, max u v z, w} J O} (f : F ⟶ G) :
    f ≫ toBidual O 𝒥 G =
      toBidual O 𝒥 F ≫ (bidualFunctor O 𝒥).map f := by
  ext U x
  apply Sheaf.hom_ext
  ext V q
  change q.hom.app (op (Over.mk (𝟙 V.unop.left)))
      (G.val.map V.unop.hom.op ((f.val.app U).hom x)) =
    q.hom.app (op (Over.mk (𝟙 V.unop.left)))
      ((f.val.app (op V.unop.left)).hom (F.val.map V.unop.hom.op x))
  have h := ConcreteCategory.congr_hom (f.val.naturality V.unop.hom.op) x
  exact congrArg (fun t ↦ q.hom.app (op (Over.mk (𝟙 V.unop.left))) t) h.symm

/-- Naturality of bidual evaluation in the identity-functor presentation. -/
theorem evaluation_naturality
    (𝒥 : Sheaf J AddCommGrpCat.{max u v z})
    {F G : ringedSiteModuleCategory.{u, v, max u v z, w} J O} (f : F ⟶ G) :
    (𝟭 (ringedSiteModuleCategory.{u, v, max u v z, w} J O)).map f ≫ toBidual O 𝒥 G =
      toBidual O 𝒥 F ≫ (bidualFunctor O 𝒥).map f := by
  exact toBidual_naturality O 𝒥 f

/-- Canonical bidual evaluation as a natural transformation. -/
@[stacks 01DS "canonical bidual evaluation transformation"]
noncomputable def evaluation
    (𝒥 : Sheaf J AddCommGrpCat.{max u v z}) :
    𝟭 (ringedSiteModuleCategory.{u, v, max u v z, w} J O) ⟶ bidualFunctor O 𝒥 where
  app F := toBidual O 𝒥 F
  naturality := fun {_ _} f ↦ evaluation_naturality O 𝒥 f

/-- The canonical evaluation transformation satisfies the local formula `x ↦ (f ↦ f(x))`. -/
theorem evaluation_isEvaluation
    (𝒥 : Sheaf J AddCommGrpCat.{max u v z}) :
    IsEvaluation O 𝒥 (evaluation O 𝒥) := by
  intro F U x f
  change f.hom.app (op (Over.mk (𝟙 U.unop))) (F.val.map (𝟙 U.unop).op x) = _
  simp

/-- The abelian sheaf `𝒥` separates module maps when local maps into `𝒥` detect equality. -/
@[stacks 01DS "abelian dual separates module maps"]
def Separates
    (𝒥 : Sheaf J AddCommGrpCat.{max u v z}) : Prop :=
  ∀ {F G : ringedSiteModuleCategory.{u, v, max u v z, w} J O} (f g : F ⟶ G),
    (∀ (U : Cᵒᵖ) (q : LocalHom O 𝒥 G U),
      preFun O 𝒥 f U q = preFun O 𝒥 g U q) → f = g

/-- A coseparator among abelian sheaves separates the underlying maps of module sheaves. -/
theorem separates_of_isCoseparator
    (𝒥 : Sheaf J AddCommGrpCat.{max u v z}) (h𝒥 : IsCoseparator 𝒥) :
    Separates O 𝒥 := by
  intro F G f g h
  have hfg : (underlying O).map f = (underlying O).map g := by
    apply h𝒥.def
    intro q
    apply Sheaf.hom_ext
    ext U x
    let qU : LocalHom O 𝒥 G U :=
      { hom := Functor.whiskerLeft (Over.forget U.unop).op q.hom }
    have e := congrArg (fun k ↦ k.hom.app (op (Over.mk (𝟙 U.unop))) x) (h U qU)
    exact e
  ext U x
  exact congrArg (fun k : (underlying O).obj F ⟶ (underlying O).obj G ↦
    (k.hom.app U).hom x) hfg

/-- If `𝒥` separates module maps, every component of canonical bidual evaluation is monic. -/
@[stacks 01DS]
theorem mono_toBidual
    (𝒥 : Sheaf J AddCommGrpCat.{max u v z})
    (h𝒥 : Separates O 𝒥) (F : ringedSiteModuleCategory.{u, v, max u v z, w} J O) :
    Mono (toBidual O 𝒥 F) := by
  constructor
  intro G f g h
  apply h𝒥 f g
  intro U q
  apply Sheaf.hom_ext
  ext V x
  let qV := restrictFun O 𝒥 F V.unop.hom.op q
  have e := congrArg (fun k : G ⟶ bidual O 𝒥 F ↦
    (((k.val.app (op V.unop.left)).hom x).hom.app
      (op (Over.mk (𝟙 V.unop.left)))) qV) h
  change qV.hom.app (op (Over.mk (𝟙 V.unop.left)))
      (F.val.map (𝟙 V.unop.left).op ((f.val.app (op V.unop.left)).hom x)) =
    qV.hom.app (op (Over.mk (𝟙 V.unop.left)))
      (F.val.map (𝟙 V.unop.left).op ((g.val.app (op V.unop.left)).hom x)) at e
  simp only [op_id, PresheafOfModules.map_id] at e
  change qV.hom.app (op (Over.mk (𝟙 V.unop.left)))
      ((f.val.app (op V.unop.left)).hom x) =
    qV.hom.app (op (Over.mk (𝟙 V.unop.left)))
      ((g.val.app (op V.unop.left)).hom x) at e
  change q.hom.app (op (Over.mk ((𝟙 V.unop.left) ≫ V.unop.hom)))
      ((f.val.app (op V.unop.left)).hom x) =
    q.hom.app (op (Over.mk ((𝟙 V.unop.left) ≫ V.unop.hom)))
      ((g.val.app (op V.unop.left)).hom x) at e
  have hi : (𝟙 V.unop.left) ≫ V.unop.hom = V.unop.hom := Category.id_comp _
  rw [hi] at e
  exact e

/-- Evaluation into the bidual defined by a coseparator is monic. -/
@[stacks 01DS "coseparator form"]
theorem mono_toBidual_of_isCoseparator
    (𝒥 : Sheaf J AddCommGrpCat.{max u v z}) (h𝒥 : IsCoseparator 𝒥)
    (F : ringedSiteModuleCategory.{u, v, max u v z, w} J O) :
    Mono (toBidual O 𝒥 F) := by
  exact mono_toBidual O 𝒥 (separates_of_isCoseparator O 𝒥 h𝒥) F

end SheafOfModules.RingedSite.AbelianDual
