module

public import ReasLib.CategoryTheory.Sites.Topos.InternalModule
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings

@[expose] public section

open CategoryTheory

universe u₀ v₀ u₁ v₁ w

universe uC vC uD vD

namespace CategoryTheory.Adjunction

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

variable {C : Type uC} [Category.{vC} C] [CartesianMonoidalCategory C] [BraidedCategory C]
variable {D : Type uD} [Category.{vD} D] [CartesianMonoidalCategory D] [BraidedCategory D]
variable {F : C ⥤ D} [F.Braided] {G : D ⥤ C} [G.Braided] (adj : F ⊣ G)
set_option backward.isDefEq.respectTransparency false in
/-- A Cartesian adjunction transports a two-sorted binary-operation diagram
along its forward Hom equivalence. -/
theorem homEquiv_binary_operation
    {A M : C} {B N : D} (a : A ⊗ M ⟶ M) (b : B ⊗ N ⟶ N)
    (qA : F.obj A ⟶ B) (qM : F.obj M ⟶ N)
    (hq : Functor.LaxMonoidal.μ F A M ≫ F.map a ≫ qM = (qA ⊗ₘ qM) ≫ b) :
    a ≫ (adj.homEquiv _ _) qM =
      ((adj.homEquiv _ _) qA ⊗ₘ (adj.homEquiv _ _) qM) ≫
        Functor.LaxMonoidal.μ G B N ≫ G.map b := by
  letI := NatTrans.IsMonoidal.of_cartesianMonoidalCategory (𝟭 C) (F ⋙ G) adj.unit
  have hu : adj.unit.app (A ⊗ M) =
      (adj.unit.app A ⊗ₘ adj.unit.app M) ≫
        Functor.LaxMonoidal.μ G (F.obj A) (F.obj M) ≫ G.map (Functor.LaxMonoidal.μ F A M) := by
    simpa only [Functor.LaxMonoidal.id_μ, Category.id_comp,
      Functor.LaxMonoidal.comp_μ, Category.assoc] using NatTrans.IsMonoidal.tensor (τ := adj.unit) (X := A) (Y := M)
  simp only [Adjunction.homEquiv_unit]
  calc
    _ = adj.unit.app (A ⊗ M) ≫ G.map (F.map a) ≫ G.map qM := by
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun k => k ≫ G.map qM) (adj.unit.naturality a)).trans
          (Category.assoc _ _ _))
    _ = (adj.unit.app A ⊗ₘ adj.unit.app M) ≫
        Functor.LaxMonoidal.μ G (F.obj A) (F.obj M) ≫
          G.map (Functor.LaxMonoidal.μ F A M ≫ F.map a ≫ qM) := by
      rw [hu]
      simp only [Functor.map_comp, Category.assoc]
    _ = (adj.unit.app A ⊗ₘ adj.unit.app M) ≫
        Functor.LaxMonoidal.μ G (F.obj A) (F.obj M) ≫ G.map ((qA ⊗ₘ qM) ≫ b) := by rw [hq]
    _ = (adj.unit.app A ⊗ₘ adj.unit.app M) ≫ (G.map qA ⊗ₘ G.map qM) ≫
        Functor.LaxMonoidal.μ G B N ≫ G.map b := by
      rw [G.map_comp, ← Functor.LaxMonoidal.μ_natural_assoc]
    _ = _ := by rw [← Category.assoc, ← tensorHom_comp_tensorHom]
set_option backward.isDefEq.respectTransparency false in
/-- The inverse Hom equivalence transports the same binary-operation diagram
back through the Cartesian adjunction. -/
theorem homEquiv_symm_binary_operation
    {A M : C} {B N : D} (a : A ⊗ M ⟶ M) (b : B ⊗ N ⟶ N)
    (kA : A ⟶ G.obj B) (kM : M ⟶ G.obj N)
    (hk : a ≫ kM = (kA ⊗ₘ kM) ≫ Functor.LaxMonoidal.μ G B N ≫ G.map b) :
    Functor.LaxMonoidal.μ F A M ≫ F.map a ≫ (adj.homEquiv _ _).symm kM =
      ((adj.homEquiv _ _).symm kA ⊗ₘ (adj.homEquiv _ _).symm kM) ≫ b := by
  letI := NatTrans.IsMonoidal.of_cartesianMonoidalCategory (G ⋙ F) (𝟭 D) adj.counit
  have he : Functor.LaxMonoidal.μ F (G.obj B) (G.obj N) ≫
      F.map (Functor.LaxMonoidal.μ G B N) ≫ adj.counit.app (B ⊗ N) =
        (adj.counit.app B ⊗ₘ adj.counit.app N) := by
    simpa only [Functor.LaxMonoidal.id_μ, Category.comp_id,
      Functor.LaxMonoidal.comp_μ, Category.assoc] using NatTrans.IsMonoidal.tensor (τ := adj.counit) (X := B) (Y := N)
  simp only [Adjunction.homEquiv_counit]
  calc
    _ = Functor.LaxMonoidal.μ F A M ≫ F.map (a ≫ kM) ≫ adj.counit.app N := by
      simp only [Functor.map_comp, Category.assoc]
    _ = Functor.LaxMonoidal.μ F A M ≫ F.map ((kA ⊗ₘ kM) ≫
        Functor.LaxMonoidal.μ G B N ≫ G.map b) ≫ adj.counit.app N := by rw [hk]
    _ = (F.map kA ⊗ₘ F.map kM) ≫
        Functor.LaxMonoidal.μ F (G.obj B) (G.obj N) ≫
          F.map (Functor.LaxMonoidal.μ G B N) ≫ adj.counit.app (B ⊗ N) ≫ b := by
      simp only [Functor.map_comp, Category.assoc]
      rw [← Functor.LaxMonoidal.μ_natural_assoc]
      exact congrArg (fun k => (F.map kA ⊗ₘ F.map kM) ≫
        Functor.LaxMonoidal.μ F (G.obj B) (G.obj N) ≫
          F.map (Functor.LaxMonoidal.μ G B N) ≫ k)
        (adj.counit.naturality b)
    _ = (F.map kA ⊗ₘ F.map kM) ≫ (adj.counit.app B ⊗ₘ adj.counit.app N) ≫ b := by
      simpa only [Category.assoc] using
        congrArg (fun k => (F.map kA ⊗ₘ F.map kM) ≫ k ≫ b) he
    _ = _ := by rw [← Category.assoc, ← tensorHom_comp_tensorHom]
end CategoryTheory.Adjunction

namespace CategoryTheory.Sheaf.InternalModule

variable {C : Type u₀} [Category.{v₀} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget RingCat.{w})]

/-- The component function with its module carriers retained for instance
inference. Forgetting to a type-valued sheaf erases these bundled instances. -/
noncomputable def underlyingApp (R : Sheaf J RingCat.{w})
    {M N : SheafOfModules.{w} R}
    (α : (ToInternal.underlying R).obj M ⟶ (ToInternal.underlying R).obj N)
    (U : Cᵒᵖ) : M.val.obj U → N.val.obj U := α.hom.app U

/-- Lift a genuinely additive and linear map of underlying sheaves to a
module map. The function is supplied explicitly; no morphism is chosen from
an existence statement. -/
noncomputable def homOfUnderlying (R : Sheaf J RingCat.{w})
    {M N : SheafOfModules.{w} R}
    (α : (ToInternal.underlying R).obj M ⟶ (ToInternal.underlying R).obj N)
    (ha : ∀ U (x y : M.val.obj U),
      underlyingApp R α U (x + y) =
        underlyingApp R α U x + underlyingApp R α U y)
    (hs : ∀ U (r : R.obj.obj U) (x : M.val.obj U),
      underlyingApp R α U (r • x) = r • underlyingApp R α U x) :
    M ⟶ N where
  val :=
    { app := fun U ↦
        @ModuleCat.ofHom (R.obj.obj U) _ (M.val.obj U) (N.val.obj U)
          (M.val.obj U).isAddCommGroup (M.val.obj U).isModule
          (N.val.obj U).isAddCommGroup (N.val.obj U).isModule
          { toFun := α.hom.app U
            map_add' := ha U
            map_smul' := hs U }
      naturality := by
        intro U V g
        ext x
        exact NatTrans.naturality_apply α.hom g x }

/-- Lift an isomorphism of underlying sheaf-valued functors whose forward components
preserve addition and scalar multiplication. The given inverse functions are retained. -/
noncomputable def functorIsoOfUnderlying {A : Type u₁} [Category.{v₁} A]
    (R : Sheaf J RingCat.{w}) {F G : A ⥤ SheafOfModules.{w} R}
    (e : F ⋙ ToInternal.underlying R ≅ G ⋙ ToInternal.underlying R)
    (ha : ∀ M U (x y : (F.obj M).val.obj U),
      underlyingApp R (e.hom.app M) U (x + y) =
        underlyingApp R (e.hom.app M) U x + underlyingApp R (e.hom.app M) U y)
    (hs : ∀ M U (r : R.obj.obj U) (x : (F.obj M).val.obj U),
      underlyingApp R (e.hom.app M) U (r • x) =
        r • underlyingApp R (e.hom.app M) U x) : F ≅ G :=
  NatIso.ofComponents
    (fun M ↦ (SheafOfModules.fullyFaithfulForget R).preimageIso
      (PresheafOfModules.isoMk (fun U ↦
        LinearEquiv.toModuleIso
          { ((((sheafToPresheaf J (Type w)).mapIso (e.app M)).app U).toEquiv) with
            map_add' := ha M U
            map_smul' := hs M U }) (by
          intro U V g
          ext x
          exact NatTrans.naturality_apply (e.hom.app M).hom g x)))
    (by
      intro M N g
      ext U x
      exact congrArg (fun k => k.hom.app U x) (e.hom.naturality g))

/-- The lifted forward map is the supplied underlying component function. -/
@[simp]
theorem functorIsoOfUnderlying_hom_app {A : Type u₁} [Category.{v₁} A]
    (R : Sheaf J RingCat.{w}) {F G : A ⥤ SheafOfModules.{w} R}
    (e : F ⋙ ToInternal.underlying R ≅ G ⋙ ToInternal.underlying R)
    (ha : ∀ M U (x y : (F.obj M).val.obj U),
      underlyingApp R (e.hom.app M) U (x + y) =
        underlyingApp R (e.hom.app M) U x + underlyingApp R (e.hom.app M) U y)
    (hs : ∀ M U (r : R.obj.obj U) (x : (F.obj M).val.obj U),
      underlyingApp R (e.hom.app M) U (r • x) =
        r • underlyingApp R (e.hom.app M) U x)
    (M : A) (U : Cᵒᵖ) (x : (F.obj M).val.obj U) :
    (((functorIsoOfUnderlying R e ha hs).hom.app M).val.app U).hom x =
      underlyingApp R (e.hom.app M) U x := rfl

/-- The lifted inverse map is the supplied inverse component function. -/
@[simp]
theorem functorIsoOfUnderlying_inv_app {A : Type u₁} [Category.{v₁} A]
    (R : Sheaf J RingCat.{w}) {F G : A ⥤ SheafOfModules.{w} R}
    (e : F ⋙ ToInternal.underlying R ≅ G ⋙ ToInternal.underlying R)
    (ha : ∀ M U (x y : (F.obj M).val.obj U),
      underlyingApp R (e.hom.app M) U (x + y) =
        underlyingApp R (e.hom.app M) U x + underlyingApp R (e.hom.app M) U y)
    (hs : ∀ M U (r : R.obj.obj U) (x : (F.obj M).val.obj U),
      underlyingApp R (e.hom.app M) U (r • x) =
        r • underlyingApp R (e.hom.app M) U x)
    (M : A) (U : Cᵒᵖ) (x : (G.obj M).val.obj U) :
    (((functorIsoOfUnderlying R e ha hs).inv.app M).val.app U).hom x =
      underlyingApp R (e.inv.app M) U x := rfl

end CategoryTheory.Sheaf.InternalModule

namespace CategoryTheory.MorphismOfTopoiIn

variable {C₀ : Type u₀} [Category.{v₀} C₀] {J₀ : GrothendieckTopology C₀}
variable {C₁ : Type u₁} [Category.{v₁} C₁] {J₁ : GrothendieckTopology C₁}
variable [J₀.HasSheafCompose (forget RingCat.{w})]
variable [J₁.HasSheafCompose (forget RingCat.{w})]
variable (f : MorphismOfTopoiIn.{u₀, u₁, v₀, v₁, w} J₀ J₁)
variable (R : Sheaf J₀ RingCat.{w})

/-- Direct image over the original coefficient ring: after module direct
image, restrict scalars along the actual ring-adjunction unit. -/
noncomputable def moduleRightOver :
    SheafOfModules.{w} (f.ringInverseImage.obj R) ⥤ SheafOfModules.{w} R :=
  f.moduleDirectImage (f.ringInverseImage.obj R) ⋙
    SheafOfModules.restrictScalars (f.ringAdjunction.unit.app R)

/-- Restricting scalars does not change the underlying sheaf, so the direct
image comparison remains the canonical one. -/
noncomputable def moduleRightOverForgetIso :
    f.moduleRightOver R ⋙ Sheaf.InternalModule.ToInternal.underlying R ≅
      Sheaf.InternalModule.ToInternal.underlying (f.ringInverseImage.obj R) ⋙ f.pushforward :=
  f.moduleDirectImageForgetIso (f.ringInverseImage.obj R)

/-- The forward mate on underlying sheaves, transported along the canonical
forgetful comparisons on both sides. -/
noncomputable def moduleMateUnderlying
    (A : SheafOfModules.{w} R)
    (B : SheafOfModules.{w} (f.ringInverseImage.obj R))
    (h : (f.moduleInverseImage R).obj A ⟶ B) :
    (Sheaf.InternalModule.ToInternal.underlying R).obj A ⟶
      (Sheaf.InternalModule.ToInternal.underlying R).obj ((f.moduleRightOver R).obj B) :=
  (f.adjunction.homEquiv _ _)
      ((f.moduleInverseImageForgetIso R).inv.app A ≫
        (Sheaf.InternalModule.ToInternal.underlying (f.ringInverseImage.obj R)).map h) ≫
    (f.moduleRightOverForgetIso R).inv.app B

/-- The backward mate on underlying sheaves uses the inverse of the same
topos adjunction; no arbitrary comparison map is introduced. -/
noncomputable def moduleUnmateUnderlying
    (A : SheafOfModules.{w} R)
    (B : SheafOfModules.{w} (f.ringInverseImage.obj R))
    (h : A ⟶ (f.moduleRightOver R).obj B) :
    (Sheaf.InternalModule.ToInternal.underlying (f.ringInverseImage.obj R)).obj
        ((f.moduleInverseImage R).obj A) ⟶
      (Sheaf.InternalModule.ToInternal.underlying (f.ringInverseImage.obj R)).obj B :=
  (f.moduleInverseImageForgetIso R).hom.app A ≫
    (f.adjunction.homEquiv _ _).symm
      ((Sheaf.InternalModule.ToInternal.underlying R).map h ≫
        (f.moduleRightOverForgetIso R).hom.app B)

namespace ModuleAdjunctionLaws

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Sheaf.InternalModule Sheaf.InternalRing

noncomputable section
set_option backward.isDefEq.respectTransparency false

local instance sourceBraiding : BraidedCategory (Sheaf J₀ (Type w)) := sheafBraidedCategory J₀
local instance targetBraiding : BraidedCategory (Sheaf J₁ (Type w)) := sheafBraidedCategory J₁
local instance inverseBraided : f.inverseImage.Braided := Functor.Braided.ofChosenFiniteProducts f.inverseImage
local instance directBraided : f.pushforward.Braided := by
  letI := LeftExactAdjunction.pushforwardPreservesFiniteProducts f
  exact Functor.Braided.ofChosenFiniteProducts f.pushforward

set_option backward.isDefEq.respectTransparency false in
theorem moduleInvForget_hom (A : SheafOfModules.{w} R) :
    (f.moduleInverseImageForgetIso R).hom.app A = 𝟙 _ := by
  change f.inverseImage.map (𝟙 ((ToInternal.underlying R).obj A)) = 𝟙 _
  exact f.inverseImage.map_id _
set_option backward.isDefEq.respectTransparency false in
theorem moduleInvForget_inv (A : SheafOfModules.{w} R) :
    (f.moduleInverseImageForgetIso R).inv.app A = 𝟙 _ := by
  change f.inverseImage.map (𝟙 ((ToInternal.underlying R).obj A)) = 𝟙 _
  exact f.inverseImage.map_id _
set_option backward.isDefEq.respectTransparency false in
theorem moduleRightForget_hom (B : SheafOfModules.{w} (f.ringInverseImage.obj R)) :
    (f.moduleRightOverForgetIso R).hom.app B = 𝟙 _ := by
  change f.pushforward.map (𝟙 ((ToInternal.underlying (f.ringInverseImage.obj R)).obj B)) = 𝟙 _
  exact f.pushforward.map_id _
set_option backward.isDefEq.respectTransparency false in
theorem moduleRightForget_inv (B : SheafOfModules.{w} (f.ringInverseImage.obj R)) :
    (f.moduleRightOverForgetIso R).inv.app B = 𝟙 _ := by
  change f.pushforward.map (𝟙 ((ToInternal.underlying (f.ringInverseImage.obj R)).obj B)) = 𝟙 _
  exact f.pushforward.map_id _
set_option backward.isDefEq.respectTransparency false in
theorem inv_add (A : SheafOfModules.{w} R) :
    ToInternal.add (f.ringInverseImage.obj R) ((f.moduleInverseImage R).obj A) =
      Functor.LaxMonoidal.μ f.inverseImage ((ToInternal.underlying R).obj A) ((ToInternal.underlying R).obj A) ≫
        f.inverseImage.map (ToInternal.add R A) := by
  ext U x
  rfl
set_option backward.isDefEq.respectTransparency false in
theorem inv_smul (A : SheafOfModules.{w} R) :
    ToInternal.smul (f.ringInverseImage.obj R) ((f.moduleInverseImage R).obj A) =
      Functor.LaxMonoidal.μ f.inverseImage (Sheaf.InternalRing.underlying R) ((ToInternal.underlying R).obj A) ≫
        f.inverseImage.map (ToInternal.smul R A) := by
  ext U x
  rfl
set_option backward.isDefEq.respectTransparency false in
theorem right_add (B : SheafOfModules.{w} (f.ringInverseImage.obj R)) :
    ToInternal.add R ((f.moduleRightOver R).obj B) =
      Functor.LaxMonoidal.μ f.pushforward
        ((ToInternal.underlying (f.ringInverseImage.obj R)).obj B)
        ((ToInternal.underlying (f.ringInverseImage.obj R)).obj B) ≫
          f.pushforward.map (ToInternal.add (f.ringInverseImage.obj R) B) := by
  ext U x
  rfl
set_option backward.isDefEq.respectTransparency false in
theorem right_smul (B : SheafOfModules.{w} (f.ringInverseImage.obj R)) :
    ToInternal.smul R ((f.moduleRightOver R).obj B) =
      ((sheafCompose J₀ (forget RingCat.{w})).map (f.ringAdjunction.unit.app R) ⊗ₘ
        𝟙 ((ToInternal.underlying R).obj ((f.moduleRightOver R).obj B))) ≫
        Functor.LaxMonoidal.μ f.pushforward (Sheaf.InternalRing.underlying (f.ringInverseImage.obj R))
          ((ToInternal.underlying (f.ringInverseImage.obj R)).obj B) ≫
            f.pushforward.map (ToInternal.smul (f.ringInverseImage.obj R) B) := by
  ext U x
  rfl
theorem mate_normal (A : SheafOfModules.{w} R)
    (B : SheafOfModules.{w} (f.ringInverseImage.obj R))
    (h : (f.moduleInverseImage R).obj A ⟶ B) :
    f.moduleMateUnderlying R A B h = (f.adjunction.homEquiv _ _)
      ((ToInternal.underlying (f.ringInverseImage.obj R)).map h) := by
  unfold moduleMateUnderlying
  let q := (ToInternal.underlying (f.ringInverseImage.obj R)).map h
  calc
    _ = (f.adjunction.homEquiv _ _) (𝟙 _ ≫ q) ≫
        (f.moduleRightOverForgetIso R).inv.app B :=
      congrArg (fun k => (f.adjunction.homEquiv _ _) (k ≫ q) ≫
        (f.moduleRightOverForgetIso R).inv.app B) (moduleInvForget_inv f R A)
    _ = (f.adjunction.homEquiv _ _) q ≫ (f.moduleRightOverForgetIso R).inv.app B :=
      congrArg (fun k => (f.adjunction.homEquiv _ _) k ≫
        (f.moduleRightOverForgetIso R).inv.app B) (Category.id_comp q)
    _ = (f.adjunction.homEquiv _ _) q ≫ 𝟙 _ :=
      congrArg (fun k => (f.adjunction.homEquiv _ _) q ≫ k) (moduleRightForget_inv f R B)
    _ = _ := Category.comp_id _

theorem unmate_normal (A : SheafOfModules.{w} R)
    (B : SheafOfModules.{w} (f.ringInverseImage.obj R))
    (h : A ⟶ (f.moduleRightOver R).obj B) :
    f.moduleUnmateUnderlying R A B h = (f.adjunction.homEquiv _ _).symm
      ((ToInternal.underlying R).map h) := by
  unfold moduleUnmateUnderlying
  let k := (ToInternal.underlying R).map h
  calc
    _ = 𝟙 _ ≫ (f.adjunction.homEquiv _ _).symm
        (k ≫ (f.moduleRightOverForgetIso R).hom.app B) :=
      congrArg (fun t => t ≫ (f.adjunction.homEquiv _ _).symm
        (k ≫ (f.moduleRightOverForgetIso R).hom.app B)) (moduleInvForget_hom f R A)
    _ = (f.adjunction.homEquiv _ _).symm (k ≫ (f.moduleRightOverForgetIso R).hom.app B) :=
      Category.id_comp _
    _ = (f.adjunction.homEquiv _ _).symm (k ≫ 𝟙 _) :=
      congrArg (fun t => (f.adjunction.homEquiv _ _).symm (k ≫ t))
        (moduleRightForget_hom f R B)
    _ = _ := congrArg (f.adjunction.homEquiv _ _).symm (Category.comp_id k)

theorem mate_add (A : SheafOfModules.{w} R)
    (B : SheafOfModules.{w} (f.ringInverseImage.obj R))
    (h : (f.moduleInverseImage R).obj A ⟶ B)
    (U : C₀ᵒᵖ) (x y : A.val.obj U) :
    underlyingApp R (f.moduleMateUnderlying R A B h) U (x + y) =
      underlyingApp R (f.moduleMateUnderlying R A B h) U x +
        underlyingApp R (f.moduleMateUnderlying R A B h) U y := by
  let q := (ToInternal.underlying (f.ringInverseImage.obj R)).map h
  have hq : Functor.LaxMonoidal.μ f.inverseImage
      ((ToInternal.underlying R).obj A) ((ToInternal.underlying R).obj A) ≫
        f.inverseImage.map (ToInternal.add R A) ≫ q =
      (q ⊗ₘ q) ≫ ToInternal.add (f.ringInverseImage.obj R) B := by
    calc
      _ = ToInternal.add (f.ringInverseImage.obj R) ((f.moduleInverseImage R).obj A) ≫ q :=
        (Category.assoc _ _ _).symm.trans
          (congrArg (fun t => t ≫ q) (inv_add f R A).symm)
      _ = _ := by
        ext V z
        exact (h.val.app V).hom.map_add z.1 z.2
  have hb := f.adjunction.homEquiv_binary_operation (ToInternal.add R A)
    (ToInternal.add (f.ringInverseImage.obj R) B) q q hq
  have he : ToInternal.add R A ≫ f.moduleMateUnderlying R A B h =
      (f.moduleMateUnderlying R A B h ⊗ₘ f.moduleMateUnderlying R A B h) ≫
        ToInternal.add R ((f.moduleRightOver R).obj B) := by
    rw [mate_normal, right_add]
    exact hb
  exact congrArg (fun k => k.hom.app U (x, y)) he

theorem unmate_add (A : SheafOfModules.{w} R)
    (B : SheafOfModules.{w} (f.ringInverseImage.obj R))
    (h : A ⟶ (f.moduleRightOver R).obj B)
    (U : C₁ᵒᵖ) (x y : ((f.moduleInverseImage R).obj A).val.obj U) :
    underlyingApp (f.ringInverseImage.obj R) (f.moduleUnmateUnderlying R A B h) U (x + y) =
      underlyingApp (f.ringInverseImage.obj R) (f.moduleUnmateUnderlying R A B h) U x +
        underlyingApp (f.ringInverseImage.obj R) (f.moduleUnmateUnderlying R A B h) U y := by
  let k := (ToInternal.underlying R).map h
  have hk : ToInternal.add R A ≫ k = (k ⊗ₘ k) ≫
      Functor.LaxMonoidal.μ f.pushforward
        ((ToInternal.underlying (f.ringInverseImage.obj R)).obj B)
        ((ToInternal.underlying (f.ringInverseImage.obj R)).obj B) ≫
          f.pushforward.map (ToInternal.add (f.ringInverseImage.obj R) B) := by
    rw [← right_add]
    ext V z
    exact (h.val.app V).hom.map_add z.1 z.2
  have hb := f.adjunction.homEquiv_symm_binary_operation (ToInternal.add R A)
    (ToInternal.add (f.ringInverseImage.obj R) B) k k hk
  have he : ToInternal.add (f.ringInverseImage.obj R) ((f.moduleInverseImage R).obj A) ≫
      f.moduleUnmateUnderlying R A B h =
      (f.moduleUnmateUnderlying R A B h ⊗ₘ f.moduleUnmateUnderlying R A B h) ≫
        ToInternal.add (f.ringInverseImage.obj R) B := by
    rw [unmate_normal, inv_add]
    exact hb
  exact congrArg (fun z => z.hom.app U (x, y)) he

theorem mate_smul (A : SheafOfModules.{w} R)
    (B : SheafOfModules.{w} (f.ringInverseImage.obj R))
    (h : (f.moduleInverseImage R).obj A ⟶ B)
    (U : C₀ᵒᵖ) (r : R.obj.obj U) (x : A.val.obj U) :
    underlyingApp R (f.moduleMateUnderlying R A B h) U (r • x) =
      r • underlyingApp R (f.moduleMateUnderlying R A B h) U x := by
  let q := (ToInternal.underlying (f.ringInverseImage.obj R)).map h
  have hq : Functor.LaxMonoidal.μ f.inverseImage
      (Sheaf.InternalRing.underlying R) ((ToInternal.underlying R).obj A) ≫
        f.inverseImage.map (ToInternal.smul R A) ≫ q =
      (𝟙 _ ⊗ₘ q) ≫ ToInternal.smul (f.ringInverseImage.obj R) B := by
    calc
      _ = ToInternal.smul (f.ringInverseImage.obj R) ((f.moduleInverseImage R).obj A) ≫ q :=
        (Category.assoc _ _ _).symm.trans
          (congrArg (fun t => t ≫ q) (inv_smul f R A).symm)
      _ = _ := by
        ext V z
        exact (h.val.app V).hom.map_smul z.1 z.2
  have hb := f.adjunction.homEquiv_binary_operation (ToInternal.smul R A)
    (ToInternal.smul (f.ringInverseImage.obj R) B) (𝟙 _) q hq
  have he : ToInternal.smul R A ≫ f.moduleMateUnderlying R A B h =
      (𝟙 _ ⊗ₘ f.moduleMateUnderlying R A B h) ≫
        ToInternal.smul R ((f.moduleRightOver R).obj B) := by
    rw [mate_normal, right_smul, MorphismOfTopoiIn.ringAdjunction_unit_forget]
    have hr : (f.adjunction.homEquiv _ _) (𝟙 (f.inverseImage.obj (Sheaf.InternalRing.underlying R))) =
        f.adjunction.unit.app (Sheaf.InternalRing.underlying R) := f.adjunction.homEquiv_id _
    have hb' := hb.trans (congrArg (fun t =>
      (t ⊗ₘ (f.adjunction.homEquiv _ _) q) ≫
        Functor.LaxMonoidal.μ f.pushforward (Sheaf.InternalRing.underlying (f.ringInverseImage.obj R))
          ((ToInternal.underlying (f.ringInverseImage.obj R)).obj B) ≫
            f.pushforward.map (ToInternal.smul (f.ringInverseImage.obj R) B)) hr)
    exact hb'
  exact congrArg (fun z => z.hom.app U (r, x)) he

theorem unmate_smul (A : SheafOfModules.{w} R)
    (B : SheafOfModules.{w} (f.ringInverseImage.obj R))
    (h : A ⟶ (f.moduleRightOver R).obj B)
    (U : C₁ᵒᵖ) (r : (f.ringInverseImage.obj R).obj.obj U)
    (x : ((f.moduleInverseImage R).obj A).val.obj U) :
    underlyingApp (f.ringInverseImage.obj R) (f.moduleUnmateUnderlying R A B h) U (r • x) =
      r • underlyingApp (f.ringInverseImage.obj R) (f.moduleUnmateUnderlying R A B h) U x := by
  let k := (ToInternal.underlying R).map h
  have hk : ToInternal.smul R A ≫ k =
      (f.adjunction.unit.app (Sheaf.InternalRing.underlying R) ⊗ₘ k) ≫
        Functor.LaxMonoidal.μ f.pushforward (Sheaf.InternalRing.underlying (f.ringInverseImage.obj R))
          ((ToInternal.underlying (f.ringInverseImage.obj R)).obj B) ≫
            f.pushforward.map (ToInternal.smul (f.ringInverseImage.obj R) B) := by
    have hlin : ToInternal.smul R A ≫ k = (𝟙 _ ⊗ₘ k) ≫
        ToInternal.smul R ((f.moduleRightOver R).obj B) := by
      ext V z
      exact (h.val.app V).hom.map_smul z.1 z.2
    rw [right_smul, MorphismOfTopoiIn.ringAdjunction_unit_forget] at hlin
    exact hlin
  have hb := f.adjunction.homEquiv_symm_binary_operation (ToInternal.smul R A)
    (ToInternal.smul (f.ringInverseImage.obj R) B)
    (f.adjunction.unit.app (Sheaf.InternalRing.underlying R)) k hk
  have he : ToInternal.smul (f.ringInverseImage.obj R) ((f.moduleInverseImage R).obj A) ≫
      f.moduleUnmateUnderlying R A B h =
      (𝟙 _ ⊗ₘ f.moduleUnmateUnderlying R A B h) ≫ ToInternal.smul (f.ringInverseImage.obj R) B := by
    rw [unmate_normal, inv_smul]
    have hr : (f.adjunction.homEquiv _ _).symm
        (f.adjunction.unit.app (Sheaf.InternalRing.underlying R)) =
          𝟙 (f.inverseImage.obj (Sheaf.InternalRing.underlying R)) := f.adjunction.homEquiv_symm_unit _
    have hb' := hb.trans (congrArg (fun t =>
      (t ⊗ₘ (f.adjunction.homEquiv _ _).symm k) ≫ ToInternal.smul (f.ringInverseImage.obj R) B) hr)
    exact hb'
  exact congrArg (fun z => z.hom.app U (r, x)) he

end
end ModuleAdjunctionLaws

/-- The underlying Hom equivalence is the original topos adjunction conjugated
by the specified carrier comparisons. Its two functions are fully determined. -/
noncomputable def moduleUnderlyingHomEquiv
    (A : SheafOfModules.{w} R)
    (B : SheafOfModules.{w} (f.ringInverseImage.obj R)) :
    (((Sheaf.InternalModule.ToInternal.underlying (f.ringInverseImage.obj R)).obj
        ((f.moduleInverseImage R).obj A)) ⟶
      (Sheaf.InternalModule.ToInternal.underlying (f.ringInverseImage.obj R)).obj B) ≃
    ((Sheaf.InternalModule.ToInternal.underlying R).obj A ⟶
      (Sheaf.InternalModule.ToInternal.underlying R).obj ((f.moduleRightOver R).obj B)) :=
  (Iso.homCongr ((f.moduleInverseImageForgetIso R).app A) (Iso.refl _)).trans
    ((f.adjunction.homEquiv _ _).trans
      (Iso.homCongr (Iso.refl _) (((f.moduleRightOverForgetIso R).app B).symm)))

set_option backward.isDefEq.respectTransparency false in
theorem moduleUnderlyingHomEquiv_apply
    (A : SheafOfModules.{w} R) (B : SheafOfModules.{w} (f.ringInverseImage.obj R))
    (h : (Sheaf.InternalModule.ToInternal.underlying (f.ringInverseImage.obj R)).obj
        ((f.moduleInverseImage R).obj A) ⟶
      (Sheaf.InternalModule.ToInternal.underlying (f.ringInverseImage.obj R)).obj B) :
    f.moduleUnderlyingHomEquiv R A B h =
      (f.adjunction.homEquiv _ _)
        ((f.moduleInverseImageForgetIso R).inv.app A ≫ h) ≫
          (f.moduleRightOverForgetIso R).inv.app B := by
  simp [moduleUnderlyingHomEquiv, Iso.homCongr]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem moduleUnderlyingHomEquiv_symm_apply
    (A : SheafOfModules.{w} R) (B : SheafOfModules.{w} (f.ringInverseImage.obj R))
    (h : (Sheaf.InternalModule.ToInternal.underlying R).obj A ⟶
      (Sheaf.InternalModule.ToInternal.underlying R).obj ((f.moduleRightOver R).obj B)) :
    (f.moduleUnderlyingHomEquiv R A B).symm h =
      (f.moduleInverseImageForgetIso R).hom.app A ≫
        (f.adjunction.homEquiv _ _).symm
          (h ≫ (f.moduleRightOverForgetIso R).hom.app B) := by
  simp [moduleUnderlyingHomEquiv, Iso.homCongr]
  rfl

/-- Lift the forward mate to modules over the original ring. Additivity and
linearity are laws of the specified mate, not extra choices of data. -/
noncomputable def moduleMate
    (A : SheafOfModules.{w} R)
    (B : SheafOfModules.{w} (f.ringInverseImage.obj R))
    (h : (f.moduleInverseImage R).obj A ⟶ B) :
    A ⟶ (f.moduleRightOver R).obj B :=
  Sheaf.InternalModule.homOfUnderlying R (f.moduleMateUnderlying R A B h)
    (ModuleAdjunctionLaws.mate_add f R A B h)
    (ModuleAdjunctionLaws.mate_smul f R A B h)

/-- Lift the backward mate over the inverse-image ring. -/
noncomputable def moduleUnmate
    (A : SheafOfModules.{w} R)
    (B : SheafOfModules.{w} (f.ringInverseImage.obj R))
    (h : A ⟶ (f.moduleRightOver R).obj B) :
    (f.moduleInverseImage R).obj A ⟶ B :=
  Sheaf.InternalModule.homOfUnderlying (f.ringInverseImage.obj R)
    (f.moduleUnmateUnderlying R A B h)
    (ModuleAdjunctionLaws.unmate_add f R A B h)
    (ModuleAdjunctionLaws.unmate_smul f R A B h)

/-- The coefficient-varying module Hom equivalence has explicit forward
and backward maps induced by the underlying topos adjunction. -/
noncomputable def moduleHomEquiv
    (A : SheafOfModules.{w} R)
    (B : SheafOfModules.{w} (f.ringInverseImage.obj R)) :
    ((f.moduleInverseImage R).obj A ⟶ B) ≃ (A ⟶ (f.moduleRightOver R).obj B) where
  toFun := f.moduleMate R A B
  invFun := f.moduleUnmate R A B
  left_inv := by
    intro h
    ext U x
    have he := (f.moduleUnderlyingHomEquiv R A B).symm_apply_apply
      ((Sheaf.InternalModule.ToInternal.underlying (f.ringInverseImage.obj R)).map h)
    rw [moduleUnderlyingHomEquiv_apply, moduleUnderlyingHomEquiv_symm_apply] at he
    exact congrArg (fun k => k.hom.app U x) he
  right_inv := by
    intro h
    ext U x
    have he := (f.moduleUnderlyingHomEquiv R A B).apply_symm_apply
      ((Sheaf.InternalModule.ToInternal.underlying R).map h)
    rw [moduleUnderlyingHomEquiv_symm_apply, moduleUnderlyingHomEquiv_apply] at he
    exact congrArg (fun k => k.hom.app U x) he

set_option backward.isDefEq.respectTransparency false in
/-- Inverse image of modules is left adjoint to direct image followed by
restriction along the ring unit. The Hom equivalence is fixed canonically. -/
noncomputable def moduleAdjunction : f.moduleInverseImage R ⊣ f.moduleRightOver R :=
  Adjunction.mkOfHomEquiv
    { homEquiv := f.moduleHomEquiv R
      homEquiv_naturality_left_symm := by
        intro A' A B m n
        ext U x
        let F := Sheaf.InternalModule.ToInternal.underlying R
        let G := Sheaf.InternalModule.ToInternal.underlying (f.ringInverseImage.obj R)
        have he : (f.moduleInverseImageForgetIso R).hom.app A' ≫
            (f.adjunction.homEquiv _ _).symm
              (F.map (m ≫ n) ≫ (f.moduleRightOverForgetIso R).hom.app B) =
            G.map ((f.moduleInverseImage R).map m) ≫
              (f.moduleInverseImageForgetIso R).hom.app A ≫
                (f.adjunction.homEquiv _ _).symm
                  (F.map n ≫ (f.moduleRightOverForgetIso R).hom.app B) := by
          rw [F.map_comp, Category.assoc, f.adjunction.homEquiv_naturality_left_symm]
          exact (Category.assoc _ _ _).symm.trans
            (congrArg (fun k => k ≫
              (f.adjunction.homEquiv _ _).symm
                (F.map n ≫ (f.moduleRightOverForgetIso R).hom.app B))
              ((f.moduleInverseImageForgetIso R).hom.naturality m).symm)
        exact congrArg (fun k => k.hom.app U x) he
      homEquiv_naturality_right := by
        intro A B B' m n
        ext U x
        let F := Sheaf.InternalModule.ToInternal.underlying R
        let G := Sheaf.InternalModule.ToInternal.underlying (f.ringInverseImage.obj R)
        have he : (f.adjunction.homEquiv _ _)
            ((f.moduleInverseImageForgetIso R).inv.app A ≫ G.map (m ≫ n)) ≫
              (f.moduleRightOverForgetIso R).inv.app B' =
            ((f.adjunction.homEquiv _ _)
              ((f.moduleInverseImageForgetIso R).inv.app A ≫ G.map m) ≫
                (f.moduleRightOverForgetIso R).inv.app B) ≫
                  F.map ((f.moduleRightOver R).map n) := by
          rw [G.map_comp]
          calc
            _ = (f.adjunction.homEquiv _ _)
                (((f.moduleInverseImageForgetIso R).inv.app A ≫ G.map m) ≫ G.map n) ≫
                  (f.moduleRightOverForgetIso R).inv.app B' :=
              congrArg (fun k => (f.adjunction.homEquiv _ _) k ≫
                (f.moduleRightOverForgetIso R).inv.app B') (Category.assoc _ _ _).symm
            _ = ((f.adjunction.homEquiv _ _)
                ((f.moduleInverseImageForgetIso R).inv.app A ≫ G.map m) ≫
                  f.pushforward.map (G.map n)) ≫ (f.moduleRightOverForgetIso R).inv.app B' :=
              congrArg (fun k => k ≫ (f.moduleRightOverForgetIso R).inv.app B')
                (f.adjunction.homEquiv_naturality_right _ (G.map n))
            _ = _ := (Category.assoc _ _ _).trans
              ((congrArg (fun k => (f.adjunction.homEquiv _ _)
                ((f.moduleInverseImageForgetIso R).inv.app A ≫ G.map m) ≫ k)
                ((f.moduleRightOverForgetIso R).inv.naturality n)).trans
                  (Category.assoc _ _ _).symm)
        exact congrArg (fun k => k.hom.app U x) he }

end CategoryTheory.MorphismOfTopoiIn
