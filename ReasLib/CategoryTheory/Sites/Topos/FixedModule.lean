module
public import ReasLib.CategoryTheory.Sites.Topos.AbelianExact
public import ReasLib.CategoryTheory.Sites.Topos.Monoid
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-! # Sheaves of modules over a fixed ring under geometric morphisms

For each scalar `r`, apply the abelian image functor to the global additive
endomorphism `r • -`. Thus the coefficient ring stays fixed; this is distinct
from modules over a varying ring sheaf.
-/
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
@[expose] public section
noncomputable section
universe u v u' v' w r
open CategoryTheory CategoryTheory.Limits
namespace CategoryTheory.Sheaf.FixedModuleImage
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
variable {R : Type r} [Ring R]
variable [J.HasSheafCompose (forget AddCommGrpCat.{w})]
variable [J.HasSheafCompose (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})]

abbrev abelian (A : Sheaf J (ModuleCat.{w} R)) : Sheaf J AddCommGrpCat.{w} :=
  (sheafCompose J (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})).obj A

def scalar (A : Sheaf J (ModuleCat.{w} R)) (t : R) : abelian A ⟶ abelian A :=
  ObjectProperty.homMk
    { app := fun V ↦ AddCommGrpCat.ofHom
        { toFun := fun x ↦ t • x
          map_zero' := smul_zero t
          map_add' := smul_add t }
      naturality := by
        intro V W g
        ext x
        exact ((A.obj.map g).hom.map_smul t x).symm }

/-- Scalar multiplication by one is the identity additive sheaf map. -/
@[simp] theorem scalar_one (A : Sheaf J (ModuleCat.{w} R)) : scalar A 1 = 𝟙 (abelian A) := by
  ext V x
  letI : Module R ((abelian A).obj.obj V) := (A.obj.obj V).isModule
  exact one_smul R x

/-- Composition of the specified scalar endomorphisms is multiplication in the base ring. -/
theorem scalar_mul (A : Sheaf J (ModuleCat.{w} R)) (s t : R) :
    scalar A (s * t) = scalar A t ≫ scalar A s := by
  ext V x
  letI : Module R ((abelian A).obj.obj V) := (A.obj.obj V).isModule
  exact mul_smul s t x

/-- Addition in the fixed base ring is pointwise addition of additive endomorphisms. -/
theorem scalar_add (A : Sheaf J (ModuleCat.{w} R)) (s t : R) :
    scalar A (s + t) = scalar A s + scalar A t := by
  ext V x
  letI : Module R ((abelian A).obj.obj V) := (A.obj.obj V).isModule
  exact add_smul s t x

/-- The zero scalar is the zero additive endomorphism. -/
@[simp] theorem scalar_zero (A : Sheaf J (ModuleCat.{w} R)) : scalar A 0 = 0 := by
  ext V x
  letI : Module R ((abelian A).obj.obj V) := (A.obj.obj V).isModule
  exact zero_smul R x

variable (F : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w}) [hF : F.Additive]
abbrev base (A : Sheaf J (ModuleCat.{w} R)) := F.obj (abelian A)
def imageSMul (A : Sheaf J (ModuleCat.{w} R)) (V : Dᵒᵖ) (t : R)
    (x : (base F A).obj.obj V) : (base F A).obj.obj V := (F.map (scalar A t)).hom.app V x

include hF in
/-- Additivity and functoriality preserve all fixed-ring module equations. -/
theorem module_laws (A : Sheaf J (ModuleCat.{w} R)) (V : Dᵒᵖ) :
    (∀ x, imageSMul F A V 1 x = x) ∧
    (∀ s t x, imageSMul F A V (s * t) x = imageSMul F A V s (imageSMul F A V t x)) ∧
    (∀ t, imageSMul F A V t 0 = 0) ∧
    (∀ t x y, imageSMul F A V t (x + y) = imageSMul F A V t x + imageSMul F A V t y) ∧
    (∀ s t x, imageSMul F A V (s + t) x = imageSMul F A V s x + imageSMul F A V t x) ∧
    (∀ x, imageSMul F A V 0 x = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [imageSMul, scalar_one, F.map_id]
    rfl
  · intro s t x
    simp only [imageSMul, scalar_mul, F.map_comp]
    rfl
  · intro t
    exact ((F.map (scalar A t)).hom.app V).hom.map_zero
  · intro t x y
    exact ((F.map (scalar A t)).hom.app V).hom.map_add x y
  · intro s t x
    simp only [imageSMul, scalar_add, F.map_add]
    rfl
  · intro x
    simp only [imageSMul, scalar_zero, F.map_zero]
    rfl

@[implicit_reducible]
def sectionModule (A : Sheaf J (ModuleCat.{w} R)) (V : Dᵒᵖ) :
    Module R ((base F A).obj.obj V) where
  smul := imageSMul F A V
  one_smul := (module_laws F A V).1
  mul_smul := (module_laws F A V).2.1
  smul_zero := (module_laws F A V).2.2.1
  smul_add := (module_laws F A V).2.2.2.1
  add_smul := (module_laws F A V).2.2.2.2.1
  zero_smul := (module_laws F A V).2.2.2.2.2
attribute [local instance] sectionModule

omit [J.HasSheafCompose (forget AddCommGrpCat.{w})] hF in
/-- Restrictions commute with each transported scalar endomorphism. -/
theorem restriction_law (A : Sheaf J (ModuleCat.{w} R)) {V W : Dᵒᵖ} (g : V ⟶ W)
    (t : R) (x : (base F A).obj.obj V) :
    (base F A).obj.map g (imageSMul F A V t x) =
      imageSMul F A W t ((base F A).obj.map g x) := by
  exact (ConcreteCategory.congr_hom ((F.map (scalar A t)).hom.naturality g) x).symm

def presheaf (A : Sheaf J (ModuleCat.{w} R)) : Dᵒᵖ ⥤ ModuleCat.{w} R where
  obj V := ModuleCat.of R ((base F A).obj.obj V)
  map g := ModuleCat.ofHom
    { toFun := (base F A).obj.map g
      map_add' := ((base F A).obj.map g).hom.map_add
      map_smul' := restriction_law F A g }
  map_id V := by ext x; exact ConcreteCategory.congr_hom ((base F A).obj.map_id V) x
  map_comp g h := by ext x; exact ConcreteCategory.congr_hom ((base F A).obj.map_comp g h) x

/-- The abelian sheaf detects the module sheaf condition. -/
theorem presheaf_isSheaf (A : Sheaf J (ModuleCat.{w} R)) :
    Presheaf.IsSheaf K (presheaf F A) := sorry

def obj (A : Sheaf J (ModuleCat.{w} R)) : Sheaf K (ModuleCat.{w} R) :=
  ⟨presheaf F A, presheaf_isSheaf F A⟩

/-- The image of a module map commutes with each transported scalar action. -/
theorem map_law {A B : Sheaf J (ModuleCat.{w} R)} (α : A ⟶ B) (V : Dᵒᵖ)
    (t : R) (x : (base F A).obj.obj V) :
    (F.map ((sheafCompose J (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})).map α)).hom.app V
      (imageSMul F A V t x) = imageSMul F B V t
      ((F.map ((sheafCompose J (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})).map α)).hom.app V x) := sorry

def map {A B : Sheaf J (ModuleCat.{w} R)} (α : A ⟶ B) : obj F A ⟶ obj F B :=
  ObjectProperty.homMk
    { app := fun V ↦ ModuleCat.ofHom
        { toFun := (F.map ((sheafCompose J (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})).map α)).hom.app V
          map_add' := ((F.map ((sheafCompose J (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})).map α)).hom.app V).hom.map_add
          map_smul' := map_law F α V }
      naturality := by
        intro V W g
        ext x
        exact ConcreteCategory.congr_hom
          ((F.map ((sheafCompose J (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})).map α)).hom.naturality g) x }

def functor : Sheaf J (ModuleCat.{w} R) ⥤ Sheaf K (ModuleCat.{w} R) where
  obj := obj F
  map := map F
  map_id A := by
    ext V x
    exact congrArg (fun t ↦ (t.hom.app V).hom x) (F.map_id (abelian A))
  map_comp α β := by
    ext V x
    exact congrArg (fun t ↦ (t.hom.app V).hom x)
      (F.map_comp ((sheafCompose J (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})).map α)
        ((sheafCompose J (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})).map β))
end CategoryTheory.Sheaf.FixedModuleImage

namespace CategoryTheory.Sheaf.FixedModuleImage
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Type r} [Ring R]
variable [J.HasSheafCompose (forget (ModuleCat.{w} R))]

def underlyingApp {A B : Sheaf J (ModuleCat.{w} R)}
    (α : (sheafCompose J (forget (ModuleCat.{w} R))).obj A ⟶
      (sheafCompose J (forget (ModuleCat.{w} R))).obj B) (V : Cᵒᵖ) : A.obj.obj V → B.obj.obj V := α.hom.app V

/-- The equations required to lift a specified underlying sheaf map. -/
def HomLaws {A B : Sheaf J (ModuleCat.{w} R)}
    (α : (sheafCompose J (forget (ModuleCat.{w} R))).obj A ⟶
      (sheafCompose J (forget (ModuleCat.{w} R))).obj B) : Prop :=
  (∀ V (x y : A.obj.obj V), underlyingApp α V (x + y) = underlyingApp α V x + underlyingApp α V y) ∧
  (∀ V (t : R) (x : A.obj.obj V), underlyingApp α V (t • x) = t • underlyingApp α V x)

/-- Lift the given component functions; this never selects a map from existence. -/
def homOfUnderlying {A B : Sheaf J (ModuleCat.{w} R)}
    (α : (sheafCompose J (forget (ModuleCat.{w} R))).obj A ⟶
      (sheafCompose J (forget (ModuleCat.{w} R))).obj B) (h : HomLaws α) : A ⟶ B :=
  ObjectProperty.homMk
    { app := fun V ↦ ModuleCat.ofHom
        { toFun := α.hom.app V
          map_add' := h.1 V
          map_smul' := h.2 V }
      naturality := by
        intro V W g
        ext x
        exact ConcreteCategory.congr_hom (α.hom.naturality g) x }
end CategoryTheory.Sheaf.FixedModuleImage

namespace CategoryTheory.MorphismOfTopoiIn
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
variable {R : Type r} [Ring R]
variable [J.HasSheafCompose (forget (ModuleCat.{w} R))] [K.HasSheafCompose (forget (ModuleCat.{w} R))]
variable [J.HasSheafCompose (forget AddCommGrpCat.{w})]
variable [K.HasSheafCompose (forget AddCommGrpCat.{w})]
variable [J.HasSheafCompose (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})]
variable [K.HasSheafCompose (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})]
/-- The abelian right adjoint is additive. -/
theorem abelianDirectImage_additive (f : MorphismOfTopoiIn.{u, u', v, v', w} J K) :
    f.abelianDirectImage.Additive := by
  letI : f.abelianDirectImage.IsRightAdjoint := f.abelianAdjunction.isRightAdjoint
  letI := f.abelianAdjunction.rightAdjoint_preservesLimits
  exact Functor.additive_of_preserves_binary_products _

/-- Inverse image of fixedmodule sheaves for an arbitrary geometric morphism. -/
def fixedModuleInverseImage (f : MorphismOfTopoiIn.{u, u', v, v', w} J K) :
    Sheaf J (ModuleCat.{w} R) ⥤ Sheaf K (ModuleCat.{w} R) :=
  letI : (f.abelianInverseImage).Additive := inferInstance
  Sheaf.FixedModuleImage.functor f.abelianInverseImage

/-- The comparison retains the actual underlying sheaf and component functions. -/
def fixedModuleInverseImageForgetIso (f : MorphismOfTopoiIn.{u, u', v, v', w} J K) :
    (f.fixedModuleInverseImage (R := R)) ⋙ sheafCompose K (forget (ModuleCat.{w} R)) ≅
      sheafCompose J (forget (ModuleCat.{w} R)) ⋙ f.inverseImage :=
  NatIso.ofComponents (fun A ↦ ObjectProperty.isoMk _ (Iso.refl _)) (by intros; ext V x; rfl)

/-- Direct image of fixedmodule sheaves for an arbitrary geometric morphism. -/
def fixedModuleDirectImage (f : MorphismOfTopoiIn.{u, u', v, v', w} J K) :
    Sheaf K (ModuleCat.{w} R) ⥤ Sheaf J (ModuleCat.{w} R) :=
  letI : (f.abelianDirectImage).Additive := abelianDirectImage_additive f
  Sheaf.FixedModuleImage.functor f.abelianDirectImage

/-- The comparison retains the actual underlying sheaf and component functions. -/
def fixedModuleDirectImageForgetIso (f : MorphismOfTopoiIn.{u, u', v, v', w} J K) :
    (f.fixedModuleDirectImage (R := R)) ⋙ sheafCompose J (forget (ModuleCat.{w} R)) ≅
      sheafCompose K (forget (ModuleCat.{w} R)) ⋙ f.pushforward :=
  NatIso.ofComponents (fun A ↦ ObjectProperty.isoMk _ (Iso.refl _)) (by intros; ext V x; rfl)

variable (f : MorphismOfTopoiIn.{u, u', v, v', w} J K)

/-- The geometric unit preserves the transported operations. -/
theorem fixedModuleUnit_laws (A : Sheaf J (ModuleCat.{w} R)) :
    Sheaf.FixedModuleImage.HomLaws (A := A)
      (B := (f.fixedModuleDirectImage (R := R)).obj ((f.fixedModuleInverseImage (R := R)).obj A))
      (f.adjunction.unit.app ((sheafCompose J (forget (ModuleCat.{w} R))).obj A)) := sorry

/-- The geometric counit preserves the transported operations. -/
theorem fixedModuleCounit_laws (B : Sheaf K (ModuleCat.{w} R)) :
    Sheaf.FixedModuleImage.HomLaws (A := (f.fixedModuleInverseImage (R := R)).obj ((f.fixedModuleDirectImage (R := R)).obj B))
      (B := B) (f.adjunction.counit.app ((sheafCompose K (forget (ModuleCat.{w} R))).obj B)) := sorry

/-- The lifted adjunction uses exactly the unit and counit of the geometric adjunction. -/
def fixedModuleAdjunction : (f.fixedModuleInverseImage (R := R)) ⊣ (f.fixedModuleDirectImage (R := R)) where
  unit :=
    { app := fun A ↦ Sheaf.FixedModuleImage.homOfUnderlying _ (fixedModuleUnit_laws f A)
      naturality := by
        intro A B α
        ext V x
        exact congrArg (fun t ↦ t.hom.app V x)
          (f.adjunction.unit.naturality ((sheafCompose J (forget (ModuleCat.{w} R))).map α)) }
  counit :=
    { app := fun B ↦ Sheaf.FixedModuleImage.homOfUnderlying _ (fixedModuleCounit_laws f B)
      naturality := by
        intro A B α
        ext V x
        exact congrArg (fun t ↦ t.hom.app V x)
          (f.adjunction.counit.naturality ((sheafCompose K (forget (ModuleCat.{w} R))).map α)) }
  left_triangle_components A := by
    ext V x
    exact congrArg (fun t ↦ t.hom.app V x)
      (f.adjunction.left_triangle_components ((sheafCompose J (forget (ModuleCat.{w} R))).obj A))
  right_triangle_components B := by
    ext V x
    exact congrArg (fun t ↦ t.hom.app V x)
      (f.adjunction.right_triangle_components ((sheafCompose K (forget (ModuleCat.{w} R))).obj B))

/-- The unit comparison is an equality of the specified underlying maps. -/
@[simp] theorem fixedModuleAdjunction_unit (A : Sheaf J (ModuleCat.{w} R)) :
    (sheafCompose J (forget (ModuleCat.{w} R))).map ((f.fixedModuleAdjunction (R := R)).unit.app A) =
      f.adjunction.unit.app ((sheafCompose J (forget (ModuleCat.{w} R))).obj A) := rfl

/-- The counit comparison is an equality of the specified underlying maps. -/
@[simp] theorem fixedModuleAdjunction_counit (B : Sheaf K (ModuleCat.{w} R)) :
    (sheafCompose K (forget (ModuleCat.{w} R))).map ((f.fixedModuleAdjunction (R := R)).counit.app B) =
      f.adjunction.counit.app ((sheafCompose K (forget (ModuleCat.{w} R))).obj B) := rfl
end CategoryTheory.MorphismOfTopoiIn
