module
public import ReasLib.CategoryTheory.Sites.Topos.Monoid
public import Mathlib.Algebra.Category.Grp.Limits

/-! # Group sheaves under arbitrary morphisms of topoi

Multiplication is transported by `MonoidImage`; inversion is the image of the
original inversion morphism. This uses the canonical bundled category `GrpCat`.
-/
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
@[expose] public section
noncomputable section
universe u v u' v' w
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace CategoryTheory.Sheaf.GroupImage
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget GrpCat.{w})]
variable [J.HasSheafCompose (forget MonCat.{w})]
variable [J.HasSheafCompose (forget₂ GrpCat.{w} MonCat.{w})]

abbrev underlying (A : Sheaf J GrpCat.{w}) : Sheaf J (Type w) :=
  (sheafCompose J (forget GrpCat.{w})).obj A
abbrev monoid (A : Sheaf J GrpCat.{w}) : Sheaf J MonCat.{w} :=
  (sheafCompose J (forget₂ GrpCat.{w} MonCat.{w})).obj A

def inversion (A : Sheaf J GrpCat.{w}) : underlying A ⟶ underlying A :=
  ObjectProperty.homMk
    { app := fun V ↦ ↾fun x ↦ (x⁻¹ : A.obj.obj V)
      naturality := by intro V W g; ext x; exact ((A.obj.map g).hom.map_inv x).symm }

variable (F : Sheaf J (Type w) ⥤ Sheaf K (Type w)) [PreservesFiniteProducts F]
abbrev base (A : Sheaf J GrpCat.{w}) := MonoidImage.obj F (monoid A)

def imageInv (A : Sheaf J GrpCat.{w}) (V : Dᵒᵖ) (x : (base F A).obj.obj V) :
    (base F A).obj.obj V := (F.map (inversion A)).hom.app V x

/-- Inversion transported as a unary morphism satisfies cancellation. -/
theorem group_laws (A : Sheaf J GrpCat.{w}) (V : Dᵒᵖ) (x : (base F A).obj.obj V) :
    imageInv F A V x * x = 1 := sorry

@[implicit_reducible]
def sectionGroup (A : Sheaf J GrpCat.{w}) (V : Dᵒᵖ) : Group ((base F A).obj.obj V) :=
  { ((base F A).obj.obj V).str with
    inv := imageInv F A V
    inv_mul_cancel := group_laws F A V }

attribute [local instance] sectionGroup

def presheaf (A : Sheaf J GrpCat.{w}) : Dᵒᵖ ⥤ GrpCat.{w} where
  obj V := @GrpCat.of ((base F A).obj.obj V) (sectionGroup F A V)
  map g := GrpCat.ofHom ((base F A).obj.map g).hom
  map_id V := by ext x; exact ConcreteCategory.congr_hom ((base F A).obj.map_id V) x
  map_comp g h := by ext x; exact ConcreteCategory.congr_hom ((base F A).obj.map_comp g h) x

/-- Forgetting group structure detects the sheaf condition. -/
theorem presheaf_isSheaf (A : Sheaf J GrpCat.{w}) : Presheaf.IsSheaf K (presheaf F A) := sorry

def obj (A : Sheaf J GrpCat.{w}) : Sheaf K GrpCat.{w} :=
  ⟨presheaf F A, presheaf_isSheaf F A⟩

def map {A B : Sheaf J GrpCat.{w}} (α : A ⟶ B) : obj F A ⟶ obj F B :=
  ObjectProperty.homMk
    { app := fun V ↦ GrpCat.ofHom
        ((MonoidImage.map F ((sheafCompose J (forget₂ GrpCat.{w} MonCat.{w})).map α)).hom.app V).hom
      naturality := by intro V W g; ext x
                       exact ConcreteCategory.congr_hom
                         ((F.map ((sheafCompose J (forget GrpCat.{w})).map α)).hom.naturality g) x }

def functor : Sheaf J GrpCat.{w} ⥤ Sheaf K GrpCat.{w} where
  obj := obj F
  map := map F
  map_id A := by ext V x; exact congrArg (fun t ↦ t.hom.app V x) (F.map_id (underlying A))
  map_comp α β := by
    ext V x
    exact congrArg (fun t ↦ t.hom.app V x)
      (F.map_comp ((sheafCompose J (forget GrpCat.{w})).map α)
        ((sheafCompose J (forget GrpCat.{w})).map β))
end CategoryTheory.Sheaf.GroupImage

namespace CategoryTheory.Sheaf.GroupImage
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget GrpCat.{w})]

def underlyingApp {A B : Sheaf J GrpCat.{w}}
    (α : (sheafCompose J (forget GrpCat.{w})).obj A ⟶
      (sheafCompose J (forget GrpCat.{w})).obj B) (V : Cᵒᵖ) : A.obj.obj V → B.obj.obj V := α.hom.app V

/-- The equations required to lift a specified underlying sheaf map. -/
def HomLaws {A B : Sheaf J GrpCat.{w}}
    (α : (sheafCompose J (forget GrpCat.{w})).obj A ⟶
      (sheafCompose J (forget GrpCat.{w})).obj B) : Prop :=
  (∀ V, underlyingApp α V (1 : A.obj.obj V) = (1 : B.obj.obj V)) ∧
  (∀ V (x y : A.obj.obj V), underlyingApp α V (x * y) = underlyingApp α V x * underlyingApp α V y)

/-- Lift the given component functions; this never selects a map from existence. -/
def homOfUnderlying {A B : Sheaf J GrpCat.{w}}
    (α : (sheafCompose J (forget GrpCat.{w})).obj A ⟶
      (sheafCompose J (forget GrpCat.{w})).obj B) (h : HomLaws α) : A ⟶ B :=
  ObjectProperty.homMk
    { app := fun V ↦ GrpCat.ofHom
        { toFun := α.hom.app V
          map_one' := h.1 V
          map_mul' := h.2 V }
      naturality := by
        intro V W g
        ext x
        exact ConcreteCategory.congr_hom (α.hom.naturality g) x }
end CategoryTheory.Sheaf.GroupImage

namespace CategoryTheory.MorphismOfTopoiIn
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget GrpCat.{w})] [K.HasSheafCompose (forget GrpCat.{w})]
variable [J.HasSheafCompose (forget MonCat.{w})] [K.HasSheafCompose (forget MonCat.{w})]
variable [J.HasSheafCompose (forget₂ GrpCat.{w} MonCat.{w})]
variable [K.HasSheafCompose (forget₂ GrpCat.{w} MonCat.{w})]
/-- Inverse image of group sheaves for an arbitrary geometric morphism. -/
def groupInverseImage (f : MorphismOfTopoiIn.{u, u', v, v', w} J K) :
    Sheaf J GrpCat.{w} ⥤ Sheaf K GrpCat.{w} :=
  letI : PreservesFiniteProducts f.inverseImage := Sheaf.FiniteProductImage.inverseProducts f
  Sheaf.GroupImage.functor f.inverseImage

/-- The comparison retains the actual underlying sheaf and component functions. -/
def groupInverseImageForgetIso (f : MorphismOfTopoiIn.{u, u', v, v', w} J K) :
    f.groupInverseImage ⋙ sheafCompose K (forget GrpCat.{w}) ≅
      sheafCompose J (forget GrpCat.{w}) ⋙ f.inverseImage :=
  NatIso.ofComponents (fun A ↦ ObjectProperty.isoMk _ (Iso.refl _)) (by intros; ext V x; rfl)

/-- Direct image of group sheaves for an arbitrary geometric morphism. -/
def groupDirectImage (f : MorphismOfTopoiIn.{u, u', v, v', w} J K) :
    Sheaf K GrpCat.{w} ⥤ Sheaf J GrpCat.{w} :=
  letI : PreservesFiniteProducts f.pushforward := LeftExactAdjunction.pushforwardPreservesFiniteProducts f
  Sheaf.GroupImage.functor f.pushforward

/-- The comparison retains the actual underlying sheaf and component functions. -/
def groupDirectImageForgetIso (f : MorphismOfTopoiIn.{u, u', v, v', w} J K) :
    f.groupDirectImage ⋙ sheafCompose J (forget GrpCat.{w}) ≅
      sheafCompose K (forget GrpCat.{w}) ⋙ f.pushforward :=
  NatIso.ofComponents (fun A ↦ ObjectProperty.isoMk _ (Iso.refl _)) (by intros; ext V x; rfl)

variable (f : MorphismOfTopoiIn.{u, u', v, v', w} J K)

/-- The geometric unit preserves the transported operations. -/
theorem groupUnit_laws (A : Sheaf J GrpCat.{w}) :
    Sheaf.GroupImage.HomLaws (A := A)
      (B := f.groupDirectImage.obj (f.groupInverseImage.obj A))
      (f.adjunction.unit.app ((sheafCompose J (forget GrpCat.{w})).obj A)) := sorry

/-- The geometric counit preserves the transported operations. -/
theorem groupCounit_laws (B : Sheaf K GrpCat.{w}) :
    Sheaf.GroupImage.HomLaws (A := f.groupInverseImage.obj (f.groupDirectImage.obj B))
      (B := B) (f.adjunction.counit.app ((sheafCompose K (forget GrpCat.{w})).obj B)) := sorry

/-- The lifted adjunction uses exactly the unit and counit of the geometric adjunction. -/
def groupAdjunction : f.groupInverseImage ⊣ f.groupDirectImage where
  unit :=
    { app := fun A ↦ Sheaf.GroupImage.homOfUnderlying _ (groupUnit_laws f A)
      naturality := by
        intro A B α
        ext V x
        exact congrArg (fun t ↦ t.hom.app V x)
          (f.adjunction.unit.naturality ((sheafCompose J (forget GrpCat.{w})).map α)) }
  counit :=
    { app := fun B ↦ Sheaf.GroupImage.homOfUnderlying _ (groupCounit_laws f B)
      naturality := by
        intro A B α
        ext V x
        exact congrArg (fun t ↦ t.hom.app V x)
          (f.adjunction.counit.naturality ((sheafCompose K (forget GrpCat.{w})).map α)) }
  left_triangle_components A := by
    ext V x
    exact congrArg (fun t ↦ t.hom.app V x)
      (f.adjunction.left_triangle_components ((sheafCompose J (forget GrpCat.{w})).obj A))
  right_triangle_components B := by
    ext V x
    exact congrArg (fun t ↦ t.hom.app V x)
      (f.adjunction.right_triangle_components ((sheafCompose K (forget GrpCat.{w})).obj B))

/-- The unit comparison is an equality of the specified underlying maps. -/
@[simp] theorem groupAdjunction_unit (A : Sheaf J GrpCat.{w}) :
    (sheafCompose J (forget GrpCat.{w})).map (f.groupAdjunction.unit.app A) =
      f.adjunction.unit.app ((sheafCompose J (forget GrpCat.{w})).obj A) := rfl

/-- The counit comparison is an equality of the specified underlying maps. -/
@[simp] theorem groupAdjunction_counit (B : Sheaf K GrpCat.{w}) :
    (sheafCompose K (forget GrpCat.{w})).map (f.groupAdjunction.counit.app B) =
      f.adjunction.counit.app ((sheafCompose K (forget GrpCat.{w})).obj B) := rfl
end CategoryTheory.MorphismOfTopoiIn
