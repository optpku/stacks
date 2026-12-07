module
public import ReasLib.CategoryTheory.Sites.Topos.Monoid
public import Mathlib.CategoryTheory.Category.Pointed

/-! # Pointed sheaves under arbitrary morphisms of topoi -/
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
@[expose] public section
noncomputable section
universe u v u' v' w
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace CategoryTheory.Sheaf.PointedImage
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget Pointed.{w})]
abbrev underlying (A : Sheaf J Pointed.{w}) : Sheaf J (Type w) :=
  (sheafCompose J (forget Pointed.{w})).obj A

def point (A : Sheaf J Pointed.{w}) : 𝟙_ (Sheaf J (Type w)) ⟶ underlying A :=
  ObjectProperty.homMk
    { app := fun V ↦ ↾fun _ ↦ (A.obj.obj V).point
      naturality := by intro V W g; ext x; exact (A.obj.map g).map_point.symm }
variable (F : Sheaf J (Type w) ⥤ Sheaf K (Type w)) [PreservesFiniteProducts F]
def imagePoint (A : Sheaf J Pointed.{w}) (V : Dᵒᵖ) : (F.obj (underlying A)).obj.obj V :=
  (FiniteProductImage.nullary F (point A)).hom.app V PUnit.unit

/-- The transported point is a global section. -/
theorem restriction_law (A : Sheaf J Pointed.{w}) {V W : Dᵒᵖ} (g : V ⟶ W) :
    (F.obj (underlying A)).obj.map g (imagePoint F A V) = imagePoint F A W := by
  exact (ConcreteCategory.congr_hom
    ((FiniteProductImage.nullary F (point A)).hom.naturality g) PUnit.unit).symm

def presheaf (A : Sheaf J Pointed.{w}) : Dᵒᵖ ⥤ Pointed.{w} where
  obj V := Pointed.of (imagePoint F A V)
  map g := ⟨(F.obj (underlying A)).obj.map g, restriction_law F A g⟩
  map_id V := by
    apply Pointed.Hom.ext
    funext x
    exact ConcreteCategory.congr_hom ((F.obj (underlying A)).obj.map_id V) x
  map_comp g h := by
    apply Pointed.Hom.ext
    funext x
    exact ConcreteCategory.congr_hom ((F.obj (underlying A)).obj.map_comp g h) x

/-- Forgetting the point detects the sheaf condition. -/
theorem presheaf_isSheaf (A : Sheaf J Pointed.{w}) : Presheaf.IsSheaf K (presheaf F A) := sorry

def obj (A : Sheaf J Pointed.{w}) : Sheaf K Pointed.{w} :=
  ⟨presheaf F A, presheaf_isSheaf F A⟩

/-- The image of a pointed morphism preserves the specified point. -/
theorem map_law {A B : Sheaf J Pointed.{w}} (α : A ⟶ B) (V : Dᵒᵖ) :
    (F.map ((sheafCompose J (forget Pointed.{w})).map α)).hom.app V (imagePoint F A V) =
      imagePoint F B V := sorry

def map {A B : Sheaf J Pointed.{w}} (α : A ⟶ B) : obj F A ⟶ obj F B :=
  ObjectProperty.homMk
    { app := fun V ↦ ⟨(F.map ((sheafCompose J (forget Pointed.{w})).map α)).hom.app V,
        map_law F α V⟩
      naturality := by intro V W g; apply Pointed.Hom.ext; funext x
                       exact ConcreteCategory.congr_hom
                         ((F.map ((sheafCompose J (forget Pointed.{w})).map α)).hom.naturality g) x }

def functor : Sheaf J Pointed.{w} ⥤ Sheaf K Pointed.{w} where
  obj := obj F
  map := map F
  map_id A := by
    ext V x
    exact congrArg (fun t ↦ t.hom.app V x) (F.map_id (underlying A))
  map_comp α β := by
    ext V x
    exact congrArg (fun t ↦ t.hom.app V x)
      (F.map_comp ((sheafCompose J (forget Pointed.{w})).map α)
        ((sheafCompose J (forget Pointed.{w})).map β))
end CategoryTheory.Sheaf.PointedImage

namespace CategoryTheory.Sheaf.PointedImage
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget Pointed.{w})]

def underlyingApp {A B : Sheaf J Pointed.{w}}
    (α : (sheafCompose J (forget Pointed.{w})).obj A ⟶
      (sheafCompose J (forget Pointed.{w})).obj B) (V : Cᵒᵖ) : A.obj.obj V → B.obj.obj V := α.hom.app V

/-- The equations required to lift a specified underlying sheaf map. -/
def HomLaws {A B : Sheaf J Pointed.{w}}
    (α : (sheafCompose J (forget Pointed.{w})).obj A ⟶
      (sheafCompose J (forget Pointed.{w})).obj B) : Prop :=
  ∀ V, underlyingApp α V (A.obj.obj V).point = (B.obj.obj V).point

/-- Lift the given component functions; this never selects a map from existence. -/
def homOfUnderlying {A B : Sheaf J Pointed.{w}}
    (α : (sheafCompose J (forget Pointed.{w})).obj A ⟶
      (sheafCompose J (forget Pointed.{w})).obj B) (h : HomLaws α) : A ⟶ B :=
  ObjectProperty.homMk
    { app := fun V ↦ 
        ⟨α.hom.app V, h V⟩
      naturality := by
        intro V W g
        apply Pointed.Hom.ext; funext x
        exact ConcreteCategory.congr_hom (α.hom.naturality g) x }
end CategoryTheory.Sheaf.PointedImage

namespace CategoryTheory.MorphismOfTopoiIn
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget Pointed.{w})] [K.HasSheafCompose (forget Pointed.{w})]
/-- Inverse image of pointed sheaves for an arbitrary geometric morphism. -/
def pointedInverseImage (f : MorphismOfTopoiIn.{u, u', v, v', w} J K) :
    Sheaf J Pointed.{w} ⥤ Sheaf K Pointed.{w} :=
  letI : PreservesFiniteProducts f.inverseImage := Sheaf.FiniteProductImage.inverseProducts f
  Sheaf.PointedImage.functor f.inverseImage

/-- The comparison retains the actual underlying sheaf and component functions. -/
def pointedInverseImageForgetIso (f : MorphismOfTopoiIn.{u, u', v, v', w} J K) :
    f.pointedInverseImage ⋙ sheafCompose K (forget Pointed.{w}) ≅
      sheafCompose J (forget Pointed.{w}) ⋙ f.inverseImage :=
  NatIso.ofComponents (fun A ↦ ObjectProperty.isoMk _ (Iso.refl _)) (by intros; ext V x; rfl)

/-- Direct image of pointed sheaves for an arbitrary geometric morphism. -/
def pointedDirectImage (f : MorphismOfTopoiIn.{u, u', v, v', w} J K) :
    Sheaf K Pointed.{w} ⥤ Sheaf J Pointed.{w} :=
  letI : PreservesFiniteProducts f.pushforward := LeftExactAdjunction.pushforwardPreservesFiniteProducts f
  Sheaf.PointedImage.functor f.pushforward

/-- The comparison retains the actual underlying sheaf and component functions. -/
def pointedDirectImageForgetIso (f : MorphismOfTopoiIn.{u, u', v, v', w} J K) :
    f.pointedDirectImage ⋙ sheafCompose J (forget Pointed.{w}) ≅
      sheafCompose K (forget Pointed.{w}) ⋙ f.pushforward :=
  NatIso.ofComponents (fun A ↦ ObjectProperty.isoMk _ (Iso.refl _)) (by intros; ext V x; rfl)

variable (f : MorphismOfTopoiIn.{u, u', v, v', w} J K)

/-- The geometric unit preserves the transported operations. -/
theorem pointedUnit_laws (A : Sheaf J Pointed.{w}) :
    Sheaf.PointedImage.HomLaws (A := A)
      (B := f.pointedDirectImage.obj (f.pointedInverseImage.obj A))
      (f.adjunction.unit.app ((sheafCompose J (forget Pointed.{w})).obj A)) := sorry

/-- The geometric counit preserves the transported operations. -/
theorem pointedCounit_laws (B : Sheaf K Pointed.{w}) :
    Sheaf.PointedImage.HomLaws (A := f.pointedInverseImage.obj (f.pointedDirectImage.obj B))
      (B := B) (f.adjunction.counit.app ((sheafCompose K (forget Pointed.{w})).obj B)) := sorry

/-- The lifted adjunction uses exactly the unit and counit of the geometric adjunction. -/
def pointedAdjunction : f.pointedInverseImage ⊣ f.pointedDirectImage where
  unit :=
    { app := fun A ↦ Sheaf.PointedImage.homOfUnderlying _ (pointedUnit_laws f A)
      naturality := by
        intro A B α
        ext V x
        exact congrArg (fun t ↦ t.hom.app V x)
          (f.adjunction.unit.naturality ((sheafCompose J (forget Pointed.{w})).map α)) }
  counit :=
    { app := fun B ↦ Sheaf.PointedImage.homOfUnderlying _ (pointedCounit_laws f B)
      naturality := by
        intro A B α
        ext V x
        exact congrArg (fun t ↦ t.hom.app V x)
          (f.adjunction.counit.naturality ((sheafCompose K (forget Pointed.{w})).map α)) }
  left_triangle_components A := by
    ext V x
    exact congrArg (fun t ↦ t.hom.app V x)
      (f.adjunction.left_triangle_components ((sheafCompose J (forget Pointed.{w})).obj A))
  right_triangle_components B := by
    ext V x
    exact congrArg (fun t ↦ t.hom.app V x)
      (f.adjunction.right_triangle_components ((sheafCompose K (forget Pointed.{w})).obj B))

/-- The unit comparison is an equality of the specified underlying maps. -/
@[simp] theorem pointedAdjunction_unit (A : Sheaf J Pointed.{w}) :
    (sheafCompose J (forget Pointed.{w})).map (f.pointedAdjunction.unit.app A) =
      f.adjunction.unit.app ((sheafCompose J (forget Pointed.{w})).obj A) := rfl

/-- The counit comparison is an equality of the specified underlying maps. -/
@[simp] theorem pointedAdjunction_counit (B : Sheaf K Pointed.{w}) :
    (sheafCompose K (forget Pointed.{w})).map (f.pointedAdjunction.counit.app B) =
      f.adjunction.counit.app ((sheafCompose K (forget Pointed.{w})).obj B) := rfl
end CategoryTheory.MorphismOfTopoiIn
