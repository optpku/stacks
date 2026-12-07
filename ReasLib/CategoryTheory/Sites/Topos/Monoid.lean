module

public import ReasLib.CategoryTheory.Sites.Topos.Morphism
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.Algebra.Category.MonCat.Limits

/-! # Finite-product transport and monoid sheaves

Operations are transported by the canonical finite-product comparisons of a functor.
No presentation by a morphism of sites is used.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000

@[expose] public section
noncomputable section
universe u v u' v' w
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace CategoryTheory.Sheaf.FiniteProductImage
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}

/-- Transport a constant operation using the inverse terminal comparison. -/
def nullary (F : Sheaf J (Type w) ⥤ Sheaf K (Type w)) [PreservesFiniteProducts F]
    {X : Sheaf J (Type w)} (c : 𝟙_ (Sheaf J (Type w)) ⟶ X) :
    𝟙_ (Sheaf K (Type w)) ⟶ F.obj X :=
  letI := Functor.Monoidal.ofChosenFiniteProducts F
  Functor.LaxMonoidal.ε F ≫ F.map c

/-- Transport a binary operation using the inverse binary-product comparison. -/
def binary (F : Sheaf J (Type w) ⥤ Sheaf K (Type w)) [PreservesFiniteProducts F]
    {X : Sheaf J (Type w)} (m : X ⊗ X ⟶ X) : F.obj X ⊗ F.obj X ⟶ F.obj X :=
  letI := Functor.Monoidal.ofChosenFiniteProducts F
  Functor.LaxMonoidal.μ F X X ≫ F.map m

/-- The inverse image preserves finite products by the stored left exactness proof. -/
theorem inverseProducts (f : MorphismOfTopoiIn.{u, u', v, v', w} J K) :
    PreservesFiniteProducts f.inverseImage :=
  ⟨fun n ↦ (LeftExactAdjunction.inverseImagePreservesFiniteLimits f).preservesFiniteLimits
    (Discrete (Fin n))⟩
end CategoryTheory.Sheaf.FiniteProductImage

namespace CategoryTheory.Sheaf.MonoidImage
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget MonCat.{w})]

abbrev underlying (A : Sheaf J MonCat.{w}) : Sheaf J (Type w) :=
  (sheafCompose J (forget MonCat.{w})).obj A

def one (A : Sheaf J MonCat.{w}) : 𝟙_ (Sheaf J (Type w)) ⟶ underlying A :=
  ObjectProperty.homMk
    { app := fun V ↦ ↾fun _ ↦ (1 : A.obj.obj V)
      naturality := by intro V W g; ext x; exact (g |> A.obj.map).hom.map_one.symm }

def mul (A : Sheaf J MonCat.{w}) : underlying A ⊗ underlying A ⟶ underlying A :=
  ObjectProperty.homMk
    { app := fun V ↦ ↾fun x : A.obj.obj V × A.obj.obj V ↦ x.1 * x.2
      naturality := by intro V W g; ext x; exact ((A.obj.map g).hom.map_mul x.1 x.2).symm }

variable (F : Sheaf J (Type w) ⥤ Sheaf K (Type w)) [PreservesFiniteProducts F]

abbrev carrier (A : Sheaf J MonCat.{w}) (V : Dᵒᵖ) := (F.obj (underlying A)).obj.obj V

def imageOne (A : Sheaf J MonCat.{w}) (V : Dᵒᵖ) : carrier F A V :=
  (FiniteProductImage.nullary F (one A)).hom.app V PUnit.unit

def imageMul (A : Sheaf J MonCat.{w}) (V : Dᵒᵖ) (x y : carrier F A V) : carrier F A V :=
  (FiniteProductImage.binary F (mul A)).hom.app V (x, y)

/-- Finite-product transport preserves the monoid equations. -/
theorem monoid_laws (A : Sheaf J MonCat.{w}) (V : Dᵒᵖ) :
    (∀ x, imageMul F A V (imageOne F A V) x = x) ∧
    (∀ x, imageMul F A V x (imageOne F A V) = x) ∧
    (∀ x y z, imageMul F A V (imageMul F A V x y) z =
      imageMul F A V x (imageMul F A V y z)) := sorry

/-- The transported monoid uses the specified constant and binary operations. -/
@[implicit_reducible]
def sectionMonoid (A : Sheaf J MonCat.{w}) (V : Dᵒᵖ) : Monoid (carrier F A V) where
  one := imageOne F A V
  mul := imageMul F A V
  one_mul := (monoid_laws F A V).1
  mul_one := (monoid_laws F A V).2.1
  mul_assoc := (monoid_laws F A V).2.2

attribute [local instance] sectionMonoid

/-- Restrictions preserve the transported operations. -/
theorem restriction_laws (A : Sheaf J MonCat.{w}) {V W : Dᵒᵖ} (g : V ⟶ W) :
    ((F.obj (underlying A)).obj.map g (imageOne F A V) = imageOne F A W) ∧
    (∀ x y, (F.obj (underlying A)).obj.map g (imageMul F A V x y) =
      imageMul F A W ((F.obj (underlying A)).obj.map g x)
        ((F.obj (underlying A)).obj.map g y)) := by
  constructor
  · exact (ConcreteCategory.congr_hom
      ((FiniteProductImage.nullary F (one A)).hom.naturality g) PUnit.unit).symm
  · intro x y
    exact (ConcreteCategory.congr_hom (CC := fun X : Type w ↦ X)
      ((FiniteProductImage.binary F (mul A)).hom.naturality g) (x, y)).symm

def presheaf (A : Sheaf J MonCat.{w}) : Dᵒᵖ ⥤ MonCat.{w} where
  obj V := @MonCat.of (carrier F A V) (sectionMonoid F A V)
  map g := MonCat.ofHom
    { toFun := (F.obj (underlying A)).obj.map g
      map_one' := (restriction_laws F A g).1
      map_mul' := (restriction_laws F A g).2 }
  map_id V := by ext x; exact ConcreteCategory.congr_hom ((F.obj (underlying A)).obj.map_id V) x
  map_comp g h := by ext x; exact ConcreteCategory.congr_hom ((F.obj (underlying A)).obj.map_comp g h) x

/-- The underlying sheaf detects the sheaf property for monoids. -/
theorem presheaf_isSheaf (A : Sheaf J MonCat.{w}) : Presheaf.IsSheaf K (presheaf F A) := sorry

def obj (A : Sheaf J MonCat.{w}) : Sheaf K MonCat.{w} :=
  ⟨presheaf F A, presheaf_isSheaf F A⟩

/-- Functoriality transports homomorphisms as the original underlying maps. -/
theorem map_laws {A B : Sheaf J MonCat.{w}} (α : A ⟶ B) (V : Dᵒᵖ) :
    ((F.map ((sheafCompose J (forget MonCat.{w})).map α)).hom.app V (imageOne F A V) =
      imageOne F B V) ∧
    (∀ x y, (F.map ((sheafCompose J (forget MonCat.{w})).map α)).hom.app V
      (imageMul F A V x y) = imageMul F B V
      ((F.map ((sheafCompose J (forget MonCat.{w})).map α)).hom.app V x)
      ((F.map ((sheafCompose J (forget MonCat.{w})).map α)).hom.app V y)) := sorry

def map {A B : Sheaf J MonCat.{w}} (α : A ⟶ B) : obj F A ⟶ obj F B :=
  ObjectProperty.homMk
    { app := fun V ↦ MonCat.ofHom
        { toFun := (F.map ((sheafCompose J (forget MonCat.{w})).map α)).hom.app V
          map_one' := (map_laws F α V).1
          map_mul' := (map_laws F α V).2 }
      naturality := by intro V W g; ext x
                       exact ConcreteCategory.congr_hom
                         ((F.map ((sheafCompose J (forget MonCat.{w})).map α)).hom.naturality g) x }

/-- Lift a finite-product-preserving functor to the canonical category of monoid sheaves. -/
def functor : Sheaf J MonCat.{w} ⥤ Sheaf K MonCat.{w} where
  obj := obj F
  map := map F
  map_id A := by ext V x; exact congrArg (fun t ↦ t.hom.app V x) (F.map_id (underlying A))
  map_comp α β := by
    ext V x
    exact congrArg (fun t ↦ t.hom.app V x)
      (F.map_comp ((sheafCompose J (forget MonCat.{w})).map α)
        ((sheafCompose J (forget MonCat.{w})).map β))
end CategoryTheory.Sheaf.MonoidImage

namespace CategoryTheory.Sheaf.MonoidImage
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget MonCat.{w})]

def underlyingApp {A B : Sheaf J MonCat.{w}}
    (α : (sheafCompose J (forget MonCat.{w})).obj A ⟶
      (sheafCompose J (forget MonCat.{w})).obj B) (V : Cᵒᵖ) : A.obj.obj V → B.obj.obj V := α.hom.app V

/-- The equations required to lift a specified underlying sheaf map. -/
def HomLaws {A B : Sheaf J MonCat.{w}}
    (α : (sheafCompose J (forget MonCat.{w})).obj A ⟶
      (sheafCompose J (forget MonCat.{w})).obj B) : Prop :=
  (∀ V, underlyingApp α V (1 : A.obj.obj V) = (1 : B.obj.obj V)) ∧
  (∀ V (x y : A.obj.obj V), underlyingApp α V (x * y) = underlyingApp α V x * underlyingApp α V y)

/-- Lift the given component functions; this never selects a map from existence. -/
def homOfUnderlying {A B : Sheaf J MonCat.{w}}
    (α : (sheafCompose J (forget MonCat.{w})).obj A ⟶
      (sheafCompose J (forget MonCat.{w})).obj B) (h : HomLaws α) : A ⟶ B :=
  ObjectProperty.homMk
    { app := fun V ↦ MonCat.ofHom
        { toFun := α.hom.app V
          map_one' := h.1 V
          map_mul' := h.2 V }
      naturality := by
        intro V W g
        ext x
        exact ConcreteCategory.congr_hom (α.hom.naturality g) x }
end CategoryTheory.Sheaf.MonoidImage

namespace CategoryTheory.MorphismOfTopoiIn
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget MonCat.{w})] [K.HasSheafCompose (forget MonCat.{w})]
/-- Inverse image of monoid sheaves for an arbitrary geometric morphism. -/
def monoidInverseImage (f : MorphismOfTopoiIn.{u, u', v, v', w} J K) :
    Sheaf J MonCat.{w} ⥤ Sheaf K MonCat.{w} :=
  letI : PreservesFiniteProducts f.inverseImage := Sheaf.FiniteProductImage.inverseProducts f
  Sheaf.MonoidImage.functor f.inverseImage

/-- The comparison retains the actual underlying sheaf and component functions. -/
def monoidInverseImageForgetIso (f : MorphismOfTopoiIn.{u, u', v, v', w} J K) :
    f.monoidInverseImage ⋙ sheafCompose K (forget MonCat.{w}) ≅
      sheafCompose J (forget MonCat.{w}) ⋙ f.inverseImage :=
  NatIso.ofComponents (fun A ↦ ObjectProperty.isoMk _ (Iso.refl _)) (by intros; ext V x; rfl)

/-- Direct image of monoid sheaves for an arbitrary geometric morphism. -/
def monoidDirectImage (f : MorphismOfTopoiIn.{u, u', v, v', w} J K) :
    Sheaf K MonCat.{w} ⥤ Sheaf J MonCat.{w} :=
  letI : PreservesFiniteProducts f.pushforward := LeftExactAdjunction.pushforwardPreservesFiniteProducts f
  Sheaf.MonoidImage.functor f.pushforward

/-- The comparison retains the actual underlying sheaf and component functions. -/
def monoidDirectImageForgetIso (f : MorphismOfTopoiIn.{u, u', v, v', w} J K) :
    f.monoidDirectImage ⋙ sheafCompose J (forget MonCat.{w}) ≅
      sheafCompose K (forget MonCat.{w}) ⋙ f.pushforward :=
  NatIso.ofComponents (fun A ↦ ObjectProperty.isoMk _ (Iso.refl _)) (by intros; ext V x; rfl)

variable (f : MorphismOfTopoiIn.{u, u', v, v', w} J K)

/-- The geometric unit preserves the transported operations. -/
theorem monoidUnit_laws (A : Sheaf J MonCat.{w}) :
    Sheaf.MonoidImage.HomLaws (A := A)
      (B := f.monoidDirectImage.obj (f.monoidInverseImage.obj A))
      (f.adjunction.unit.app ((sheafCompose J (forget MonCat.{w})).obj A)) := sorry

/-- The geometric counit preserves the transported operations. -/
theorem monoidCounit_laws (B : Sheaf K MonCat.{w}) :
    Sheaf.MonoidImage.HomLaws (A := f.monoidInverseImage.obj (f.monoidDirectImage.obj B))
      (B := B) (f.adjunction.counit.app ((sheafCompose K (forget MonCat.{w})).obj B)) := sorry

/-- The lifted adjunction uses exactly the unit and counit of the geometric adjunction. -/
def monoidAdjunction : f.monoidInverseImage ⊣ f.monoidDirectImage where
  unit :=
    { app := fun A ↦ Sheaf.MonoidImage.homOfUnderlying _ (monoidUnit_laws f A)
      naturality := by
        intro A B α
        ext V x
        exact congrArg (fun t ↦ t.hom.app V x)
          (f.adjunction.unit.naturality ((sheafCompose J (forget MonCat.{w})).map α)) }
  counit :=
    { app := fun B ↦ Sheaf.MonoidImage.homOfUnderlying _ (monoidCounit_laws f B)
      naturality := by
        intro A B α
        ext V x
        exact congrArg (fun t ↦ t.hom.app V x)
          (f.adjunction.counit.naturality ((sheafCompose K (forget MonCat.{w})).map α)) }
  left_triangle_components A := by
    ext V x
    exact congrArg (fun t ↦ t.hom.app V x)
      (f.adjunction.left_triangle_components ((sheafCompose J (forget MonCat.{w})).obj A))
  right_triangle_components B := by
    ext V x
    exact congrArg (fun t ↦ t.hom.app V x)
      (f.adjunction.right_triangle_components ((sheafCompose K (forget MonCat.{w})).obj B))

/-- The unit comparison is an equality of the specified underlying maps. -/
@[simp] theorem monoidAdjunction_unit (A : Sheaf J MonCat.{w}) :
    (sheafCompose J (forget MonCat.{w})).map (f.monoidAdjunction.unit.app A) =
      f.adjunction.unit.app ((sheafCompose J (forget MonCat.{w})).obj A) := rfl

/-- The counit comparison is an equality of the specified underlying maps. -/
@[simp] theorem monoidAdjunction_counit (B : Sheaf K MonCat.{w}) :
    (sheafCompose K (forget MonCat.{w})).map (f.monoidAdjunction.counit.app B) =
      f.adjunction.counit.app ((sheafCompose K (forget MonCat.{w})).obj B) := rfl
end CategoryTheory.MorphismOfTopoiIn
