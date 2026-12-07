module
public import ReasLib.CategoryTheory.Sites.Topos.FixedModule
public import ReasLib.CategoryTheory.Functor.Algebraic.Instances

/-! # Lie algebra sheaves under arbitrary geometric morphisms

The bracket is a binary operation on the underlying sheaf of sets. It is
transported by the finite-product comparison, then conjugated by the specified
module forgetful comparison. Scalars remain in the fixed commutative base ring.
-/
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
@[expose] public section
noncomputable section
universe u v u' v' w r
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace CategoryTheory.Sheaf.LieAlgebraImage
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
variable {R : Type r} [CommRing R]

/-- Forgetting the bracket preserves sheaves. This instance has no data fields. -/
instance forgetModule_hasSheafCompose :
    J.HasSheafCompose (forget₂ (LieAlgebraCat.{w} R) (ModuleCat.{w} R)) := sorry

variable [J.HasSheafCompose (forget (LieAlgebraCat.{w} R))]
variable [J.HasSheafCompose (forget (ModuleCat.{w} R))]
variable [K.HasSheafCompose (forget (ModuleCat.{w} R))]
abbrev module (A : Sheaf J (LieAlgebraCat.{w} R)) : Sheaf J (ModuleCat.{w} R) :=
  (sheafCompose J (forget₂ (LieAlgebraCat.{w} R) (ModuleCat.{w} R))).obj A
abbrev underlying (A : Sheaf J (LieAlgebraCat.{w} R)) : Sheaf J (Type w) :=
  (sheafCompose J (forget (LieAlgebraCat.{w} R))).obj A

def bracket (A : Sheaf J (LieAlgebraCat.{w} R)) : underlying A ⊗ underlying A ⟶ underlying A :=
  ObjectProperty.homMk
    { app := fun V ↦ ↾fun x : A.obj.obj V × A.obj.obj V ↦ (⁅x.1, x.2⁆ : A.obj.obj V)
      naturality := by intro V W g; ext x; exact ((A.obj.map g).map_lie x.1 x.2).symm }

variable (F : Sheaf J (Type w) ⥤ Sheaf K (Type w)) [PreservesFiniteProducts F]
variable (G : Sheaf J (ModuleCat.{w} R) ⥤ Sheaf K (ModuleCat.{w} R))
variable (e : G ⋙ sheafCompose K (forget (ModuleCat.{w} R)) ≅
  sheafCompose J (forget (ModuleCat.{w} R)) ⋙ F)
abbrev base (A : Sheaf J (LieAlgebraCat.{w} R)) := G.obj (module A)

def bracketMap (A : Sheaf J (LieAlgebraCat.{w} R)) :
    (sheafCompose K (forget (ModuleCat.{w} R))).obj (base G A) ⊗
      (sheafCompose K (forget (ModuleCat.{w} R))).obj (base G A) ⟶
        (sheafCompose K (forget (ModuleCat.{w} R))).obj (base G A) :=
  (e.hom.app (module A) ⊗ₘ e.hom.app (module A)) ≫
    FiniteProductImage.binary F (bracket A) ≫ e.inv.app (module A)

def imageBracket (A : Sheaf J (LieAlgebraCat.{w} R)) (V : Dᵒᵖ)
    (x y : (base G A).obj.obj V) : (base G A).obj.obj V :=
  (bracketMap F G e A).hom.app V (x, y)

/-- The specified comparison and finite products transport the Lie-ring equations. -/
theorem lie_laws (A : Sheaf J (LieAlgebraCat.{w} R)) (V : Dᵒᵖ) :
    (∀ x y z, imageBracket F G e A V (x + y) z =
      imageBracket F G e A V x z + imageBracket F G e A V y z) ∧
    (∀ x y z, imageBracket F G e A V x (y + z) =
      imageBracket F G e A V x y + imageBracket F G e A V x z) ∧
    (∀ x, imageBracket F G e A V x x = 0) ∧
    (∀ x y z, imageBracket F G e A V x (imageBracket F G e A V y z) =
      imageBracket F G e A V (imageBracket F G e A V x y) z +
        imageBracket F G e A V y (imageBracket F G e A V x z)) := sorry

@[implicit_reducible]
def sectionLieRing (A : Sheaf J (LieAlgebraCat.{w} R)) (V : Dᵒᵖ) :
    LieRing ((base G A).obj.obj V) :=
  { ((base G A).obj.obj V).isAddCommGroup with
    bracket := imageBracket F G e A V
    add_lie := (lie_laws F G e A V).1
    lie_add := (lie_laws F G e A V).2.1
    lie_self := (lie_laws F G e A V).2.2.1
    leibniz_lie := (lie_laws F G e A V).2.2.2 }

/-- The specified unary scalar morphism on the underlying sheaf. -/
def moduleScalar (A : Sheaf J (ModuleCat.{w} R)) (t : R) :
    (sheafCompose J (forget (ModuleCat.{w} R))).obj A ⟶
      (sheafCompose J (forget (ModuleCat.{w} R))).obj A :=
  ObjectProperty.homMk
    { app := fun V ↦ ↾fun x : A.obj.obj V ↦ t • x
      naturality := by intro V W g; ext x; exact ((A.obj.map g).hom.map_smul t x).symm }

/-- The module image transports the original scalar operations through its comparison.
An arbitrary lift of a set functor to modules need not have this property. -/
def ScalarCompatible : Prop :=
  ∀ (A : Sheaf J (ModuleCat.{w} R)) (t : R) (V : Dᵒᵖ) (x : (G.obj A).obj.obj V),
    (e.hom.app A).hom.app V (t • x) =
      (F.map (moduleScalar A t)).hom.app V ((e.hom.app A).hom.app V x)

/-- The transported bracket is compatible with the original fixed scalars. -/
theorem scalar_law (hs : ScalarCompatible F G e) (A : Sheaf J (LieAlgebraCat.{w} R)) (V : Dᵒᵖ)
    (t : R) (x y : (base G A).obj.obj V) :
    imageBracket F G e A V x (t • y) = t • imageBracket F G e A V x y := sorry

variable (hs : ScalarCompatible F G e)

@[implicit_reducible]
def sectionLieAlgebra (A : Sheaf J (LieAlgebraCat.{w} R)) (V : Dᵒᵖ) :
    @LieAlgebra R ((base G A).obj.obj V) _ (sectionLieRing F G e A V) :=
  letI : LieRing ((base G A).obj.obj V) := sectionLieRing F G e A V
  { ((base G A).obj.obj V).isModule with lie_smul := scalar_law F G e hs A V }

/-- Restrictions preserve the specified bracket morphism. -/
theorem restriction_law (A : Sheaf J (LieAlgebraCat.{w} R)) {V W : Dᵒᵖ} (g : V ⟶ W)
    (x y : (base G A).obj.obj V) :
    (base G A).obj.map g (imageBracket F G e A V x y) =
      imageBracket F G e A W ((base G A).obj.map g x) ((base G A).obj.map g y) := by
  exact (ConcreteCategory.congr_hom (CC := fun X : Type w ↦ X) ((bracketMap F G e A).hom.naturality g) (x, y)).symm

def presheaf (A : Sheaf J (LieAlgebraCat.{w} R)) : Dᵒᵖ ⥤ LieAlgebraCat.{w} R where
  obj V := @LieAlgebraCat.of R _ ((base G A).obj.obj V)
    (sectionLieRing F G e A V) (sectionLieAlgebra F G e hs A V)
  map {V W} g := by
    letI : LieRing ((base G A).obj.obj V) := sectionLieRing F G e A V
    letI : LieAlgebra R ((base G A).obj.obj V) := sectionLieAlgebra F G e hs A V
    letI : LieRing ((base G A).obj.obj W) := sectionLieRing F G e A W
    letI : LieAlgebra R ((base G A).obj.obj W) := sectionLieAlgebra F G e hs A W
    exact LieAlgebraCat.ofHom R
      { ((base G A).obj.map g).hom with
        map_lie' := fun {x y} ↦ restriction_law F G e A g x y }
  map_id V := by ext x; exact ConcreteCategory.congr_hom ((base G A).obj.map_id V) x
  map_comp g h := by ext x; exact ConcreteCategory.congr_hom ((base G A).obj.map_comp g h) x

/-- The module sheaf detects the Lie-algebra sheaf condition. -/
theorem presheaf_isSheaf (A : Sheaf J (LieAlgebraCat.{w} R)) :
    Presheaf.IsSheaf K (presheaf F G e hs A) := sorry

def obj (A : Sheaf J (LieAlgebraCat.{w} R)) : Sheaf K (LieAlgebraCat.{w} R) :=
  ⟨presheaf F G e hs A, presheaf_isSheaf F G e hs A⟩

/-- Naturality of the comparison transports bracket-preserving maps. -/
theorem map_law {A B : Sheaf J (LieAlgebraCat.{w} R)} (α : A ⟶ B) (V : Dᵒᵖ)
    (x y : (base G A).obj.obj V) :
    (G.map ((sheafCompose J (forget₂ (LieAlgebraCat.{w} R) (ModuleCat.{w} R))).map α)).hom.app V
      (imageBracket F G e A V x y) = imageBracket F G e B V
      ((G.map ((sheafCompose J (forget₂ (LieAlgebraCat.{w} R) (ModuleCat.{w} R))).map α)).hom.app V x)
      ((G.map ((sheafCompose J (forget₂ (LieAlgebraCat.{w} R) (ModuleCat.{w} R))).map α)).hom.app V y) := sorry

def map {A B : Sheaf J (LieAlgebraCat.{w} R)} (α : A ⟶ B) : obj F G e hs A ⟶ obj F G e hs B :=
  ObjectProperty.homMk
    { app := fun V ↦ by
        letI : LieRing ((base G A).obj.obj V) := sectionLieRing F G e A V
        letI : LieAlgebra R ((base G A).obj.obj V) := sectionLieAlgebra F G e hs A V
        letI : LieRing ((base G B).obj.obj V) := sectionLieRing F G e B V
        letI : LieAlgebra R ((base G B).obj.obj V) := sectionLieAlgebra F G e hs B V
        exact LieAlgebraCat.ofHom R
          { ((G.map ((sheafCompose J (forget₂ (LieAlgebraCat.{w} R) (ModuleCat.{w} R))).map α)).hom.app V).hom with
            map_lie' := fun {x y} ↦ map_law F G e α V x y }
      naturality := by
        intro V W g
        ext x
        exact ConcreteCategory.congr_hom
          ((G.map ((sheafCompose J (forget₂ (LieAlgebraCat.{w} R) (ModuleCat.{w} R))).map α)).hom.naturality g) x }

def functor : Sheaf J (LieAlgebraCat.{w} R) ⥤ Sheaf K (LieAlgebraCat.{w} R) where
  obj := obj F G e hs
  map := map F G e hs
  map_id A := by
    ext V x
    exact congrArg (fun t ↦ (t.hom.app V).hom x) (G.map_id (module A))
  map_comp α β := by
    ext V x
    exact congrArg (fun t ↦ (t.hom.app V).hom x)
      (G.map_comp ((sheafCompose J (forget₂ (LieAlgebraCat.{w} R) (ModuleCat.{w} R))).map α)
        ((sheafCompose J (forget₂ (LieAlgebraCat.{w} R) (ModuleCat.{w} R))).map β))
end CategoryTheory.Sheaf.LieAlgebraImage

namespace CategoryTheory.Sheaf.LieAlgebraImage
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Type r} [CommRing R]
variable [J.HasSheafCompose (forget (LieAlgebraCat.{w} R))]

def underlyingApp {A B : Sheaf J (LieAlgebraCat.{w} R)}
    (α : (sheafCompose J (forget (LieAlgebraCat.{w} R))).obj A ⟶
      (sheafCompose J (forget (LieAlgebraCat.{w} R))).obj B) (V : Cᵒᵖ) : A.obj.obj V → B.obj.obj V := α.hom.app V

/-- The equations required to lift a specified underlying sheaf map. -/
def HomLaws {A B : Sheaf J (LieAlgebraCat.{w} R)}
    (α : (sheafCompose J (forget (LieAlgebraCat.{w} R))).obj A ⟶
      (sheafCompose J (forget (LieAlgebraCat.{w} R))).obj B) : Prop :=
  (∀ V (x y : A.obj.obj V), underlyingApp α V (x + y) = underlyingApp α V x + underlyingApp α V y) ∧
  (∀ V (t : R) (x : A.obj.obj V), underlyingApp α V (t • x) = t • underlyingApp α V x) ∧
  (∀ V (x y : A.obj.obj V), underlyingApp α V ⁅x, y⁆ = ⁅underlyingApp α V x, underlyingApp α V y⁆)

/-- Lift the given component functions; this never selects a map from existence. -/
def homOfUnderlying {A B : Sheaf J (LieAlgebraCat.{w} R)}
    (α : (sheafCompose J (forget (LieAlgebraCat.{w} R))).obj A ⟶
      (sheafCompose J (forget (LieAlgebraCat.{w} R))).obj B) (h : HomLaws α) : A ⟶ B :=
  ObjectProperty.homMk
    { app := fun V ↦ LieAlgebraCat.ofHom R
        { toFun := α.hom.app V
          map_add' := h.1 V
          map_smul' := h.2.1 V
          map_lie' := fun {x y} ↦ h.2.2 V x y }
      naturality := by
        intro V W g
        ext x
        exact ConcreteCategory.congr_hom (α.hom.naturality g) x }
end CategoryTheory.Sheaf.LieAlgebraImage

namespace CategoryTheory.MorphismOfTopoiIn
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
variable {R : Type r} [CommRing R]
variable [J.HasSheafCompose (forget (LieAlgebraCat.{w} R))] [K.HasSheafCompose (forget (LieAlgebraCat.{w} R))]
variable [J.HasSheafCompose (forget AddCommGrpCat.{w})]
variable [K.HasSheafCompose (forget AddCommGrpCat.{w})]
variable [J.HasSheafCompose (forget (ModuleCat.{w} R))]
variable [K.HasSheafCompose (forget (ModuleCat.{w} R))]
variable [J.HasSheafCompose (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})]
variable [K.HasSheafCompose (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})]
omit [J.HasSheafCompose (forget (LieAlgebraCat.{w} R))]
  [K.HasSheafCompose (forget (LieAlgebraCat.{w} R))]
  [K.HasSheafCompose (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})] in
/-- The canonical fixed-module inverse image transports each scalar operation. -/
theorem fixedModuleInverseImage_scalarCompatible
    (f : MorphismOfTopoiIn.{u, u', v, v', w} J K) :
    Sheaf.LieAlgebraImage.ScalarCompatible f.inverseImage
      (f.fixedModuleInverseImage (R := R)) f.fixedModuleInverseImageForgetIso := by
  intro A t V x
  exact congrArg (fun h ↦ h.hom.app V x)
    (f.abelianInverseImageForgetIso.hom.naturality (Sheaf.FixedModuleImage.scalar A t))

omit [J.HasSheafCompose (forget (LieAlgebraCat.{w} R))]
  [K.HasSheafCompose (forget (LieAlgebraCat.{w} R))]
  [J.HasSheafCompose (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})] in
/-- The canonical fixed-module direct image transports each scalar operation. -/
theorem fixedModuleDirectImage_scalarCompatible
    (f : MorphismOfTopoiIn.{u, u', v, v', w} J K) :
    Sheaf.LieAlgebraImage.ScalarCompatible f.pushforward
      (f.fixedModuleDirectImage (R := R)) f.fixedModuleDirectImageForgetIso := by
  intro A t V x
  exact congrArg (fun h ↦ h.hom.app V x)
    (f.abelianDirectImageForgetIso.hom.naturality (Sheaf.FixedModuleImage.scalar A t))

/-- Inverse image of Lie-algebra sheaves for an arbitrary geometric morphism. -/
def lieAlgebraInverseImage (f : MorphismOfTopoiIn.{u, u', v, v', w} J K) :
    Sheaf J (LieAlgebraCat.{w} R) ⥤ Sheaf K (LieAlgebraCat.{w} R) :=
  letI : PreservesFiniteProducts f.inverseImage := Sheaf.FiniteProductImage.inverseProducts f
  Sheaf.LieAlgebraImage.functor f.inverseImage f.fixedModuleInverseImage
    f.fixedModuleInverseImageForgetIso (fixedModuleInverseImage_scalarCompatible f)

/-- The comparison retains the actual underlying sheaf and component functions. -/
def lieAlgebraInverseImageForgetIso (f : MorphismOfTopoiIn.{u, u', v, v', w} J K) :
    (f.lieAlgebraInverseImage (R := R)) ⋙ sheafCompose K (forget (LieAlgebraCat.{w} R)) ≅
      sheafCompose J (forget (LieAlgebraCat.{w} R)) ⋙ f.inverseImage :=
  NatIso.ofComponents (fun A ↦ ObjectProperty.isoMk _ (Iso.refl _)) (by intros; ext V x; rfl)

/-- Direct image of Lie-algebra sheaves for an arbitrary geometric morphism. -/
def lieAlgebraDirectImage (f : MorphismOfTopoiIn.{u, u', v, v', w} J K) :
    Sheaf K (LieAlgebraCat.{w} R) ⥤ Sheaf J (LieAlgebraCat.{w} R) :=
  letI : PreservesFiniteProducts f.pushforward := LeftExactAdjunction.pushforwardPreservesFiniteProducts f
  Sheaf.LieAlgebraImage.functor f.pushforward f.fixedModuleDirectImage
    f.fixedModuleDirectImageForgetIso (fixedModuleDirectImage_scalarCompatible f)

/-- The comparison retains the actual underlying sheaf and component functions. -/
def lieAlgebraDirectImageForgetIso (f : MorphismOfTopoiIn.{u, u', v, v', w} J K) :
    (f.lieAlgebraDirectImage (R := R)) ⋙ sheafCompose J (forget (LieAlgebraCat.{w} R)) ≅
      sheafCompose K (forget (LieAlgebraCat.{w} R)) ⋙ f.pushforward :=
  NatIso.ofComponents (fun A ↦ ObjectProperty.isoMk _ (Iso.refl _)) (by intros; ext V x; rfl)

variable (f : MorphismOfTopoiIn.{u, u', v, v', w} J K)

/-- The geometric unit preserves the transported operations. -/
theorem lieAlgebraUnit_laws (A : Sheaf J (LieAlgebraCat.{w} R)) :
    Sheaf.LieAlgebraImage.HomLaws (A := A)
      (B := (f.lieAlgebraDirectImage (R := R)).obj ((f.lieAlgebraInverseImage (R := R)).obj A))
      (f.adjunction.unit.app ((sheafCompose J (forget (LieAlgebraCat.{w} R))).obj A)) := sorry

/-- The geometric counit preserves the transported operations. -/
theorem lieAlgebraCounit_laws (B : Sheaf K (LieAlgebraCat.{w} R)) :
    Sheaf.LieAlgebraImage.HomLaws (A := (f.lieAlgebraInverseImage (R := R)).obj ((f.lieAlgebraDirectImage (R := R)).obj B))
      (B := B) (f.adjunction.counit.app ((sheafCompose K (forget (LieAlgebraCat.{w} R))).obj B)) := sorry

/-- The lifted adjunction uses exactly the unit and counit of the geometric adjunction. -/
def lieAlgebraAdjunction : (f.lieAlgebraInverseImage (R := R)) ⊣ (f.lieAlgebraDirectImage (R := R)) where
  unit :=
    { app := fun A ↦ Sheaf.LieAlgebraImage.homOfUnderlying _ (lieAlgebraUnit_laws f A)
      naturality := by
        intro A B α
        ext V x
        exact congrArg (fun t ↦ t.hom.app V x)
          (f.adjunction.unit.naturality ((sheafCompose J (forget (LieAlgebraCat.{w} R))).map α)) }
  counit :=
    { app := fun B ↦ Sheaf.LieAlgebraImage.homOfUnderlying _ (lieAlgebraCounit_laws f B)
      naturality := by
        intro A B α
        ext V x
        exact congrArg (fun t ↦ t.hom.app V x)
          (f.adjunction.counit.naturality ((sheafCompose K (forget (LieAlgebraCat.{w} R))).map α)) }
  left_triangle_components A := by
    ext V x
    exact congrArg (fun t ↦ t.hom.app V x)
      (f.adjunction.left_triangle_components ((sheafCompose J (forget (LieAlgebraCat.{w} R))).obj A))
  right_triangle_components B := by
    ext V x
    exact congrArg (fun t ↦ t.hom.app V x)
      (f.adjunction.right_triangle_components ((sheafCompose K (forget (LieAlgebraCat.{w} R))).obj B))

/-- The unit comparison is an equality of the specified underlying maps. -/
@[simp] theorem lieAlgebraAdjunction_unit (A : Sheaf J (LieAlgebraCat.{w} R)) :
    (sheafCompose J (forget (LieAlgebraCat.{w} R))).map ((f.lieAlgebraAdjunction (R := R)).unit.app A) =
      f.adjunction.unit.app ((sheafCompose J (forget (LieAlgebraCat.{w} R))).obj A) := rfl

/-- The counit comparison is an equality of the specified underlying maps. -/
@[simp] theorem lieAlgebraAdjunction_counit (B : Sheaf K (LieAlgebraCat.{w} R)) :
    (sheafCompose K (forget (LieAlgebraCat.{w} R))).map ((f.lieAlgebraAdjunction (R := R)).counit.app B) =
      f.adjunction.counit.app ((sheafCompose K (forget (LieAlgebraCat.{w} R))).obj B) := rfl
end CategoryTheory.MorphismOfTopoiIn
