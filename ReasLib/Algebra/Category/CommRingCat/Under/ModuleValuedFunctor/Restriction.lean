module

public import ReasLib.Algebra.Category.CommRingCat.Under.FinitePresentation
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.FilteredColimit
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward

@[expose] public section

open CategoryTheory CommRingCat Opposite

universe u

namespace ModuleValuedFunctor

/-- The inclusion of finitely presented algebras into all algebras. -/
def Restricted.inclusion (A : CommRingCat.{u}) : FinitelyPresentedAlgebra A ⥤ Under A :=
  ObjectProperty.ι _

/-- The coefficient ring presheaf on the opposite category of finitely presented algebras. -/
def Restricted.coefficientPresheaf (A : CommRingCat.{u}) :
    (FinitelyPresentedAlgebra A)ᵒᵖᵒᵖ ⥤ RingCat.{u} :=
  (Restricted.inclusion A).op.op ⋙ ModuleValuedFunctor.coefficientPresheaf A

/-- Module-valued functors on finitely presented algebras are standard module presheaves. -/
abbrev Restricted (A : CommRingCat.{u}) :=
  PresheafOfModules.{u} (Restricted.coefficientPresheaf A)

namespace Restricted

/-- Evaluate a restricted functor at an algebra. -/
abbrev obj {A : CommRingCat.{u}} (F : Restricted A) (B : FinitelyPresentedAlgebra A) :=
  PresheafOfModules.obj F (op (op B))

/-- The transition map along a map of finitely presented algebras. -/
abbrev map {A : CommRingCat.{u}} (F : Restricted A) {B B' : FinitelyPresentedAlgebra A}
    (f : B ⟶ B') := PresheafOfModules.map F f.op.op

/-- Identity transition on elements. -/
theorem map_id {A : CommRingCat.{u}} (F : Restricted A) (B : FinitelyPresentedAlgebra A)
    (x : obj F B) : map F (𝟙 B) x = x := by
  change PresheafOfModules.map F (𝟙 (op (op B))) x = x
  rw [PresheafOfModules.map_id]
  rfl

/-- Composite transition on elements. -/
theorem map_comp {A : CommRingCat.{u}} (F : Restricted A)
    {B B' B'' : FinitelyPresentedAlgebra A} (f : B ⟶ B') (g : B' ⟶ B'')
    (x : obj F B) : map F (f ≫ g) x = map F g (map F f x) :=
  F.map_comp_apply f.op.op g.op.op x

/-- Pointwise construction, retaining the elementwise functoriality API. -/
def mk {A : CommRingCat.{u}} (obj : ∀ B : FinitelyPresentedAlgebra A, ModuleCat.{u} B.obj.right)
    (map : ∀ {B B' : FinitelyPresentedAlgebra A} (f : B ⟶ B'),
      obj B ⟶ (ModuleCat.restrictScalars f.hom.right.hom).obj (obj B'))
    (map_id : ∀ B (x : obj B), map (𝟙 B) x = x)
    (map_comp : ∀ {B B' B''} (f : B ⟶ B') (g : B' ⟶ B'') (x : obj B),
      map (f ≫ g) x = map g (map f x)) : Restricted A where
  obj X := obj X.unop.unop
  map f := map f.unop.unop
  map_id X := by ext x; exact map_id X.unop.unop x
  map_comp f g := by ext x; exact map_comp f.unop.unop g.unop.unop x

/-- Restriction is standard precomposition by the inclusion of finitely presented algebras. -/
def precompose (A : CommRingCat.{u}) :
    PresheafOfModules.{u} (ModuleValuedFunctor.coefficientPresheaf A) ⥤ Restricted A :=
  PresheafOfModules.pushforward₀ (inclusion A).op (ModuleValuedFunctor.coefficientPresheaf A)

/-- Restrict a module-valued functor to finitely presented algebras. -/
def ofGlobal {A : CommRingCat.{u}} (F : ModuleValuedFunctor.{u, u} A) : Restricted A :=
  (precompose A).obj F.toPresheaf

/-- Restriction preserves the module assigned to a finitely presented algebra. -/
theorem ofGlobal_obj {A : CommRingCat.{u}} (F : ModuleValuedFunctor.{u, u} A)
    (B : FinitelyPresentedAlgebra A) : obj (ofGlobal F) B = F.obj B.obj := rfl

/-- Restriction preserves transition maps. -/
theorem ofGlobal_map {A : CommRingCat.{u}} (F : ModuleValuedFunctor.{u, u} A)
    {B B' : FinitelyPresentedAlgebra A} (f : B ⟶ B') :
    map (ofGlobal F) f = F.map f.hom := rfl

/-- Morphisms are the standard morphisms of module presheaves. -/
abbrev Hom {A : CommRingCat.{u}} (F G : Restricted A) := F ⟶ G

/-- The component of a restricted morphism over an algebra. -/
abbrev Hom.app {A : CommRingCat.{u}} {F G : Restricted A} (f : Hom F G)
    (B : FinitelyPresentedAlgebra A) := PresheafOfModules.Hom.app f (op (op B))

/-- Pointwise construction of standard morphisms from elementwise naturality. -/
def Hom.mk {A : CommRingCat.{u}} {F G : Restricted A}
    (app : ∀ B : FinitelyPresentedAlgebra A, obj F B ⟶ obj G B)
    (naturality : ∀ {B B'} (f : B ⟶ B') (x : obj F B),
      map G f (app B x) = app B' (map F f x)) : Hom F G where
  app X := app X.unop.unop
  naturality f := by
    ext x
    exact (naturality f.unop.unop x).symm

/-- Elementwise naturality in the original orientation. -/
theorem Hom.naturality {A : CommRingCat.{u}} {F G : Restricted A} (f : Hom F G)
    {B B' : FinitelyPresentedAlgebra A} (g : B ⟶ B') (x : obj F B) :
    map G g (Hom.app f B x) = Hom.app f B' (map F g x) :=
  (PresheafOfModules.naturality_apply f g.op.op x).symm

/-- Restricted morphisms are determined by their components. -/
@[ext]
theorem Hom.ext {A : CommRingCat.{u}} {F G : Restricted A} {f g : Hom F G}
    (h : ∀ B, Hom.app f B = Hom.app g B) : f = g := by
  apply PresheafOfModules.hom_ext
  intro X
  exact h X.unop.unop

/-- The identity morphism, inherited from the standard category. -/
abbrev Hom.id {A : CommRingCat.{u}} (F : Restricted A) : Hom F F := 𝟙 F

/-- The identity acts identically on each component. -/
theorem Hom.id_app {A : CommRingCat.{u}} (F : Restricted A)
    (B : FinitelyPresentedAlgebra A) : Hom.app (Hom.id F) B = 𝟙 _ := rfl

/-- Composition, inherited from the standard category. -/
abbrev Hom.comp {A : CommRingCat.{u}} {F G H : Restricted A}
    (f : Hom F G) (g : Hom G H) : Hom F H := f ≫ g

/-- Composition is computed componentwise. -/
theorem Hom.comp_app {A : CommRingCat.{u}} {F G H : Restricted A}
    (f : Hom F G) (g : Hom G H) (B : FinitelyPresentedAlgebra A) :
    Hom.app (Hom.comp f g) B = Hom.app f B ≫ Hom.app g B := rfl

/-- Restrict a morphism using standard precomposition. -/
def Hom.ofGlobal {A : CommRingCat.{u}} {F G : ModuleValuedFunctor.{u, u} A}
    (f : ModuleValuedFunctor.Hom F G) : Hom (ofGlobal F) (ofGlobal G) :=
  (precompose A).map (presheafHomEquiv F G f)

/-- Restriction preserves each linear component. -/
theorem Hom.ofGlobal_app {A : CommRingCat.{u}} {F G : ModuleValuedFunctor.{u, u} A}
    (f : ModuleValuedFunctor.Hom F G) (B : FinitelyPresentedAlgebra A) :
    Hom.app (Hom.ofGlobal f) B = f.app B.obj := rfl

/-- The standard category of module presheaves, bundled for compatibility. -/
def category (A : CommRingCat.{u}) : Cat.{u + 1, u + 1} := Cat.of (Restricted A)

/-- The bundled category uses standard module-presheaf morphisms. -/
theorem category_hom (A : CommRingCat.{u}) (F G : category A) :
    (F ⟶ G) = Hom F G := rfl

end Restricted

/-- The category of tensor-adequate module-valued functors on all `A`-algebras. -/
abbrev TensorAdeq (A : CommRingCat.{u}) :=
  ObjectProperty.FullSubcategory (TensorAdequate (A := A))

/-- Every object of `TensorAdeq A` is tensor-adequate. -/
theorem TensorAdeq.adequate {A : CommRingCat.{u}} (F : TensorAdeq A) :
    TensorAdequate F.obj := F.property

/-- Restriction from tensor-adequate module-valued functors to finitely presented algebras. -/
def restriction (A : CommRingCat.{u}) : TensorAdeq A ⥤ Restricted.category A where
  obj F := Restricted.ofGlobal F.obj
  map f := Restricted.Hom.ofGlobal f.hom
  map_id F := by
    apply Restricted.Hom.ext
    intro B
    rfl
  map_comp f g := by
    apply Restricted.Hom.ext
    intro B
    rfl

/-- The restriction functor has the expected object map. -/
theorem restriction_obj (A : CommRingCat.{u}) (F : TensorAdeq A) :
    (restriction A).obj F = Restricted.ofGlobal F.obj := rfl

/-- Restriction of tensor-adequate functors is full. -/
instance restrictionFull (A : CommRingCat.{u}) : (restriction A).Full := sorry

/-- Restriction of tensor-adequate functors is faithful. -/
instance restrictionFaithful (A : CommRingCat.{u}) : (restriction A).Faithful := sorry

/-- A tensor-adequate module-valued functor is determined by its restriction to finitely
presented algebras, on both objects and morphisms. -/
theorem restrictionFullyFaithful (A : CommRingCat.{u}) :
    Nonempty (restriction A).FullyFaithful := by
  apply (Functor.FullyFaithful.nonempty_iff_map_bijective (restriction A)).2
  intro F G
  exact ⟨(restriction A).map_injective, (restriction A).map_surjective⟩

end ModuleValuedFunctor
