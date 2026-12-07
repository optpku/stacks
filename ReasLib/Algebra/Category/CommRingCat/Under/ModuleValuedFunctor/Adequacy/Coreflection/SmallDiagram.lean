module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Generators

/-!
# The small diagram of matrix kernels over a module-valued functor

This is the category of pairs and commuting triangles in Stacks, Tag 06Z6.
Both objects and arrows are encoded in the universe of the module values.
In particular, arrow data use the explicit `FiniteMatrix.homCodeEquiv`, rather
than a choice of representatives supplied by abstract smallness.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace ModuleValuedFunctor.TensorAdequate.Coreflection.SmallDiagram

variable {A : CommRingCat.{u}} (F : ModuleValuedFunctor.bundled.{u, u} A)

/-- A separate copy of the existing small object type, to carry small Hom types. -/
structure Obj where
  generator : GeneratorObject F

/-- A kernel map encoded by its universal value, with the triangle over `F`. -/
def Hom (X Y : Obj F) : Type u :=
  {t : X.generator.matrix.HomCode Y.generator.matrix.kernelFunctor //
    X.generator.matrix.decode Y.generator.matrix.kernelFunctor t ≫ Y.generator.arrow =
      X.generator.arrow}

noncomputable section

/-- The explicit encoding and decoding retain exactly the old triangle relation. -/
def homEquiv (X Y : Obj F) : Hom F X Y ≃ (X.generator ⟶ Y.generator) where
  toFun t := ⟨X.generator.matrix.decode _ t.val, t.property⟩
  invFun f := ⟨X.generator.matrix.encode _ f.map, by
    simpa only [FiniteMatrix.decode_encode] using f.triangle⟩
  left_inv t := by
    apply Subtype.ext
    exact X.generator.matrix.encode_decode _ t.val
  right_inv f := by
    apply GeneratorHom.ext
    exact X.generator.matrix.decode_encode _ f.map

/-- Identity and composition are the encodings of the actual kernel maps.
All category laws follow from the proved, explicit equivalence on arrows. -/
instance : SmallCategory (Obj F) where
  Hom := Hom F
  id X := (homEquiv F X X).symm (𝟙 X.generator)
  comp {X Y Z} f g := (homEquiv F X Z).symm
    (homEquiv F X Y f ≫ homEquiv F Y Z g)
  id_comp {X Y} f := by
    apply (homEquiv F X Y).injective
    simp only [Equiv.apply_symm_apply, Category.id_comp]
  comp_id {X Y} f := by
    apply (homEquiv F X Y).injective
    simp only [Equiv.apply_symm_apply, Category.comp_id]
  assoc {W X Y Z} f g h := by
    apply (homEquiv F W Z).injective
    simp only [Equiv.apply_symm_apply, Category.assoc]

/-- Decoding the encoded identity gives the identity kernel map. -/
@[simp] theorem homEquiv_id (X : Obj F) :
    homEquiv F X X (𝟙 X) = 𝟙 X.generator :=
  (homEquiv F X X).apply_symm_apply _

/-- Decoding respects composition of the actual kernel maps. -/
@[simp] theorem homEquiv_comp {X Y Z : Obj F} (f : X ⟶ Y) (g : Y ⟶ Z) :
    homEquiv F X Z (f ≫ g) = homEquiv F X Y f ≫ homEquiv F Y Z g :=
  (homEquiv F X Z).apply_symm_apply _

/-- Decode the small index category into the existing category of triangles. -/
def toGeneratorIndex : Obj F ⥤ GeneratorIndex.Obj F where
  obj X := X.generator
  map f := homEquiv F _ _ f
  map_id X := (homEquiv F X X).apply_symm_apply _
  map_comp f g := (homEquiv F _ _).apply_symm_apply _

/-- Encode each existing triangle; there is no selection of an object or map. -/
def fromGeneratorIndex : GeneratorIndex.Obj F ⥤ Obj F where
  obj X := ⟨X⟩
  map f := (homEquiv F _ _).symm f
  map_id X := rfl
  map_comp {X Y Z} f g := by
    change (homEquiv F ⟨X⟩ ⟨Z⟩).symm (f ≫ g) =
      (homEquiv F ⟨X⟩ ⟨Z⟩).symm
        (homEquiv F ⟨X⟩ ⟨Y⟩ ((homEquiv F ⟨X⟩ ⟨Y⟩).symm f) ≫
          homEquiv F ⟨Y⟩ ⟨Z⟩ ((homEquiv F ⟨Y⟩ ⟨Z⟩).symm g))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The small category presents all the original pairs and arrows. -/
def equivalence : Obj F ≌ GeneratorIndex.Obj F where
  functor := toGeneratorIndex F
  inverse := fromGeneratorIndex F
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro X Y f
    change f ≫ 𝟙 _ = 𝟙 _ ≫ (homEquiv F X Y).symm (homEquiv F X Y f)
    simp only [Equiv.symm_apply_apply, Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro X Y f
    change homEquiv F _ _ ((homEquiv F _ _).symm f) ≫ 𝟙 _ = 𝟙 _ ≫ f
    simp only [Equiv.apply_symm_apply, Category.comp_id, Category.id_comp])
  functor_unitIso_comp X := by
    change homEquiv F X X (𝟙 X) ≫ 𝟙 _ = 𝟙 _
    rw [homEquiv_id, Category.id_comp]

/-- The small diagram sends a pair to its specified finite-matrix kernel. -/
def diagram : Obj F ⥤ ModuleValuedFunctor.bundled.{u, u} A :=
  toGeneratorIndex F ⋙ GeneratorIndex.diagram F

/-- The canonical cocone consists of the decoded maps to `F`. -/
def cocone : Cocone (diagram F) where
  pt := F
  ι :=
    { app := fun X ↦ X.generator.arrow
      naturality := fun _ _ f ↦ (homEquiv F _ _ f).triangle }

@[simp] theorem diagram_obj (X : Obj F) :
    (diagram F).obj X = X.generator.matrix.kernelFunctor := rfl

@[simp] theorem diagram_map {X Y : Obj F} (f : X ⟶ Y) :
    (diagram F).map f = X.generator.matrix.decode _ f.val := rfl

@[simp] theorem cocone_ι_app (X : Obj F) :
    (cocone F).ι.app X = X.generator.arrow := rfl

/-- Each vertex has the existing finite-free kernel presentation. -/
theorem diagram_obj_linearlyAdequate (X : Obj F) :
    TensorLinearlyAdequate ((diagram F).obj X) :=
  X.generator.matrix.kernelFunctor_linearlyAdequate

end

end ModuleValuedFunctor.TensorAdequate.Coreflection.SmallDiagram
