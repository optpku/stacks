module

public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy.Kernel
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Generators

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

/-- The explicit matrix Hom codes make the triangle category locally small.
Shrinking its Hom types allows the proved small-colimit construction to apply. -/
theorem ModuleValuedFunctor.GeneratorIndex.diagram_hasColimit
    {A : CommRingCat.{u}} (F : ModuleValuedFunctor.bundled.{u, u} A) : HasColimit
    (ModuleValuedFunctor.GeneratorIndex.diagram F) := by
  letI : LocallySmall.{u} (ModuleValuedFunctor.GeneratorIndex.Obj F) :=
    ⟨fun X Y ↦ ModuleValuedFunctor.GeneratorIndex.smallHom F X Y⟩
  letI : HasColimitsOfShape
      (ShrinkHoms (ModuleValuedFunctor.GeneratorIndex.Obj F))
      (ModuleValuedFunctor.bundled.{u, u} A) :=
    ModuleValuedFunctor.TensorAdequate.bundledHasColimitsOfShape A _
  letI : HasColimitsOfShape (ModuleValuedFunctor.GeneratorIndex.Obj F)
      (ModuleValuedFunctor.bundled.{u, u} A) :=
    hasColimitsOfShape_of_equivalence
      (ShrinkHoms.equivalence.{u} (ModuleValuedFunctor.GeneratorIndex.Obj F)).symm
  infer_instance

namespace ModuleValuedFunctor

namespace GeneratorIndex

variable {A : CommRingCat.{u}}
variable {F G H : ModuleValuedFunctor.bundled.{u, u} A}

/- The object map below changes only the small code recording the triangle.
   The matrix kernel and its actual morphism are retained verbatim. -/
noncomputable def mapObject (f : F ⟶ G) (X : GeneratorIndex.Obj F) :
    GeneratorIndex.Obj G where
  matrix := X.matrix
  code := X.matrix.encode G (X.arrow ≫ f)

@[simp] theorem mapObject_arrow (f : F ⟶ G) (X : GeneratorIndex.Obj F) :
    (mapObject f X).arrow = X.arrow ≫ f :=
  X.matrix.decode_encode G (X.arrow ≫ f)

/- The map on the index categories is induced by postcomposition of the
   specified triangle with `f`; its kernel morphism is exactly the old one. -/
noncomputable def map (f : F ⟶ G) : GeneratorIndex.Obj F ⥤ GeneratorIndex.Obj G where
  obj := mapObject f
  map h :=
    { map := h.map
      triangle := by
        change h.map ≫ (mapObject f _).arrow = (mapObject f _).arrow
        rw [mapObject_arrow, mapObject_arrow, ← Category.assoc, h.triangle] }
  map_id X := by
    apply GeneratorHom.ext
    rfl
  map_comp f g := by
    apply GeneratorHom.ext
    rfl

@[simp] theorem mapObject_id (X : GeneratorIndex.Obj F) :
    mapObject (𝟙 F) X = X := by
  cases X with
  | mk p c =>
    simp [mapObject, GeneratorObject.arrow]

@[simp] theorem mapObject_comp (f : F ⟶ G) (g : G ⟶ H)
    (X : GeneratorIndex.Obj F) :
    mapObject (f ≫ g) X = mapObject g ((map f).obj X) := by
  cases X with
  | mk p c =>
    simp [mapObject, map, GeneratorObject.arrow, Category.assoc]

end GeneratorIndex

end ModuleValuedFunctor

namespace ModuleValuedFunctor.TensorAdequate

variable {A : CommRingCat.{u}}

attribute [local instance] ModuleValuedFunctor.GeneratorIndex.diagram_hasColimit

/- The ambient object is the genuine colimit of the explicit generator diagram.
   No representative of an isomorphism class is selected. -/
noncomputable def Q0 (F : ModuleValuedFunctor.bundled.{u, u} A) :
    ModuleValuedFunctor.bundled.{u, u} A :=
  colimit (ModuleValuedFunctor.GeneratorIndex.diagram F)

/-- The specified structure map of a matrix kernel in the generator diagram. -/
noncomputable def q0ι (F : ModuleValuedFunctor.bundled.{u, u} A)
    (X : ModuleValuedFunctor.GeneratorIndex.Obj F) : X.matrix.kernelFunctor ⟶ Q0 F :=
  colimit.ι (ModuleValuedFunctor.GeneratorIndex.diagram F) X

@[reassoc (attr := simp)] theorem q0ι_triangle
    (F : ModuleValuedFunctor.bundled.{u, u} A)
    {X Y : ModuleValuedFunctor.GeneratorIndex.Obj F} (h : X ⟶ Y) :
    h.map ≫ q0ι F Y = q0ι F X :=
  colimit.w (ModuleValuedFunctor.GeneratorIndex.diagram F) h

@[ext] theorem q0_hom_ext {F G : ModuleValuedFunctor.bundled.{u, u} A}
    {f g : Q0 F ⟶ G}
    (h : ∀ X, q0ι F X ≫ f = q0ι F X ≫ g) : f = g :=
  colimit.hom_ext h

/- Its canonical map to `F` is the colimit map induced by the generator
   triangles. -/
noncomputable def q0Counit (F : ModuleValuedFunctor.bundled.{u, u} A) :
    Q0 F ⟶ F :=
  colimit.desc (ModuleValuedFunctor.GeneratorIndex.diagram F)
    (ModuleValuedFunctor.GeneratorIndex.cocone F)

@[reassoc (attr := simp)] theorem q0ι_counit
    (F : ModuleValuedFunctor.bundled.{u, u} A)
    (X : ModuleValuedFunctor.GeneratorIndex.Obj F) :
    q0ι F X ≫ q0Counit F = X.arrow :=
  colimit.ι_desc (ModuleValuedFunctor.GeneratorIndex.cocone F) X

noncomputable def q0MapCocone {F G : ModuleValuedFunctor.bundled.{u, u} A}
    (f : F ⟶ G) : Cocone (ModuleValuedFunctor.GeneratorIndex.diagram F) where
  pt := Q0 G
  ι :=
    { app := fun X => colimit.ι (ModuleValuedFunctor.GeneratorIndex.diagram G)
        ((ModuleValuedFunctor.GeneratorIndex.map f).obj X)
      naturality := by
        intro X Y h
        change h.map ≫ colimit.ι (ModuleValuedFunctor.GeneratorIndex.diagram G)
            ((ModuleValuedFunctor.GeneratorIndex.map f).obj Y) =
          colimit.ι (ModuleValuedFunctor.GeneratorIndex.diagram G)
            ((ModuleValuedFunctor.GeneratorIndex.map f).obj X)
        exact colimit.w (ModuleValuedFunctor.GeneratorIndex.diagram G)
          ((ModuleValuedFunctor.GeneratorIndex.map f).map h) }

noncomputable def q0Map {F G : ModuleValuedFunctor.bundled.{u, u} A}
    (f : F ⟶ G) : Q0 F ⟶ Q0 G :=
  colimit.desc (ModuleValuedFunctor.GeneratorIndex.diagram F) (q0MapCocone f)

@[reassoc (attr := simp)] theorem q0ι_map
    {F G : ModuleValuedFunctor.bundled.{u, u} A} (f : F ⟶ G)
    (X : ModuleValuedFunctor.GeneratorIndex.Obj F) :
    q0ι F X ≫ q0Map f = q0ι G (ModuleValuedFunctor.GeneratorIndex.mapObject f X) :=
  colimit.ι_desc (q0MapCocone f) X

/-- The structure map indexed by a specified matrix and a specified arrow. -/
noncomputable def q0Matrixι (F : ModuleValuedFunctor.bundled.{u, u} A)
    (p : ModuleValuedFunctor.FiniteMatrix A) (φ : p.kernelFunctor ⟶ F) :
    p.kernelFunctor ⟶ Q0 F :=
  q0ι F ⟨p, p.encode F φ⟩

@[reassoc (attr := simp)] theorem q0Matrixι_counit
    (F : ModuleValuedFunctor.bundled.{u, u} A)
    (p : ModuleValuedFunctor.FiniteMatrix A) (φ : p.kernelFunctor ⟶ F) :
    q0Matrixι F p φ ≫ q0Counit F = φ := by
  rw [q0Matrixι, q0ι_counit]
  exact p.decode_encode F φ

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)] theorem q0Matrixι_map
    {F G : ModuleValuedFunctor.bundled.{u, u} A} (f : F ⟶ G)
    (p : ModuleValuedFunctor.FiniteMatrix A) (φ : p.kernelFunctor ⟶ F) :
    q0Matrixι F p φ ≫ q0Map f = q0Matrixι G p (φ ≫ f) := by
  change q0ι F ⟨p, p.encode F φ⟩ ≫ q0Map f =
    q0ι G ⟨p, p.encode G (φ ≫ f)⟩
  rw [q0ι_map]
  exact congrArg (fun ψ : p.kernelFunctor ⟶ F ↦ q0Matrixι G p (ψ ≫ f))
    (p.decode_encode F φ)

set_option backward.isDefEq.respectTransparency false in
theorem q0_map_id (F : ModuleValuedFunctor.bundled.{u, u} A) :
    q0Map (𝟙 F) = 𝟙 (Q0 F) := by
  apply q0_hom_ext
  intro X
  rw [q0ι_map, Category.comp_id]
  let h : X ⟶ ModuleValuedFunctor.GeneratorIndex.mapObject (𝟙 F) X :=
    { map := 𝟙 _
      triangle := by
        rw [Category.id_comp, ModuleValuedFunctor.GeneratorIndex.mapObject_arrow,
          Category.comp_id] }
  simpa only [h, Category.id_comp] using q0ι_triangle F h

set_option backward.isDefEq.respectTransparency false in
theorem q0_map_comp {F G H : ModuleValuedFunctor.bundled.{u, u} A}
    (f : F ⟶ G) (g : G ⟶ H) :
    q0Map (f ≫ g) = q0Map f ≫ q0Map g := by
  apply q0_hom_ext
  intro X
  rw [q0ι_map, ← Category.assoc, q0ι_map, q0ι_map]
  let h : ModuleValuedFunctor.GeneratorIndex.mapObject (f ≫ g) X ⟶
      ModuleValuedFunctor.GeneratorIndex.mapObject g
        (ModuleValuedFunctor.GeneratorIndex.mapObject f X) :=
    { map := 𝟙 _
      triangle := by
        simp only [Category.id_comp, ModuleValuedFunctor.GeneratorIndex.mapObject_arrow,
          Category.assoc] }
  simpa only [h, Category.id_comp] using (q0ι_triangle H h).symm

noncomputable def Q0Functor :
    ModuleValuedFunctor.bundled.{u, u} A ⥤ ModuleValuedFunctor.bundled.{u, u} A where
  obj := Q0
  map := q0Map
  map_id := q0_map_id
  map_comp := q0_map_comp

set_option backward.isDefEq.respectTransparency false in
theorem q0Counit_naturality {F G : ModuleValuedFunctor.bundled.{u, u} A}
    (f : F ⟶ G) :
    q0Map f ≫ q0Counit G = q0Counit F ≫ f := by
  apply q0_hom_ext
  intro X
  simp only [← Category.assoc, q0ι_map, q0ι_counit,
    ModuleValuedFunctor.GeneratorIndex.mapObject_arrow]

noncomputable def q0CounitNatTrans : Q0Functor (A := A) ⟶ 𝟭 _ where
  app F := q0Counit F
  naturality F G f := q0Counit_naturality f

/- Public facade names for the ambient construction. -/
noncomputable def q0 :
    ModuleValuedFunctor.bundled.{u, u} A ⥤ ModuleValuedFunctor.bundled.{u, u} A :=
  Q0Functor

noncomputable def q0ToId : q0 (A := A) ⟶ 𝟭 _ :=
  q0CounitNatTrans

end ModuleValuedFunctor.TensorAdequate

/- Compatibility projections for the original object-level API.  They are
   transparent aliases of the functorial construction above. -/
namespace ModuleValuedFunctor.GeneratorIndex

variable {A : CommRingCat.{u}} (F : ModuleValuedFunctor.bundled.{u, u} A)

attribute [local instance] ModuleValuedFunctor.GeneratorIndex.diagram_hasColimit

noncomputable def Q0 : ModuleValuedFunctor.bundled.{u, u} A :=
  ModuleValuedFunctor.TensorAdequate.Q0 F

noncomputable def ι (X : Obj F) : X.matrix.kernelFunctor ⟶ Q0 F :=
  ModuleValuedFunctor.TensorAdequate.q0ι F X

noncomputable def q : Q0 F ⟶ F :=
  ModuleValuedFunctor.TensorAdequate.q0Counit F

@[reassoc (attr := simp)] theorem ι_q (X : Obj F) :
    ι F X ≫ q F = X.arrow :=
  ModuleValuedFunctor.TensorAdequate.q0ι_counit F X

@[ext] theorem Q0_hom_ext {G : ModuleValuedFunctor.bundled.{u, u} A}
    (f g : Q0 F ⟶ G) (h : ∀ X : Obj F, ι F X ≫ f = ι F X ≫ g) : f = g := by
  apply ModuleValuedFunctor.TensorAdequate.q0_hom_ext
  exact h

noncomputable def pointwiseIsColimit (B : Under A) : IsColimit
    ((presheafFunctor A ⋙ PresheafOfModules.evaluation (coefficientPresheaf A)
      (Opposite.op (Opposite.op B))).mapCocone
      (colimit.cocone (ModuleValuedFunctor.GeneratorIndex.diagram F))) := by
  letI : LocallySmall.{u} (Obj F) :=
    ⟨fun X Y ↦ smallHom F X Y⟩
  letI := HasColimitsOfShape.of_small.{u, u} AddCommGrpCat.{u} (Obj F)
  letI : (presheafFunctor A).IsEquivalence :=
    (presheafEquivalence A).isEquivalence_functor
  exact isColimitOfPreserves _
    (colimit.isColimit (ModuleValuedFunctor.GeneratorIndex.diagram F))

theorem q_surjective (hF : ModuleValuedFunctor.TensorAdequate F) (B : Under A) :
    Function.Surjective ((q F).app B) := by
  intro x
  obtain ⟨X, y, hy⟩ := ModuleValuedFunctor.TensorAdequate.exists_generator_preimage
    hF B x
  refine ⟨(ι F X).app B y, ?_⟩
  change ((ι F X ≫ q F).app B) y = x
  rw [ι_q]
  exact hy

end ModuleValuedFunctor.GeneratorIndex

namespace ModuleValuedFunctor.TensorAdequate

/-- A coproduct of tensor-adequate module-valued functors is tensor adequate. -/
theorem coproduct (A : CommRingCat.{u}) {ι : Type u}
    (F : ι → ModuleValuedFunctor.bundled.{u, u} A) (c : Cofan F)
    (hc : IsColimit c) (hF : ∀ i, ModuleValuedFunctor.TensorAdequate (F i)) :
    ModuleValuedFunctor.TensorAdequate c.pt := sorry

/-- Tensor adequacy is closed under colimits indexed by any small category. -/
theorem closedUnderColimitsOfShape (A : CommRingCat.{u})
    (J : Type u) [SmallCategory J] :
    ObjectProperty.IsClosedUnderColimitsOfShape
      (ModuleValuedFunctor.TensorAdequate (A := A)) J := sorry

end ModuleValuedFunctor.TensorAdequate
