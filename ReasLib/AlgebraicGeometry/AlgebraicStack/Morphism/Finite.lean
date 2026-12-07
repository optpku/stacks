module

public import ReasLib.CategoryTheory.Fibered.RelativelyRepresentable.BaseChange
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Graph
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Equivalence.Mk
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Pseudofunctor.Construction.Equivalence
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Functoriality.Map.Projections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Finite
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.Property

/-!
# Integral and finite morphisms of algebraic stacks

A morphism of algebraic stacks is integral, respectively finite, when it is
representable by algebraic spaces and has the algebraic-space integral,
respectively finite, property on scheme-slice tests.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/-- A morphism of algebraic stacks is integral when it is representable by
algebraic spaces and has the algebraic-space integral property on scheme-slice
representing morphisms. -/
@[mk_iff]
class IsIntegralHom {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) : Prop where
  /-- The 1-morphism is representable by algebraic spaces. -/
  representable : relativelyRepresentableByAlgebraicSpaces f
  /-- Every scheme-slice representing morphism of algebraic spaces is integral. -/
  has_isIntegralHom : Groupoids.Hom.has (@AlgebraicSpace.IsIntegralHom S) f

/-- A morphism of algebraic stacks is finite when it is representable by
algebraic spaces and has the algebraic-space finite property on scheme-slice
representing morphisms. -/
@[mk_iff]
class IsFinite {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) : Prop where
  /-- The 1-morphism is representable by algebraic spaces. -/
  representable : relativelyRepresentableByAlgebraicSpaces f
  /-- Every scheme-slice representing morphism of algebraic spaces is finite. -/
  has_isFinite : Groupoids.Hom.has (@AlgebraicSpace.IsFinite S) f

/-- The identity base change is represented by the test scheme itself, with
identity projection. The inverse graph equivalence is the first projection. -/
theorem representsBaseChange_identity {S : Scheme.{u}} {X : GroupoidsOver S}
    {U : Over S} (y : GroupoidsOver.slice U ⟶ X) :
    RepresentsBaseChange (𝟙 X) y (AlgebraicSpace.ofOver U) (𝟙 _) := by
  let c := AlgebraicSpace.ofOverSliceEquiv U
  refine ⟨(TwoFibreProduct.graph.equivalence y).symm.trans c.symm, ⟨?_⟩⟩
  change (TwoFibreProduct.fst y (𝟙 X) ≫ c.inv) ≫ (𝟙 _ ≫ c.hom) ≅
    TwoFibreProduct.fst y (𝟙 X)
  exact Bicategory.whiskerLeftIso _ (λ_ c.hom) ≪≫ (α_ _ _ _) ≪≫
    Bicategory.whiskerLeftIso _ c.counit ≪≫ (ρ_ _)

/-- Any space projection representing an identity base change is an isomorphism. -/
theorem isIso_of_representsBaseChange_identity {S : Scheme.{u}} {X : GroupoidsOver S}
    {U : Over S} {y : GroupoidsOver.slice U ⟶ X} {F : AlgebraicSpace S}
    {p : F ⟶ AlgebraicSpace.ofOver U} (h : RepresentsBaseChange (𝟙 X) y F p) :
    IsIso p := by
  obtain ⟨i, hi⟩ := Groupoids.Hom.representsBaseChange_iso h
    (representsBaseChange_identity y)
  have hp : i.hom = p := by simpa only [Category.comp_id] using hi
  rw [← hp]
  infer_instance

/-- Base change of a supplied equivalence is represented by the test scheme
with identity projection. The cospan equivalence keeps the test leg fixed. -/
theorem representsBaseChange_equivalence {S : Scheme.{u}} {X Y : GroupoidsOver S}
    (e : X ≌ Y) {U : Over S} (y : GroupoidsOver.slice U ⟶ Y) :
    RepresentsBaseChange e.hom y (AlgebraicSpace.ofOver U) (𝟙 _) := by
  let t : Bicategory.Cospan.mk _ _ _ y e.hom ≌
      Bicategory.Cospan.mk _ _ _ y (𝟙 Y) :=
    Bicategory.Cospan.equivalenceMk (Bicategory.Equivalence.id _) e
      (Bicategory.Equivalence.id _) ((λ_ y) ≪≫ (ρ_ y).symm) (Iso.refl _)
  let a := TwoFibreProduct.pseudofunctor.mapEquivalence.{u + 1, u, u + 1, u} t
  obtain ⟨b, ⟨hb⟩⟩ := representsBaseChange_identity y
  refine ⟨a.trans b, ⟨?_⟩⟩
  change (a.hom ≫ b.hom) ≫ _ ≅ _
  refine (α_ _ _ _) ≪≫ Bicategory.whiskerLeftIso a.hom hb ≪≫ ?_
  exact TwoFibreProduct.map.fstIso
    (Bicategory.Cospan.Hom.toCospanTransform t.hom) ≪≫ (ρ_ _)

/-- Every projection representing the base change of a supplied equivalence
is an isomorphism of algebraic spaces. -/
theorem isIso_of_representsBaseChange_equivalence {S : Scheme.{u}}
    {X Y : GroupoidsOver S} (e : X ≌ Y) {U : Over S}
    {y : GroupoidsOver.slice U ⟶ Y} {F : AlgebraicSpace S}
    {p : F ⟶ AlgebraicSpace.ofOver U} (h : RepresentsBaseChange e.hom y F p) :
    IsIso p := by
  obtain ⟨i, hi⟩ := Groupoids.Hom.representsBaseChange_iso h
    (representsBaseChange_equivalence e y)
  have hp : i.hom = p := by simpa only [Category.comp_id] using hi
  rw [← hp]
  infer_instance

namespace IsIntegralHom

/-- The identity morphism of an algebraic stack is integral. -/
instance id {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X] :
    IsIntegralHom (𝟙 X) := by
  refine ⟨?_, ?_⟩
  · intro U y
    exact ⟨AlgebraicSpace.ofOver U, 𝟙 _, representsBaseChange_identity y⟩
  · intro U y F p h
    letI := isIso_of_representsBaseChange_identity h
    infer_instance

/-- An isomorphism of algebraic stacks is integral. -/
instance of_isIso {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) [IsIso f] :
    IsIntegralHom f := by
  let e : X ≌ Y := Bicategory.Equivalence.mkOfAdjointifyCounit
    (eqToIso (IsIso.hom_inv_id f).symm) (eqToIso (IsIso.inv_hom_id f))
  refine ⟨?_, ?_⟩
  · intro U y
    exact ⟨AlgebraicSpace.ofOver U, 𝟙 _, representsBaseChange_equivalence e y⟩
  · intro U y F p h
    letI := isIso_of_representsBaseChange_equivalence e h
    infer_instance

/-- A representing morphism of algebraic spaces for an integral morphism of
algebraic stacks is integral. -/
theorem spec {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) [IsIntegralHom f]
    {U : Over S} (y : GroupoidsOver.slice U ⟶ Y) {Fy : AlgebraicSpace S}
    {fy : Fy ⟶ AlgebraicSpace.ofOver U} (h : RepresentsBaseChange f y Fy fy) :
    AlgebraicSpace.IsIntegralHom fy :=
  IsIntegralHom.has_isIntegralHom y Fy fy h

/-- An integral morphism of algebraic stacks is representable by algebraic
spaces. -/
theorem relativelyRepresentable {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) [IsIntegralHom f] :
    relativelyRepresentableByAlgebraicSpaces f :=
  IsIntegralHom.representable (f := f)

/-- An integral morphism of algebraic stacks is representable by schemes. -/
theorem relativelyRepresentable_scheme {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) [IsIntegralHom f] :
    FiberedCategoryOver.Groupoids.relativelyRepresentable f :=
  sorry

/-- An integral morphism of algebraic spaces induces an integral morphism of
the associated algebraic stacks. -/
instance of_toGroupoids {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [AlgebraicSpace.IsIntegralHom f] :
    IsIntegralHom (AlgebraicSpace.toGroupoids.map f) :=
  sorry

end IsIntegralHom

namespace IsFinite

/-- The identity morphism of an algebraic stack is finite. -/
instance id {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X] :
    IsFinite (𝟙 X) := by
  refine ⟨?_, ?_⟩
  · intro U y
    exact ⟨AlgebraicSpace.ofOver U, 𝟙 _, representsBaseChange_identity y⟩
  · intro U y F p h
    letI := isIso_of_representsBaseChange_identity h
    infer_instance

/-- An isomorphism of algebraic stacks is finite. -/
instance of_isIso {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) [IsIso f] :
    IsFinite f := by
  let e : X ≌ Y := Bicategory.Equivalence.mkOfAdjointifyCounit
    (eqToIso (IsIso.hom_inv_id f).symm) (eqToIso (IsIso.inv_hom_id f))
  refine ⟨?_, ?_⟩
  · intro U y
    exact ⟨AlgebraicSpace.ofOver U, 𝟙 _, representsBaseChange_equivalence e y⟩
  · intro U y F p h
    letI := isIso_of_representsBaseChange_equivalence e h
    infer_instance

/-- A representing morphism of algebraic spaces for a finite morphism of
algebraic stacks is finite. -/
theorem spec {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) [IsFinite f]
    {U : Over S} (y : GroupoidsOver.slice U ⟶ Y) {Fy : AlgebraicSpace S}
    {fy : Fy ⟶ AlgebraicSpace.ofOver U} (h : RepresentsBaseChange f y Fy fy) :
    AlgebraicSpace.IsFinite fy :=
  IsFinite.has_isFinite y Fy fy h

/-- A finite morphism of algebraic stacks is representable by algebraic
spaces. -/
theorem relativelyRepresentable {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) [IsFinite f] :
    relativelyRepresentableByAlgebraicSpaces f :=
  IsFinite.representable (f := f)

/-- A finite morphism of algebraic stacks is representable by schemes. -/
theorem relativelyRepresentable_scheme {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) [IsFinite f] :
    FiberedCategoryOver.Groupoids.relativelyRepresentable f := by
  letI : IsIntegralHom f := ⟨IsFinite.representable (f := f), fun {U} y F p h ↦ by
    letI : AlgebraicSpace.IsFinite p := IsFinite.spec f y h
    infer_instance⟩
  exact IsIntegralHom.relativelyRepresentable_scheme f

/-- A finite morphism of algebraic spaces induces a finite morphism of the
associated algebraic stacks. -/
instance of_toGroupoids {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [AlgebraicSpace.IsFinite f] :
    IsFinite (AlgebraicSpace.toGroupoids.map f) :=
  sorry

end IsFinite

/-- A finite morphism of algebraic stacks is integral. -/
instance (priority := 900) instIsIntegralHom_of_isFinite
    {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) [IsFinite f] :
    IsIntegralHom f := by
  refine ⟨IsFinite.representable (f := f), ?_⟩
  intro U y Fy fy h
  letI : AlgebraicSpace.IsFinite fy := IsFinite.spec f y h
  infer_instance

end AlgebraicGeometry.AlgebraicStack
