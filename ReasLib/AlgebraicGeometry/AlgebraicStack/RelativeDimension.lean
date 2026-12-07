module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Dimension
public import ReasLib.AlgebraicGeometry.AlgebraicStack.LocallyOfFiniteType.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicStack.TwoFibreProduct
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Lifting
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Bilimit
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.PseudoCone.Bilimit

/-!
# Relative dimension of morphisms of algebraic stacks

The relative dimension of a locally of finite type morphism of
algebraic stacks at a point is the dimension of any field-valued
2-fibre through that point, valued in `EInt` so that it may be negative.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/-- The relative dimension of a locally of finite type morphism `f : T ⟶ X` of
algebraic stacks at a point `t` of `|T|`, as the supremum of
`dimensionAt` along field-valued 2-fibre lifts of `t`. The Noetherian
hypothesis required by `dimensionAt` is supplied by the LFT projection of the
actual fibre to the spectrum of a field. -/
noncomputable def relativeDimensionAt {S : Scheme.{u}} {T X : GroupoidsOver S}
    [AlgebraicStack T] [AlgebraicStack X]
    (f : T ⟶ X) [LocallyOfFiniteType f] (t : Points T) : EInt :=
  ⨆ (p : FieldValuedPoint X) (hp : Points.mk p = Points.map f t)
      (c : PseudoPullbackCone f p.hom) (hStack : AlgebraicStack c.pt)
      (hc : c.IsBilimit)
      (tFiber : @Points S c.pt hStack)
      (ht : @Points.map S c.pt hStack T inferInstance c.fst tFiber = t),
    @dimensionAt S c.pt hStack
      (@LocallyOfFiniteType.isLocallyNoetherian_fieldFiber S T X _ _ f _ p c hStack hc)
      tFiber

/-- The relative dimension of `f` at `t` equals the dimension at any lift of `t`
to a field-valued bilimit 2-fibre of `f`. -/
theorem relativeDimensionAt_eq {S : Scheme.{u}} {T X : GroupoidsOver S}
    [AlgebraicStack T] [AlgebraicStack X]
    (f : T ⟶ X) [LocallyOfFiniteType f] (t : Points T)
    (p : FieldValuedPoint X) (hp : Points.mk p = Points.map f t)
    (c : PseudoPullbackCone f p.hom) [AlgebraicStack c.pt]
    [IsLocallyNoetherian c.pt] (hc : c.IsBilimit) (tFiber : Points c.pt)
    (ht : Points.map c.fst tFiber = t) :
    relativeDimensionAt f t = dimensionAt tFiber :=
  sorry

/-- The relative dimension of `f` at `t` is the dimension at some lift of `t` to
a field-valued 2-fibre `T ×_X Spec k` representing the image of `t`. -/
theorem relativeDimensionAt_spec {S : Scheme.{u}} {T X : GroupoidsOver S}
    [AlgebraicStack T] [AlgebraicStack X]
    (f : T ⟶ X) [LocallyOfFiniteType f] (t : Points T) :
    ∃ (p : FieldValuedPoint X) (c : PseudoPullbackCone f p.hom)
      (hStack : AlgebraicStack c.pt) (hLN : @IsLocallyNoetherian S c.pt hStack)
      (hc : c.IsBilimit) (tFiber : @Points S c.pt hStack),
      Points.mk p = Points.map f t ∧
        @Points.map S c.pt hStack T inferInstance c.fst tFiber = t ∧
        relativeDimensionAt f t = @dimensionAt S c.pt hStack hLN tFiber :=
  by
    obtain ⟨p, hp⟩ := Quotient.exists_rep (Points.map f t)
    obtain ⟨z, hz⟩ := Points.mem_range_map_of_iso p.structureHom p.hom
      (𝟙 _) ⟨λ_ p.hom⟩
    let c := TwoFibreProduct.cone.{u + 1, u, u + 1, u} f p.hom
    have hc : c.IsBilimit := TwoFibreProduct.cone.isBilimit f p.hom
    letI : AlgebraicStack c.pt := by
      change AlgebraicStack (TwoFibreProduct.apex.{u + 1, u, u + 1, u} f p.hom)
      infer_instance
    letI : IsLocallyNoetherian c.pt :=
      LocallyOfFiniteType.isLocallyNoetherian_fieldFiber f p c hc
    obtain ⟨tFiber, ht, _⟩ := Points.exists_of_map_eq c.iso hc t z
      (by rw [hz]; exact hp.symm)
    exact ⟨p, c, inferInstance, inferInstance, hc, tFiber, hp, ht,
      relativeDimensionAt_eq f t p hp c hc tFiber ht⟩

/-- In a Cartesian square of algebraic stacks with locally
of finite type vertical morphisms, relative dimension at a point of the upper
left stack equals relative dimension at its image in the upper right stack. -/
theorem relativeDimensionAt_eq_of_isBilimit {S : Scheme.{u}}
    {T X T' X' : GroupoidsOver S}
    [AlgebraicStack T] [AlgebraicStack X] [AlgebraicStack T'] [AlgebraicStack X']
    {f : T ⟶ X} {g : X' ⟶ X} {g' : T' ⟶ T} {f' : T' ⟶ X'}
    [LocallyOfFiniteType f] [LocallyOfFiniteType f']
    (iso : g' ≫ f ≅ f' ≫ g) (h : (PseudoPullbackCone.mk f g T' g' f' iso).IsBilimit)
    (t' : Points T') :
    relativeDimensionAt f' t' = relativeDimensionAt f (Points.map g' t') :=
  sorry

end AlgebraicGeometry.AlgebraicStack
