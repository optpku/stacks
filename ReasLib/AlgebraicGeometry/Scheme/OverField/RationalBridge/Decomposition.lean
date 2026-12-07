module

public import Mathlib.AlgebraicGeometry.Limits
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.IrreducibleComponents
public import ReasLib.AlgebraicGeometry.Scheme.OverField.RationalBridge

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.SchemeOverField CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

namespace RationalBridge

/-- The scheme over `K` obtained as the coproduct of the component schemes of a family of
rational bridges on the base change of `X` to `K`. -/
noncomputable def componentCoproduct
    {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
    (X : SchemeOverField k)
    {ι : Type u}
    (bridges : ι → RationalBridge (FieldExtension.Over.baseChange k K X)) :
    SchemeOverField K :=
  Over.mk (Limits.Sigma.desc fun i : ι ↦
    (RationalBridge.componentScheme
      (FieldExtension.Over.baseChange k K X) (bridges i).component).hom)

/-- The structure morphism of `componentCoproduct` is the Sigma coproduct of the component
morphisms of the bridge family. -/
theorem componentCoproduct_hom
    {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
    (X : SchemeOverField k)
    {ι : Type u}
    (bridges : ι → RationalBridge (FieldExtension.Over.baseChange k K X)) :
    (componentCoproduct K X bridges).hom =
      Limits.Sigma.desc fun i : ι ↦
        (RationalBridge.componentScheme
          (FieldExtension.Over.baseChange k K X) (bridges i).component).hom := sorry

/-- The canonical morphism from the coproduct of the summand components into the base-changed
scheme `X_K`. -/
noncomputable def componentCoproductMap
    {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
    (X : SchemeOverField k)
    {ι : Type u}
    (bridges : ι → RationalBridge (FieldExtension.Over.baseChange k K X)) :
    (componentCoproduct K X bridges).left ⟶
      (FieldExtension.Over.baseChange k K X).left :=
  Limits.Sigma.desc fun i : ι ↦
    (FieldExtension.Over.baseChange k K X).left.irreducibleComponentSubschemeι
      (bridges i).component

/-- The coproduct-to-`X_K` morphism is the Sigma descent of the component inclusions. -/
theorem componentCoproductMap_spec
    {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
    (X : SchemeOverField k)
    {ι : Type u}
    (bridges : ι → RationalBridge (FieldExtension.Over.baseChange k K X)) :
    componentCoproductMap K X bridges =
      Limits.Sigma.desc fun i : ι ↦
        (FieldExtension.Over.baseChange k K X).left.irreducibleComponentSubschemeι
          (bridges i).component := sorry

/-- The inclusion of the selected component after base change to `K`. -/
noncomputable def baseChangeComponentMap
    {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
    (X : SchemeOverField k) (B : RationalBridge X) :
    (FieldExtension.Over.baseChange k K (RationalBridge.componentScheme X B.component)).left ⟶
      (FieldExtension.Over.baseChange k K X).left :=
  ((FieldExtension.Over.functor k K).map
    (Over.homMk (X.left.irreducibleComponentSubschemeι B.component) :
      RationalBridge.componentScheme X B.component ⟶ X)).left

/-- The selected-component map is obtained by applying field-extension base change to its
canonical inclusion into `X`. -/
theorem baseChangeComponentMap_spec
    {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
    (X : SchemeOverField k) (B : RationalBridge X) :
    baseChangeComponentMap K X B =
      ((FieldExtension.Over.functor k K).map
        (Over.homMk (X.left.irreducibleComponentSubschemeι B.component) :
          RationalBridge.componentScheme X B.component ⟶ X)).left := sorry

/-- A finite scheme-theoretic union of rational bridges presenting a base-changed component.
The bridges may intersect; the defining ideal is the intersection of their component ideals. -/
structure BaseChangeDecomposition
    {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
    (X : SchemeOverField k) (B : RationalBridge X) where
  /-- The finite indexing type of the rational bridges. -/
  ι : Type u
  /-- Finiteness of the indexing type. -/
  finite : Finite ι
  /-- The rational bridges appearing in the union after base change to `K`. -/
  bridges : ι → RationalBridge (FieldExtension.Over.baseChange k K X)
  /-- Every bridge lies in the component fibre of the selected bridge component. -/
  component_fiber :
    ∀ i : ι,
      FieldExtension.Irreducible.componentsMap k K X.hom (bridges i).component = B.component
  /-- The base-changed closed component is the scheme-theoretic union of the bridges,
  expressed by equality of its defining ideal with the intersection of their ideals. -/
  union_eq :
    (baseChangeComponentMap K X B).ker =
      ⨅ i : ι, componentIdeal (FieldExtension.Over.baseChange k K X) (bridges i).component

namespace BaseChangeDecomposition

/-- Construct a finite union presentation from its index, bridge family, and ideal equality. -/
def of
    {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
    (X : SchemeOverField k) (B : RationalBridge X)
    (ι : Type u) (finite : Finite ι)
    (bridges : ι → RationalBridge (FieldExtension.Over.baseChange k K X))
    (component_fiber :
      ∀ i : ι,
        FieldExtension.Irreducible.componentsMap k K X.hom (bridges i).component = B.component)
    (union_eq :
      (baseChangeComponentMap K X B).ker =
        ⨅ i : ι, componentIdeal (FieldExtension.Over.baseChange k K X) (bridges i).component) :
    BaseChangeDecomposition K X B :=
  { ι := ι
    finite := finite
    bridges := bridges
    component_fiber := component_fiber
    union_eq := union_eq }

/-- The specification records finiteness, the component fibre, and the scheme-theoretic union. -/
theorem spec
    {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
    {X : SchemeOverField k} {B : RationalBridge X}
    (D : BaseChangeDecomposition K X B) :
    Finite D.ι ∧
      (∀ i : D.ι,
        FieldExtension.Irreducible.componentsMap k K X.hom (D.bridges i).component = B.component) ∧
      (baseChangeComponentMap K X B).ker =
        ⨅ i : D.ι,
          componentIdeal (FieldExtension.Over.baseChange k K X) (D.bridges i).component :=
  ⟨D.finite, D.component_fiber, D.union_eq⟩

end BaseChangeDecomposition

/-- Over any field extension, a rational bridge on a proper one-dimensional at-worst-nodal
scheme with constant global functions is a finite scheme-theoretic union of rational bridges
after base change. The bridges need not be disjoint.

This is a corrected, weaker variant of Stacks, Tag 0E65
(`curves.tex`, `lemma-rational-bridge-field-extension`), not a formalization of its printed
disjoint-union assertion. That assertion fails for the definition in
`example-rational-bridge`: take `k = ℝ`, `K = ℂ`, and the projective plane curve
`X = V(z * (x^2 + y^2))`, with selected component `C = V(x^2 + y^2)`.
The curve `X` is proper, geometrically connected and nodal. The integral plane conic `C`
has arithmetic genus zero and global sections `ℝ`; its complementary component is
`V(z)`, and their intersection is `Spec ℂ`, of degree two over `ℝ`.
Thus `C` is a rational bridge. Over `ℂ`, however, its two lines `V(x + i*y)` and
`V(x - i*y)` meet at `[0:0:1]`. Each line is a rational bridge in the resulting triangle,
but their union is connected and cannot be their disjoint coproduct.
The printed proof's decomposition over the section field therefore need not consist of
irreducible components. -/
theorem baseChange_decomposition
    {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]
    (X : SchemeOverField k) [IsProper X.hom]
    (h_dimension : topologicalKrullDim X.left = 1)
    (hΓ : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom))
    (h_nodal : atWorstNodal X) (B : RationalBridge X) :
    Nonempty (RationalBridge.BaseChangeDecomposition K X B) := sorry


end RationalBridge

end AlgebraicGeometry
