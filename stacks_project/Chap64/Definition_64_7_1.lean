module

public import ReasLib.CategoryTheory.Filtration.Projective
import ReasLib.CategoryTheory.Filtration.FiniteBiproduct
import ReasLib.CategoryTheory.Filtration.FiniteInjective
import ReasLib.CategoryTheory.Filtration.Derived.BoundedLocalization
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

noncomputable section

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [CategoryWithHomology (GradedObject ℤ C)]
variable [HasDerivedCategory (GradedObject ℤ C)]

/- Definition 64.7.1: filtered projectivity is projectivity of every associated graded piece. -/
@[stacks 03TA] #check (CategoryTheory.DecreasingFilteredObject.IsFilteredProjective : CategoryTheory.DecreasingFilteredObject C → Prop)

/- (1): Fil(C) is the additive category of decreasing ℤ-filtrations. -/
#check @DecreasingFilteredObject
#check @DecreasingFiltration
#check (inferInstance : Category (DecreasingFilteredObject C))
#check (inferInstance : Preadditive (DecreasingFilteredObject C))
#check (inferInstance : HasZeroObject (DecreasingFilteredObject C))
#check (inferInstance : HasBinaryBiproducts (DecreasingFilteredObject C))

/- (2): Filᶠ(C) is the full additive subcategory of finite filtrations. -/
#check @DecreasingFilteredObject.IsFinite
#check @DecreasingFilteredObject.Finite.category
#check @DecreasingFilteredObject.Finite.inclusion
#check @DecreasingFilteredObject.Finite.preadditive
#check @DecreasingFilteredObject.Finite.hasBinaryBiproducts

/- (3): a finite filtered object is filtered injective (resp. projective) when
every graded piece is injective (resp. projective). -/
#check @DecreasingFilteredObject.gradedPiece
#check @DecreasingFilteredObject.IsFilteredInjective
#check @DecreasingFilteredObject.Finite.FilteredInjective.property
#check @DecreasingFilteredObject.IsFilteredProjective

/- (4): Comp(Filᶠ(C)) ⊃ Comp⁺(Filᶠ(C)) and K(Filᶠ(C)) ⊃ K⁺(Filᶠ(C)) are the
usual cochain and homotopy categories. -/
#check CochainComplex (DecreasingFilteredObject.Finite.category C) ℤ
#check CochainComplex.Plus (DecreasingFilteredObject.Finite.category C)
#check HomotopyCategory (DecreasingFilteredObject.Finite.category C) (ComplexShape.up ℤ)
#check HomotopyCategory.Plus (DecreasingFilteredObject.Finite.category C)

/- (5): a morphism of complexes is a filtered quasi-isomorphism when every
associated-graded piece is a quasi-isomorphism. -/
#check @DecreasingFilteredObject.Finite.AssociatedGraded.cochain
#check @DecreasingFilteredObject.Finite.CochainComplex.quasiIso
#check @DecreasingFilteredObject.Finite.Homotopy.quasiIso
#check @DecreasingFilteredObject.Finite.Homotopy.quasiIso_iff

/- (6): DF(C) (resp. DF⁺(C)) is obtained by inverting filtered
quasi-isomorphisms in K(Filᶠ(C)) (resp. K⁺(Filᶠ(C))). -/
#check @DecreasingFilteredObject.FiniteDerived.Quotient.Category
#check @DecreasingFilteredObject.FiniteDerived.Quotient.functor
#check @DecreasingFilteredObject.FiniteDerived.Quotient.isLocalization
#check @DecreasingFilteredObject.FiniteDerived.Plus.QuasiIso
#check @DecreasingFilteredObject.FiniteDerived.Plus.Quotient.canonicalFunctor
#check @DecreasingFilteredObject.FiniteDerived.Plus.Quotient.canonical_isLocalization
#check @DecreasingFilteredObject.FiniteDerived.Plus.canonicalCategory
