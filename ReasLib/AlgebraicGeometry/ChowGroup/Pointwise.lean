module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.AlgebraicGeometry.ResidueField
public import ReasLib.AlgebraicGeometry.ChowGroup
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure.GenericPoint
public import Mathlib.AlgebraicGeometry.FunctionField
public import ReasLib.Algebra.KTheory.Milnor.DegreeOne
public import ReasLib.AlgebraicGeometry.CycleGroup.Pointwise
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction

/-!
# Pointwise K₁ presentation of Chow groups

This file defines the primed product of degree-one Milnor K-groups of residue fields, the
boundary map sending a locally finite family to the corresponding sum of pushed-forward
principal cycles, and the resulting short complex with Chow groups.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Function Set Topology

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup.Pointwise

variable {X : Scheme.{u}}

/-- The unrestricted product of degree-one Milnor K-groups of residue fields of
points of dimension `k`. -/
abbrev degreeOneCoefficients (d : X → ℤ) (k : ℤ) : Type u :=
  (x : {x : X // d x = k}) → MilnorK.Group 1 (X.residueField x.1)

/-- A family of `K₁ᴹ` coefficients is locally finite when every quasi-compact open of `X`
meets only finitely many nonzero terms. -/
def IsLocallyFinite {d : X → ℤ} {k : ℤ} (n : degreeOneCoefficients d k) : Prop :=
  ∀ U : X.Opens, IsCompact (U : Set X) → {x | x.1 ∈ U ∧ n x ≠ 0}.Finite

/-- The zero degree-one coefficient family is locally finite. -/
private theorem zero_isLocallyFinite (d : X → ℤ) (k : ℤ) :
    IsLocallyFinite (0 : degreeOneCoefficients d k) := by
  intro U _
  simp

/-- Addition preserves local finiteness of degree-one coefficient families. -/
private theorem add_isLocallyFinite {d : X → ℤ} {k : ℤ}
    {a b : degreeOneCoefficients d k} (ha : IsLocallyFinite a) (hb : IsLocallyFinite b) :
    IsLocallyFinite (a + b) := by
  intro U hU
  refine ((ha U hU).union (hb U hU)).subset ?_
  intro x hx
  by_cases hax : a x = 0
  · exact Or.inr ⟨hx.1, by simpa [Pi.add_apply, hax] using hx.2⟩
  · exact Or.inl ⟨hx.1, hax⟩

/-- Negation preserves local finiteness of degree-one coefficient families. -/
private theorem neg_isLocallyFinite {d : X → ℤ} {k : ℤ}
    {a : degreeOneCoefficients d k} (ha : IsLocallyFinite a) :
    IsLocallyFinite (-a) := by
  intro U hU
  simpa only [Pi.neg_apply, neg_ne_zero] using ha U hU

/-- The primed sum is the subgroup of locally finite families in the unrestricted
product of `K₁ᴹ(κ(x))`. -/
@[reducible, no_expose] def locallyFinite (d : X → ℤ) (k : ℤ) :
    AddSubgroup (degreeOneCoefficients d k) where
  carrier := {n | IsLocallyFinite n}
  zero_mem' := zero_isLocallyFinite d k
  add_mem' := add_isLocallyFinite
  neg_mem' := neg_isLocallyFinite

/-- Membership in the primed degree-one sum is local finiteness of the coefficient family. -/
theorem mem_locallyFinite_iff {d : X → ℤ} {k : ℤ} (n : degreeOneCoefficients d k) :
    n ∈ locallyFinite d k ↔ IsLocallyFinite n := Iff.rfl

/-- The canonical field homomorphism from `κ(x)` to the function field of the reduced
closure of `x`. -/
def residueFieldToFunctionField (x : X) :
    X.residueField x →+* (Scheme.PointClosure.scheme x).functionField :=
  let W := Scheme.PointClosure.scheme x
  let η := genericPoint W
  (Scheme.descResidueField (𝟙 W.functionField)).hom.comp
    ((X.residueFieldCongr (Scheme.PointClosure.ι_map_genericPoint x).symm).hom ≫
      (Scheme.PointClosure.ι x).residueFieldMap η).hom

/-- The canonical map `κ(x) → R(W_x)` is bijective. -/
theorem residueFieldToFunctionField_bijective (x : X) :
    Function.Bijective (residueFieldToFunctionField x) := by
  let W := Scheme.PointClosure.scheme x
  let η := genericPoint W
  have hdesc : Function.Surjective
      (W.descResidueField (x := η) (K := W.functionField) (𝟙 W.functionField)) := by
    intro a
    refine ⟨W.residue η a, ?_⟩
    change (W.residue η ≫ W.descResidueField (x := η) (K := W.functionField) (𝟙 W.functionField)) a = a
    rw [Scheme.residue_descResidueField]
    rfl
  have hmap : Function.Surjective ((Scheme.PointClosure.ι x).residueFieldMap η) := by
    intro a
    obtain ⟨b, hb⟩ := W.residue_surjective η a
    obtain ⟨c, hc⟩ := (Scheme.PointClosure.ι x).stalkMap_surjective η b
    refine ⟨X.residue ((Scheme.PointClosure.ι x) η) c, ?_⟩
    change (X.residue ((Scheme.PointClosure.ι x) η) ≫
      (Scheme.PointClosure.ι x).residueFieldMap η) c = a
    rw [Scheme.residue_residueFieldMap]
    change W.residue η ((Scheme.PointClosure.ι x).stalkMap η c) = a
    rw [hc, hb]
  refine ⟨(residueFieldToFunctionField x).injective, ?_⟩
  exact hdesc.comp (hmap.comp
    (ConcreteCategory.bijective_of_isIso
      (X.residueFieldCongr (Scheme.PointClosure.ι_map_genericPoint x).symm).hom).2)

/-- Transport of a degree-one Milnor K-class in `κ(x)` to a unit in the function field
of the reduced closure of `x`. -/
def toFunctionFieldUnits (x : X) (ξ : MilnorK.Group 1 (X.residueField x)) :
    (Scheme.PointClosure.scheme x).functionFieldˣ :=
  Units.map (residueFieldToFunctionField x).toMonoidHom
    (Additive.toMul (MilnorK.degreeOneInverse (X.residueField x) ξ))

/-- Transport of `K₁ᴹ(κ(x))` recovers the image of the corresponding residue-field unit. -/
theorem toFunctionFieldUnits_spec (x : X) (a : (X.residueField x)ˣ) :
    toFunctionFieldUnits x (MilnorK.degreeOneMap (X.residueField x) (Additive.ofMul a)) =
      Units.map (residueFieldToFunctionField x).toMonoidHom a := by
  rw [toFunctionFieldUnits, MilnorK.degreeOneInverse_degreeOneMap]
  rw [toMul_ofMul]

/-- The reduced closures of the nonzero support of a primed degree-one family are
locally finite. -/
theorem locallyFinite_closedSubset {d : X → ℤ} {m : ℤ} (n : locallyFinite d m) :
    LocallyFinite fun j : {x : {x : X // d x = m} // n.1 x ≠ 0} ↦
      (Scheme.PointClosure.closedSubset j.1.1 : Set X) := by
  intro y
  obtain ⟨U, hU, hyU, _⟩ :=
    exists_isAffineOpen_mem_and_subset (show y ∈ (⊤ : X.Opens) from trivial)
  let I : Set {x : {x : X // d x = m} // n.1 x ≠ 0} :=
    {j | j.1.1 ∈ U}
  have hI : I.Finite := by
    refine Set.Finite.of_injOn (f := fun j : {x : {x : X // d x = m} // n.1 x ≠ 0} ↦ j.1)
      ?_ (fun j₁ j₂ _ _ h ↦ by
        apply Subtype.ext
        simpa using h) (n.2 U hU.isCompact)
    intro j hj
    exact ⟨hj, j.2⟩
  refine ⟨(U : Set X), U.isOpen.mem_nhds hyU, ?_⟩
  refine hI.subset ?_
  intro j hj
  have hne : ((Scheme.PointClosure.closedSubset j.1.1 : Set X) ∩ (U : Set X)).Nonempty := hj
  obtain ⟨z, hzcl, hzU⟩ := hne
  have hspec : j.1.1 ⤳ z := by
    rw [Scheme.PointClosure.coe_closedSubset] at hzcl
    exact specializes_iff_mem_closure.mpr hzcl
  exact (specializes_iff_forall_open.mp hspec U U.isOpen hzU)

variable [IsLocallyNoetherian X]
variable (d : X → ℤ) [IsDimensionFunction d] (k : ℤ)

/-- The underlying map of `∂` on a primed degree-one family. -/
def boundaryHom_toFun (n : locallyFinite d (k + 1)) : CycleGroup X d k :=
  RationalEquivalence.boundary d k
    (fun j : {x : {x : X // d x = k + 1} // n.1 x ≠ 0} ↦ j.1.1)
    (fun j ↦ j.1.2)
    (fun j ↦ toFunctionFieldUnits j.1.1 (n.1 j.1))
    (locallyFinite_closedSubset n)

/-- The principal-cycle boundary of the zero family is zero. -/
private theorem boundaryHom_toFun_zero :
    boundaryHom_toFun d k 0 = 0 := by
  apply Subtype.ext
  apply Function.locallyFinsuppWithin.ext
  intro z
  change (∑ᶠ j : {x : {x : X // d x = k + 1} //
    (0 : locallyFinite d (k + 1)).1 x ≠ 0}, _) = 0
  apply finsum_eq_zero_of_forall_eq_zero
  intro j
  exact False.elim (j.2 rfl)

/-- The principal-cycle boundary preserves addition of locally finite families. -/
private theorem boundaryHom_toFun_add (a b : locallyFinite d (k + 1)) :
    boundaryHom_toFun d k (a + b) = boundaryHom_toFun d k a + boundaryHom_toFun d k b :=
  sorry

/-- The boundary `∂` sends a locally finite family of degree-one residue-field classes
at dimension `k + 1` to the corresponding locally finite sum of pushed-forward principal
cycles in `Z_k(X)`. -/
@[no_expose] def boundaryHom : locallyFinite d (k + 1) →+ CycleGroup X d k where
  toFun := boundaryHom_toFun d k
  map_zero' := boundaryHom_toFun_zero d k
  map_add' := boundaryHom_toFun_add d k

/-- Evaluating `∂` recovers the locally finite principal-cycle sum. -/
theorem boundaryHom_apply (n : locallyFinite d (k + 1)) :
    boundaryHom d k n = boundaryHom_toFun d k n := by rfl

/-- A primed family supported at a single point of dimension `k + 1` is sent to the
corresponding pushed-forward principal cycle. -/
theorem boundaryHom_principal (x : X) (hx : d x = k + 1) (n : locallyFinite d (k + 1))
    (hsupp : ∀ y : {y : X // d y = k + 1}, n.1 y ≠ 0 → y = ⟨x, hx⟩) :
    boundaryHom d k n =
      RationalEquivalence.principal d k x hx (toFunctionFieldUnits x (n.1 ⟨x, hx⟩)) := sorry

/-- The image of `∂` is the subgroup of rationally trivial degree-`k` cycles. -/
theorem range_eq_boundaries :
    (boundaryHom d k).range = RationalEquivalence.boundaries d k := sorry

/-- The composite of `∂` with the quotient map to Chow groups is zero. -/
theorem boundaryHom_comp_chowClass :
    AddCommGrpCat.ofHom (boundaryHom d k) ≫ AddCommGrpCat.ofHom (chowClass d k) = 0 := by
  ext n
  change chowClass d k (boundaryHom_toFun d k n) = 0
  apply (chowClass_eq_zero_iff d k (boundaryHom_toFun d k n)).2
  let J := {x : {x : X // d x = k + 1} // n.1 x ≠ 0}
  refine ⟨J, (fun j : J ↦ j.1.1), (fun j : J ↦ j.1.2),
    (fun j : J ↦ toFunctionFieldUnits j.1.1 (n.1 j.1)),
    locallyFinite_closedSubset n, rfl⟩

/-- The short complex `⊕'_{δ(x)=k+1} K₁ᴹ(κ(x)) → Z_k(X) → CH_k(X)`. -/
def complex : ShortComplex Ab :=
  ShortComplex.mk (AddCommGrpCat.ofHom (boundaryHom d k))
    (AddCommGrpCat.ofHom (chowClass d k)) (boundaryHom_comp_chowClass d k)

/-- The first arrow of the pointwise presentation complex is `∂`. -/
theorem complex_f : (complex d k).f = AddCommGrpCat.ofHom (boundaryHom d k) := rfl

/-- The second arrow of the pointwise presentation complex is the Chow class map. -/
theorem complex_g : (complex d k).g = AddCommGrpCat.ofHom (chowClass d k) := rfl

/-- For a locally finite-type scheme over a universally catenary base with a dimension
function, the pointwise principal-divisor complex is exact and its Chow-class arrow is
an epimorphism. -/
theorem exact {S X : Scheme.{u}} (p : X ⟶ S) [UniversallyCatenary S]
    [LocallyOfFiniteType p] (δ : S → ℤ) [IsDimensionFunction δ] (k : ℤ) :
    (@complex X (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance k).Exact ∧
      Epi (@complex X (LocallyOfFiniteType.isLocallyNoetherian p)
        (p.relativeDimensionFunction δ) inferInstance k).g := by
  let d := p.relativeDimensionFunction δ
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  change (complex d k).Exact ∧ Epi (complex d k).g
  constructor
  · apply (ShortComplex.ab_exact_iff (complex d k)).2
    intro α hα
    change chowClass d k α = 0 at hα
    have hmem : α ∈ RationalEquivalence.boundaries d k :=
      (QuotientAddGroup.eq_zero_iff α).1 hα
    rw [← range_eq_boundaries d k] at hmem
    exact hmem
  · apply (AddCommGrpCat.epi_iff_surjective _).2
    exact QuotientAddGroup.mk_surjective

end AlgebraicGeometry.ChowGroup.Pointwise
