module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.RationalBridge
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Semistable

/-!
# Stable morphisms of schemes

A morphism of schemes is a stable family of curves when it is at-worst-nodal
of relative dimension one, the unit `𝒪_S ⟶ f_* 𝒪_X` remains an isomorphism
after every base change, and every residue-field fibre has genus at least two
and has neither a rational tail nor a rational bridge. Properness is a separate
condition on this generalized scheme predicate.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.Scheme.Hom
open SheafOfModules

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

/-- A scheme over a field is a stable fibre if it has genus at least two and
has neither a rational tail nor a rational bridge. -/
@[mk_iff]
class IsStableFibre {k : Type u} [Field k] (X : SchemeOverField k) : Prop where
  /-- The first cohomology of the structure sheaf has dimension at least two. -/
  genus_ge_two :
    2 ≤ cohomologyFinrank X.hom (unit X.left.ringCatSheaf : X.left.Modules) 1
  /-- The scheme has no rational tail. -/
  no_rational_tail : ¬ Nonempty (RationalTail X)
  /-- The scheme has no rational bridge. -/
  no_rational_bridge : ¬ Nonempty (RationalBridge X)

namespace IsStableFibre

/-- A stable fibre has genus at least two and has neither a rational tail nor a
rational bridge. -/
theorem spec {k : Type u} [Field k] (X : SchemeOverField k)
    [IsStableFibre X] :
    2 ≤ cohomologyFinrank X.hom (unit X.left.ringCatSheaf : X.left.Modules) 1 ∧
      ¬ Nonempty (RationalTail X) ∧ ¬ Nonempty (RationalBridge X) :=
  ⟨genus_ge_two (X := X), no_rational_tail (X := X), no_rational_bridge (X := X)⟩

/-- On a proper one-dimensional scheme over a field with only constant global
functions, the genus bound of a stable fibre is the arithmetic genus. -/
theorem genus {k : Type u} [Field k] (X : SchemeOverField k)
    [IsProper X.hom] [IsStableFibre X]
    (h_dimension : topologicalKrullDim X.left = 1)
    (hΓ : Function.Bijective (globalSectionsMap X.hom)) :
    2 ≤ SchemeOverField.genus X h_dimension hΓ :=
  genus_ge_two (X := X)

/-- A stable fibre is a semistable fibre. -/
instance instIsSemistableFibre {k : Type u} [Field k] (X : SchemeOverField k)
    [IsStableFibre X] : IsSemistableFibre X :=
  { genus_ge_one := le_trans (by decide : 1 ≤ 2) (genus_ge_two (X := X))
    no_rational_tail := no_rational_tail (X := X) }

-- The closure of the empty open subscheme is empty.
private theorem closure_bot_empty (X : Scheme.{u}) :
    IsEmpty (schemeTheoreticClosure (⊥ : X.Opens)) := by
  haveI : IsEmpty (⊥ : X.Opens).toScheme := ⟨fun x => x.2⟩
  have hs : (schemeTheoreticClosureIdeal (⊥ : X.Opens)).support = ⊥ := by
    unfold schemeTheoreticClosureIdeal
    rw [Scheme.ker_eq_top_of_isEmpty, Scheme.IdealSheafData.support_top]
  refine ⟨fun x => ?_⟩
  have hx := (Scheme.IdealSheafData.range_subschemeι
    (schemeTheoreticClosureIdeal (⊥ : X.Opens))).le ⟨x, rfl⟩
  rw [hs] at hx
  exact hx

private theorem component_openComplement_eq_bot (X : Scheme.{u})
    [IrreducibleSpace X] (Z : irreducibleComponents X) :
    (Scheme.IdealSheafData.vanishingIdeal (X.irreducibleComponentClosed Z)).openComplement = ⊥ := by
  have hZ : (Z : Set X) = Set.univ := by
    simpa only [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] using Z.property
  ext x
  change (x ∉ (Scheme.IdealSheafData.vanishingIdeal
    (X.irreducibleComponentClosed Z)).support) ↔ x ∈ (⊥ : X.Opens)
  change (x ∉ (Z : Set X)) ↔ False
  simp [hZ]

/-- An irreducible scheme with degree-one structure-sheaf cohomology of dimension
at least two is a stable fibre: a component has empty complement. -/
theorem ofIrreducibleGenusGeTwo {k : Type u} [Field k] (X : SchemeOverField k)
    [IrreducibleSpace X.left]
    (hgenus : 2 ≤ cohomologyFinrank X.hom
      (unit X.left.ringCatSheaf : X.left.Modules) 1) : IsStableFibre X := by
  refine ⟨hgenus, ?_, ?_⟩
  · rintro ⟨T⟩
    have hU := component_openComplement_eq_bot X.left T.component
    have hempty : IsEmpty (RationalTail.complementIdeal X T.component).subscheme := by
      change IsEmpty (schemeTheoreticClosure _)
      rw [show (RationalTail.componentIdeal X T.component).openComplement = ⊥ from hU]
      exact closure_bot_empty X.left
    exact T.complement_nonempty.elim hempty.false
  · rintro ⟨B⟩
    have hU : RationalBridge.complement X B.component = ⊥ := by
      rw [← component_openComplement_eq_bot X.left B.component]
      ext x
      change (x ∉ Set.range (X.left.irreducibleComponentSubschemeι B.component)) ↔
        x ∉ (Scheme.IdealSheafData.vanishingIdeal
          (X.left.irreducibleComponentClosed B.component)).support
      rw [Scheme.IdealSheafData.range_subschemeι]
      rfl
    have hempty : IsEmpty (RationalBridge.complementScheme X B.component).left := by
      change IsEmpty (schemeTheoreticClosure _)
      rw [hU]
      exact closure_bot_empty X.left
    exact B.complement_nonempty.elim hempty.false

/-- A projective smooth geometrically irreducible curve of genus at least two
is a stable fibre. -/
theorem ofSmoothGenusGeTwo {k : Type u} [Field k] (X : SchemeOverField k)
    [Curve X] [Projective X.hom] [Smooth X.hom] [GeometricallyIrreducible X.hom]
    (hgenus : 2 ≤ Curve.genus X) : IsStableFibre X :=
  ofIrreducibleGenusGeTwo X hgenus

end IsStableFibre

end AlgebraicGeometry.SchemeOverField

namespace AlgebraicGeometry

open SchemeOverField

/-- A morphism of schemes is a stable family if it is at-worst-nodal of relative
dimension one, the unit `𝒪_S ⟶ f_* 𝒪_X` remains an isomorphism after every
base change, and every residue-field fibre is a stable fibre. Properness is
not part of this generalized scheme predicate. -/
@[mk_iff]
class IsStableFamily {X S : Scheme.{u}} (f : X ⟶ S) : Prop extends AtWorstNodal f where
  /-- The unit `𝒪_{S'} ⟶ (f ×_S S')_* 𝒪_{X ×_S S'}` is an isomorphism for every
  base change `g : S' ⟶ S`. -/
  structureSheaf_afterBaseChange :
    ∀ {S' : Scheme.{u}} (g : S' ⟶ S),
      IsIso (commRingSheafPushforwardMap (pullback.snd f g).toShHom)
  /-- Every residue-field fibre has genus at least two and has neither a
  rational tail nor a rational bridge. -/
  fibres_stable : ∀ s : S, IsStableFibre (fibreOverField f s)

namespace IsStableFamily

/-- Every residue-field fibre of a stable morphism is a stable fibre. -/
instance instIsStableFibre_fibreOverField {X S : Scheme.{u}} (f : X ⟶ S)
    [h : IsStableFamily f] (s : S) : IsStableFibre (fibreOverField f s) :=
  h.fibres_stable s

/-- A stable family of schemes is at-worst-nodal of relative dimension
one. -/
instance instAtWorstNodal {X S : Scheme.{u}} (f : X ⟶ S) [h : IsStableFamily f] :
    AtWorstNodal f :=
  h.toAtWorstNodal

/-- A stable family of schemes is semistable. -/
instance instSemistable {X S : Scheme.{u}} (f : X ⟶ S) [IsStableFamily f] :
    Semistable f :=
  { toAtWorstNodal := inferInstance
    structureSheaf_afterBaseChange := IsStableFamily.structureSheaf_afterBaseChange (f := f)
    fibres_semistable := fun _ => inferInstance }

/-- A stable family is at-worst-nodal, the unit `𝒪_S ⟶ f_* 𝒪_X` remains an
isomorphism after every base change, and every residue-field fibre is a stable
fibre. -/
theorem spec {X S : Scheme.{u}} (f : X ⟶ S) [IsStableFamily f] :
    AtWorstNodal f ∧
      (∀ {S' : Scheme.{u}} (g : S' ⟶ S),
        IsIso (commRingSheafPushforwardMap (pullback.snd f g).toShHom)) ∧
      ∀ s : S, IsStableFibre (fibreOverField f s) :=
  ⟨inferInstance, structureSheaf_afterBaseChange (f := f), fibres_stable (f := f)⟩

/-- Every residue-field fibre of a stable family has genus at least two. -/
theorem fiber_genus_ge_two {X S : Scheme.{u}} (f : X ⟶ S) [IsStableFamily f] (s : S) :
    2 ≤ cohomologyFinrank (fibreOverField f s).hom
      (unit (fibreOverField f s).left.ringCatSheaf :
        (fibreOverField f s).left.Modules) 1 :=
  IsStableFibre.genus_ge_two (X := fibreOverField f s)

/-- No residue-field fibre of a stable family has a rational tail. -/
theorem no_rational_tail {X S : Scheme.{u}} (f : X ⟶ S) [IsStableFamily f] (s : S) :
    ¬ Nonempty (RationalTail (fibreOverField f s)) :=
  IsStableFibre.no_rational_tail (X := fibreOverField f s)

/-- No residue-field fibre of a stable family has a rational bridge. -/
theorem no_rational_bridge {X S : Scheme.{u}} (f : X ⟶ S) [IsStableFamily f] (s : S) :
    ¬ Nonempty (RationalBridge (fibreOverField f s)) :=
  IsStableFibre.no_rational_bridge (X := fibreOverField f s)

/-- A projective smooth geometrically irreducible curve of genus at least two
is a stable family over its ground field. -/
theorem ofSmoothGenusGeTwo {k : Type u} [Field k] (X : SchemeOverField k)
    [Curve X] [Projective X.hom] [Smooth X.hom] [GeometricallyIrreducible X.hom]
    (hgenus : 2 ≤ Curve.genus X) : IsStableFamily X.hom :=
  sorry

/-- A proper stable family has geometrically connected fibres. -/
instance instGeometricallyConnected {X S : Scheme.{u}} (f : X ⟶ S)
    [IsProper f] [IsStableFamily f] : GeometricallyConnected f :=
  sorry

/-- A residue-field fibre of genus less than two obstructs stability of a morphism. -/
theorem not_of_fiber_genus_lt_two {X S : Scheme.{u}} (f : X ⟶ S) {s : S}
    (h : cohomologyFinrank (fibreOverField f s).hom
        (unit (fibreOverField f s).left.ringCatSheaf :
          (fibreOverField f s).left.Modules) 1 < 2) :
    ¬ IsStableFamily f :=
  fun _ => (not_lt_of_ge (fiber_genus_ge_two f s)) h

end IsStableFamily

/-- For a proper scheme over a field, stability of the structure morphism is
nodality, a universally invertible structure-sheaf unit, genus at least two,
and the absence of rational tails and rational bridges. -/
theorem stable_schemeOverField_iff {k : Type u} [Field k]
    (X : SchemeOverField k) [IsProper X.hom] :
    IsStableFamily X.hom ↔
      AtWorstNodal X.hom ∧
        (∀ {S' : Scheme.{u}} (g : S' ⟶ Spec (CommRingCat.of k)),
          IsIso (commRingSheafPushforwardMap (pullback.snd X.hom g).toShHom)) ∧
        IsStableFibre X :=
  sorry

end AlgebraicGeometry
