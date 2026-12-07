module

public import ReasLib.AlgebraicGeometry.Scheme.RationalFunction

/-!
# Rational functions at generic points

This file gives the comparison maps from the rational-function ring of a scheme with finitely
many irreducible components to the stalks and residue fields at its component generic points.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-- The comparison from the rational-function ring of a scheme with finitely many irreducible
components to the product of the stalks at its component generic points. -/
def rationalFunctionRingToPiStalk (X : Scheme.{u})
    [Finite (irreducibleComponents X)] :
    X.rationalFunctionRing →+* ∀ η : genericPoints X, X.presheaf.stalk η.1 := by
  classical
  let point_mem : ∀ (U : RationalFunction.DenseOpenIndex X) (η : genericPoints X),
      (η.1 : X) ∈ U.1 := by
    intro U η
    let Z : irreducibleComponents X := genericPoints.component η
    let V : Set X := (⋃₀ (irreducibleComponents X \ {(Z : Set X)}))ᶜ
    have hV_open : IsOpen V := by
      dsimp [V]
      rw [Set.sUnion_eq_biUnion, isOpen_compl_iff]
      exact (Set.toFinite (irreducibleComponents X)).sdiff.isClosed_biUnion
        fun W hW ↦ isClosed_of_mem_irreducibleComponents W hW.1
    have hV_closure : closure V = (Z : Set X) :=
      closure_sUnion_irreducibleComponents_sdiff_singleton
        (Set.toFinite (irreducibleComponents X)) Z.1 Z.2
    have hV_nonempty : V.Nonempty := by
      apply Set.Nonempty.of_closure
      rw [hV_closure]
      exact Z.2.1.nonempty
    obtain ⟨x, hxV, hxU⟩ := U.2.inter_open_nonempty V hV_open hV_nonempty
    apply (genericPoints.isGenericPoint η).mem_open_set_iff U.1.isOpen |>.2
    exact ⟨x, hV_closure ▸ subset_closure hxV, hxU⟩
  refine Ring.DirectLimit.lift
    (fun U : RationalFunction.DenseOpenIndex X ↦ RationalFunction.sections X U)
    (fun U V hUV ↦
      (RationalFunction.restriction X U V hUV :
        RationalFunction.sections X U → RationalFunction.sections X V))
    (∀ η : genericPoints X, X.presheaf.stalk η.1)
    (fun U ↦ RingHom.pi fun η ↦
      (X.presheaf.germ U.1 η.1 (point_mem U η)).hom) ?_
  intro U V hUV s
  ext η
  exact X.presheaf.germ_res_apply (homOfLE hUV) η.1 (point_mem V η) s

/-- A section representing a rational function maps to its germ at every component generic
point. -/
@[simp]
theorem rationalFunctionRingToPiStalk_stage_apply (X : Scheme.{u})
    [Finite (irreducibleComponents X)] (U : RationalFunction.DenseOpenIndex X)
    (s : RationalFunction.sections X U) (η : genericPoints X) (hη : (η.1 : X) ∈ U.1) :
    X.rationalFunctionRingToPiStalk (RationalFunction.stage X U s) η =
      X.presheaf.germ U.1 η.1 hη s := by
  simp [rationalFunctionRingToPiStalk, RationalFunction.stage]

/-- For a scheme with finitely many irreducible components, the comparison from its
rational-function ring to the product of the component-generic stalks is bijective. -/
theorem rationalFunctionRingToPiStalk_bijective (X : Scheme.{u})
    [Finite (irreducibleComponents X)] :
    Function.Bijective
      (X.rationalFunctionRingToPiStalk :
        X.rationalFunctionRing → ∀ η : genericPoints X, X.presheaf.stalk η.1) := sorry

/-- The comparison from the rational-function ring to the product of the residue fields at
component generic points. -/
def rationalFunctionRingToPiResidueField (X : Scheme.{u})
    [Finite (irreducibleComponents X)] :
    X.rationalFunctionRing →+* ∀ η : genericPoints X, X.residueField η.1 :=
  RingHom.pi fun η ↦
    (X.residue η.1).hom.comp
      ((Pi.evalRingHom (fun η : genericPoints X ↦ X.presheaf.stalk η.1) η).comp
        X.rationalFunctionRingToPiStalk)

/-- The residue-field comparison is obtained by applying the residue map to each
component-generic stalk value. -/
@[simp]
theorem rationalFunctionRingToPiResidueField_apply (X : Scheme.{u})
    [Finite (irreducibleComponents X)] (f : X.rationalFunctionRing)
    (η : genericPoints X) :
    X.rationalFunctionRingToPiResidueField f η =
      X.residue η.1 (X.rationalFunctionRingToPiStalk f η) := rfl

/-- On a reduced scheme, generic residue values detect rational functions.
If a representative vanishes at all generic points, its basic open is empty,
since the generic points are dense. Reducedness then makes the section zero. -/
theorem rationalFunctionRingToPiResidueField_injective (X : Scheme.{u})
    [Finite (irreducibleComponents X)] [IsReduced X] :
    Function.Injective X.rationalFunctionRingToPiResidueField := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  obtain ⟨U, s, rfl⟩ := RationalFunction.exists_rep X f
  have hEmpty : ¬ (X.basicOpen s : Set X).Nonempty := by
    intro hne
    have hdense : Dense (genericPoints X) := by
      rw [dense_iff_closure_eq, genericPoints.closure]
    obtain ⟨η, hηO, hη⟩ :=
      hdense.inter_open_nonempty _ (X.basicOpen s).isOpen hne
    have hηU : η ∈ U.val := X.basicOpen_le s hηO
    have hzero : X.residue η (X.presheaf.germ U.val η hηU s) = 0 := by
      have h := congrFun hf ⟨η, hη⟩
      rw [rationalFunctionRingToPiResidueField_apply,
        rationalFunctionRingToPiStalk_stage_apply X U s ⟨η, hη⟩ hηU] at h
      exact h
    have hu := (X.mem_basicOpen s η hηU).mp hηO
    exact (hu.map (X.residue η).hom).ne_zero hzero
  have hs : s = 0 := by
    apply (AlgebraicGeometry.basicOpen_eq_bot_iff s).mp
    apply SetLike.coe_injective
    exact Set.not_nonempty_iff_eq_empty.mp hEmpty
  rw [hs, map_zero]

/-- For a reduced scheme with finitely many irreducible components, the comparison from its
rational-function ring to the product of the component-generic residue fields is bijective. -/
theorem rationalFunctionRingToPiResidueField_bijective (X : Scheme.{u})
    [Finite (irreducibleComponents X)] [IsReduced X] :
    Function.Bijective
      (X.rationalFunctionRingToPiResidueField :
        X.rationalFunctionRing → ∀ η : genericPoints X, X.residueField η.1) := sorry

/-- The comparison from the rational-function ring of an integral scheme to the residue field
at its generic point. -/
def rationalFunctionRingToResidueField_genericPoint (X : Scheme.{u}) [IsIntegral X] :
    X.rationalFunctionRing →+* X.residueField (genericPoint X) :=
  (X.residue (genericPoint X)).hom.comp
    X.rationalFunctionRing_equiv_functionField.toRingHom

/-- The generic-point residue-field comparison is the residue map applied after the canonical
rational-function/function-field equivalence. -/
@[simp]
theorem rationalFunctionRingToResidueField_genericPoint_apply (X : Scheme.{u}) [IsIntegral X]
    (f : X.rationalFunctionRing) :
    X.rationalFunctionRingToResidueField_genericPoint f =
      X.residue (genericPoint X) (X.rationalFunctionRing_equiv_functionField f) := rfl

/-- For an integral scheme, the comparison from its rational-function ring to the residue field
at the generic point is bijective. -/
theorem rationalFunctionRingToResidueField_genericPoint_bijective (X : Scheme.{u})
    [IsIntegral X] :
    Function.Bijective
      (X.rationalFunctionRingToResidueField_genericPoint :
        X.rationalFunctionRing → X.residueField (genericPoint X)) := sorry

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.RationalFunction

open Opposite

set_option backward.isDefEq.respectTransparency false in
/-- Pull back dense-open representatives along an open scheme map. The transition
equations are the naturality equations of the actual map of structure sheaves. -/
def pullbackOfIsOpenMap {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : IsOpenMap f) :
    RationalFunction Y →+* RationalFunction X :=
  Ring.DirectLimit.lift
    (fun U : DenseOpenIndex Y ↦ sections Y U)
    (fun U V h ↦ (restriction Y U V h : sections Y U → sections Y V))
    (RationalFunction X)
    (fun U ↦ (stage X ⟨f ⁻¹ᵁ U.1, U.2.preimage hf⟩).comp (f.app U.1).hom)
    (by
      intro U V h s
      have hn : f.app V.1 (Y.presheaf.map (homOfLE h).op s) =
          X.presheaf.map ((Opens.map f.base).map (homOfLE h)).op (f.app U.1 s) :=
        RingHom.congr_fun (congrArg CommRingCat.Hom.hom
          (f.naturality (homOfLE h).op)) s
      change stage X ⟨f ⁻¹ᵁ V.1, V.2.preimage hf⟩
        (f.app V.1 (Y.presheaf.map (homOfLE h).op s)) = _
      refine (congrArg (stage X ⟨f ⁻¹ᵁ V.1, V.2.preimage hf⟩) hn).trans ?_
      exact Ring.DirectLimit.of_f
        (ι := DenseOpenIndex X)
        (G := fun W : DenseOpenIndex X ↦ sections X W)
        (f := fun (U V : DenseOpenIndex X) h ↦
          (restriction X U V h : sections X U → sections X V))
        (i := ⟨f ⁻¹ᵁ U.1, U.2.preimage hf⟩)
        (j := ⟨f ⁻¹ᵁ V.1, V.2.preimage hf⟩)
        (show f ⁻¹ᵁ V.1 ≤ f ⁻¹ᵁ U.1 from ((Opens.map f.base).map (homOfLE h)).le) _)


set_option backward.isDefEq.respectTransparency false in
/-- Pullback computes on each supplied dense-open representative. -/
theorem pullbackOfIsOpenMap_stage {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : IsOpenMap f) (U : DenseOpenIndex Y) (s : sections Y U) :
    pullbackOfIsOpenMap f hf (stage Y U s) =
      stage X ⟨f ⁻¹ᵁ U.1, U.2.preimage hf⟩ (f.app U.1 s) := by
  simp [pullbackOfIsOpenMap, stage]

/-- In particular the map on global sections is the original `appTop`. -/
theorem pullbackOfIsOpenMap_stage_top {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : IsOpenMap f) (s : Γ(Y, ⊤)) :
    pullbackOfIsOpenMap f hf (stage Y ⟨⊤, dense_univ⟩ s) =
      stage X ⟨⊤, dense_univ⟩ (f.appTop s) := by
  exact pullbackOfIsOpenMap_stage f hf ⟨⊤, dense_univ⟩ s

end AlgebraicGeometry.Scheme.RationalFunction
