module

public import ReasLib.CategoryTheory.DerivedCategory.ModulesOnCategory.QuasiCoherent.SmallSources
public import ReasLib.CategoryTheory.DerivedCategory.SmallHom.Grothendieck
import Mathlib.Tactic.CrossRefAttribute

/-!
# Brown representability for quasi-coherent derived modules on a chaotic site

This file specializes the universe-sensitive Brown API to the canonical category
`Chaotic.QC 𝒪`.  The structural closure facts remain in `ChaoticClosure`; this leaf owns
representability and right-adjoint consequences.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite
open ComplexShape
open SheafOfModules.RingedSite

universe u v w uD vD

namespace CategoryTheory.ModulesOnCategory.Chaotic

variable {C : Type u} [Category.{v} C]
variable (𝒪 : Sheaf (⊥ : GrothendieckTopology C)
  CommRingCat.{max (max u v) w})
variable [((⊥ : GrothendieckTopology C)).HasSheafCompose
  (forget₂ CommRingCat.{max (max u v) w} RingCat.{max (max u v) w})]

/-- The ambient unbounded derived category of module sheaves on the chaotic ringed site. -/
@[stacks 0GZ0 "ambient derived category"]
abbrev AmbientDerived :=
  RingedSiteDerived.{u, v, max (max u v) w, max (max u v) w}
    (⊥ : GrothendieckTopology C) 𝒪

/-- The canonical fully faithful inclusion of quasi-coherent objects into the ambient derived
category. -/
@[stacks 0GZ0 "(1), canonical inclusion"]
abbrev inclusion : QC 𝒪 ⥤ AmbientDerived 𝒪 :=
  ObjectProperty.ι (isQuasiCoherent 𝒪)

/-- The standard derived category of module sheaves on the chaotic site is locally small in the
coefficient universe.  We compute its morphisms through the homotopy localization and use the
Grothendieck K-injective replacement theorem. -/
instance ambientDerived_locallySmall :
    LocallySmall.{max (max u v) w} (AmbientDerived 𝒪) := by
  let A := SheafOfModules.{max (max u v) w}
    (ringSheaf (⊥ : GrothendieckTopology C) 𝒪)
  letI : IsGrothendieckAbelian.{max (max u v) w} A := inferInstance
  constructor
  intro K L
  let K₀ := (DerivedCategory.Q (C := A)).objPreimage K
  let L₀ := (DerivedCategory.Q (C := A)).objPreimage L
  let K' : HomotopyCategory A (up ℤ) :=
    (HomotopyCategory.quotient A (up ℤ)).obj K₀
  let L' : HomotopyCategory A (up ℤ) :=
    (HomotopyCategory.quotient A (up ℤ)).obj L₀
  letI : Localization.HasSmallLocalizedHom.{max (max u v) w}
      (HomotopyCategory.quasiIso A (up ℤ)) K' L' :=
    DerivedCategory.HomotopyLocalizedHom.of_grothendieck K' L'
  let eK := (DerivedCategory.quotientCompQhIso _).app K₀ ≪≫
    (DerivedCategory.Q (C := A)).objObjPreimageIso K
  let eL := (DerivedCategory.quotientCompQhIso _).app L₀ ≪≫
    (DerivedCategory.Q (C := A)).objObjPreimageIso L
  have hs : Small.{max (max u v) w}
      ((DerivedCategory.Qh (C := A)).obj K' ⟶
      (DerivedCategory.Qh (C := A)).obj L') :=
    Localization.small_of_hasSmallLocalizedHom
      (HomotopyCategory.quasiIso A (up ℤ)) (DerivedCategory.Qh (C := A)) K' L'
  letI : Small.{max (max u v) w}
      ((DerivedCategory.Qh (C := A)).obj K' ⟶
      (DerivedCategory.Qh (C := A)).obj L') := hs
  let map : (K ⟶ L) →
      ((DerivedCategory.Qh (C := A)).obj K' ⟶
      (DerivedCategory.Qh (C := A)).obj L') :=
    fun f ↦ eK.hom ≫ f ≫ eL.inv
  exact small_of_injective (f := map) (by
    intro f g h
    apply (cancel_mono eL.inv).mp
    apply (cancel_epi eK.hom).mp
    change (eK.hom ≫ f ≫ eL.inv) = (eK.hom ≫ g ≫ eL.inv) at h
    simpa only [Category.assoc] using h)

/-- The quasi-coherent full subcategory inherits the same coefficient-universe local smallness. -/
instance qc_locallySmall : LocallySmall.{max (max u v) w} (QC 𝒪) :=
  locallySmall_of_faithful (inclusion 𝒪)

/-- Morphisms from every prescribed Brown generator shift into an ambient object are small. -/
theorem inclusion_shift_hom_small (E : smallBrownSet 𝒪) (n : ℤ) (Y : AmbientDerived 𝒪) :
    Small.{max (max u v) w} ((inclusion 𝒪).obj (E.1⟦n⟧) ⟶ Y) := by
  infer_instance

/-- Coefficient-universe form of Proposition 21.43.9 (0GZ0) (2): a contravariant
homological functor on `QC 𝒪` preserving the available coproducts as products is representable
when its values on all integer shifts of the canonical bounded sources are small in that
universe. Source local smallness bounds the kernel indices and the representable
reconstruction used in the Brown argument. -/
@[stacks 0GZ0 "(2)"]
theorem existsRepresentation
    (H : (QC 𝒪)ᵒᵖ ⥤
      AddCommGrpCat.{max (max (u + 1) (v + 1)) (w + 1)})
    [H.rightOp.IsHomological]
    [∀ J : Type (max (max u v) w), PreservesLimitsOfShape (Discrete J) H]
    [LocallySmall.{max (max u v) w} (QC 𝒪)]
    (hsmall : ∀ (E : smallBrownSet 𝒪) (n : ℤ),
      Small.{max (max u v) w} (H.obj (op (E.1⟦n⟧)))) :
    ∃ K : QC 𝒪, Nonempty (preadditiveYoneda.obj K ≅ H) :=
  BrownRepresentability.SmallSet.existsRepresentation H inferInstance
    (smallBrownSet 𝒪) (smallBrownSet_isSet 𝒪) hsmall

section RightAdjoint

variable {D : Type uD} [Category.{vD} D]
  [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [_root_.CategoryTheory.IsTriangulated D]

/-- Coefficient-universe form of Proposition 21.43.9 (0GZ0) (3): an exact functor out of
`QC 𝒪` preserving the available coproducts has an exact right adjoint when morphisms from
the images of all integer shifts of the canonical bounded sources to each target are small
in that universe. Source local smallness supplies the Brown kernel and reconstruction bounds;
no coefficient-universe bound on all target Hom types is required. -/
@[stacks 0GZ0 "(3)"]
theorem hasExactRightAdjoint
    (F : QC 𝒪 ⥤ D)
    [LocallySmall.{max (max (u + 1) (v + 1)) (w + 1)} D]
    [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type (max (max u v) w),
      PreservesColimitsOfShape (Discrete J) F]
    [LocallySmall.{max (max u v) w} (QC 𝒪)]
    (hsmall : ∀ (E : smallBrownSet 𝒪) (n : ℤ) (Y : D),
      Small.{max (max u v) w} (F.obj (E.1⟦n⟧) ⟶ Y)) :
    ∃ (G : D ⥤ QC 𝒪) (adj : F ⊣ G),
      G.IsTriangulatedWith (adj.rightAdjointCommShift ℤ) :=
  Functor.Brown.SmallSet.hasTriangulatedRightAdjoint F
    (smallBrownSet 𝒪) (smallBrownSet_isSet 𝒪) hsmall

end RightAdjoint

/-- The canonical inclusion of `QC 𝒪` is a left adjoint.  Mathlib's chosen
`(inclusion 𝒪).rightAdjoint` is therefore available to downstream files. -/
@[stacks 0GZ0 "(4), right-adjoint existence"]
instance inclusionIsLeftAdjoint : (inclusion 𝒪).IsLeftAdjoint := sorry

/-- Proposition 21.43.9 (0GZ0) (4): the chosen right adjoint of the canonical inclusion is
triangulated for the shift comparison induced by its adjunction. -/
@[stacks 0GZ0 "(4), exact right adjoint"]
theorem inclusionRightAdjoint_isTriangulated :
    (inclusion 𝒪).rightAdjoint.IsTriangulatedWith
      ((Adjunction.ofIsLeftAdjoint (inclusion 𝒪)).rightAdjointCommShift ℤ) := sorry

end CategoryTheory.ModulesOnCategory.Chaotic
