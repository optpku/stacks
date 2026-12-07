module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.Pairing
public import ReasLib.AlgebraicGeometry.Scheme.K0.PerfectComparison
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Noetherian
public import ReasLib.CategoryTheory.Monoidal.Closed.Duality.Linear
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.MonoidalLinear
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Duality

@[expose] public section

open AlgebraicGeometry CategoryTheory
open MonoidalClosed.Dual.Pairing
open Scheme.Hom
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex

/- The derived tensor product used below is the canonical K-flat tensor on
  `D(𝒪_X)`.  The closed structure remains an explicit choice, but it is now
  necessarily a closed structure for this fixed tensor owner. -/
local instance perfectPairingCanonicalMonoidal {X : Scheme.{u}}
    [hX₀ : RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends X.toRingedSpace]
    [hX₁ : RingedSpace.ModuleDerived.KFlat.TensorDescends X.toRingedSpace]
    [hX₂ : RingedSpace.ModuleDerived.KFlat.IsLocalization X.toRingedSpace] :
    MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace) :=
  RingedSpace.ModuleDerived.monoidalCategory X.toRingedSpace

local instance perfectPairingCanonicalSymmetric {X : Scheme.{u}}
    [hX₀ : RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends X.toRingedSpace]
    [hX₁ : RingedSpace.ModuleDerived.KFlat.TensorDescends X.toRingedSpace]
    [hX₂ : RingedSpace.ModuleDerived.KFlat.IsLocalization X.toRingedSpace] :
    SymmetricCategory (RingedSpace.ModuleDerived X.toRingedSpace) :=
  RingedSpace.ModuleDerived.symmetricCategory X.toRingedSpace

/-- The canonical comparison from the degree-zero tensor-dual presentation of
`Hⁱ(X, ω_X ⊗ᴸ Eᵛ)` to `Extⁱ(E, ω_X)`. -/
noncomputable def perfectTensorExtComparison
    {k : Type u} [Field k] {X : Scheme.{u}}
    [hX₀ : RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends X.toRingedSpace]
    [hX₁ : RingedSpace.ModuleDerived.KFlat.TensorDescends X.toRingedSpace]
    [hX₂ : RingedSpace.ModuleDerived.KFlat.IsLocalization X.toRingedSpace]
    [HX : @MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace) _
      (@RingedSpace.ModuleDerived.monoidalCategory X.toRingedSpace hX₀ hX₁ hX₂)]
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (E : @RingedSpace.ModuleDerived.Perfect X.toRingedSpace) (i : ℤ) :
    DerivedExt.value f (𝟙_ (RingedSpace.ModuleDerived X.toRingedSpace))
      ((properDualizingComplex f).obj⟦i⟧ ⊗ MonoidalClosed.dual E.obj) 0 →ₗ[k]
        DerivedExt.value f
          ((@coherentBoundedToDerivedQCoh X
            (LocallyOfFiniteType.isLocallyNoetherian f)).obj
              ((@Scheme.K0.perfectToBoundedCoherent X
                (FiniteType.isNoetherian f)).obj E)).obj
          (properDualizingComplex f).obj i := by
  letI := RingedSpace.ModuleDerived.scalarLinear X.toRingedSpace (globalSectionsMap f)
  letI := RingedSpace.ModuleDerived.monoidalLinearFor X.toRingedSpace (globalSectionsMap f)
  exact (MonoidalClosed.Dual.homComparisonLinearMap k E.obj
    ((properDualizingComplex f).obj⟦i⟧)).comp
      (ShiftedHom.zeroLinearEquiv k _ _).toLinearMap

/-- The tensor-dual comparison is bijective because a perfect complex is right-dualizable. -/
theorem perfectTensorExtComparison_bijective
    {k : Type u} [Field k] {X : Scheme.{u}}
    [hX₀ : RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends X.toRingedSpace]
    [hX₁ : RingedSpace.ModuleDerived.KFlat.TensorDescends X.toRingedSpace]
    [hX₂ : RingedSpace.ModuleDerived.KFlat.IsLocalization X.toRingedSpace]
    [HX : @MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace) _
      (@RingedSpace.ModuleDerived.monoidalCategory X.toRingedSpace hX₀ hX₁ hX₂)]
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (E : @RingedSpace.ModuleDerived.Perfect X.toRingedSpace) (i : ℤ) :
    Function.Bijective (perfectTensorExtComparison f E i) := sorry

/-- Composing the tensor-to-`Ext` comparison with a class from `E` is cup product followed
by the dual evaluation map, in the pointwise form of
`MonoidalClosed.Dual.Pairing.commSq_apply`. -/
theorem perfectTensorExtComparison_comp
    {k : Type u} [Field k] {X : Scheme.{u}}
    [hX₀ : RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends X.toRingedSpace]
    [hX₁ : RingedSpace.ModuleDerived.KFlat.TensorDescends X.toRingedSpace]
    [hX₂ : RingedSpace.ModuleDerived.KFlat.IsLocalization X.toRingedSpace]
    [HX : @MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace) _
      (@RingedSpace.ModuleDerived.monoidalCategory X.toRingedSpace hX₀ hX₁ hX₂)]
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (E : @RingedSpace.ModuleDerived.Perfect X.toRingedSpace) (i : ℤ)
    (ξ : DerivedExt.value f (𝟙_ (RingedSpace.ModuleDerived X.toRingedSpace))
      ((properDualizingComplex f).obj⟦i⟧ ⊗ MonoidalClosed.dual E.obj) 0)
    (η : 𝟙_ (RingedSpace.ModuleDerived X.toRingedSpace) ⟶ E.obj) :
    η ≫ perfectTensorExtComparison f E i ξ =
      right ((properDualizingComplex f).obj⟦i⟧) E.obj
        (top ((properDualizingComplex f).obj⟦i⟧) E.obj
          ((ShiftedHom.homEquiv (0 : ℤ) rfl).symm ξ, η)) := by
  exact (commSq_apply ((properDualizingComplex f).obj⟦i⟧) E.obj
    ((ShiftedHom.homEquiv (0 : ℤ) rfl).symm ξ) η).symm

/-- The tensor-dual trace pairing, obtained by transporting `pairingWith` along
the canonical tensor-to-`Ext` comparison in its first argument. -/
noncomputable def perfectPairingWith
    {k : Type u} [Field k] {X : Scheme.{u}}
    [hX₀ : RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends X.toRingedSpace]
    [hX₁ : RingedSpace.ModuleDerived.KFlat.TensorDescends X.toRingedSpace]
    [hX₂ : RingedSpace.ModuleDerived.KFlat.IsLocalization X.toRingedSpace]
    [HX : @MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace) _
      (@RingedSpace.ModuleDerived.monoidalCategory X.toRingedSpace hX₀ hX₁ hX₂)]
    (e : fieldObject k ≅ ModuleCat.of k k)
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (E : @RingedSpace.ModuleDerived.Perfect X.toRingedSpace) (i : ℤ) :=
  let K :=
    (@coherentBoundedToDerivedQCoh X
      (LocallyOfFiniteType.isLocallyNoetherian f)).obj
        ((@Scheme.K0.perfectToBoundedCoherent X
          (FiniteType.isNoetherian f)).obj E)
  (pairingWith e f i K).compl₁₂
    (perfectTensorExtComparison f E i) LinearMap.id

/-- For a perfect complex, the trace pairing on
`Hⁱ(X, ω_X ⊗ᴸ Eᵛ) × H⁻ⁱ(X, E)` is perfect in every degree. -/
instance pairingWith_isPerfPair_of_perfect
    {k : Type u} [Field k] {X : Scheme.{u}}
    [hX₀ : RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends X.toRingedSpace]
    [hX₁ : RingedSpace.ModuleDerived.KFlat.TensorDescends X.toRingedSpace]
    [hX₂ : RingedSpace.ModuleDerived.KFlat.IsLocalization X.toRingedSpace]
    [HX : @MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace) _
      (@RingedSpace.ModuleDerived.monoidalCategory X.toRingedSpace hX₀ hX₁ hX₂)]
    (e : fieldObject k ≅ ModuleCat.of k k)
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (E : @RingedSpace.ModuleDerived.Perfect X.toRingedSpace) (i : ℤ) :
    LinearMap.IsPerfPair (perfectPairingWith e f E i) := sorry

/-- Evaluating the transported pairing gives the trace of the cup product followed by
the dual evaluation map; `MonoidalClosed.Dual.Pairing.commSq_apply` identifies this with
the displayed `homComparison`, and `pairingWith_trace` supplies the trace formula. -/
theorem perfectPairingWith_apply
    {k : Type u} [Field k] {X : Scheme.{u}}
    [hX₀ : RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends X.toRingedSpace]
    [hX₁ : RingedSpace.ModuleDerived.KFlat.TensorDescends X.toRingedSpace]
    [hX₂ : RingedSpace.ModuleDerived.KFlat.IsLocalization X.toRingedSpace]
    [HX : @MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace) _
      (@RingedSpace.ModuleDerived.monoidalCategory X.toRingedSpace hX₀ hX₁ hX₂)]
    (e : fieldObject k ≅ ModuleCat.of k k)
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (E : @RingedSpace.ModuleDerived.Perfect X.toRingedSpace) (i : ℤ)
    (ξ : DerivedExt.value f (𝟙_ (RingedSpace.ModuleDerived X.toRingedSpace))
      ((properDualizingComplex f).obj⟦i⟧ ⊗ MonoidalClosed.dual E.obj) 0)
    (η : cohomologyOverField f
      ((@coherentBoundedToDerivedQCoh X
        (LocallyOfFiniteType.isLocallyNoetherian f)).obj
          ((@Scheme.K0.perfectToBoundedCoherent X
            (FiniteType.isNoetherian f)).obj E)) (-i)) :
    perfectPairingWith e f E i ξ η =
      traceWith e f
        (cohomologyOverFieldMap f
          (ShiftedHom.sourceShiftEquiv
            ((@coherentBoundedToDerivedQCoh X
              (LocallyOfFiniteType.isLocallyNoetherian f)).obj
                ((@Scheme.K0.perfectToBoundedCoherent X
                  (FiniteType.isNoetherian f)).obj E))
            (properDualizingComplex f) i
            (ambientExtLift f i
              ((@coherentBoundedToDerivedQCoh X
                (LocallyOfFiniteType.isLocallyNoetherian f)).obj
                  ((@Scheme.K0.perfectToBoundedCoherent X
                    (FiniteType.isNoetherian f)).obj E))
              (perfectTensorExtComparison f E i ξ))) 0
          ((cohomologyNegShiftIso f i
            ((@coherentBoundedToDerivedQCoh X
              (LocallyOfFiniteType.isLocallyNoetherian f)).obj
                ((@Scheme.K0.perfectToBoundedCoherent X
                  (FiniteType.isNoetherian f)).obj E))).inv η)) := sorry

end AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex
