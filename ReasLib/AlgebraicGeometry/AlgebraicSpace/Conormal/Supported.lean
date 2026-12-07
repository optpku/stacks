module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Functorial
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.ClosedImmersion
public import ReasLib.LinearAlgebra.TensorProduct.Annihilated
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Immersion

/-!
# Supported conormal quotient comparisons

For a closed immersion, the ideal annihilates its conormal quotient. The module
adjunction unit and the coborder comparison are therefore sectionwise bijective.
The inverse coborder comparison is induced by the reverse geometric square.
The supported-unit inverse uses the sheafified quotient-tensor action after the
canonical geometric comparison with that tensor sheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Deformation

variable {S : Scheme.{u}}


/-- The square comparing the coborder factorization with the original closed immersion. -/
theorem coborderSquare {X X' : AlgebraicSpace S} (i : X ⟶ X') [IsClosedImmersion i] :
    CommSq (𝟙 X) (IsImmersion.liftCoborder i) i (IsImmersion.coborderRange i).ι := sorry

/-- The actual pullback comparison from the ambient ideal quotient to its coborder conormal. -/
def pullbackQuotientToConormal {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsClosedImmersion i] :
    (Modules.pullback i).obj
        (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i)) ⟶
      Hom.conormalSheaf i :=
  (eqToIso (congrArg Modules.pullback (IsImmersion.liftCoborder_comp i).symm)).hom.app
      (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i)) ≫
    (Modules.pullbackCompIso (IsImmersion.liftCoborder i) (IsImmersion.coborderRange i).ι).inv.app
      (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i)) ≫
    (Modules.pullback (IsImmersion.liftCoborder i)).map
      (Hom.Conormal.idealQuotientMap (coborderSquare i))

/-- The coborder comparison is bijective on every actual section module. -/
theorem pullbackQuotientToConormal_section_bijective {X X' : AlgebraicSpace S}
    (i : X ⟶ X') [IsClosedImmersion i] (U : (smallEtaleSite X)ᵒᵖ) :
    Function.Bijective ((pullbackQuotientToConormal i).val.app U) := sorry

/-- A closed immersion has empty image boundary, so the identity of the ambient
space lands in its coborder open. -/
theorem range_id_subset_coborder_of_closed {X X' : AlgebraicSpace S}
    (i : X ⟶ X') [IsClosedImmersion i] :
    Set.range (Points.map (𝟙 X')) ⊆
      _root_.coborder (Set.range (Points.map i)) := by
  simp only [_root_.coborder, (IsClosedImmersion.isClosed_range_points i).closure_eq,
    Set.diff_self, Set.compl_empty]
  exact Set.subset_univ _

/-- The inverse coborder inclusion retains each ambient section in the open subtype. -/
def closedCoborderRetraction {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsClosedImmersion i] : X' ⟶ (IsImmersion.coborderRange i).X :=
  OpenSubspace.Construction.lift (𝟙 X') (range_id_subset_coborder_of_closed i)

/-- The reverse coborder square for a closed immersion. -/
theorem closedCoborderRetraction_square {X X' : AlgebraicSpace S}
    (i : X ⟶ X') [IsClosedImmersion i] :
    CommSq (𝟙 X) i (IsImmersion.liftCoborder i) (closedCoborderRetraction i) := ⟨by rfl⟩

/-- The inverse coborder comparison is induced by the reverse square on actual ideal
quotients. It uses the concrete open-subtype lift, without choosing inverse sections. -/
def pullbackQuotientToConormalInv {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsClosedImmersion i] :
    Hom.conormalSheaf i ⟶
      (Modules.pullback i).obj
        (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i)) :=
  (eqToIso (congrArg Modules.pullback
      (show IsImmersion.liftCoborder i = i ≫ closedCoborderRetraction i from
        (Category.id_comp _).symm.trans (closedCoborderRetraction_square i).w))).hom.app
      (Modules.quotientByIdeal (Hom.idealSheafSubobject (IsImmersion.liftCoborder i))
        (Hom.idealSheaf (IsImmersion.liftCoborder i))) ≫
    (Modules.pullbackCompIso i (closedCoborderRetraction i)).inv.app
      (Modules.quotientByIdeal (Hom.idealSheafSubobject (IsImmersion.liftCoborder i))
        (Hom.idealSheaf (IsImmersion.liftCoborder i))) ≫
    (Modules.pullback i).map
      (Hom.Conormal.idealQuotientMap (closedCoborderRetraction_square i))

/-- The inverse recovers the section sent through the coborder comparison. -/
@[simp]
theorem pullbackQuotientToConormalInv_apply_map {X X' : AlgebraicSpace S}
    (i : X ⟶ X') [IsClosedImmersion i] (U : (smallEtaleSite X)ᵒᵖ)
    (x : ((Modules.pullback i).obj
      (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i))).val.obj U) :
    (pullbackQuotientToConormalInv i).val.app U
        ((pullbackQuotientToConormal i).val.app U x) = x :=
  sorry

/-- The forward coborder comparison sends the reconstructed section back to its input. -/
@[simp]
theorem pullbackQuotientToConormal_apply_inv {X X' : AlgebraicSpace S}
    (i : X ⟶ X') [IsClosedImmersion i] (U : (smallEtaleSite X)ᵒᵖ)
    (y : (Hom.conormalSheaf i).val.obj U) :
    (pullbackQuotientToConormal i).val.app U
        ((pullbackQuotientToConormalInv i).val.app U y) = y :=
  sorry

/-- The inverse coborder value is determined by the specified forward map. -/
theorem pullbackQuotientToConormalInv_eq_iff {X X' : AlgebraicSpace S}
    (i : X ⟶ X') [IsClosedImmersion i] (U : (smallEtaleSite X)ᵒᵖ)
    (y : (Hom.conormalSheaf i).val.obj U)
    (x : ((Modules.pullback i).obj
      (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i))).val.obj U) :
    (pullbackQuotientToConormalInv i).val.app U y = x ↔
      (pullbackQuotientToConormal i).val.app U x = y := by
  constructor
  · intro h
    rw [← h]
    exact pullbackQuotientToConormal_apply_inv i U y
  · intro h
    rw [← h]
    exact pullbackQuotientToConormalInv_apply_map i U x

/-- The inverse supported unit applies the actual sheafified quotient-tensor action
after the closed-immersion geometric comparison. -/
def conormalQuotientUnitInv {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsClosedImmersion i] :
    (Modules.pushforward i).obj ((Modules.pullback i).obj
      (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i))) ⟶
      Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i) :=
  Modules.supportedUnitInv i _
    (Modules.idealAction_quotientByIdeal_eq_zero (Hom.idealSheafSubobject i)
      (Hom.idealSheaf i))

/-- The conormal inverse agrees with the former fixed quotient-comparison inverse. -/
theorem conormalQuotientUnitInv_eq_fixedInverse {X X' : AlgebraicSpace S}
    (i : X ⟶ X') [IsClosedImmersion i] :
    conormalQuotientUnitInv i =
      inv (Modules.quotientByIdealComparison i
        (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i))) ≫
      Modules.quotientByIdealDescOfAnnihilated (Hom.idealSheafSubobject i) _
        (Modules.idealAction_quotientByIdeal_eq_zero (Hom.idealSheafSubobject i)
          (Hom.idealSheaf i)) :=
  Modules.supportedUnitInv_eq_fixedInverse i _ _

/-- The supported unit followed by its inverse is the identity. -/
@[simp]
theorem conormalQuotientUnit_hom_inv_id {X X' : AlgebraicSpace S}
    (i : X ⟶ X') [IsClosedImmersion i] :
    (Modules.pullbackPushforwardAdjunction i).unit.app
        (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i)) ≫
      conormalQuotientUnitInv i = 𝟙 _ :=
  Modules.unit_comp_supportedUnitInv i _ _

/-- The inverse supported unit followed by the unit is the identity. -/
@[simp]
theorem conormalQuotientUnit_inv_hom_id {X X' : AlgebraicSpace S}
    (i : X ⟶ X') [IsClosedImmersion i] :
    conormalQuotientUnitInv i ≫
      (Modules.pullbackPushforwardAdjunction i).unit.app
        (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i)) = 𝟙 _ :=
  Modules.supportedUnitInv_comp_unit i _ _

/-- The inverse supported unit recovers every section under the actual adjunction unit. -/
@[simp]
theorem conormalQuotientUnitInv_apply_unit {X X' : AlgebraicSpace S}
    (i : X ⟶ X') [IsClosedImmersion i] (U : (smallEtaleSite X')ᵒᵖ)
    (x : (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i)).val.obj U) :
    (conormalQuotientUnitInv i).val.app U
        (((Modules.pullbackPushforwardAdjunction i).unit.app
          (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i))).val.app U x) = x := by
  exact congrArg (fun f ↦ f.val.app U x) (conormalQuotientUnit_hom_inv_id i)

/-- Applying the actual supported unit to its reconstructed section recovers its input. -/
@[simp]
theorem conormalQuotientUnit_apply_inv {X X' : AlgebraicSpace S}
    (i : X ⟶ X') [IsClosedImmersion i] (U : (smallEtaleSite X')ᵒᵖ)
    (y : ((Modules.pushforward i).obj ((Modules.pullback i).obj
      (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i)))).val.obj U) :
    ((Modules.pullbackPushforwardAdjunction i).unit.app
      (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i))).val.app U
        ((conormalQuotientUnitInv i).val.app U y) = y := by
  exact congrArg (fun f ↦ f.val.app U y) (conormalQuotientUnit_inv_hom_id i)

/-- The supported unit is bijective on sections, with its specified inverse. -/
theorem conormalQuotientUnit_section_bijective {X X' : AlgebraicSpace S}
    (i : X ⟶ X') [IsClosedImmersion i] (U : (smallEtaleSite X')ᵒᵖ) :
    Function.Bijective (((Modules.pullbackPushforwardAdjunction i).unit.app
      (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i))).val.app U) :=
  ⟨Function.LeftInverse.injective (conormalQuotientUnitInv_apply_unit i U),
    Function.RightInverse.surjective (conormalQuotientUnit_apply_inv i U)⟩

/-- The inverse supported-unit value is uniquely characterized by the specified unit. -/
theorem conormalQuotientUnitInv_eq_iff {X X' : AlgebraicSpace S}
    (i : X ⟶ X') [IsClosedImmersion i] (U : (smallEtaleSite X')ᵒᵖ)
    (y : ((Modules.pushforward i).obj ((Modules.pullback i).obj
      (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i)))).val.obj U)
    (x : (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i)).val.obj U) :
    (conormalQuotientUnitInv i).val.app U y = x ↔
      ((Modules.pullbackPushforwardAdjunction i).unit.app
        (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i))).val.app U x = y := by
  constructor
  · intro h
    rw [← h]
    exact conormalQuotientUnit_apply_inv i U y
  · intro h
    rw [← h]
    exact conormalQuotientUnitInv_apply_unit i U x

/-- The specified supported quotient comparison has both concrete inverse components. -/
def pullbackQuotientToConormalIso {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsClosedImmersion i] :
    (Modules.pullback i).obj
      (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i)) ≅
      Hom.conormalSheaf i where
  hom := pullbackQuotientToConormal i
  inv := pullbackQuotientToConormalInv i
  hom_inv_id := sorry
  inv_hom_id := sorry

/-- The specified supported unit has its actual inverse section reconstruction. -/
def conormalQuotientUnitIso {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsClosedImmersion i] :
    Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i) ≅
      (Modules.pushforward i).obj ((Modules.pullback i).obj
        (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i))) where
  hom := (Modules.pullbackPushforwardAdjunction i).unit.app _
  inv := conormalQuotientUnitInv i
  hom_inv_id := conormalQuotientUnit_hom_inv_id i
  inv_hom_id := conormalQuotientUnit_inv_hom_id i

instance pullbackQuotientToConormal_isIso {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsClosedImmersion i] : IsIso (pullbackQuotientToConormal i) :=
  (pullbackQuotientToConormalIso i).isIso_hom

instance conormalQuotientUnit_isIso {X X' : AlgebraicSpace S} (i : X ⟶ X')
    [IsClosedImmersion i] :
    IsIso ((Modules.pullbackPushforwardAdjunction i).unit.app
      (Modules.quotientByIdeal (Hom.idealSheafSubobject i) (Hom.idealSheaf i))) :=
  (conormalQuotientUnitIso i).isIso_hom

end AlgebraicGeometry.AlgebraicSpace.Hom.Deformation
