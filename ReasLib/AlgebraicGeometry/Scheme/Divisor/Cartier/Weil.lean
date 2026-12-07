module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Cartier
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Principal
public import ReasLib.AlgebraicGeometry.Scheme.FunctionField.MeromorphicStalk
public import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TopCat.Presheaf
open TopologicalSpace
open scoped nonZeroDivisors

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsIntegral X]

variable [HasSheafify (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology X.toTopCat).HasSheafCompose
  (CategoryTheory.forget CommRingCat.{u})]

/-- The order of a meromorphic unit section at the generic point of a prime divisor. -/
def meromorphicSectionOrderValue (Z : PrimeDivisor X) {U : X.Opens}
    (hξ : genericPoint X ∈ U)
    (g : (meromorphicUnitsAddPresheaf : TopCat.Presheaf AddCommGrpCat.{u} X.toTopCat).obj
      (op U)) : ℤ :=
  X.ord
    ((functionFieldMeromorphicStalkEquiv X).symm
      ((X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.germ U
          (genericPoint X) hξ).hom
        (Sheaf.unitsAddSheafValue X.toLocallyRingedSpace.meromorphicFunctionSheaf g)))
    Z.genericPoint

set_option backward.isDefEq.respectTransparency false in
/-- The unit-order section map sends the additive zero to the order of the unit function. -/
theorem meromorphicSectionOrderValue_zero (Z : PrimeDivisor X) {U : X.Opens}
    (hξ : genericPoint X ∈ U) :
    meromorphicSectionOrderValue (X := X) Z hξ 0 = 0 := by
  unfold meromorphicSectionOrderValue
  rw [Sheaf.unitsAddSheafValue_zero, map_one, map_one]
  by_cases h : Order.coheight Z.genericPoint = 1
  · rw [X.ord_eq_ordHom_of_coheight_eq_one h]
    simp
  · exact X.ord_eq_zero_of_coheight_neq_one h _

set_option backward.isDefEq.respectTransparency false in
/-- The unit-order section map is additive, using multiplication of meromorphic units. -/
theorem meromorphicSectionOrderValue_add (Z : PrimeDivisor X) {U : X.Opens}
    (hξ : genericPoint X ∈ U)
    (g h : (meromorphicUnitsAddPresheaf : TopCat.Presheaf AddCommGrpCat.{u} X.toTopCat).obj
      (op U)) :
    meromorphicSectionOrderValue (X := X) Z hξ (g + h) =
      meromorphicSectionOrderValue (X := X) Z hξ g + meromorphicSectionOrderValue (X := X) Z hξ h := by
  let Q := X.toLocallyRingedSpace.meromorphicFunctionSheaf
  let e := (functionFieldMeromorphicStalkEquiv X).symm
  let ψ := e.toRingHom.comp (Q.presheaf.germ U (genericPoint X) hξ).hom
  have hg := (Sheaf.unitsAddSheafUnit Q g).isUnit.map ψ
  have hh := (Sheaf.unitsAddSheafUnit Q h).isUnit.map ψ
  rw [Sheaf.unitsAddSheafUnit_val] at hg hh
  unfold meromorphicSectionOrderValue
  rw [Sheaf.unitsAddSheafValue_add, map_mul, map_mul]
  exact X.ord_mul hg.ne_zero hh.ne_zero

/-- The additive map on unit sections used in the generic-stalk colimit. -/
noncomputable def meromorphicSectionOrderHom (Z : PrimeDivisor X) {U : X.Opens}
    (hξ : genericPoint X ∈ U) :
    (meromorphicUnitsAddPresheaf : TopCat.Presheaf AddCommGrpCat.{u} X.toTopCat).obj
        (op U) →+ ULift.{u} ℤ where
  toFun := fun g ↦ ULift.up (meromorphicSectionOrderValue (X := X) Z hξ g)
  map_zero' := congrArg ULift.up (meromorphicSectionOrderValue_zero (X := X) Z hξ)
  map_add' := fun g h ↦ congrArg ULift.up (meromorphicSectionOrderValue_add (X := X) Z hξ g h)

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a meromorphic unit section does not change its generic order. -/
theorem meromorphicSectionOrderHom_restrict (Z : PrimeDivisor X)
    {U V : X.Opens} (i : U ⟶ V) (hU : genericPoint X ∈ U)
    (hV : genericPoint X ∈ V)
    (g : (meromorphicUnitsAddPresheaf : TopCat.Presheaf AddCommGrpCat.{u} X.toTopCat).obj
      (op V)) :
    meromorphicSectionOrderHom (X := X) Z hU
        ((meromorphicUnitsAddPresheaf : TopCat.Presheaf AddCommGrpCat.{u} X.toTopCat).map i.op g) =
      meromorphicSectionOrderHom (X := X) Z hV g := by
  change ULift.up (meromorphicSectionOrderValue Z hU
      ((Sheaf.unitsAddSheaf X.toLocallyRingedSpace.meromorphicFunctionSheaf).1.map i.op g)) =
    ULift.up (meromorphicSectionOrderValue Z hV g)
  congr 1
  unfold meromorphicSectionOrderValue
  rw [Sheaf.unitsAddSheafValue_map, TopCat.Presheaf.germ_res_apply]

/-- A neighborhood of any point of an integral scheme contains the generic point. -/
theorem genericPoint_mem_of_mem {x : X} {U : X.Opens} (hx : x ∈ U) :
    genericPoint X ∈ U :=
  (genericPoint_spec X).mem_open_set_iff U.isOpen |>.mpr ⟨x, ⟨Set.mem_univ _, hx⟩⟩

/-- The order map on meromorphic-unit germs is descended from the generic-neighborhood diagram. -/
noncomputable def meromorphicUnitsStalkOrderCocone (x : X) (Z : PrimeDivisor X) :
    Cocone ((OpenNhds.inclusion x).op ⋙
      (meromorphicUnitsAddPresheaf : TopCat.Presheaf AddCommGrpCat.{u} X.toTopCat)) :=
  Cocone.mk (AddCommGrpCat.of (ULift.{u} ℤ))
    { app := fun U ↦
        AddCommGrpCat.ofHom
          (meromorphicSectionOrderHom (X := X) Z
            (genericPoint_mem_of_mem (X := X) U.unop.2))
      naturality := by
        intro U V i
        apply ConcreteCategory.hom_ext
        intro g
        exact meromorphicSectionOrderHom_restrict (X := X) Z
          ((OpenNhds.inclusion x).map i.unop)
          (genericPoint_mem_of_mem (X := X) V.unop.2)
          (genericPoint_mem_of_mem (X := X) U.unop.2) g }

/-- The canonical additive order map from the meromorphic-units stalk to `ℤ`. -/
noncomputable def meromorphicUnitsStalkOrder (x : X) (Z : PrimeDivisor X) :
    TopCat.Presheaf.stalk
      (meromorphicUnitsAddPresheaf : TopCat.Presheaf AddCommGrpCat.{u} X.toTopCat) x ⟶
      AddCommGrpCat.of (ULift.{u} ℤ) := by
  let F := (OpenNhds.inclusion x).op ⋙
      (meromorphicUnitsAddPresheaf : TopCat.Presheaf AddCommGrpCat.{u} X.toTopCat)
  change colimit F ⟶ AddCommGrpCat.of (ULift.{u} ℤ)
  exact colimit.desc F (meromorphicUnitsStalkOrderCocone (X := X) x Z)

set_option backward.isDefEq.respectTransparency false in
/-- Projection formula for the generic-neighborhood order map. -/
theorem meromorphicUnitsStalkOrder_germ (x : X) (Z : PrimeDivisor X) {U : X.Opens}
    (hx : x ∈ U)
    (g : (meromorphicUnitsAddPresheaf : TopCat.Presheaf AddCommGrpCat.{u} X.toTopCat).obj
      (op U)) :
    meromorphicUnitsStalkOrder (X := X) x Z
        ((meromorphicUnitsAddPresheaf : TopCat.Presheaf AddCommGrpCat.{u} X.toTopCat).germ U
          x hx g) =
      ULift.up (meromorphicSectionOrderValue (X := X) Z
        (genericPoint_mem_of_mem (X := X) hx) g) := by
  exact ConcreteCategory.congr_hom
    (colimit.ι_desc (meromorphicUnitsStalkOrderCocone (X := X) x Z) (op ⟨U, hx⟩)) g

set_option backward.isDefEq.respectTransparency false in
/-- The order map on the meromorphic-units stalk kills the image of structure-sheaf units. -/
theorem unitsAddMapStalk_comp_meromorphicUnitsStalkOrder (Z : PrimeDivisor X) :
    unitsAddMapStalk (X := X) Z.genericPoint ≫
        meromorphicUnitsStalkOrder (X := X) Z.genericPoint Z = 0 := by
  apply TopCat.Presheaf.stalk_hom_ext (Sheaf.unitsAddSheaf X.sheaf).1
  intro U hx
  apply ConcreteCategory.hom_ext
  intro g
  change meromorphicUnitsStalkOrder (X := X) Z.genericPoint Z
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat Z.genericPoint).map
        (Sheaf.unitsAddMap X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom).hom
        (TopCat.Presheaf.germ (X := X.toTopCat)
          (Sheaf.unitsAddSheaf X.sheaf).1 U Z.genericPoint hx g)) = 0
  erw [TopCat.Presheaf.stalkFunctor_map_germ_apply (X := X.toTopCat)
    U Z.genericPoint hx
    (Sheaf.unitsAddMap X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom).hom g,
    meromorphicUnitsStalkOrder_germ]
  change ULift.up (meromorphicSectionOrderValue Z
      (genericPoint_mem_of_mem (X := X) hx)
      (Sheaf.unitsAddMapFunction X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom
        (op U) g)) = 0
  apply ULift.ext
  change meromorphicSectionOrderValue Z _ _ = 0
  unfold meromorphicSectionOrderValue Sheaf.unitsAddMapFunction
  rw [Sheaf.unitsAddSheafValue_section, Units.coe_map, Sheaf.unitsAddSheafUnit_val]
  let r : X.presheaf.obj (op U) :=
    Sheaf.unitsAddSheafValue X.sheaf (U := op U) g
  have hmer :
      (X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.germ U
          (genericPoint X) (genericPoint_mem_of_mem (X := X) hx))
        ((X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom.hom.app (op U)) r) =
      algebraMap X.functionField
        (X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.stalk (genericPoint X))
        (X.presheaf.germ U (genericPoint X)
          (genericPoint_mem_of_mem (X := X) hx) r) := by
    exact (TopCat.Presheaf.stalkFunctor_map_germ_apply U (genericPoint X)
      (genericPoint_mem_of_mem (X := X) hx)
      X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom.hom r).symm
  change X.ord ((functionFieldMeromorphicStalkEquiv X).symm
    ((X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.germ U
      (genericPoint X) _) ((X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom.hom.app
        (op U)) r))) Z.genericPoint = 0
  rw [hmer]
  change X.ord ((functionFieldMeromorphicStalkEquiv X).symm
    ((functionFieldMeromorphicStalkEquiv X)
      (X.presheaf.germ U (genericPoint X) _ r))) Z.genericPoint = 0
  rw [RingEquiv.symm_apply_apply]
  have hr : IsUnit (X.presheaf.germ U Z.genericPoint hx r) := by
    change IsUnit ((X.presheaf.germ U Z.genericPoint hx).hom
      (Sheaf.unitsAddSheafValue X.sheaf (U := op U) g))
    rw [← Sheaf.unitsAddSheafUnit_val]
    exact (Sheaf.unitsAddSheafUnit X.sheaf g).isUnit.map
      (X.presheaf.germ U Z.genericPoint hx).hom
  have hfield : X.presheaf.germ U (genericPoint X)
      (genericPoint_mem_of_mem (X := X) hx) r =
      algebraMap (X.presheaf.stalk Z.genericPoint) X.functionField
        (X.presheaf.germ U Z.genericPoint hx r) := by
    exact (ConcreteCategory.congr_hom (X.presheaf.germ_stalkSpecializes hx
      ((genericPoint_spec X).specializes trivial)) r).symm
  rw [hfield]
  by_cases hZ : Order.coheight Z.genericPoint = 1
  · letI : Ring.KrullDimLE 1 (X.presheaf.stalk Z.genericPoint) :=
      krullDimLE_of_coheight_le hZ.le
    rw [X.ord_eq_ordHom_of_coheight_eq_one hZ]
    change Multiplicative.toAdd
      ((Ring.ordFrac (X.presheaf.stalk Z.genericPoint)
        (algebraMap (X.presheaf.stalk Z.genericPoint) X.functionField
          (X.presheaf.germ U Z.genericPoint hx r))).unzeroD 1) = 0
    simp [Ring.ordFrac_of_isUnit hr]
  · exact X.ord_eq_zero_of_coheight_neq_one hZ _

/-- The order map on Cartier germs, obtained by canonical cokernel descent. -/
noncomputable def cartierStalkOrder (Z : PrimeDivisor X) :
    TopCat.Presheaf.stalk
      (cartierDivisorAddPresheaf : TopCat.Presheaf AddCommGrpCat.{u} X.toTopCat)
      Z.genericPoint ⟶ AddCommGrpCat.of (ULift.{u} ℤ) := by
  letI : IsIso (cartierCokernelStalkComparison (X := X) Z.genericPoint) :=
    cartierCokernelStalkComparison_isIso (X := X) Z.genericPoint
  exact (asIso (cartierCokernelStalkComparison (X := X) Z.genericPoint)).inv ≫
    cokernel.desc (unitsAddMapStalk (X := X) Z.genericPoint)
      (meromorphicUnitsStalkOrder (X := X) Z.genericPoint Z)
      (unitsAddMapStalk_comp_meromorphicUnitsStalkOrder (X := X) Z)

set_option backward.isDefEq.respectTransparency false in
/-- The Cartier-stalk order descends the order on meromorphic-unit germs. -/
theorem cartierCokernelStalk_comp_cartierStalkOrder (Z : PrimeDivisor X) :
    cartierCokernelStalk (X := X) Z.genericPoint ≫ cartierStalkOrder (X := X) Z =
      meromorphicUnitsStalkOrder (X := X) Z.genericPoint Z := by
  letI := cartierCokernelStalkComparison_isIso (X := X) Z.genericPoint
  have hπ : cokernel.π (unitsAddMapStalk (X := X) Z.genericPoint) ≫
      cartierCokernelStalkComparison (X := X) Z.genericPoint =
        cartierCokernelStalk (X := X) Z.genericPoint := cokernel.π_desc _ _ _
  rw [← hπ, Category.assoc]
  change cokernel.π (unitsAddMapStalk (X := X) Z.genericPoint) ≫
    ((asIso (cartierCokernelStalkComparison (X := X) Z.genericPoint)).hom ≫
      (asIso (cartierCokernelStalkComparison (X := X) Z.genericPoint)).inv ≫
        cokernel.desc _ _ _) = _
  rw [Iso.hom_inv_id_assoc, cokernel.π_desc]

/-- The order of a Cartier divisor along a prime divisor, evaluated on its generic Cartier germ. -/
def cartierOrder (τ : CartierDivisor X) (Z : PrimeDivisor X) : ℤ :=
  ULift.down ((cartierStalkOrder (X := X) Z).hom (cartierGerm τ Z.genericPoint))

/-- Projection of `cartierOrder` to the canonical order map on the Cartier stalk. -/
theorem cartierOrder_eq_cartierStalkOrder_apply (τ : CartierDivisor X) (Z : PrimeDivisor X) :
    cartierOrder τ Z =
      ULift.down ((cartierStalkOrder (X := X) Z).hom (cartierGerm τ Z.genericPoint)) :=
  rfl

/-- A vanishing Cartier germ at the generic point of a prime divisor has order zero. -/
theorem cartierOrder_eq_zero_of_germ_zero (τ : CartierDivisor X) (Z : PrimeDivisor X)
    (h : cartierGerm τ Z.genericPoint = 0) :
    cartierOrder τ Z = 0 := by
  simp [cartierOrder, h]

set_option backward.isDefEq.respectTransparency false in
/-- A local meromorphic-unit representative computes the Cartier order as the function-field
order of vanishing of the germ of that unit at the generic point of `X`. -/
theorem cartierOrder_spec (τ : CartierDivisor X) (Z : PrimeDivisor X)
    {U : X.Opens} (hξ : Z.genericPoint ∈ U)
    (f : ((X.toLocallyRingedSpace.meromorphicFunctionSheaf).presheaf.obj (op U))ˣ)
    (hτ :
      (cartierDivisorAddSheaf X).1.map (homOfLE (le_top : U ≤ ⊤)).op τ =
        ((cokernel.π
              (Sheaf.unitsAddMap
                X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom)).hom.app
            (op U)).hom
          (Sheaf.unitsAddSheafSection
            X.toLocallyRingedSpace.meromorphicFunctionSheaf f)) :
    cartierOrder τ Z =
      X.ord
        ((functionFieldMeromorphicStalkEquiv X).symm
          ((X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.germ U
              (genericPoint X)
              (((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr
                ⟨Z.genericPoint, ⟨Set.mem_univ _, hξ⟩⟩)).hom f.val))
        Z.genericPoint := by
  let x := Z.genericPoint
  let M : TopCat.Presheaf AddCommGrpCat.{u} X.toTopCat := meromorphicUnitsAddPresheaf
  let C : TopCat.Presheaf AddCommGrpCat.{u} X.toTopCat := cartierDivisorAddPresheaf
  let s := Sheaf.unitsAddSheafSection X.toLocallyRingedSpace.meromorphicFunctionSheaf f
  have hg : cartierGerm τ x =
      cartierCokernelStalk x (M.germ U x hξ s) := by
    have h : C.germ U x hξ (C.map (homOfLE (le_top : U ≤ ⊤)).op τ) =
        C.germ U x hξ
          (((cokernel.π (Sheaf.unitsAddMap
            X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom)).hom.app (op U)).hom s) :=
      congrArg (fun t ↦ C.germ U x hξ t) hτ
    rw [TopCat.Presheaf.germ_res_apply] at h
    exact h.trans (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hξ
      (cokernel.π (Sheaf.unitsAddMap
        X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom)).hom s).symm
  calc
    cartierOrder τ Z = ULift.down
        (meromorphicUnitsStalkOrder x Z (M.germ U x hξ s)) := by
      unfold cartierOrder
      rw [hg]
      exact congrArg ULift.down (ConcreteCategory.congr_hom
        (cartierCokernelStalk_comp_cartierStalkOrder Z) (M.germ U x hξ s))
    _ = meromorphicSectionOrderValue Z (genericPoint_mem_of_mem hξ) s :=
      congrArg ULift.down (meromorphicUnitsStalkOrder_germ x Z hξ s)
    _ = _ := by
      rw [meromorphicSectionOrderValue, Sheaf.unitsAddSheafValue_section]

/-- On an affine local equation `f = a / b` in `𝒦(U)` with `b` a nonzerodivisor, the Cartier
order is the difference of orders of `a` and `b`. -/
theorem cartierOrder_eq_ord_sub (τ : CartierDivisor X) (Z : PrimeDivisor X)
    (U : X.affineOpens) (a b : Γ(X, U))
    (hξ : Z.genericPoint ∈ (U : X.Opens))
    (hb : b ∈ nonZeroDivisors (Γ(X, U)))
    (f : ((X.toLocallyRingedSpace.meromorphicFunctionSheaf).presheaf.obj
      (op (U : X.Opens)))ˣ)
    (hf :
      algebraMap (Γ(X, U))
          ((X.toLocallyRingedSpace.meromorphicFunctionSheaf).presheaf.obj
            (op (U : X.Opens))) a =
        (f : (X.toLocallyRingedSpace.meromorphicFunctionSheaf).presheaf.obj
            (op (U : X.Opens))) *
          algebraMap (Γ(X, U))
            ((X.toLocallyRingedSpace.meromorphicFunctionSheaf).presheaf.obj
              (op (U : X.Opens))) b)
    (hτ :
      (cartierDivisorAddSheaf X).1.map
          (homOfLE (le_top : (U : X.Opens) ≤ ⊤)).op τ =
        ((cokernel.π
              (Sheaf.unitsAddMap
                X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom)).hom.app
            (op (U : X.Opens))).hom
          (Sheaf.unitsAddSheafSection
            X.toLocallyRingedSpace.meromorphicFunctionSheaf f)) :
    cartierOrder τ Z =
      X.ord (algebraMap (X.presheaf.stalk Z.genericPoint) X.functionField
          (X.presheaf.germ (U : X.Opens) Z.genericPoint hξ a)) Z.genericPoint -
      X.ord (algebraMap (X.presheaf.stalk Z.genericPoint) X.functionField
          (X.presheaf.germ (U : X.Opens) Z.genericPoint hξ b)) Z.genericPoint := sorry

/-- An affine meromorphic-unit representative `a / b` computes the Cartier order as the
length of the prime-divisor stalk modulo `a`, minus its length modulo `b`. -/
theorem cartierOrder_eq_length_sub (τ : CartierDivisor X) (Z : PrimeDivisor X)
    (U : X.affineOpens) (a b : Γ(X, U))
    (hξ : Z.genericPoint ∈ (U : X.Opens))
    (hb : b ∈ nonZeroDivisors (Γ(X, U)))
    (f : ((X.toLocallyRingedSpace.meromorphicFunctionSheaf).presheaf.obj
      (op (U : X.Opens)))ˣ)
    (hf :
      algebraMap (Γ(X, U))
          ((X.toLocallyRingedSpace.meromorphicFunctionSheaf).presheaf.obj
            (op (U : X.Opens))) a =
        (f : (X.toLocallyRingedSpace.meromorphicFunctionSheaf).presheaf.obj
            (op (U : X.Opens))) *
          algebraMap (Γ(X, U))
            ((X.toLocallyRingedSpace.meromorphicFunctionSheaf).presheaf.obj
              (op (U : X.Opens))) b)
    (hτ :
      (cartierDivisorAddSheaf X).1.map
          (homOfLE (le_top : (U : X.Opens) ≤ ⊤)).op τ =
        ((cokernel.π
              (Sheaf.unitsAddMap
                X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom)).hom.app
            (op (U : X.Opens))).hom
          (Sheaf.unitsAddSheafSection
            X.toLocallyRingedSpace.meromorphicFunctionSheaf f)) :
    cartierOrder τ Z =
      ((Ring.ord (X.presheaf.stalk Z.genericPoint)
          (X.presheaf.germ (U : X.Opens) Z.genericPoint hξ a)).toNat : ℤ) -
      ((Ring.ord (X.presheaf.stalk Z.genericPoint)
          (X.presheaf.germ (U : X.Opens) Z.genericPoint hξ b)).toNat : ℤ) := sorry

/-- The Cartier order of the zero divisor is zero. -/
@[simp]
theorem cartierOrder_zero (Z : PrimeDivisor X) :
    cartierOrder (0 : CartierDivisor X) Z = 0 := by
  apply cartierOrder_eq_zero_of_germ_zero
  exact map_zero _

set_option backward.isDefEq.respectTransparency false in
/-- Cartier orders turn addition of Cartier divisors into addition of integers. -/
@[simp]
theorem cartierOrder_add (τ σ : CartierDivisor X) (Z : PrimeDivisor X) :
    cartierOrder (τ + σ) Z = cartierOrder τ Z + cartierOrder σ Z := by
  simp only [cartierOrder, cartierGerm, map_add]
  exact ULift.add_down

/-- Negating a Cartier divisor negates its order along each prime divisor. -/
@[simp]
theorem cartierOrder_neg (τ : CartierDivisor X) (Z : PrimeDivisor X) :
    cartierOrder (-τ) Z = -cartierOrder τ Z := by
  apply eq_neg_iff_add_eq_zero.mpr
  rw [← cartierOrder_add, neg_add_cancel, cartierOrder_zero]

/-- The nonzero Cartier orders form a locally finite family of prime-divisor supports. -/
theorem locallyFinite_cartierOrder (τ : CartierDivisor X) :
    LocallyFinite fun Z : PrimeDivisor X ↦
      if cartierOrder τ Z = 0 then (∅ : Set X) else (Z.support : Set X) := sorry

/-- The Weil divisor associated to a Cartier divisor on a locally Noetherian integral scheme. -/
def weilDivisor_ofCartier (τ : CartierDivisor X) : WeilDivisor X :=
  WeilDivisor.ofCoeff X (fun Z ↦ cartierOrder τ Z) (locallyFinite_cartierOrder τ)

/-- The coefficient of the associated Weil divisor of a Cartier divisor is its Cartier
order. -/
theorem weilDivisor_ofCartier_coeff (τ : CartierDivisor X) (Z : PrimeDivisor X) :
    (weilDivisor_ofCartier τ).coeff Z = cartierOrder τ Z :=
  rfl

/-- The Weil divisor associated to the zero Cartier divisor is zero. -/
@[simp]
theorem weilDivisor_ofCartier_zero :
    weilDivisor_ofCartier (0 : CartierDivisor X) = 0 := by
  apply WeilDivisor.ext X
  intro Z
  exact cartierOrder_zero Z

/-- The Weil divisor construction preserves addition of Cartier divisors. -/
@[simp]
theorem weilDivisor_ofCartier_add (τ σ : CartierDivisor X) :
    weilDivisor_ofCartier (τ + σ) =
      weilDivisor_ofCartier τ + weilDivisor_ofCartier σ := by
  apply WeilDivisor.ext X
  intro Z
  exact cartierOrder_add τ σ Z

/-- The Weil divisor construction preserves negation of Cartier divisors. -/
@[simp]
theorem weilDivisor_ofCartier_neg (τ : CartierDivisor X) :
    weilDivisor_ofCartier (-τ) = -weilDivisor_ofCartier τ := by
  apply WeilDivisor.ext X
  intro Z
  exact cartierOrder_neg τ Z

variable (X) in
/-- The additive map from Cartier divisors to locally finite Weil divisors, with underlying
function the original Cartier-to-Weil construction. -/
def weilDivisor_ofCartierHom : CartierDivisor X →+ WeilDivisor X where
  toFun := weilDivisor_ofCartier
  map_zero' := weilDivisor_ofCartier_zero
  map_add' := weilDivisor_ofCartier_add

/-- The Cartier-to-Weil additive map evaluates to the original Weil divisor construction. -/
@[simp]
theorem weilDivisor_ofCartierHom_apply (τ : CartierDivisor X) :
    weilDivisor_ofCartierHom X τ = weilDivisor_ofCartier τ := rfl

end AlgebraicGeometry.Scheme
