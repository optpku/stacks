module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Ulift
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Ulift
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Restriction
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.FunctorialResolution
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# A common universe for property-P cells

For an algebra in universe `uA` and an input module in universe `uM`, use `max uA uM`.
The algebra and input are lifted by the specified `ULift` constructions.  Regular cells are
shifts of the regular module of this lifted algebra, so no regular module in a universe
smaller than the algebra is required.  All comparisons below have explicit degreewise maps.
The all-cycles/all-pairs tower and telescope quotient are applied in that common universe.
Restriction along the specified algebra raising map returns the resulting module, augmentation,
filtration and actual maps to the original DGA. The same-universe API remains available
unchanged. No equivalence of derived categories across universes is assumed.
-/

@[expose] public section

noncomputable section

universe u uA uM

open CategoryTheory CategoryTheory.Limits

namespace DifferentialGradedModule.PropertyP.UniverseLift

variable {R : Type u} [CommRing R] (A : CochainDGAlgebra.{u, uA} R)

/-- The specified common-universe scalar algebra. -/
abbrev algebra : CochainDGAlgebra.{u, max uA uM} R :=
  CochainDGAlgebra.ulift.{u, uA, max uA uM} A

/-- The canonical degreewise raising map into the carrier lift. -/
def algebraUp : CochainDGAlgebra.Hom A (algebra.{u, uA, uM} A) where
  map _ := (ULift.moduleEquiv (R := R)).symm.toLinearMap
  comm_d := by intros; rfl
  map_one := rfl
  map_mul := by intros; rfl

/-- The canonical degreewise lowering map, inverse to `algebraUp` on carriers. -/
def algebraDown : CochainDGAlgebra.Hom (algebra.{u, uA, uM} A) A where
  map _ := (ULift.moduleEquiv (R := R)).toLinearMap
  comm_d := by intros; rfl
  map_one := rfl
  map_mul := by intros; rfl

/-- The input module in the same universe as `algebra`. -/
abbrev module (M : DifferentialGradedModule.{u, uM} A) :
    DifferentialGradedModule.{u, max uA uM} (algebra.{u, uA, uM} A) :=
  (algebraDown.{u, uA, uM} A).restrictModule
    (DifferentialGradedModule.ulift.{u, uM, uA, max uA uM} M)

/-- Raise an input element into the specified common-universe module. -/
def up (M : DifferentialGradedModule.{u, uM} A) (n : ℤ) :
    M.X n →ₗ[R] (module A M).X n :=
  (ULift.moduleEquiv (R := R)).symm.toLinearMap

/-- Lower a common-universe input element. -/
def down (M : DifferentialGradedModule.{u, uM} A) (n : ℤ) :
    (module A M).X n →ₗ[R] M.X n :=
  (ULift.moduleEquiv (R := R)).toLinearMap

@[simp] theorem down_up (M : DifferentialGradedModule.{u, uM} A) (n : ℤ) (x : M.X n) :
    down A M n (up A M n x) = x := rfl

@[simp] theorem up_down (M : DifferentialGradedModule.{u, uM} A) (n : ℤ)
    (x : (module A M).X n) : up A M n (down A M n x) = x := rfl

@[simp] theorem module_d_up (M : DifferentialGradedModule.{u, uM} A) (n : ℤ)
    (x : M.X n) : (module A M).d n (up A M n x) = up A M (n + 1) (M.d n x) := by
  exact DifferentialGradedModule.ulift_d_apply M n (up A M n x)

@[simp] theorem module_d_down (M : DifferentialGradedModule.{u, uM} A) (n : ℤ)
    (x : (module A M).X n) :
    down A M (n + 1) ((module A M).d n x) = M.d n (down A M n x) := by
  exact congrArg ULift.down (DifferentialGradedModule.ulift_d_apply M n x)

@[simp] theorem module_smul_up (M : DifferentialGradedModule.{u, uM} A)
    (p i : ℤ) (x : M.X p) (a : A.X i) :
    (module A M).smul p i (up A M p x) ((algebraUp A).map i a) =
      up A M (p + i) (M.smul p i x a) := by
  exact DifferentialGradedModule.ulift_smul M p i (up A M p x) a

@[simp] theorem module_smul_down (M : DifferentialGradedModule.{u, uM} A)
    (p i : ℤ) (x : (module A M).X p) (a : (algebra.{u, uA, uM} A).X i) :
    down A M (p + i) ((module A M).smul p i x a) =
      M.smul p i (down A M p x) ((algebraDown A).map i a) := by
  exact congrArg ULift.down (DifferentialGradedModule.ulift_smul M p i x a.down)

/-- Restriction from the lifted algebra uses the specified raising map of algebras. -/
abbrev restrict : DifferentialGradedModule.{u, max uA uM} (algebra.{u, uA, uM} A) ⥤
    DifferentialGradedModule.{u, max uA uM} A :=
  (algebraUp.{u, uA, uM} A).restrictFunctor

private theorem hom_ext {B : CochainDGAlgebra.{u, uA} R}
    {M N : DifferentialGradedModule.{u, uM} B} {f g : M ⟶ N}
    (h : ∀ n x, f.hom n x = g.hom n x) : f = g := by
  have hh : f.hom = g.hom := funext fun n ↦ LinearMap.ext (h n)
  cases f
  cases g
  cases hh
  rfl

/-- After restriction, the simultaneous lift is the existing carrier-only lift. -/
def restrictModuleIso (M : DifferentialGradedModule.{u, uM} A) :
    (restrict A).obj (module A M) ≅ ulift.{u, uM, uA, max uA uM} M :=
  { hom :=
      { hom := fun _ ↦ LinearMap.id
        comm_d := by intros; rfl
        comm_smul := by intros; rfl }
    inv :=
      { hom := fun _ ↦ LinearMap.id
        comm_d := by intros; rfl
        comm_smul := by intros; rfl }
    hom_inv_id := by apply hom_ext; intros; rfl
    inv_hom_id := by apply hom_ext; intros; rfl }

/-- Lift a morphism while changing both the carrier and the scalar algebra. -/
def moduleHom {M N : DifferentialGradedModule.{u, uM} A} (f : M ⟶ N) :
    module A M ⟶ module A N :=
  (algebraDown A).restrictHom (DifferentialGradedModule.uliftHom f)

@[simp] theorem restrictModuleIso_hom_apply (M : DifferentialGradedModule.{u, uM} A)
    (n : ℤ) (x : (module A M).X n) : (restrictModuleIso A M).hom.hom n x = x := rfl

@[simp] theorem restrictModuleIso_inv_apply (M : DifferentialGradedModule.{u, uM} A)
    (n : ℤ) (x : (module A M).X n) : (restrictModuleIso A M).inv.hom n x = x := rfl

/-- A regular cell is an actual shift of the common-universe algebra's regular module. -/
abbrev regularCell (k : ℤ) :
    DifferentialGradedModule.{u, max uA uM} (algebra.{u, uA, uM} A) :=
  shift (algebra.{u, uA, uM} A).regularModule k

/-- The regular module of the original algebra, lifted to the common carrier universe and
restricted along the explicit lowering map. -/
abbrev liftedRegularModule :
    DifferentialGradedModule.{u, max uA uM} (algebra.{u, uA, uM} A) :=
  (algebraDown A).restrictModule
    (DifferentialGradedModule.ulift.{u, uA, uA, max uA uM} A.regularModule)

/-- The lifted regular module is identified with the regular module of the lifted algebra
by the identity on `ULift` carriers, in both directions. -/
def regularIso :
    liftedRegularModule A ≅
      (algebra.{u, uA, uM} A).regularModule where
  hom :=
    { hom := fun _ ↦ LinearMap.id
      comm_d := by intros; rfl
      comm_smul := by intros; rfl }
  inv :=
    { hom := fun _ ↦ LinearMap.id
      comm_d := by intros; rfl
      comm_smul := by intros; rfl }
  hom_inv_id := by apply hom_ext; intros; rfl
  inv_hom_id := by apply hom_ext; intros; rfl

/-- Transport the regular-module comparison through each integer shift. -/
def regularCellIso (k : ℤ) :
    shift (liftedRegularModule A) k ≅
      regularCell.{u, uA, uM} A k where
  hom := shiftMap (regularIso A).hom k
  inv := shiftMap (regularIso A).inv k
  hom_inv_id := by apply hom_ext; intros; rfl
  inv_hom_id := by apply hom_ext; intros; rfl

/-- The differential comparison for the explicit simultaneous lift of a shifted regular
module.  This is a named Prop obligation; the underlying map remains the specified identity. -/
theorem liftedRegularShiftIso_comm_d (M : DifferentialGradedModule.{u, uA} A) (k n : ℤ)
    (x : ((algebraDown A).restrictModule
      (DifferentialGradedModule.ulift.{u, uA, uA, max uA uM} (shift M k))).X n) :
    ((algebraDown A).restrictModule
      (DifferentialGradedModule.ulift.{u, uA, uA, max uA uM} (shift M k))).d n x =
      (shift ((algebraDown A).restrictModule
        (DifferentialGradedModule.ulift.{u, uA, uA, max uA uM} M)) k).d n x := by
  exact DifferentialGradedModule.ulift_shift_d_apply M k n x

private theorem shift_lift_cast {X Y : Type a} (h : X = Y) (z : X) :
    ULift.up.{b} (cast h z) =
      cast (congrArg (ULift.{b}) h) (ULift.up z) := by
  cases h
  rfl

private theorem shift_castCurried
    {P X Y : ModuleCat.{a} R} {Q : ModuleCat.{b} R}
    (h : X = Y) (f : P →ₗ[R] Q →ₗ[R] X) (z : P) (a : Q) :
    ModuleCat.castLinearMap
        (congrArg (fun Z : ModuleCat.{a} R ↦ ModuleCat.of R (Q →ₗ[R] Z)) h) f z a =
      cast (congrArg (fun Z : ModuleCat.{a} R ↦ (Z : Type a)) h) (f z a) := by
  cases h
  rfl

/-- The action comparison for the explicit simultaneous lift of a shifted regular module. -/
theorem liftedRegularShiftIso_comm_smul (M : DifferentialGradedModule.{u, uA} A) (k p i : ℤ)
    (x : ((algebraDown A).restrictModule
      (DifferentialGradedModule.ulift.{u, uA, uA, max uA uM} (shift M k))).X p)
    (a : (algebra A).X i) :
    ((algebraDown A).restrictModule
      (DifferentialGradedModule.ulift.{u, uA, uA, max uA uM} (shift M k))).smul p i x a =
      (shift ((algebraDown A).restrictModule
        (DifferentialGradedModule.ulift.{u, uA, uA, max uA uM} M)) k).smul p i x a := by
  change ULift.up (ModuleCat.castLinearMap
      (congrArg (fun n : ℤ ↦ ModuleCat.of R (A.X i →ₗ[R] M.X n))
        (shift_smul_index p i k)) (M.smul (p + k) i) x.down a.down) =
    ModuleCat.castLinearMap
      (congrArg (fun n : ℤ ↦ ModuleCat.of R
        ((algebra A).X i →ₗ[R] (ulift.{u, uA, uA, max uA uM} M).X n))
        (shift_smul_index p i k))
      (((algebraDown A).restrictModule
        (ulift.{u, uA, uA, max uA uM} M)).smul (p + k) i) x a
  erw [shift_castCurried (congrArg M.X (shift_smul_index p i k)),
    shift_castCurried (congrArg
      (fun n : ℤ ↦ (ulift.{u, uA, uA, max uA uM} M).X n)
      (shift_smul_index p i k))]
  exact shift_lift_cast (congrArg (fun n : ℤ ↦ (M.X n : Type uA))
    (shift_smul_index p i k)) (M.smul (p + k) i x.down a.down)

/-- The explicit carrier lift commutes with an integer shift. -/
def liftedRegularShiftIso (M : DifferentialGradedModule.{u, uA} A) (k : ℤ) :
    (algebraDown A).restrictModule
        (DifferentialGradedModule.ulift.{u, uA, uA, max uA uM} (shift M k)) ≅
      shift ((algebraDown A).restrictModule
        (DifferentialGradedModule.ulift.{u, uA, uA, max uA uM} M)) k where
  hom :=
    { hom := fun _ ↦ LinearMap.id
      comm_d := by
        intro n x
        exact @liftedRegularShiftIso_comm_d.{u, uA, uM, uA, max uA uM, max uA uM}
          _ _ A M k n x
      comm_smul := by
        intro p i x a
        exact @liftedRegularShiftIso_comm_smul.{u, uA, uM, uA, max uA uM}
          _ _ A M k p i x a }
  inv :=
    { hom := fun _ ↦ LinearMap.id
      comm_d := by
        intro n x
        exact (@liftedRegularShiftIso_comm_d.{u, uA, uM, uA, max uA uM, max uA uM}
          _ _ A M k n x).symm
      comm_smul := by
        intro p i x a
        exact (@liftedRegularShiftIso_comm_smul.{u, uA, uM, uA, max uA uM}
          _ _ A M k p i x a).symm }
  hom_inv_id := by apply hom_ext; intros; rfl
  inv_hom_id := by apply hom_ext; intros; rfl

@[simp] theorem regularCellIso_hom_apply (k n : ℤ)
    (x : ULift.{max uA uM} (A.X (n + k))) :
    (regularCellIso A k).hom.hom n x = x := rfl

@[simp] theorem regularCellIso_inv_apply (k n : ℤ)
    (x : (regularCell.{u, uA, uM} A k).X n) :
    (regularCellIso A k).inv.hom n x = x := rfl

/-- Lift an original regular cell and compare it with the actual common-universe regular cell.
The two constituent isomorphisms both have explicitly specified identity maps on carriers. -/
def liftedRegularCellIso (k : ℤ) :
    (algebraDown A).restrictModule
      (DifferentialGradedModule.ulift.{u, uA, uA, max uA uM}
        (shift A.regularModule k)) ≅
      regularCell.{u, uA, uM} A k :=
  liftedRegularShiftIso A A.regularModule k ≪≫ regularCellIso A k

/-- After restricting the lifted regular module, the carrier comparison is the identity. -/
def liftedRegularRestrictIso (M : DifferentialGradedModule.{u, uA} A) :
    (restrict A).obj
        ((algebraDown A).restrictModule
          (DifferentialGradedModule.ulift.{u, uA, uA, max uA uM} M)) ≅
      DifferentialGradedModule.ulift.{u, uA, uA, max uA uM} M where
  hom :=
    { hom := fun _ ↦ LinearMap.id
      comm_d := by intros; rfl
      comm_smul := by intros; rfl }
  inv :=
    { hom := fun _ ↦ LinearMap.id
      comm_d := by intros; rfl
      comm_smul := by intros; rfl }
  hom_inv_id := by apply hom_ext; intros; rfl
  inv_hom_id := by apply hom_ext; intros; rfl

@[simp] theorem liftedRegularCellIso_hom_apply (k n : ℤ)
    (x : ULift.{max uA uM} (A.X (n + k))) :
    (liftedRegularCellIso A k).hom.hom n x = x := rfl

@[simp] theorem liftedRegularCellIso_inv_apply (k n : ℤ)
    (x : (regularCell.{u, uA, uM} A k).X n) :
    (liftedRegularCellIso A k).inv.hom n x = x := rfl

/-- The actual common-universe regular cell, restricted to `A`, is the specified carrier
lift of the original regular shift. -/
def restrictedRegularCellIso (k : ℤ) :
    (restrict.{u, uA, uM} A).obj (regularCell.{u, uA, uM} A k) ≅
      ulift.{u, uA, uA, max uA uM} (shift A.regularModule k) :=
  (restrict A).mapIso (liftedRegularCellIso A k).symm ≪≫
    liftedRegularRestrictIso A (shift A.regularModule k)

@[simp] theorem restrictedRegularCellIso_hom_apply (k n : ℤ)
    (x : (regularCell.{u, uA, uM} A k).X n) :
    (restrictedRegularCellIso A k).hom.hom n x = x := rfl

@[simp] theorem restrictedRegularCellIso_inv_apply (k n : ℤ)
    (x : ULift.{max uA uM} (A.X (n + k))) :
    (restrictedRegularCellIso A k).inv.hom n x = x := rfl

/-- Raise an element of an original regular shift into its common-universe regular cell. -/
def regularCellUp (k n : ℤ) :
    (shift A.regularModule k).X n →ₗ[R] (regularCell.{u, uA, uM} A k).X n :=
  (ULift.moduleEquiv (R := R) (M := A.X (n + k))).symm.toLinearMap

/-- Lower an element of a common-universe regular cell into the original regular shift. -/
def regularCellDown (k n : ℤ) :
    (regularCell.{u, uA, uM} A k).X n →ₗ[R] (shift A.regularModule k).X n :=
  (ULift.moduleEquiv (R := R) (M := A.X (n + k))).toLinearMap

@[simp] theorem regularCellDown_up (k n : ℤ) (x : (shift A.regularModule k).X n) :
    regularCellDown.{u, uA, uM} A k n (regularCellUp A k n x) = x := rfl

@[simp] theorem regularCellUp_down (k n : ℤ) (x : (regularCell.{u, uA, uM} A k).X n) :
    regularCellUp A k n (regularCellDown A k n x) = x := rfl

@[simp] theorem regularCell_d_up (k n : ℤ) (x : (shift A.regularModule k).X n) :
    (regularCell.{u, uA, uM} A k).d n (regularCellUp A k n x) =
      regularCellUp A k (n + 1) ((shift A.regularModule k).d n x) := by
  exact ((liftedRegularCellIso A k).hom.comm_d n (ULift.up x)).symm

@[simp] theorem regularCell_smul_up (k p i : ℤ)
    (x : (shift A.regularModule k).X p) (a : A.X i) :
    (regularCell.{u, uA, uM} A k).smul p i (regularCellUp A k p x)
        ((algebraUp A).map i a) =
      regularCellUp A k (p + i) ((shift A.regularModule k).smul p i x a) := by
  exact ((liftedRegularCellIso A k).hom.comm_smul p i
    (ULift.up x) (ULift.up a)).symm

@[simp] theorem regularCell_d_down (k n : ℤ)
    (x : (regularCell.{u, uA, uM} A k).X n) :
    regularCellDown A k (n + 1) ((regularCell A k).d n x) =
      (shift A.regularModule k).d n (regularCellDown A k n x) := by
  exact congrArg ULift.down ((liftedRegularCellIso A k).inv.comm_d n x)

@[simp] theorem regularCell_smul_down (k p i : ℤ)
    (x : (regularCell.{u, uA, uM} A k).X p) (a : (algebra.{u, uA, uM} A).X i) :
    regularCellDown A k (p + i) ((regularCell A k).smul p i x a) =
      (shift A.regularModule k).smul p i (regularCellDown A k p x)
        ((algebraDown A).map i a) := by
  exact congrArg ULift.down
    ((liftedRegularCellIso A k).inv.comm_smul p i x a)

/-- Simultaneous lifting on objects and their actual degreewise maps. -/
def moduleFunctor : DifferentialGradedModule.{u, uM} A ⥤
    DifferentialGradedModule.{u, max uA uM} (algebra.{u, uA, uM} A) where
  obj := module A
  map := moduleHom A
  map_id := by intro M; apply hom_ext; intros; rfl
  map_comp := by intro M N P f g; apply hom_ext; intros; rfl

/-- The all-cycles/all-pairs resolution in a universe containing both inputs. Its object is
the explicit telescope quotient, not a choice from `Resolution.nonempty`. -/
abbrev resolution (M : DifferentialGradedModule.{u, uM} A) :
    Resolution (algebra.{u, uA, uM} A) (module A M) :=
  Resolution.canonical (algebra A) (module A M)

/-- The specified common-universe replacement over the lifted algebra. -/
abbrev liftedReplacement : DifferentialGradedModule.{u, uM} A ⥤
    DifferentialGradedModule.{u, max uA uM} (algebra.{u, uA, uM} A) :=
  moduleFunctor A ⋙ replacementFunctor (algebra A)

/-- The replacement functor with its action restricted back to the original DGA. -/
def replacement : DifferentialGradedModule.{u, uM} A ⥤
    DifferentialGradedModule.{u, max uA uM} A where
  obj M := (restrict A).obj (resolution A M).obj
  map f := (restrict A).map
    ((replacementFunctor (algebra A)).map ((moduleFunctor A).map f))
  map_id := by
    intro M
    change (restrict A).map
      ((replacementFunctor (algebra A)).map ((moduleFunctor A).map (𝟙 M))) = _
    calc
      (restrict A).map
          ((replacementFunctor (algebra A)).map ((moduleFunctor A).map (𝟙 M))) =
          (restrict A).map
            ((replacementFunctor (algebra A)).map (𝟙 ((moduleFunctor A).obj M))) := by
              rw [CategoryTheory.Functor.map_id]
      _ = (restrict A).map
            (𝟙 ((replacementFunctor (algebra A)).obj ((moduleFunctor A).obj M))) := by
              rw [CategoryTheory.Functor.map_id]
      _ = 𝟙 ((restrict A).obj (resolution A M).obj) := by
              rw [CategoryTheory.Functor.map_id]
              change 𝟙 ((restrict A).obj
                (PrivateConstruction.omegaObj (module A M))) =
                𝟙 ((restrict A).obj
                  (PrivateConstruction.omegaObj (module A M)))
              rfl
  map_comp := by
    intro M N P f g
    change (restrict A).map
        ((replacementFunctor (algebra A)).map ((moduleFunctor A).map (f ≫ g))) = _
    calc
      (restrict A).map
          ((replacementFunctor (algebra A)).map ((moduleFunctor A).map (f ≫ g))) =
          (restrict A).map
            ((replacementFunctor (algebra A)).map
              ((moduleFunctor A).map f ≫ (moduleFunctor A).map g)) := by
                rw [CategoryTheory.Functor.map_comp]
      _ = (restrict A).map
            (((replacementFunctor (algebra A)).map ((moduleFunctor A).map f)) ≫
              ((replacementFunctor (algebra A)).map ((moduleFunctor A).map g))) := by
                rw [CategoryTheory.Functor.map_comp]
      _ = (restrict A).map ((replacementFunctor (algebra A)).map ((moduleFunctor A).map f)) ≫
          (restrict A).map ((replacementFunctor (algebra A)).map ((moduleFunctor A).map g)) := by
            rw [CategoryTheory.Functor.map_comp]

/-- The resolving module with the original DGA's action through its explicit raising map. -/
abbrev obj (M : DifferentialGradedModule.{u, uM} A) :
    DifferentialGradedModule.{u, max uA uM} A := (replacement A).obj M

/-- The actual map on resolving objects, induced by relabelling every cycle and pair. -/
abbrev map {M N : DifferentialGradedModule.{u, uM} A} (f : M ⟶ N) :
    obj A M ⟶ obj A N := (replacement A).map f

/-- The explicit augmentation to the carrier lift of the original input module. -/
def π (M : DifferentialGradedModule.{u, uM} A) :
    obj A M ⟶ ulift.{u, uM, uA, max uA uM} M :=
  (restrict A).map (resolution A M).π ≫ (restrictModuleIso A M).hom

/-- The cell filtration of the common-universe resolving object. Its pieces are genuine shifts
of the regular module of the lifted algebra. -/
abbrev filtration (M : DifferentialGradedModule.{u, uM} A) :
    Filtration (algebra.{u, uA, uM} A) (resolution A M).obj :=
  (resolution A M).filtration

/-- Restriction evaluates the lifted action at the raised original scalar. -/
@[simp] theorem obj_smul (M : DifferentialGradedModule.{u, uM} A)
    (p i : ℤ) (x : (obj A M).X p) (a : A.X i) :
    (obj A M).smul p i x a =
      (resolution A M).obj.smul p i x ((algebraUp A).map i a) := rfl

/-- The augmentation retains the specified telescope quotient map degreewise. -/
@[simp] theorem π_apply (M : DifferentialGradedModule.{u, uM} A) (n : ℤ)
    (x : (obj A M).X n) : (π A M).hom n x = (resolution A M).π.hom n x := rfl

/-- Lower the augmentation to the original degree carrier, which may be in a smaller universe. -/
def augmentationLinear (M : DifferentialGradedModule.{u, uM} A) (n : ℤ) :
    (obj A M).X n →ₗ[R] M.X n := (down A M n).comp ((π A M).hom n)

@[simp] theorem augmentationLinear_d (M : DifferentialGradedModule.{u, uM} A)
    (n : ℤ) (x : (obj A M).X n) :
    augmentationLinear A M (n + 1) ((obj A M).d n x) =
      M.d n (augmentationLinear A M n x) :=
  congrArg ULift.down ((π A M).comm_d n x)

@[simp] theorem augmentationLinear_smul (M : DifferentialGradedModule.{u, uM} A)
    (p i : ℤ) (x : (obj A M).X p) (a : A.X i) :
    augmentationLinear A M (p + i) ((obj A M).smul p i x a) =
      M.smul p i (augmentationLinear A M p x) a :=
  congrArg ULift.down ((π A M).comm_smul p i x a)

/-- Naturality of the actual augmentation over the original DGA. -/
@[reassoc] theorem map_π {M N : DifferentialGradedModule.{u, uM} A} (f : M ⟶ N) :
    map A f ≫ π A N = π A M ≫ uliftHom.{u, uM, uA, max uA uM} f := by
  apply hom_ext
  intro n x
  exact congrArg (fun g ↦ g.hom n x)
    ((replacementAugmentation (algebra A)).naturality ((moduleFunctor A).map f))

/-- This law certifies the specified common-universe augmentation and supplies no data. -/
theorem resolution_quasiIso (M : DifferentialGradedModule.{u, uM} A) :
    quasiIso (algebra A) ((toK (algebra A)).map (resolution A M).π) :=
  (resolution A M).quasiIso_π

/-- The augmentation is quasi-isomorphic also with its action returned to the original DGA.
Restriction and the displayed comparison do not change its underlying cochain map. -/
theorem π_quasiIso (M : DifferentialGradedModule.{u, uM} A) :
    quasiIso A ((toK A).map (π A M)) := by
  intro n
  exact (resolution A M).quasiIso_π n

/-- The augmentation is a natural transformation to the specified carrier-lift functor. -/
def augmentation : replacement A ⟶ uliftFunctor.{u, uM, uA, max uA uM} A where
  app := π A
  naturality _ _ f := map_π A f

/-- Restriction along raising has an explicit inverse: restriction along lowering. Both
natural isomorphisms have identity maps on degree carriers. -/
def restrictEquivalence :
    DifferentialGradedModule.{u, max uA uM} (algebra.{u, uA, uM} A) ≌
      DifferentialGradedModule.{u, max uA uM} A where
  functor := restrict A
  inverse := (algebraDown.{u, uA, uM} A).restrictFunctor
  unitIso := NatIso.ofComponents (fun M ↦
    { hom := { hom := fun _ ↦ LinearMap.id
               comm_d := by intros; rfl
               comm_smul := by intros; rfl }
      inv := { hom := fun _ ↦ LinearMap.id
               comm_d := by intros; rfl
               comm_smul := by intros; rfl }
      hom_inv_id := by apply hom_ext; intros; rfl
      inv_hom_id := by apply hom_ext; intros; rfl })
    (by intro M N f; apply hom_ext; intros; rfl)
  counitIso := NatIso.ofComponents (fun M ↦
    { hom := { hom := fun _ ↦ LinearMap.id
               comm_d := by intros; rfl
               comm_smul := by intros; rfl }
      inv := { hom := fun _ ↦ LinearMap.id
               comm_d := by intros; rfl
               comm_smul := by intros; rfl }
      hom_inv_id := by apply hom_ext; intros; rfl
      inv_hom_id := by apply hom_ext; intros; rfl })
    (by intro M N f; apply hom_ext; intros; rfl)

/-- The equivalence witness uses the two explicitly defined restriction functors. -/
instance restrict_isEquivalence : (restrict.{u, uA, uM} A).IsEquivalence :=
  (restrictEquivalence A).isEquivalence_functor

instance restrict_preservesZeroMorphisms : (restrict.{u, uA, uM} A).PreservesZeroMorphisms where
  map_zero := by intros; rfl

/-- The filtration diagram after restriction, with its original consecutive inclusions. -/
abbrev restrictedDiagram (M : DifferentialGradedModule.{u, uM} A) :
    ℕ ⥤ DifferentialGradedModule.{u, max uA uM} A :=
  (filtration A M).toSequentialColimitFiltration.diagram ⋙ restrict A

/-- The actual filtration cocone after returning the action to the original DGA. -/
abbrev restrictedCocone (M : DifferentialGradedModule.{u, uM} A) :
    Cocone (restrictedDiagram A M) :=
  (restrict A).mapCocone (filtration A M).toSequentialColimitFiltration.cocone

/-- Descent comes from the explicit restriction equivalence and the existing telescope descent. -/
def restrictedIsColimit (M : DifferentialGradedModule.{u, uM} A) :
    IsColimit (restrictedCocone A M) :=
  isColimitOfPreserves (restrict A) (filtration A M).isColimit

/-- The actual successive pieces with their original-DGA action. -/
abbrev restrictedPiece (M : DifferentialGradedModule.{u, uM} A) (n : ℕ) :
    DifferentialGradedModule.{u, max uA uM} A :=
  (restrict A).obj ((filtration A M).piece n)

/-- Each full successive filtration row after restriction. -/
abbrev restrictedRow (M : DifferentialGradedModule.{u, uM} A) (n : ℕ) :
    ShortComplex (DifferentialGradedModule.{u, max uA uM} A) :=
  ((filtration A M).toSequentialFiltration.pieceShortComplex n).map (restrict A)

/-- Restriction preserves the displayed short exact rows. -/
theorem restrictedRow_shortExact (M : DifferentialGradedModule.{u, uM} A) (n : ℕ) :
    (restrictedRow A M n).ShortExact :=
  ((filtration A M).shortExact n).map_of_exact (restrict A)

/-- A graded retraction restricts to a graded retraction over the original DGA. -/
theorem restrict_admissible {P Q : DifferentialGradedModule.{u, max uA uM} (algebra A)}
    (f : P ⟶ Q) (hf : IsAdmissibleMono f) : IsAdmissibleMono ((restrict A).map f) := by
  obtain ⟨r, hr⟩ := (isAdmissibleMono_iff_exists_retraction f).1 hf
  apply (isAdmissibleMono_iff_exists_retraction ((restrict A).map f)).2
  refine ⟨{ hom := r.hom
            comm_smul := fun p i x a ↦ r.comm_smul p i x ((algebraUp A).map i a) }, ?_⟩
  apply Graded.hom_ext
  intro n
  exact congrArg (fun g ↦ g.hom n) hr

/-- Every restricted filtration inclusion is admissible for the original graded action. -/
theorem restrictedStep_admissible (M : DifferentialGradedModule.{u, uM} A) (n : ℕ) :
    IsAdmissibleMono ((restrict A).map ((filtration A M).step n)) :=
  restrict_admissible A _ ((filtration A M).step_mem n)

/-- The zero filtration stage stays zero. -/
theorem restrictedStageZero (M : DifferentialGradedModule.{u, uM} A) :
    IsZero ((restrictedDiagram A M).obj 0) :=
  Functor.map_isZero (restrict A) (filtration A M).stageZero

/-- Each restricted piece is a coproduct of restricted genuine regular cells. -/
def restrictedPieceIso (M : DifferentialGradedModule.{u, uM} A) (n : ℕ) :
    restrictedPiece A M n ≅ ∐ fun i : ((filtration A M).pieceData n).index ↦
      (restrict A).obj (regularCell A (((filtration A M).pieceData n).degree i)) :=
  (restrict A).mapIso ((filtration A M).pieceData n).iso ≪≫
    PreservesCoproduct.iso (restrict A) _

/-- Every summand is the specified carrier lift of an original regular shift. The construction
never requires `A.regularModule` in a module universe smaller than that of `A`. -/
def restrictedSummandIso (M : DifferentialGradedModule.{u, uM} A) (n : ℕ)
    (i : ((filtration A M).pieceData n).index) :
    (restrict A).obj (regularCell A (((filtration A M).pieceData n).degree i)) ≅
      ulift.{u, uA, uA, max uA uM}
        (shift A.regularModule (((filtration A M).pieceData n).degree i)) :=
  restrictedRegularCellIso A _

/-- The property of being a coproduct of lifted regular shifts over the original DGA,
expressed using the explicit inverse restriction. This uses no smallness assumption on `A`. -/
def IsCoproductOfLiftedShifts : ObjectProperty (DifferentialGradedModule.{u, max uA uM} A) :=
  fun P ↦ IsCoproductOfShifts (algebra.{u, uA, uM} A)
    ((algebraDown.{u, uA, uM} A).restrictModule P)

/-- Restricting and then extending a successive piece keeps its actual cell presentation. -/
def restrictedPieceData (M : DifferentialGradedModule.{u, uM} A) (n : ℕ) :
    Piece (algebra A)
      ((algebraDown.{u, uA, uM} A).restrictModule (restrictedPiece A M n)) :=
  (filtration A M).pieceData n

/-- Compare the restricted sequence with the sequence formed from its consecutive maps.
Both directions have identity components. -/
def restrictedSequenceIso (M : DifferentialGradedModule.{u, uM} A) :
    Functor.ofSequence (fun n ↦ (restrict A).map ((filtration A M).step n)) ≅
      restrictedDiagram A M := by
  let t : Functor.ofSequence (fun n ↦ (restrict A).map ((filtration A M).step n)) ⟶
      restrictedDiagram A M :=
    NatTrans.ofSequence (fun _ ↦ 𝟙 _) (by
      intro n
      rw [Functor.ofSequence_map_homOfLE_succ]
      change (restrict A).map ((filtration A M).step n) ≫ 𝟙 _ =
        𝟙 _ ≫ (restrict A).map
          ((Functor.ofSequence ((filtration A M).step)).map (homOfLE (n.le_add_right 1)))
      rw [Functor.ofSequence_map_homOfLE_succ, Category.comp_id, Category.id_comp]
      rfl)
  exact NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ t.naturality f)

/-- The full sequential filtration over the original DGA. The colimit descent, projections
and piece presentations all come from the specified lifted filtration and explicit restriction. -/
def restrictedFiltration (M : DifferentialGradedModule.{u, uM} A) :
    SequentialFiltration (obj A M) (admissibleMonomorphisms A)
      (IsCoproductOfLiftedShifts.{u, uA, uM} A) where
  stage n := (restrict A).obj ((filtration A M).stage n)
  step n := (restrict A).map ((filtration A M).step n)
  toCocone := ((Cocone.precompose (restrictedSequenceIso A M).hom).obj
    (restrictedCocone A M)).ι
  isColimit := (IsColimit.precomposeHomEquiv (restrictedSequenceIso A M)
    (restrictedCocone A M)).symm (restrictedIsColimit A M)
  stageZero := restrictedStageZero A M
  piece := restrictedPiece A M
  projection n := (restrict A).map ((filtration A M).projection n)
  zero_comp n := by
    exact (restrict A).congr_map ((filtration A M).zero_comp n)
  shortExact := restrictedRow_shortExact A M
  step_mem := restrictedStep_admissible A M
  piece_mem n := ⟨restrictedPieceData A M n⟩

end DifferentialGradedModule.PropertyP.UniverseLift
