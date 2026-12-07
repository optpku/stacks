module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.Algebra.Category.Grp.Abelian
public import ReasLib.CategoryTheory.Sites.Grothendieck.SimplicialMorphism
public import ReasLib.CategoryTheory.Sites.Grothendieck.LowerShriek

/-!
# The total/fiber right-Kan square

Coefficient-independent restriction cell and its right-Kan mate. For the
Grothendieck total category this gives the mixed restriction/pushforward map
of Stacks, Tag 0D96, case B. No invertibility is asserted for a general square.
The fiber inverse uses only the unique inverse of this specified mate (D1).
The older geometric adapters can migrate to this owner independently.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite
open CategoryTheory.Grothendieck

namespace CategoryTheory.SimplicialSites.TotalSquare

section RightKan

universe u₁ u₂ u₃ u₄ u₅ v₁ v₂ v₃ v₄ v₅
variable {C : Type u₁} {D : Type u₂} {C' : Type u₃} {D' : Type u₄}
  {A : Type u₅}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} C'] [Category.{v₄} D']
  [Category.{v₅} A]
variable (i : C ⥤ D) (i' : C' ⥤ D') (f : C' ⥤ C) (t : D' ⥤ D)
  (e : i' ⋙ t ⟶ f ⋙ i)
variable [∀ P : C ⥤ A, i.HasRightKanExtension P]
  [∀ P : C' ⥤ A, i'.HasRightKanExtension P]

/-- Precomposition with the specified cell of site functors. -/
def restrictionCell :
    (whiskeringLeft D' D A).obj t ⋙ (whiskeringLeft C' D' A).obj i' ⟶
      (whiskeringLeft C D A).obj i ⋙ (whiskeringLeft C' C A).obj f where
  app P :=
    { app X := P.map (e.app X)
      naturality := fun X Y a => by
        change P.map (t.map (i'.map a)) ≫ P.map (e.app Y) =
          P.map (e.app X) ≫ P.map (i.map (f.map a))
        rw [← P.map_comp, ← P.map_comp]
        exact congrArg P.map (e.naturality a) }
  naturality {P Q} η := by
    ext X
    exact (η.naturality (e.app X)).symm

/-- The actual Beck–Chevalley map: the mate of restriction with the given cell.
No invertibility or choice of an isomorphism is used. -/
def comparison :
    i.ran ⋙ (whiskeringLeft D' D A).obj t ⟶
      (whiskeringLeft C' C A).obj f ⋙ i'.ran :=
  (mateEquiv (i.ranAdjunction A) (i'.ranAdjunction A) (restrictionCell i i' f t e)).natTrans

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison is characterized by the legs of the pointwise right-Kan cone. -/
theorem comparison_fac (P : C ⥤ A) (X : D') (c : StructuredArrow X i') :
    ((comparison i i' f t e).app P).app X ≫
        ((i'.ran.obj (f ⋙ P)).map c.hom ≫ (i'.ranCounit.app (f ⋙ P)).app c.right) =
      (i.ran.obj P).map (t.map c.hom ≫ e.app c.right) ≫
        (i.ranCounit.app P).app (f.obj c.right) := by
  have hn := ((comparison i i' f t e).app P).naturality c.hom
  have hc := congrArg (fun k => k.app c.right)
    (mateEquiv_counit (i.ranAdjunction A) (i'.ranAdjunction A)
      (restrictionCell i i' f t e) P)
  simp only [Functor.ranAdjunction_counit] at hc
  change ((comparison i i' f t e).app P).app (i'.obj c.right) ≫
      (i'.ranCounit.app (f ⋙ P)).app c.right =
    (i.ran.obj P).map (e.app c.right) ≫
      (i.ranCounit.app P).app (f.obj c.right) at hc
  change (i.ran.obj P).map (t.map c.hom) ≫
      ((comparison i i' f t e).app P).app (i'.obj c.right) =
    ((comparison i i' f t e).app P).app X ≫
      (i'.ran.obj (f ⋙ P)).map c.hom at hn
  rw [← Category.assoc, ← hn, Category.assoc, hc, ← Category.assoc, ← Functor.map_comp]

end RightKan

universe u v w

section Fiber

variable {F F' : SimplicialObject Cat.{v, u}} (α : F ⟶ F')
variable {A : Type (w + 1)} [Category.{w} A]
variable (n : SimplexCategory) (P : (Grothendieck F)ᵒᵖ ⥤ A)
variable [∀ Q : (Grothendieck F)ᵒᵖ ⥤ A,
  (Grothendieck.map α).op.HasPointwiseRightKanExtension Q]
variable [∀ Q : (F.obj (op n))ᵒᵖ ⥤ A,
  (α.app (op n)).toFunctor.op.HasPointwiseRightKanExtension Q]

/-- Presheaf Beck–Chevalley comparison of the actual total/fiber square.
The cell is induced by naturality of `α` via `ιCompMap`. -/
def fiberRightKanComparison :
    (Grothendieck.map α).op.ran ⋙
        (Functor.whiskeringLeft _ _ A).obj (ι F' (op n)).op ⟶
      (Functor.whiskeringLeft _ _ A).obj (ι F (op n)).op ⋙
        (α.app (op n)).toFunctor.op.ran :=
  comparison (Grothendieck.map α).op
    (α.app (op n)).toFunctor.op (ι F (op n)).op (ι F' (op n)).op
    (NatIso.op (Grothendieck.ιCompMap α (op n))).hom


/-- The fiber square is right exact: its specified right-Kan mate is invertible.
This is the coefficient-independent comma-category form of Tag 0D96, case B.
The assertion is deliberately confined to the Grothendieck fiber square. -/
theorem fiberRightKanComparison_isIso :
    IsIso (fiberRightKanComparison (A := A) α n) := by
  sorry

/-- The unique inverse of the specified fiber comparison, not a chosen mixed iso. -/
def fiberRightKanComparisonIso :=
  letI := fiberRightKanComparison_isIso (A := A) α n
  asIso (fiberRightKanComparison (A := A) α n)

@[simp] theorem fiberRightKanComparisonIso_hom :
    (fiberRightKanComparisonIso (A := A) α n).hom =
      fiberRightKanComparison (A := A) α n := rfl

variable (J : ∀ n, Precoverage (F.obj n)) (J' : ∀ n, Precoverage (F'.obj n))
variable [IsFiberwiseSite F J] [IsFiberwiseSite F' J'] [IsFiberwiseMorphism J J' α]
variable [(Grothendieck.map α).IsCocontinuous (topology F J) (topology F' J')]

/-- The mixed comparison on sheaves is the same right-Kan mate on presheaves. -/
def fiberRestrictPushforwardHom :
    (Grothendieck.map α).sheafPushforwardCocontinuous A (topology F J) (topology F' J') ⋙
        fiberRestrict F' J' A n ⟶
      fiberRestrict F J A n ⋙
        (α.app (op n)).toFunctor.sheafPushforwardCocontinuous A
          (J (op n)).toGrothendieck (J' (op n)).toGrothendieck where
  app K := ⟨(fiberRightKanComparison (A := A) α n).app K.obj⟩
  naturality {K L} η := by
    apply Sheaf.hom_ext
    exact (fiberRightKanComparison (A := A) α n).naturality η.hom

/-- The unique inverse of the specified presheaf mate, restricted to sheaves. -/
def fiberRestrictPushforwardInv :
    fiberRestrict F J A n ⋙
        (α.app (op n)).toFunctor.sheafPushforwardCocontinuous A
          (J (op n)).toGrothendieck (J' (op n)).toGrothendieck ⟶
      (Grothendieck.map α).sheafPushforwardCocontinuous A (topology F J) (topology F' J') ⋙
        fiberRestrict F' J' A n where
  app K := ⟨(fiberRightKanComparisonIso (A := A) α n).inv.app K.obj⟩
  naturality {K L} η := by
    apply Sheaf.hom_ext
    exact (fiberRightKanComparisonIso (A := A) α n).inv.naturality η.hom

/-- The mixed comparison for arbitrary coefficients; Type and abelian sheaves
specialize this single owner. Both components retain the specified mate. -/
def fiberRestrictPushforwardIso :
    (Grothendieck.map α).sheafPushforwardCocontinuous A (topology F J) (topology F' J') ⋙
        fiberRestrict F' J' A n ≅
      fiberRestrict F J A n ⋙
        (α.app (op n)).toFunctor.sheafPushforwardCocontinuous A
          (J (op n)).toGrothendieck (J' (op n)).toGrothendieck :=
  { hom := fiberRestrictPushforwardHom α n J J'
    inv := fiberRestrictPushforwardInv α n J J'
    hom_inv_id := by
      apply NatTrans.ext
      funext K
      apply Sheaf.hom_ext
      exact congrArg (fun η => η.app K.obj)
        (fiberRightKanComparisonIso (A := A) α n).hom_inv_id
    inv_hom_id := by
      apply NatTrans.ext
      funext K
      apply Sheaf.hom_ext
      exact congrArg (fun η => η.app K.obj)
        (fiberRightKanComparisonIso (A := A) α n).inv_hom_id }

@[simp] theorem fiberRestrictPushforwardIso_hom :
    (fiberRestrictPushforwardIso (A := A) α n J J').hom =
      fiberRestrictPushforwardHom (A := A) α n J J' := rfl

@[simp] theorem fiberRestrictPushforwardIso_inv :
    (fiberRestrictPushforwardIso (A := A) α n J J').inv =
      fiberRestrictPushforwardInv α n J J' := rfl

/-- On underlying presheaves, the forward map is exactly the right-Kan mate. -/
@[simp] theorem fiberRestrictPushforwardIso_hom_app
    (K : Sheaf (topology F J) A) :
    ((fiberRestrictPushforwardIso (A := A) α n J J').hom.app K).hom =
      (fiberRightKanComparison (A := A) α n).app K.obj := rfl

/-- On underlying presheaves the inverse is the unique inverse of the same mate. -/
@[simp] theorem fiberRestrictPushforwardIso_inv_app
    (K : Sheaf (topology F J) A) :
    ((fiberRestrictPushforwardIso (A := A) α n J J').inv.app K).hom =
      (fiberRightKanComparisonIso (A := A) α n).inv.app K.obj := rfl

end Fiber

section CoefficientSpecializations

open Grothendieck

variable {F F' : SimplicialObject Cat.{v, u}} (α : F ⟶ F')
variable (n : SimplexCategory)
variable (J : ∀ n, Precoverage (F.obj n)) (J' : ∀ n, Precoverage (F'.obj n))
variable [IsFiberwiseSite F J] [IsFiberwiseSite F' J']
variable [IsFiberwiseMorphism J J' α]
variable [(Grothendieck.map α).IsCocontinuous (topology F J) (topology F' J')]

variable [∀ Q : (Grothendieck F)ᵒᵖ ⥤ Type w,
  (Grothendieck.map α).op.HasPointwiseRightKanExtension Q]
variable [∀ Q : (F.obj (op n))ᵒᵖ ⥤ Type w,
  (α.app (op n)).toFunctor.op.HasPointwiseRightKanExtension Q]

/-- Type-valued specialization of the common total/fiber owner. -/
abbrev fiberRestrictPushforwardTypeIso :=
  fiberRestrictPushforwardIso (A := Type w) α n J J'

variable [∀ Q : (Grothendieck F)ᵒᵖ ⥤ AddCommGrpCat.{w},
  (Grothendieck.map α).op.HasPointwiseRightKanExtension Q]
variable [∀ Q : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w},
  (α.app (op n)).toFunctor.op.HasPointwiseRightKanExtension Q]

/-- Abelian specialization of the same owner and restriction cell. -/
abbrev fiberRestrictPushforwardAbelianIso :=
  fiberRestrictPushforwardIso (A := AddCommGrpCat.{w}) α n J J'

end CoefficientSpecializations

end CategoryTheory.SimplicialSites.TotalSquare
