module

public import ReasLib.CategoryTheory.Triangulated.TStructure.TruncGE.Sequence.Functoriality
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Shift
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Presentation.Transport.Tower

@[expose] public section

/-!
# Canonical Cones over Sequential Lower Truncations

The canonical projections `X ⟶ (t.truncGE (p n)).obj X` form a natural
transformation of inverse systems and hence a cone over the selected
lower-truncation sequence.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory.Triangulated.TStructure.TruncGE.Sequence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

noncomputable section

/-- The successor compatibility equation for the canonical maps from an
object to its selected lower truncations. -/
theorem πApp_naturality (t : TStructure C) (X : C) (p : ℕ → ℤ)
    (hp : Antitone p) (n : ℕ) :
    ((Functor.const ℕᵒᵖ).obj X).map
          (homOfLE (Nat.le_add_right n 1)).op ≫
        (t.truncGEπ (p n)).app X =
      (t.truncGEπ (p (n + 1))).app X ≫
        (ofAntitone t X p hp).stepMap n := by
  change 𝟙 X ≫ (t.truncGEπ (p n)).app X =
    (t.truncGEπ (p (n + 1))).app X ≫
      (Functor.ofOpSequence (step t X p hp)).map
        (homOfLE (Nat.le_add_right n 1)).op
  rw [Functor.ofOpSequence_map_homOfLE_succ]
  exact (Category.id_comp _).trans
    (t.π_natTransTruncGEOfLE_app (p (n + 1)) (p n) (hp (Nat.le_succ n)) X).symm

/-- The canonical natural transformation from the constant inverse system at
an object to its selected lower-truncation sequence. -/
@[stacks 0H72]
def πApp (t : TStructure C) (X : C) (p : ℕ → ℤ)
    (hp : Antitone p) :
    (Functor.const ℕᵒᵖ).obj X ⟶ ofAntitone t X p hp :=
  NatTrans.ofOpSequence (fun n ↦ (t.truncGEπ (p n)).app X)
    (πApp_naturality t X p hp)

/-- The `n`th component of the canonical transformation is the lower
truncation projection at `p n`. -/
@[simp, stacks 0H72]
theorem πApp_app (t : TStructure C) (X : C) (p : ℕ → ℤ)
    (hp : Antitone p) (n : ℕ) :
    (πApp t X p hp).app (op n) = (t.truncGEπ (p n)).app X := rfl

/-- The canonical maps from an object to its lower truncations commute with
every transition, not only successor transitions. -/
@[reassoc (attr := simp)]
theorem πApp_comp_transitionMap (t : TStructure C) (X : C)
    (p : ℕ → ℤ) (hp : Antitone p) {m n : ℕ} (h : m ≤ n) :
    (πApp t X p hp).app (op n) ≫
        (ofAntitone t X p hp).transitionMap h =
      (πApp t X p hp).app (op m) := by
  exact ((πApp t X p hp).naturality (homOfLE h).op).symm.trans (Category.id_comp _)

/-- The canonical transformations to lower-truncation sequences are natural
in the original object. -/
@[reassoc, stacks 0H72]
theorem π_naturality (t : TStructure C) {X Y : C} (f : X ⟶ Y)
    (p : ℕ → ℤ) (hp : Antitone p) :
    (Functor.const ℕᵒᵖ).map f ≫ πApp t Y p hp =
      πApp t X p hp ≫ map t f p hp := by
  ext n
  change f ≫ (t.truncGEπ (p n.unop)).app Y =
    (t.truncGEπ (p n.unop)).app X ≫ (t.truncGE (p n.unop)).map f
  exact (t.truncGEπ (p n.unop)).naturality f

/-- The canonical maps to all selected lower truncations, natural in the
input object. -/
@[stacks 0H72]
def π (t : TStructure C) (p : ℕ → ℤ) (hp : Antitone p) :
    Functor.const ℕᵒᵖ ⟶ functor t p hp where
  app X := πApp t X p hp
  naturality _ _ f := π_naturality t f p hp

/-- Evaluating the global canonical transformation at an object gives its
canonical transformation of inverse systems. -/
@[simp, stacks 0H72]
theorem π_app (t : TStructure C) (X : C) (p : ℕ → ℤ)
    (hp : Antitone p) :
    (π t p hp).app X = πApp t X p hp := rfl

/-- A component of the global canonical transformation is the corresponding
lower-truncation projection. -/
@[simp, stacks 0H72]
theorem π_app_app (t : TStructure C) (X : C) (p : ℕ → ℤ)
    (hp : Antitone p) (n : ℕ) :
    ((π t p hp).app X).app (op n) = (t.truncGEπ (p n)).app X := rfl

/-- The canonical cone from an object to its selected lower-truncation
inverse system. -/
@[stacks 0H72]
def cone (t : TStructure C) (X : C) (p : ℕ → ℤ)
    (hp : Antitone p) : Cone (ofAntitone t X p hp) :=
  Cone.mk X (πApp t X p hp)

/-- The point of the canonical lower-truncation cone is the original object. -/
@[simp, stacks 0H72]
theorem cone_pt (t : TStructure C) (X : C) (p : ℕ → ℤ)
    (hp : Antitone p) :
    (cone t X p hp).pt = X := rfl

/-- A leg of the canonical cone is the corresponding lower-truncation
projection. -/
@[simp, stacks 0H72]
theorem cone_π_app (t : TStructure C) (X : C) (p : ℕ → ℤ)
    (hp : Antitone p) (n : ℕ) :
    (cone t X p hp).π.app (op n) = (t.truncGEπ (p n)).app X := rfl

/-- The compatibility equation defining the canonical morphism between
lower-truncation cones. -/
@[reassoc, stacks 0H72]
theorem coneMap_w (t : TStructure C) {X Y : C} (f : X ⟶ Y)
    (p : ℕ → ℤ) (hp : Antitone p) (n : ℕ) :
    f ≫ (cone t Y p hp).π.app (op n) =
      (cone t X p hp).π.app (op n) ≫ (map t f p hp).app (op n) := by
  change f ≫ (t.truncGEπ (p n)).app Y =
    (t.truncGEπ (p n)).app X ≫ (t.truncGE (p n)).map f
  exact (t.truncGEπ (p n)).naturality f

/-- A morphism induces the canonical morphism from the postcomposed source
cone to the target lower-truncation cone. -/
@[stacks 0H72]
def coneMap (t : TStructure C) {X Y : C} (f : X ⟶ Y)
    (p : ℕ → ℤ) (hp : Antitone p) :
    (Cone.postcompose (map t f p hp)).obj (cone t X p hp) ⟶
      cone t Y p hp where
  hom := f
  w j := coneMap_w t f p hp j.unop

/-- The apex map of the canonical cone morphism is the original morphism. -/
@[simp, stacks 0H72]
theorem coneMap_hom (t : TStructure C) {X Y : C} (f : X ⟶ Y)
    (p : ℕ → ℤ) (hp : Antitone p) :
    (coneMap t f p hp).hom = f := rfl

/-- The specified cone over the tower with cutoffs `c - n`. -/
def offsetCone (t : TStructure C) (X : C) (c : ℤ) : Cone (offsetTower t X c) :=
  cone t X (offsetIndex c) (offsetIndex_antitone c)

@[simp]
theorem offsetCone_pt (t : TStructure C) (X : C) (c : ℤ) :
    (offsetCone t X c).pt = X := rfl

@[simp]
theorem offsetCone_π_app (t : TStructure C) (X : C) (c : ℤ) (n : ℕ) :
    (offsetCone t X c).π.app (op n) = (t.truncGEπ (c - (n : ℤ))).app X := rfl

/-- Equality transport of towers carries the actual truncation projections. -/
@[reassoc]
theorem π_comp_congrIso_hom (t : TStructure C) (X : C) (p q : ℕ → ℤ)
    (hp : Antitone p) (hq : Antitone q) (h : p = q) (i : ℕ) :
    (cone t X p hp).π.app (op i) ≫ (congrIso t X p q hp hq h).hom.app (op i) =
      (cone t X q hq).π.app (op i) := by
  subst q
  simp [congrIso]

set_option backward.isDefEq.respectTransparency false in
/-- All cone legs, including the truncation projection itself, commute with
the specified finite-tail reindexing. -/
@[reassoc]
theorem shift_π_comp_reindexIso_hom (t : TStructure C) (X : C) (p q : ℕ → ℤ)
    (hp : Antitone p) (hq : Antitone q) (n : ℕ)
    (h : ∀ i, p (n + i) = q i) (i : ℕ) :
    ((cone t X p hp).shift n).π.app (op i) ≫
        (reindexIso t X p q hp hq n h).hom.app (op i) =
      (cone t X q hq).π.app (op i) := by
  simp only [reindexIso, Iso.trans_hom, NatTrans.comp_app, shiftIso_hom_app,
    Category.id_comp, Category.comp_id]
  exact π_comp_congrIso_hom t X _ q
    (fun _ _ hij ↦ hp (Nat.add_le_add_left hij n)) hq (funext h) i

set_option backward.isDefEq.respectTransparency false in
/-- The inverse reindexing likewise retains the specified cone legs. -/
@[reassoc]
theorem π_comp_reindexIso_inv (t : TStructure C) (X : C) (p q : ℕ → ℤ)
    (hp : Antitone p) (hq : Antitone q) (n : ℕ)
    (h : ∀ i, p (n + i) = q i) (i : ℕ) :
    (cone t X q hq).π.app (op i) ≫
        (reindexIso t X p q hp hq n h).inv.app (op i) =
      ((cone t X p hp).shift n).π.app (op i) := by
  rw [← shift_π_comp_reindexIso_hom t X p q hp hq n h i]
  simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Transport a tail comparison to the tower with the equal cutoff function `q`.
The isomorphism is the specified reindexing, and the product is explicit. -/
def reindexComparison (t : TStructure C) (X : C) (p q : ℕ → ℤ)
    (hp : Antitone p) (hq : Antitone q) (n : ℕ)
    (h : ∀ i, p (n + i) = q i) {L : C} {c : X ⟶ L}
    (A : HomotopyLimit.Comparison ((cone t X p hp).shift n) c)
    (Q : LimitCone (Discrete.functor (ofAntitone t X q hq).family)) :
    HomotopyLimit.Comparison (cone t X q hq) c :=
  HomotopyLimit.Comparison.ofPresentation
    (A.presentation.ofTowerIso (reindexIso t X p q hp hq n h) Q) (by
      intro i
      rw [HomotopyLimit.Presentation.ofTowerIso_stageProjection, ← Category.assoc,
        A.comp_stageProjection]
      exact shift_π_comp_reindexIso_hom t X p q hp hq n h i)

set_option backward.isDefEq.respectTransparency false in
/-- Transport in the reverse direction through that same specified reindexing. -/
def ofReindexComparison (t : TStructure C) (X : C) (p q : ℕ → ℤ)
    (hp : Antitone p) (hq : Antitone q) (n : ℕ)
    (h : ∀ i, p (n + i) = q i) {L : C} {c : X ⟶ L}
    (A : HomotopyLimit.Comparison (cone t X q hq) c)
    (Q : LimitCone (Discrete.functor ((ofAntitone t X p hp).shift n).family)) :
    HomotopyLimit.Comparison ((cone t X p hp).shift n) c :=
  HomotopyLimit.Comparison.ofPresentation
    (A.presentation.ofTowerIso (reindexIso t X p q hp hq n h).symm Q) (by
      intro i
      rw [HomotopyLimit.Presentation.ofTowerIso_stageProjection, ← Category.assoc,
        A.comp_stageProjection]
      exact π_comp_reindexIso_inv t X p q hp hq n h i)

end

end CategoryTheory.Triangulated.TStructure.TruncGE.Sequence
