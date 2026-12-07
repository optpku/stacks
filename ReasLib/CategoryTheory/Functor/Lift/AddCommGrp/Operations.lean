module

public import Mathlib.Algebra.Group.Ext
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import ReasLib.CategoryTheory.Functor.Lift.AddCommGrp

/-!
# Operation presentations of additive commutative group functor lifts

This module records the usual `0`, `-`, and `+` presentations of an additive commutative group
structure on a fixed type-valued functor.  Each presentation is equivalent to a lift through
`forget AddCommGrpCat`; no site or sheaf structure is involved.
-/

@[expose] public section

open CategoryTheory

universe w u v

/-- Natural `0`, `-`, and `+` operations on a type-valued functor satisfying the additive
commutative group axioms pointwise. -/
structure CompatibleAddCommGroupMaps {C : Type u} [Category.{w} C] (F : C ⥤ Type v) where
  /-- The zero section as a map from the singleton-valued functor. -/
  zero : ((Functor.const C).obj (PUnit : Type v) : C ⥤ Type v) ⟶ F
  /-- The additive inverse map. -/
  neg : F ⟶ F
  /-- The addition map. -/
  add : F ⨯ F ⟶ F
  /-- Zero is a left identity on every value of the functor. -/
  zero_add (c : C) (x : F.obj c) :
    add.app c (FunctorToTypes.prodMk (zero.app c PUnit.unit) x) = x
  /-- Zero is a right identity on every value of the functor. -/
  add_zero (c : C) (x : F.obj c) :
    add.app c (FunctorToTypes.prodMk x (zero.app c PUnit.unit)) = x
  /-- Addition is associative on every value of the functor. -/
  add_assoc (c : C) (x y z : F.obj c) :
    add.app c (FunctorToTypes.prodMk (add.app c (FunctorToTypes.prodMk x y)) z) =
      add.app c (FunctorToTypes.prodMk x (add.app c (FunctorToTypes.prodMk y z)))
  /-- Every section has a left additive inverse. -/
  add_left_neg (c : C) (x : F.obj c) :
    add.app c (FunctorToTypes.prodMk (neg.app c x) x) = zero.app c PUnit.unit
  /-- Addition is commutative on every value of the functor. -/
  add_comm (c : C) (x y : F.obj c) :
    add.app c (FunctorToTypes.prodMk x y) = add.app c (FunctorToTypes.prodMk y x)

/-- Natural `0`, `-`, and `+` operations together with the pointwise additive commutative groups
that they define. -/
structure CompatibleAddCommGroupMapStructure {C : Type u} [Category.{w} C]
    (F : C ⥤ Type v) where
  /-- The zero section as a map from the singleton-valued functor. -/
  zero : ((Functor.const C).obj (PUnit : Type v) : C ⥤ Type v) ⟶ F
  /-- The additive inverse map. -/
  neg : F ⟶ F
  /-- The addition map. -/
  add : F ⨯ F ⟶ F
  /-- The pointwise additive commutative group structures. -/
  addCommGroup (c : C) : AddCommGroup (F.obj c)
  /-- The zero map agrees with the pointwise zero. -/
  zero_eq (c : C) : zero.app c PUnit.unit = (addCommGroup c).zero
  /-- The inverse map agrees with the pointwise additive inverse. -/
  neg_eq (c : C) (x : F.obj c) : neg.app c x = (addCommGroup c).neg x
  /-- The addition map agrees with pointwise addition. -/
  add_eq (c : C) (x y : F.obj c) :
    add.app c (FunctorToTypes.prodMk x y) = (addCommGroup c).add x y

/-- An addition map together with the pointwise additive commutative groups it defines. -/
structure CompatibleAdditionMapStructure {C : Type u} [Category.{w} C] (F : C ⥤ Type v) where
  /-- The addition map. -/
  add : F ⨯ F ⟶ F
  /-- The pointwise additive commutative group structures. -/
  addCommGroup (c : C) : AddCommGroup (F.obj c)
  /-- The addition map agrees with pointwise addition. -/
  add_eq (c : C) (x y : F.obj c) :
    add.app c (FunctorToTypes.prodMk x y) = (addCommGroup c).add x y

namespace CategoryTheory.FunctorToTypes

variable {C : Type u} [Category.{w} C] {F G : C ⥤ Type v}

/-- The canonical product comparison sends `prodMk x y` to `(x, y)`. -/
@[simp]
theorem binaryProductIso_hom_app_prodMk (c : C) (x : F.obj c) (y : G.obj c) :
    (binaryProductIso F G).hom.app c (prodMk x y) = (x, y) := by
  simp [prodMk]

/-- Functorial maps send product pairs to the pairs of their images. -/
@[simp]
theorem prod_map_prodMk {c d : C} (f : c ⟶ d) (x : F.obj c) (y : G.obj c) :
    (F ⨯ G).map f (prodMk x y) = prodMk (F.map f x) (G.map f y) := by
  exact (types_congr_hom ((binaryProductIso F G).inv.naturality f) (x, y)).symm

end CategoryTheory.FunctorToTypes

namespace CompatibleAddCommGroupStructure

variable {C : Type u} [Category.{w} C] {F : C ⥤ Type v}

/-- Compatible pointwise structures are determined by their pointwise groups. -/
@[ext]
theorem ext {hF hG : CompatibleAddCommGroupStructure F}
    (h : hF.addCommGroup = hG.addCommGroup) : hF = hG := by
  cases hF
  cases hG
  cases h
  rfl

/-- The zero natural transformation determined by a compatible pointwise group structure. -/
def zeroNatTrans (hF : CompatibleAddCommGroupStructure F) :
    ((Functor.const C).obj (PUnit : Type v) : C ⥤ Type v) ⟶ F where
  app c := ↾fun _ => (hF.addCommGroup c).zero
  naturality := by
    intro c d f
    ext x
    exact (hF.toAddCommGrpCatMap f).hom.map_zero.symm

/-- The negation natural transformation determined by a compatible pointwise group structure. -/
def negNatTrans (hF : CompatibleAddCommGroupStructure F) : F ⟶ F where
  app c := ↾(hF.addCommGroup c).neg
  naturality := by
    intro c d f
    ext x
    exact ((hF.toAddCommGrpCatMap f).hom.map_neg x).symm

/-- The addition natural transformation on the explicit pointwise product functor. -/
def addNatTrans (hF : CompatibleAddCommGroupStructure F) :
    FunctorToTypes.prod F F ⟶ F where
  app c := ↾fun z => (hF.addCommGroup c).add z.1 z.2
  naturality := by
    intro c d f
    ext x
    exact (hF.map_add f x.1 x.2).symm

/-- The pointwise-axiom presentation determined by compatible pointwise groups. -/
noncomputable def toCompatibleAddCommGroupMaps (hF : CompatibleAddCommGroupStructure F) :
    CompatibleAddCommGroupMaps F where
  zero := hF.zeroNatTrans
  neg := hF.negNatTrans
  add := (FunctorToTypes.binaryProductIso F F).hom ≫ hF.addNatTrans
  zero_add := by
    intro c x
    letI := hF.addCommGroup c
    simp only [NatTrans.comp_app, types_comp_apply,
      FunctorToTypes.binaryProductIso_hom_app_prodMk]
    exact zero_add x
  add_zero := by
    intro c x
    letI := hF.addCommGroup c
    simp only [NatTrans.comp_app, types_comp_apply,
      FunctorToTypes.binaryProductIso_hom_app_prodMk]
    exact add_zero x
  add_assoc := by
    intro c x y z
    letI := hF.addCommGroup c
    simp only [NatTrans.comp_app, types_comp_apply,
      FunctorToTypes.binaryProductIso_hom_app_prodMk]
    exact add_assoc x y z
  add_left_neg := by
    intro c x
    letI := hF.addCommGroup c
    simp only [NatTrans.comp_app, types_comp_apply,
      FunctorToTypes.binaryProductIso_hom_app_prodMk]
    exact neg_add_cancel x
  add_comm := by
    intro c x y
    letI := hF.addCommGroup c
    simp only [NatTrans.comp_app, types_comp_apply,
      FunctorToTypes.binaryProductIso_hom_app_prodMk]
    exact add_comm x y

/-- The map-and-structure presentation determined by compatible pointwise groups. -/
noncomputable def toCompatibleAddCommGroupMapStructure
    (hF : CompatibleAddCommGroupStructure F) : CompatibleAddCommGroupMapStructure F where
  zero := hF.zeroNatTrans
  neg := hF.negNatTrans
  add := (FunctorToTypes.binaryProductIso F F).hom ≫ hF.addNatTrans
  addCommGroup := hF.addCommGroup
  zero_eq := by intro c; rfl
  neg_eq := by intro c x; rfl
  add_eq := by intro c x y; simp [addNatTrans]

/-- The addition-first presentation determined by compatible pointwise groups. -/
noncomputable def toCompatibleAdditionMapStructure
    (hF : CompatibleAddCommGroupStructure F) : CompatibleAdditionMapStructure F where
  add := (FunctorToTypes.binaryProductIso F F).hom ≫ hF.addNatTrans
  addCommGroup := hF.addCommGroup
  add_eq := by intro c x y; simp [addNatTrans]

end CompatibleAddCommGroupStructure

namespace CompatibleAddCommGroupMaps

variable {C : Type u} [Category.{w} C] {F : C ⥤ Type v}

/-- Pointwise-axiom presentations are determined by their three operations. -/
@[ext]
theorem ext {hF hG : CompatibleAddCommGroupMaps F}
    (hz : hF.zero = hG.zero) (hn : hF.neg = hG.neg) (ha : hF.add = hG.add) :
    hF = hG := by
  cases hF
  cases hG
  cases hz
  cases hn
  cases ha
  rfl

/-- The map-and-structure presentation induced by pointwise additive group axioms. -/
noncomputable def toCompatibleAddCommGroupMapStructure (hF : CompatibleAddCommGroupMaps F) :
    CompatibleAddCommGroupMapStructure F where
  zero := hF.zero
  neg := hF.neg
  add := hF.add
  addCommGroup c :=
    let _ : Zero (F.obj c) := ⟨hF.zero.app c PUnit.unit⟩
    let _ : Add (F.obj c) := ⟨fun x y => hF.add.app c (FunctorToTypes.prodMk x y)⟩
    let _ : Neg (F.obj c) := ⟨hF.neg.app c⟩
    { AddGroup.ofLeftAxioms (hF.add_assoc c) (hF.zero_add c) (hF.add_left_neg c) with
      add_comm := hF.add_comm c }
  zero_eq := by intro c; rfl
  neg_eq := by intro c x; rfl
  add_eq := by intro c x y; rfl

/-- The compatible pointwise groups induced by pointwise additive group axioms. -/
noncomputable def toCompatibleAddCommGroupStructure (hF : CompatibleAddCommGroupMaps F) :
    CompatibleAddCommGroupStructure F where
  addCommGroup := hF.toCompatibleAddCommGroupMapStructure.addCommGroup
  map_add := by
    intro c d f x y
    change F.map f (hF.add.app c (FunctorToTypes.prodMk x y)) =
      hF.add.app d (FunctorToTypes.prodMk (F.map f x) (F.map f y))
    simpa only [types_comp_apply, FunctorToTypes.prod_map_prodMk] using
      (types_congr_hom (hF.add.naturality f) (FunctorToTypes.prodMk x y)).symm

end CompatibleAddCommGroupMaps

namespace CompatibleAddCommGroupMapStructure

variable {C : Type u} [Category.{w} C] {F : C ⥤ Type v}

/-- Map-and-structure presentations are determined by their operations and pointwise groups. -/
@[ext]
theorem ext {hF hG : CompatibleAddCommGroupMapStructure F}
    (hz : hF.zero = hG.zero) (hn : hF.neg = hG.neg) (ha : hF.add = hG.add)
    (hg : hF.addCommGroup = hG.addCommGroup) : hF = hG := by
  cases hF
  cases hG
  cases hz
  cases hn
  cases ha
  cases hg
  rfl

/-- The compatible pointwise groups obtained from the map-and-structure presentation. -/
def toCompatibleAddCommGroupStructure (hF : CompatibleAddCommGroupMapStructure F) :
    CompatibleAddCommGroupStructure F where
  addCommGroup := hF.addCommGroup
  map_add := by
    intro c d f x y
    simpa only [types_comp_apply, FunctorToTypes.prod_map_prodMk, hF.add_eq] using
      (types_congr_hom (hF.add.naturality f) (FunctorToTypes.prodMk x y)).symm

end CompatibleAddCommGroupMapStructure

namespace CompatibleAdditionMapStructure

variable {C : Type u} [Category.{w} C] {F : C ⥤ Type v}

/-- Addition-first presentations are determined by their addition and pointwise groups. -/
@[ext]
theorem ext {hF hG : CompatibleAdditionMapStructure F}
    (ha : hF.add = hG.add) (hg : hF.addCommGroup = hG.addCommGroup) : hF = hG := by
  cases hF
  cases hG
  cases ha
  cases hg
  rfl

/-- The addition map agrees pointwise with the chosen pointwise addition. -/
theorem add_app_eq_add (hF : CompatibleAdditionMapStructure F) (c : C)
    (x y : F.obj c) :
    hF.add.app c (FunctorToTypes.prodMk x y) = (hF.addCommGroup c).add x y := hF.add_eq c x y

/-- The compatible pointwise groups obtained from the addition-first presentation. -/
def toCompatibleAddCommGroupStructure (hF : CompatibleAdditionMapStructure F) :
    CompatibleAddCommGroupStructure F where
  addCommGroup := hF.addCommGroup
  map_add := by
    intro c d f x y
    simpa only [types_comp_apply, FunctorToTypes.prod_map_prodMk, hF.add_eq] using
      (types_congr_hom (hF.add.naturality f) (FunctorToTypes.prodMk x y)).symm

end CompatibleAdditionMapStructure

namespace CompatibleAddCommGroupMaps

/-- Pointwise `0`, `-`, and `+` axioms on a fixed type-valued functor are equivalent to lifts
through `forget AddCommGrpCat`. -/
@[stacks 006J "pointwise operations and additive-group-valued lifts"]
noncomputable def equivAddCommGrpCatLift
  {C : Type u} [Category.{w} C] (F : C ⥤ Type v) :
    CompatibleAddCommGroupMaps F ≃
      { G : C ⥤ AddCommGrpCat.{v} // G ⋙ forget AddCommGrpCat = F } where
  toFun hF :=
    CompatibleAddCommGroupStructure.equivAddCommGrpCatLift F
      hF.toCompatibleAddCommGroupStructure
  invFun hG :=
    (CompatibleAddCommGroupStructure.equivAddCommGrpCatLift F).symm hG
      |>.toCompatibleAddCommGroupMaps
  left_inv hF := by
    change ((CompatibleAddCommGroupStructure.equivAddCommGrpCatLift F).symm
      ((CompatibleAddCommGroupStructure.equivAddCommGrpCatLift F)
        hF.toCompatibleAddCommGroupStructure)).toCompatibleAddCommGroupMaps = hF
    rw [Equiv.symm_apply_apply]
    apply CompatibleAddCommGroupMaps.ext
    · ext c x
      cases x
      rfl
    · ext c x
      rfl
    · ext c z
      obtain ⟨⟨x, y⟩, rfl⟩ :=
        (FunctorToTypes.binaryProductEquiv F F c).symm.surjective z
      exact hF.toCompatibleAddCommGroupStructure.toCompatibleAddCommGroupMapStructure.add_eq
        c x y
  right_inv hG := by
    let hF := (CompatibleAddCommGroupStructure.equivAddCommGrpCatLift F).symm hG
    have h : hF.toCompatibleAddCommGroupMaps.toCompatibleAddCommGroupStructure = hF := by
      apply CompatibleAddCommGroupStructure.ext
      funext c
      apply AddCommGroup.ext
      funext x y
      change ((FunctorToTypes.binaryProductIso F F).hom ≫ hF.addNatTrans).app c
        (FunctorToTypes.prodMk x y) = (hF.addCommGroup c).add x y
      simp [CompatibleAddCommGroupStructure.addNatTrans]
    change (CompatibleAddCommGroupStructure.equivAddCommGrpCatLift F)
      (hF.toCompatibleAddCommGroupMaps.toCompatibleAddCommGroupStructure) = hG
    rw [h]
    exact (CompatibleAddCommGroupStructure.equivAddCommGrpCatLift F).apply_symm_apply hG

end CompatibleAddCommGroupMaps

namespace CompatibleAddCommGroupMapStructure

/-- A `0`, `-`, and `+` presentation with its pointwise groups is equivalent to lifts through
`forget AddCommGrpCat`. -/
@[stacks 006J "operation structures and additive-group-valued lifts"]
noncomputable def equivAddCommGrpCatLift
  {C : Type u} [Category.{w} C] (F : C ⥤ Type v) :
    CompatibleAddCommGroupMapStructure F ≃
      { G : C ⥤ AddCommGrpCat.{v} // G ⋙ forget AddCommGrpCat = F } where
  toFun hF :=
    CompatibleAddCommGroupStructure.equivAddCommGrpCatLift F
      hF.toCompatibleAddCommGroupStructure
  invFun hG :=
    (CompatibleAddCommGroupStructure.equivAddCommGrpCatLift F).symm hG
      |>.toCompatibleAddCommGroupMapStructure
  left_inv hF := by
    change ((CompatibleAddCommGroupStructure.equivAddCommGrpCatLift F).symm
      ((CompatibleAddCommGroupStructure.equivAddCommGrpCatLift F)
        hF.toCompatibleAddCommGroupStructure)).toCompatibleAddCommGroupMapStructure = hF
    rw [Equiv.symm_apply_apply]
    apply CompatibleAddCommGroupMapStructure.ext
    · ext c x
      cases x
      exact (hF.zero_eq c).symm
    · ext c x
      exact (hF.neg_eq c x).symm
    · ext c z
      obtain ⟨⟨x, y⟩, rfl⟩ :=
        (FunctorToTypes.binaryProductEquiv F F c).symm.surjective z
      exact (hF.toCompatibleAddCommGroupStructure.toCompatibleAddCommGroupMapStructure.add_eq
        c x y).trans (hF.add_eq c x y).symm
    · rfl
  right_inv hG := by
    exact (CompatibleAddCommGroupStructure.equivAddCommGrpCatLift F).apply_symm_apply hG

end CompatibleAddCommGroupMapStructure

namespace CompatibleAdditionMapStructure

/-- An addition-first presentation with pointwise groups is equivalent to lifts through
`forget AddCommGrpCat`. -/
@[stacks 006J "addition presentations and additive-group-valued lifts"]
noncomputable def equivAddCommGrpCatLift
  {C : Type u} [Category.{w} C] (F : C ⥤ Type v) :
    CompatibleAdditionMapStructure F ≃
      { G : C ⥤ AddCommGrpCat.{v} // G ⋙ forget AddCommGrpCat = F } where
  toFun hF :=
    CompatibleAddCommGroupStructure.equivAddCommGrpCatLift F
      hF.toCompatibleAddCommGroupStructure
  invFun hG :=
    (CompatibleAddCommGroupStructure.equivAddCommGrpCatLift F).symm hG
      |>.toCompatibleAdditionMapStructure
  left_inv hF := by
    change ((CompatibleAddCommGroupStructure.equivAddCommGrpCatLift F).symm
      ((CompatibleAddCommGroupStructure.equivAddCommGrpCatLift F)
        hF.toCompatibleAddCommGroupStructure)).toCompatibleAdditionMapStructure = hF
    rw [Equiv.symm_apply_apply]
    apply CompatibleAdditionMapStructure.ext
    · ext c z
      obtain ⟨⟨x, y⟩, rfl⟩ :=
        (FunctorToTypes.binaryProductEquiv F F c).symm.surjective z
      exact (hF.toCompatibleAddCommGroupStructure.toCompatibleAdditionMapStructure.add_eq
        c x y).trans (hF.add_eq c x y).symm
    · rfl
  right_inv hG := by
    exact (CompatibleAddCommGroupStructure.equivAddCommGrpCatLift F).apply_symm_apply hG

end CompatibleAdditionMapStructure
