module

public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.LocalMorphisms
public import ReasLib.CategoryTheory.Fibered.Cleavage.Pseudofunctor.Computations.Composition
public import Mathlib.CategoryTheory.Sites.Descent.DescentData

/-!
# Descent of morphisms in the local-arrow category

A descent morphism gives a compatible family of actual local-arrow classes.
Its preimage is the explicit flattened family from `LocalMorphisms`, with
Cartesian comparison maps supplied by the displayed cleavage. This constructs
the full-faithfulness data instead of assuming a sheaf or fullness factory.
-/

@[expose] public section

open CategoryTheory Opposite GrothendieckTopology

noncomputable section

universe u v uX vX t

namespace CategoryTheory.Functor.StackificationConstruction.Localized

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace DescentMatching

variable {C : Type u} [Category.{v} C] {X : Type uX} [Category.{vX} X]
variable {p : X ⥤ C} (ξ : p.Cleavage)
variable {U : C} {ι : Type t} {Y : ι → C} (f : ∀ i, Y i ⟶ U)
variable {a b : p.Fiber U}
variable (φ : (ξ.toPseudofunctor.toDescentData f).obj a ⟶
  (ξ.toPseudofunctor.toDescentData f).obj b)

theorem overlap {T : C} (q : T ⟶ U) {i j : ι}
    (k : T ⟶ Y i) (l : T ⟶ Y j) (hk : k ≫ f i = q) (hl : l ≫ f j = q) :
    ((ξ.toPseudofunctor.mapCompOp' (f i) k q hk).hom.toNatTrans.app a).1 ≫
      ξ.cartesianHom k (ξ.reindexObj (f i) a) ≫ (φ.hom i).1 ≫ ξ.cartesianHom (f i) b =
    ((ξ.toPseudofunctor.mapCompOp' (f j) l q hl).hom.toNatTrans.app a).1 ≫
      ξ.cartesianHom l (ξ.reindexObj (f j) a) ≫ (φ.hom j).1 ≫ ξ.cartesianHom (f j) b := by
  let A := ξ.toPseudofunctor.mapCompOp' (f i) k q hk
  let B := ξ.toPseudofunctor.mapCompOp' (f j) l q hl
  have h := congrArg (fun z ↦ A.hom.toNatTrans.app a ≫ z ≫ B.inv.toNatTrans.app b)
    (φ.comm q k l hk hl)
  change A.hom.toNatTrans.app a ≫
      ((ξ.reindex k).map (φ.hom i) ≫ A.inv.toNatTrans.app b ≫ B.hom.toNatTrans.app b) ≫
        B.inv.toNatTrans.app b =
    A.hom.toNatTrans.app a ≫
      ((A.inv.toNatTrans.app a ≫ B.hom.toNatTrans.app a) ≫ (ξ.reindex l).map (φ.hom j)) ≫
        B.inv.toNatTrans.app b at h
  simp only [Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app_assoc,
    Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id] at h
  have h' := congrArg (fun z ↦ z.1 ≫ ξ.cartesianHom q b) h
  change ((A.hom.toNatTrans.app a).1 ≫ ((ξ.reindex k).map (φ.hom i)).1 ≫
      (A.inv.toNatTrans.app b).1) ≫ ξ.cartesianHom q b =
    ((B.hom.toNatTrans.app a).1 ≫ ((ξ.reindex l).map (φ.hom j)).1 ≫
      (B.inv.toNatTrans.app b).1) ≫ ξ.cartesianHom q b at h'
  dsimp only [A, B] at h'
  simp only [Category.assoc,
    Functor.Cleavage.toPseudofunctor.mapCompOp'.inv.app.fac] at h'
  erw [Functor.Cleavage.reindex.map_fac_assoc ξ k
      (x := ξ.reindexObj (f i) a) (y := ξ.reindexObj (f i) b) (φ.hom i),
    Functor.Cleavage.reindex.map_fac_assoc ξ l
      (x := ξ.reindexObj (f j) a) (y := ξ.reindexObj (f j) b) (φ.hom j)] at h'
  simpa only [Category.assoc] using h'

theorem factor {T : C} (q : T ⟶ U) {z : X} (t : z ⟶ a.1)
    [p.IsHomLift (𝟙 T ≫ q) t] {i : ι} (k : T ⟶ Y i) (hk : k ≫ f i = q)
    [p.IsHomLift (k ≫ f i) t] :
    ξ.cartesianFactor (f i) k a t =
      ξ.cartesianFactor q (𝟙 T) a t ≫
        ((ξ.toPseudofunctor.mapCompOp' (f i) k q hk).hom.toNatTrans.app a).1 ≫
          ξ.cartesianHom k (ξ.reindexObj (f i) a) := by
  letI := Functor.Cleavage.cartesianFactor.isHomLift ξ (f i) k a t
  letI := Functor.Cleavage.cartesianFactor.isHomLift ξ q (𝟙 T) a t
  letI : p.IsHomLift (𝟙 T)
      ((ξ.toPseudofunctor.mapCompOp' (f i) k q hk).hom.toNatTrans.app a).1 :=
    ((ξ.toPseudofunctor.mapCompOp' (f i) k q hk).hom.toNatTrans.app a).2
  letI : p.IsHomLift k (ξ.cartesianHom k (ξ.reindexObj (f i) a)) :=
    (ξ.reindexLift k (ξ.reindexObj (f i) a)).isStronglyCartesian.toIsHomLift
  have hc := @IsHomLift.comp C X _ _ p T T (Y i) _ _ _ (𝟙 T) k
    ((ξ.toPseudofunctor.mapCompOp' (f i) k q hk).hom.toNatTrans.app a).1
    (ξ.cartesianHom k (ξ.reindexObj (f i) a))
    ((ξ.toPseudofunctor.mapCompOp' (f i) k q hk).hom.toNatTrans.app a).2
    (ξ.reindexLift k (ξ.reindexObj (f i) a)).isStronglyCartesian.toIsHomLift
  have hc' := @IsHomLift.comp C X _ _ p T T (Y i) _ _ _ (𝟙 T) (𝟙 T ≫ k)
    (ξ.cartesianFactor q (𝟙 T) a t) _
    (Functor.Cleavage.cartesianFactor.isHomLift ξ q (𝟙 T) a t) hc
  letI : p.IsHomLift k
      (ξ.cartesianFactor q (𝟙 T) a t ≫
        ((ξ.toPseudofunctor.mapCompOp' (f i) k q hk).hom.toNatTrans.app a).1 ≫
          ξ.cartesianHom k (ξ.reindexObj (f i) a)) := by
    simpa only [Category.id_comp] using hc'
  apply Functor.Cleavage.cartesianHom.hom_ext ξ (f i) k a
  rw [Functor.Cleavage.cartesianFactor.fac]
  simp only [Category.assoc]
  erw [Functor.Cleavage.toPseudofunctor.mapCompOp'.hom.app.fac ξ (f i) k q hk a,
    Functor.Cleavage.cartesianFactor.fac]

theorem independent {T : C} (q : T ⟶ U) {z : X} (t : z ⟶ a.1)
    [p.IsHomLift (𝟙 T ≫ q) t] {i j : ι}
    (k : T ⟶ Y i) (l : T ⟶ Y j) (hk : k ≫ f i = q) (hl : l ≫ f j = q)
    [p.IsHomLift (k ≫ f i) t] [p.IsHomLift (l ≫ f j) t] :
    ξ.cartesianFactor (f i) k a t ≫ (φ.hom i).1 ≫ ξ.cartesianHom (f i) b =
    ξ.cartesianFactor (f j) l a t ≫ (φ.hom j).1 ≫ ξ.cartesianHom (f j) b := by
  rw [factor ξ f q t k hk, factor ξ f q t l hl]
  simpa only [Category.assoc] using
    congrArg (fun h ↦ ξ.cartesianFactor q (𝟙 T) a t ≫ h)
      (overlap ξ f φ q k l hk hl)

end DescentMatching

variable {C : Type u} [Category.{v} C] {X : Type uX} [Category.{vX} X]
variable (J : GrothendieckTopology C) (p : X ⥤ C) (χ : p.Cleavage)
variable (ξ : (projection J p χ).Cleavage)

/-- Passing an original arrow to its local-arrow class preserves its displayed
base arrow. This also supplies the lift proof for Cartesian comparison maps. -/
theorem fromOriginal_isHomLift {a b : X} {V W : C} (f : V ⟶ W) (α : a ⟶ b)
    (hα : p.IsHomLift f α) :
    (projection J p χ).IsHomLift f ((fromOriginal J p χ).map α) := by
  cases hα
  exact CategoryTheory.IsHomLift.map (projection J p χ) ((fromOriginal J p χ).map α)

theorem fromOriginal_refinement_fac (a : Separated J p χ) {T T' : C}
    (f : T ⟶ p.obj a.obj) (k : T' ⟶ T) :
    (fromOriginal J p χ).map (refinementArrow J p χ a f k) ≫
        (fromOriginal J p χ).map (χ.cartesianHom f ⟨a.obj, rfl⟩) =
      (fromOriginal J p χ).map (χ.cartesianHom (k ≫ f) ⟨a.obj, rfl⟩) := by
  rw [← Functor.map_comp]
  apply congrArg ((fromOriginal J p χ).map)
  unfold refinementArrow
  exact @Functor.IsStronglyCartesian.fac C X _ _ p T (p.obj a.obj)
    (χ.reindexLift f ⟨a.obj, rfl⟩).source a.obj f
    (χ.cartesianHom f ⟨a.obj, rfl⟩) (χ.reindexLift f ⟨a.obj, rfl⟩).isStronglyCartesian
    T' (χ.reindexLift (k ≫ f) ⟨a.obj, rfl⟩).source k (k ≫ f) rfl
    (χ.cartesianHom (k ≫ f) ⟨a.obj, rfl⟩)
    (χ.reindexLift (k ≫ f) ⟨a.obj, rfl⟩).isStronglyCartesian.toIsHomLift

theorem descentCoverSource_isHomLift {U : C} (R : J.Cover U)
    (a : (projection J p χ).Fiber U) (I : (R.pullback (eqToHom a.2)).Arrow) :
    (projection J p χ).IsHomLift (𝟙 I.Y ≫ I.base.f)
      ((fromOriginal J p χ).map
        (χ.cartesianHom I.f (⟨a.1.obj.obj, rfl⟩ : p.Fiber (p.obj a.1.obj.obj)))) := by
  have h := fromOriginal_isHomLift J p χ I.f
    (χ.cartesianHom I.f
      (⟨a.1.obj.obj, rfl⟩ : p.Fiber (p.obj a.1.obj.obj)))
    (χ.reindexLift I.f
      (⟨a.1.obj.obj, rfl⟩ : p.Fiber (p.obj a.1.obj.obj))).isStronglyCartesian.toIsHomLift
  simpa only [Category.id_comp, GrothendieckTopology.Cover.Arrow.base_f] using
    (IsHomLift.lift_comp_eqToHom_iff (projection J p χ) I.f _ a.2).2 h

set_option backward.isDefEq.respectTransparency false in
/-- The local descent arrow, with the actual Cartesian comparison at its source. -/
def descentCoverFamilyArrow {U : C} (R : J.Cover U)
    {a b : (projection J p χ).Fiber U}
    (φ : (ξ.toPseudofunctor.toDescentData (fun I : (R : Sieve U).arrows.category ↦ I.obj.hom)).obj a ⟶
      (ξ.toPseudofunctor.toDescentData (fun I : (R : Sieve U).arrows.category ↦ I.obj.hom)).obj b)
    (I : (R.pullback (eqToHom a.2)).Arrow) :
    (fromOriginal J p χ).obj (sourceRestriction J p χ a.1.obj I.f) ⟶ b.1 := by
  let index : (R : Sieve U).arrows.category :=
    Presieve.categoryMk (R : Sieve U).arrows I.base.f I.base.hf
  let original := χ.cartesianHom I.f
    (⟨a.1.obj.obj, rfl⟩ : p.Fiber (p.obj a.1.obj.obj))
  let originalClass := (fromOriginal J p χ).map original
  let originalLift : (projection J p χ).IsHomLift (𝟙 I.Y ≫ I.base.f) originalClass := by
    have h := fromOriginal_isHomLift J p χ I.f original
      (χ.reindexLift I.f
        (⟨a.1.obj.obj, rfl⟩ : p.Fiber (p.obj a.1.obj.obj))).isStronglyCartesian.toIsHomLift
    simpa only [Category.id_comp, GrothendieckTopology.Cover.Arrow.base_f] using
      (IsHomLift.lift_comp_eqToHom_iff (projection J p χ) I.f originalClass a.2).2 h
  let comparison := @Functor.Cleavage.cartesianFactor C _ (Localized J p χ) _
    (projection J p χ) ξ U I.Y I.Y I.base.f (𝟙 I.Y) a
    ((fromOriginal J p χ).obj (sourceRestriction J p χ a.1.obj I.f)) originalClass originalLift
  exact comparison ≫ (φ.hom index).1 ≫ ξ.cartesianHom I.base.f b

set_option backward.isDefEq.respectTransparency false in
/-- The local descent arrow lies over the displayed restriction of the fibre base map. -/
theorem descentCoverFamilyArrow_isHomLift {U : C} (R : J.Cover U)
    {a b : (projection J p χ).Fiber U}
    (φ : (ξ.toPseudofunctor.toDescentData (fun I : (R : Sieve U).arrows.category ↦ I.obj.hom)).obj a ⟶
      (ξ.toPseudofunctor.toDescentData (fun I : (R : Sieve U).arrows.category ↦ I.obj.hom)).obj b)
    (I : (R.pullback (eqToHom a.2)).Arrow) :
    (projection J p χ).IsHomLift (I.f ≫ (eqToHom a.2 ≫ eqToHom b.2.symm))
      (descentCoverFamilyArrow J p χ ξ R φ I) := by
  dsimp only [descentCoverFamilyArrow]
  let index : (R : Sieve U).arrows.category :=
    Presieve.categoryMk (R : Sieve U).arrows I.base.f I.base.hf
  let original := χ.cartesianHom I.f
    (⟨a.1.obj.obj, rfl⟩ : p.Fiber (p.obj a.1.obj.obj))
  let originalClass := (fromOriginal J p χ).map original
  letI originalLift : (projection J p χ).IsHomLift (𝟙 I.Y ≫ I.base.f) originalClass := by
    have h := fromOriginal_isHomLift J p χ I.f original
      (χ.reindexLift I.f
        (⟨a.1.obj.obj, rfl⟩ : p.Fiber (p.obj a.1.obj.obj))).isStronglyCartesian.toIsHomLift
    simpa only [Category.id_comp, GrothendieckTopology.Cover.Arrow.base_f] using
      (IsHomLift.lift_comp_eqToHom_iff (projection J p χ) I.f originalClass a.2).2 h
  let comparison := @Functor.Cleavage.cartesianFactor C _ (Localized J p χ) _
    (projection J p χ) ξ U I.Y I.Y I.base.f (𝟙 I.Y) a
    ((fromOriginal J p χ).obj (sourceRestriction J p χ a.1.obj I.f)) originalClass originalLift
  have hcomp : (projection J p χ).IsHomLift (𝟙 I.Y) comparison :=
    @Functor.Cleavage.cartesianFactor.isHomLift C _ (Localized J p χ) _
      (projection J p χ) ξ U I.Y I.Y I.base.f (𝟙 I.Y) a
      ((fromOriginal J p χ).obj (sourceRestriction J p χ a.1.obj I.f)) originalClass originalLift
  have hlast : (projection J p χ).IsHomLift I.base.f
      ((φ.hom index).1 ≫ ξ.cartesianHom I.base.f b) :=
    @IsHomLift.comp_lift_id_left' C (Localized J p χ) _ _ (projection J p χ)
      _ _ _ I.Y (φ.hom index).1 (φ.hom index).2 I.Y U I.base.f
      (ξ.cartesianHom I.base.f b)
      (ξ.reindexLift I.base.f b).isStronglyCartesian.toIsHomLift
  have h := @IsHomLift.comp C (Localized J p χ) _ _ (projection J p χ)
    I.Y I.Y U _ _ _ (𝟙 I.Y) I.base.f comparison
    ((φ.hom index).1 ≫ ξ.cartesianHom I.base.f b) hcomp hlast
  have hbase : (projection J p χ).IsHomLift I.base.f
      (comparison ≫ (φ.hom index).1 ≫ ξ.cartesianHom I.base.f b) := by
    simpa only [Category.id_comp] using h
  have htarget := (IsHomLift.lift_comp_eqToHom_iff (projection J p χ) I.base.f
    (comparison ≫ (φ.hom index).1 ≫ ξ.cartesianHom I.base.f b) b.2.symm).2 hbase
  simpa only [Cover.Arrow.base_f, Category.assoc, comparison, originalClass,
    original, index] using htarget

/-- Convert a native descent morphism to the concrete family that can be
flattened. Every comparison factor uses the actual Cartesian field of `ξ`. -/
def descentCoverFamily {U : C} (R : J.Cover U)
    {a b : (projection J p χ).Fiber U}
    (φ : (ξ.toPseudofunctor.toDescentData (fun I : (R : Sieve U).arrows.category ↦ I.obj.hom)).obj a ⟶
      (ξ.toPseudofunctor.toDescentData (fun I : (R : Sieve U).arrows.category ↦ I.obj.hom)).obj b) :
    CoverFamily J p χ a.1 b.1 where
  base := eqToHom a.2 ≫ eqToHom b.2.symm
  cover := R.pullback (eqToHom a.2)
  arrow := descentCoverFamilyArrow J p χ ξ R φ
  isHomLift := descentCoverFamilyArrow_isHomLift J p χ ξ R φ
  compatibility := by
    intro I T k
    let K := I.precomp k
    let i := Presieve.categoryMk (R : Sieve U).arrows I.base.f I.base.hf
    let j := Presieve.categoryMk (R : Sieve U).arrows K.base.f K.base.hf
    let oi := (fromOriginal J p χ).map
      (χ.cartesianHom I.f (⟨a.1.obj.obj, rfl⟩ : p.Fiber (p.obj a.1.obj.obj)))
    let ok := (fromOriginal J p χ).map
      (χ.cartesianHom K.f (⟨a.1.obj.obj, rfl⟩ : p.Fiber (p.obj a.1.obj.obj)))
    have hi : (projection J p χ).IsHomLift (𝟙 I.Y ≫ I.base.f) oi :=
      descentCoverSource_isHomLift J p χ R a I
    have hK : (projection J p χ).IsHomLift (𝟙 T ≫ K.base.f) ok :=
      descentCoverSource_isHomLift J p χ R a K
    have hk : k ≫ I.base.f = K.base.f := by
      change k ≫ (I.f ≫ eqToHom a.2) = (k ≫ I.f) ≫ eqToHom a.2
      exact (Category.assoc _ _ _).symm
    have hki : (projection J p χ).IsHomLift (k ≫ I.base.f) ok := by
      simpa only [Category.id_comp, hk] using hK
    let cI := @Functor.Cleavage.cartesianFactor C _ (Localized J p χ) _
      (projection J p χ) ξ U I.Y I.Y I.base.f (𝟙 I.Y) a _ oi hi
    let ci := @Functor.Cleavage.cartesianFactor C _ (Localized J p χ) _
      (projection J p χ) ξ U I.Y T I.base.f k a _ ok hki
    let cK := @Functor.Cleavage.cartesianFactor C _ (Localized J p χ) _
      (projection J p χ) ξ U T T K.base.f (𝟙 T) a _ ok hK
    let r := (fromOriginal J p χ).map (refinementArrow J p χ a.1.obj I.f k)
    have hr : (projection J p χ).IsHomLift k r :=
      fromOriginal_isHomLift J p χ k _
        (refinementArrow_isHomLift J p χ a.1.obj I.f k)
    have hcI : (projection J p χ).IsHomLift (𝟙 I.Y) cI :=
      @Functor.Cleavage.cartesianFactor.isHomLift C _ (Localized J p χ) _
        (projection J p χ) ξ U I.Y I.Y I.base.f (𝟙 I.Y) a _ oi hi
    have hci : (projection J p χ).IsHomLift k ci :=
      @Functor.Cleavage.cartesianFactor.isHomLift C _ (Localized J p χ) _
        (projection J p χ) ξ U I.Y T I.base.f k a _ ok hki
    have hrci : (projection J p χ).IsHomLift k (r ≫ cI) := by
      have h := @IsHomLift.comp C (Localized J p χ) _ _ (projection J p χ)
        T I.Y I.Y _ _ _ k (𝟙 I.Y) r cI hr hcI
      simpa only [Category.comp_id] using h
    have hfactor : r ≫ cI = ci := by
      letI := hrci
      letI := hci
      apply Functor.Cleavage.cartesianHom.hom_ext ξ I.base.f k a
      dsimp only [cI, ci]
      simp only [Category.assoc]
      erw [Functor.Cleavage.cartesianFactor.fac, Functor.Cleavage.cartesianFactor.fac]
      exact fromOriginal_refinement_fac J p χ a.1.obj I.f k
    letI := hK
    letI := hki
    letI : (projection J p χ).IsHomLift (𝟙 K.base.Y ≫ K.base.f) ok := by
      convert! hK
    have hmatch := @DescentMatching.independent C _ (Localized J p χ) _
      (projection J p χ) ξ U (R : Sieve U).arrows.category
      (fun L ↦ L.obj.left) (fun L ↦ L.obj.hom) a b φ T K.base.f _ ok hK
      i j k (𝟙 T) hk (Category.id_comp _) hki hK
    change r ≫ (cI ≫ (φ.hom i).1 ≫ ξ.cartesianHom I.base.f b) =
      cK ≫ (φ.hom j).1 ≫ ξ.cartesianHom K.base.f b
    rw [← Category.assoc, hfactor]
    convert! hmatch using 1

/-- The flattened native descent morphism lies over the identity of its fibre. -/
theorem descentCoverFamily_glue_isHomLift {U : C} (R : J.Cover U)
    {a b : (projection J p χ).Fiber U}
    (φ : (ξ.toPseudofunctor.toDescentData (fun I : (R : Sieve U).arrows.category ↦ I.obj.hom)).obj a ⟶
      (ξ.toPseudofunctor.toDescentData (fun I : (R : Sieve U).arrows.category ↦ I.obj.hom)).obj b) :
    (projection J p χ).IsHomLift (𝟙 U)
      (CoverFamily.glue J p χ (descentCoverFamily J p χ ξ R φ)) := by
  apply IsHomLift.of_fac' (projection J p χ) (𝟙 U) _ a.2 b.2
  change eqToHom a.2 ≫ eqToHom b.2.symm =
    eqToHom a.2 ≫ (𝟙 U ≫ eqToHom b.2.symm)
  simp only [Category.id_comp]

/-- A descent morphism's actual inverse image in the fibre category. -/
def descentPreimage {U : C} (R : J.Cover U)
    {a b : (projection J p χ).Fiber U}
    (φ : (ξ.toPseudofunctor.toDescentData (fun I : (R : Sieve U).arrows.category ↦ I.obj.hom)).obj a ⟶
      (ξ.toPseudofunctor.toDescentData (fun I : (R : Sieve U).arrows.category ↦ I.obj.hom)).obj b) : a ⟶ b :=
  ⟨CoverFamily.glue J p χ (descentCoverFamily J p χ ξ R φ),
    descentCoverFamily_glue_isHomLift J p χ ξ R φ⟩

/-- Full faithfulness stores the explicit flattened preimage, with both inverse
laws determined by restriction and uniqueness of the amalgamation. -/
def fullyFaithfulDescent {U : C} (R : J.Cover U) :
    (ξ.toPseudofunctor.toDescentData
      (fun I : (R : Sieve U).arrows.category ↦ I.obj.hom)).FullyFaithful where
  preimage := descentPreimage J p χ ξ R
  map_preimage := by
    intro a b φ
    change (projection J p χ).Fiber U at a b
    rcases a with ⟨a, rfl⟩
    apply Pseudofunctor.DescentData.hom_ext
    intro i
    let q := projection J p χ
    let x : q.Fiber (q.obj a) := ⟨a, rfl⟩
    let f := i.obj.hom
    let I : (R.pullback (eqToHom x.2)).Arrow :=
      ⟨i.obj.left, f, by
        change R (f ≫ 𝟙 _)
        simpa only [Category.comp_id] using i.property⟩
    let d := descentCoverFamily J p χ ξ R φ
    let τ := descentPreimage J p χ ξ R φ
    let oi := (fromOriginal J p χ).map
      (χ.cartesianHom f (⟨a.obj.obj, rfl⟩ : p.Fiber (p.obj a.obj.obj)))
    letI : q.IsStronglyCartesian f oi :=
      @mapIsStronglyCartesian _ _ _ _ J p χ _ _ _ _ f _
        (χ.reindexLift f (⟨a.obj.obj, rfl⟩ : p.Fiber (p.obj a.obj.obj))).isStronglyCartesian
    letI : q.IsStronglyCartesian f (ξ.cartesianHom f x) :=
      (ξ.reindexLift f x).isStronglyCartesian
    let e := Functor.IsStronglyCartesian.domainIsoOfBaseIso q
      (g := Iso.refl _) (Category.id_comp f).symm (ξ.cartesianHom f x) oi
    have he : e.hom ≫ ξ.cartesianHom f x = oi :=
      @Functor.IsStronglyCartesian.fac C (Localized J p χ) _ _ q
        i.obj.left (q.obj a) (ξ.reindexObj f x).1 a f (ξ.cartesianHom f x)
        (ξ.reindexLift f x).isStronglyCartesian i.obj.left _ (𝟙 i.obj.left) f
        (Category.id_comp f).symm oi inferInstance
    change (ξ.reindex f).map τ = φ.hom i
    apply Fiber.hom_ext
    change ((ξ.reindex f).map τ).1 = (φ.hom i).1
    letI := ((ξ.reindex f).map τ).2
    letI := (φ.hom i).2
    apply Functor.Cleavage.cartesianHom.hom_ext ξ f (𝟙 i.obj.left) b
    apply (cancel_epi e.hom).1
    calc
      e.hom ≫ (((ξ.reindex f).map τ).1 ≫ ξ.cartesianHom f b) = oi ≫ τ.1 := by
        rw [Functor.Cleavage.reindex.map_fac, ← Category.assoc]
        rw [he]
      _ = d.arrow I := CoverFamily.glue_restrict J p χ d I
      _ = e.hom ≫ ((φ.hom i).1 ≫ ξ.cartesianHom f b) := by
        let E := {g : i.obj.left ⟶ q.obj a //
          R g ∧ q.IsHomLift (𝟙 i.obj.left ≫ g) oi}
        let value (g : E) :=
          @Functor.Cleavage.cartesianFactor C _ (Localized J p χ) _ q ξ
            (q.obj a) i.obj.left i.obj.left g.1 (𝟙 i.obj.left) x _ oi g.2.2 ≫
            (φ.hom (Presieve.categoryMk (R : Sieve (q.obj a)).arrows g.1 g.2.1)).1 ≫
            ξ.cartesianHom g.1 b
        let left : E := ⟨I.base.f, I.base.hf,
          descentCoverSource_isHomLift J p χ R x I⟩
        let right : E := ⟨f, i.property, IsHomLift.lift_id_comp q f oi⟩
        have hg : left = right := Subtype.ext (Category.comp_id f)
        change value left = value right
        exact congrArg value hg
  preimage_map := by
    intro a b τ
    apply Fiber.hom_ext
    symm
    let d := descentCoverFamily J p χ ξ R
      ((ξ.toPseudofunctor.toDescentData
        (fun I : (R : Sieve U).arrows.category ↦ I.obj.hom)).map τ)
    change τ.1 = CoverFamily.glue J p χ d
    letI := τ.2
    letI : (projection J p χ).IsHomLift d.base τ.1 := by
      apply IsHomLift.of_fac' (projection J p χ) d.base τ.1 rfl rfl
      change (projection J p χ).map τ.1 =
        𝟙 _ ≫ (eqToHom a.2 ≫ eqToHom b.2.symm) ≫ 𝟙 _
      simpa only [Category.id_comp, Category.comp_id] using
        (IsHomLift.fac' (projection J p χ) (𝟙 U) τ.1)
    apply CoverFamily.glue_unique J p χ d τ.1
    intro I
    dsimp only [d, descentCoverFamily, descentCoverFamilyArrow]
    erw [Functor.Cleavage.reindex.map_fac]
    erw [← Category.assoc, Functor.Cleavage.cartesianFactor.fac]

/-- The native prestack condition is assembled from explicit descent preimages
on every covering sieve, through the implemented native sheaf bridge. -/
theorem isPrestack : ξ.toPseudofunctor.IsPrestack J :=
  Pseudofunctor.IsPrestack.of_isPrestackFor fun U R hR ↦
    { nonempty_fullyFaithful := ⟨fullyFaithfulDescent J p χ ξ ⟨R, hR⟩⟩ }

end CategoryTheory.Functor.StackificationConstruction.Localized
