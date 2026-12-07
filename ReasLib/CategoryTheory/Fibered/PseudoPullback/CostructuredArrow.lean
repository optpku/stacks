module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Projections
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Iso
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Limits.Final

/-!
# Comma indices of a based pseudo-pullback

The reverse index construction pulls back the given object of the second category along the
base map of a comma arrow. The target groupoid fibration supplies the actual vertical comparison
between the two Cartesian lifts. These are the index data needed to transport direct-image
sections through a base-change square.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped BasedFunctor

set_option backward.isDefEq.respectTransparency false
noncomputable section

universe u v uX vX uY vY uS vS
namespace CategoryTheory.BasedCategory.PseudoPullback.CostructuredArrow

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}
variable {S : BasedCategory.{vS, uS} C}
variable (F : X ⥤ᵇ S) (G : Y ⥤ᵇ S)

/-- Comma indices over a specified object on the second side of the pseudo-pullback. -/
abbrev source (y : Y.obj) :=
  CategoryTheory.CostructuredArrow (PseudoPullback.snd F G).toFunctor y

/-- Comma indices of the original first functor at the image of the specified object. -/
abbrev target (y : Y.obj) :=
  CategoryTheory.CostructuredArrow F.toFunctor (G.obj y)

/-- The stored pseudo-pullback comparison followed by the given comma arrow. -/
def forwardObj (y : Y.obj) (a : source F G y) : target F G y :=
  CategoryTheory.CostructuredArrow.mk
    ((comparisonIsoApp a.left).hom ≫ G.map a.hom)

/-- Forward transport keeps the first component of the given pseudo-pullback arrow. -/
def forwardMap (y : Y.obj) {a b : source F G y} (k : a ⟶ b) :
    forwardObj F G y a ⟶ forwardObj F G y b :=
  CategoryTheory.CostructuredArrow.homMk (fstMap k.left) (by
    change F.map (fstMap k.left) ≫ ((comparisonIsoApp b.left).hom ≫ G.map b.hom) = _
    have hn := comparisonIsoApp.naturality F G k.left
    change F.map (fstMap k.left) ≫ (comparisonIsoApp b.left).hom =
      (comparisonIsoApp a.left).hom ≫ G.map (sndMap k.left) at hn
    rw [← Category.assoc, hn, Category.assoc, ← G.toFunctor.map_comp]
    have hw : sndMap k.left ≫ b.hom = a.hom := CategoryTheory.CostructuredArrow.w k
    exact congrArg (fun f ↦ (comparisonIsoApp a.left).hom ≫ G.map f) hw)

/-- The actual forward functor on comma indices. -/
def forward (y : Y.obj) : source F G y ⥤ target F G y where
  obj := forwardObj F G y
  map := forwardMap F G y
  map_id a := by
    apply CategoryTheory.CostructuredArrow.hom_ext
    exact fstMap.id a.left
  map_comp k l := by
    apply CategoryTheory.CostructuredArrow.hom_ext
    exact fstMap.comp k.left l.left

/-- Changing a base endpoint by equality does not change which arrows lift it. -/
theorem isHomLift_eqToHom_comp_iff {A : Type*} [Category A] (p : A ⥤ C)
    {R' R T : C} (h : R' = R) (r : R ⟶ T) {a b : A} (f : a ⟶ b) :
    p.IsHomLift (eqToHom h ≫ r) f ↔ p.IsHomLift r f := by
  cases h
  simp only [eqToHom_refl, Category.id_comp]

/-- Changing the target base endpoint by equality does not change which arrows lift it. -/
theorem isHomLift_comp_eqToHom_iff {A : Type*} [Category A] (p : A ⥤ C)
    {R T T' : C} (h : T = T') (r : R ⟶ T) {a b : A} (f : a ⟶ b) :
    p.IsHomLift (r ≫ eqToHom h) f ↔ p.IsHomLift r f := by
  cases h
  simp only [eqToHom_refl, Category.comp_id]

/-- An equality in the base may be used in place of the corresponding identity lift. -/
theorem isHomLift_eqToHom_iff {A : Type*} [Category A] (p : A ⥤ C)
    {R T : C} (h : R = T) {a b : A} (f : a ⟶ b) :
    p.IsHomLift (eqToHom h) f ↔ p.IsHomLift (𝟙 R) f := by
  cases h
  rfl

section Reverse
variable [Functor.IsFibered.InGroupoids Y.p] [Functor.IsFibered.InGroupoids S.p]

/-- A groupoid fibration's given Cartesian data may be read at any specified lift of the
same base arrow. This transports its existing witness, without asserting a new lifting factory. -/
theorem cartesianOfHomLift {A : Type*} [Category A] (p : A ⥤ C)
    [Functor.IsFibered.InGroupoids p] {R T : C} (r : R ⟶ T)
    {a b : A} (f : a ⟶ b) [p.IsHomLift r f] : p.IsCartesian r f := by
  subst_hom_lift p r f
  infer_instance

/-- The image of a lift, with independently specified endpoint identifications. -/
theorem map_eq_of_isHomLift {A : Type*} [Category A] (p : A ⥤ C)
    {R T : C} (r : R ⟶ T) {a b : A} (f : a ⟶ b) [p.IsHomLift r f]
    (ha : p.obj a = R) (hb : p.obj b = T) :
    p.map f = eqToHom ha ≫ r ≫ eqToHom hb.symm := by
  subst_hom_lift p r f
  simp

/-- In a groupoid fibration, two lifts of the same base arrow agree if their composites
with a fixed arrow agree. -/
theorem hom_ext_of_postcomp {A : Type*} [Category A] (p : A ⥤ C)
    [Functor.IsFibered.InGroupoids p] {R T : C} (r : R ⟶ T)
    {a b c : A} (f : b ⟶ c) {g h : a ⟶ b} [p.IsHomLift r g] [p.IsHomLift r h]
    (w : g ≫ f = h ≫ f) : g = h := by
  subst_hom_lift p r g
  exact Functor.IsStronglyCartesian.ext p (p.map f) f (p.map g) w

/-- A comma arrow over a fixed second object is determined by its first component. -/
theorem source_hom_ext (y : Y.obj) {a b : source F G y} (k l : a ⟶ b)
    (hfst : fstMap k.left = fstMap l.left) : k = l := by
  apply CategoryTheory.CostructuredArrow.hom_ext
  apply PseudoPullback.hom_ext _ _ hfst
  have hbase : baseMap k.left = baseMap l.left := by
    apply (cancel_epi (fstBaseIso a.left).hom).1
    rw [← fstBaseIso.naturality k.left, ← fstBaseIso.naturality l.left, hfst]
  letI := sndMap.isHomLift k.left
  letI := sndMap.isHomLift l.left
  letI : Y.p.IsHomLift (baseMap k.left) (sndMap l.left) := by
    rw [hbase]
    infer_instance
  apply hom_ext_of_postcomp Y.p (baseMap k.left) b.hom
  have hk : sndMap k.left ≫ b.hom = a.hom := CategoryTheory.CostructuredArrow.w k
  have hl : sndMap l.left ≫ b.hom = a.hom := CategoryTheory.CostructuredArrow.w l
  exact hk.trans hl.symm

/-- The actual base arrow of a comma index, with the based-functor endpoint equalities. -/
def reverseBase (y : Y.obj) (a : target F G y) : X.p.obj a.left ⟶ Y.p.obj y :=
  eqToHom (F.w_obj a.left).symm ≫ S.p.map a.hom ≫ eqToHom (G.w_obj y)

/-- Pull back the supplied second-side object by the actual base arrow. -/
def reversePoint (y : Y.obj) (a : target F G y) : Y.obj :=
  Functor.IsPreFibered.pullbackObj (p := Y.p) rfl (reverseBase F G y a)

/-- The given fibration's actual Cartesian arrow from that pullback to the original object. -/
def reverseArrow (y : Y.obj) (a : target F G y) : reversePoint F G y a ⟶ y :=
  Functor.IsPreFibered.pullbackMap (p := Y.p) rfl (reverseBase F G y a)

/-- The chosen reverse arrow lies over the specified reverse base arrow. -/
theorem reverseArrow_isHomLift (y : Y.obj) (a : target F G y) :
    Y.p.IsHomLift (reverseBase F G y a) (reverseArrow F G y a) :=
  inferInstanceAs (Y.p.IsHomLift (reverseBase F G y a)
    (Functor.IsPreFibered.pullbackMap (p := Y.p) rfl (reverseBase F G y a)))

/-- The two lifts to the target fibration have the same specified base arrow. -/
theorem reverseArrow_image_isHomLift (y : Y.obj) (a : target F G y) :
    S.p.IsHomLift (S.p.map a.hom) (G.map (reverseArrow F G y a)) := by
  have h : S.p.IsHomLift (reverseBase F G y a) (G.map (reverseArrow F G y a)) := by
    letI := reverseArrow_isHomLift F G y a
    exact BasedFunctor.preserves_isHomLift G _ _
  simpa only [reverseBase, isHomLift_eqToHom_comp_iff,
    isHomLift_comp_eqToHom_iff] using h

/-- The comparison uses the two actual Cartesian lifts in the given target fibration. -/
def reverseComparison (y : Y.obj) (a : target F G y) :
    F.obj a.left ≅ G.obj (reversePoint F G y a) := by
  letI := reverseArrow_image_isHomLift F G y a
  letI := cartesianOfHomLift S.p (S.p.map a.hom) (G.map (reverseArrow F G y a))
  exact Functor.IsCartesian.domainUniqueUpToIso S.p (S.p.map a.hom)
    (G.map (reverseArrow F G y a)) a.hom

/-- The Cartesian comparison is vertical over the original first object's base. -/
theorem reverseComparison_isHomLift (y : Y.obj) (a : target F G y) :
    S.p.IsHomLift (𝟙 (X.p.obj a.left)) (reverseComparison F G y a).hom := by
  have h : S.p.IsHomLift (𝟙 (S.p.obj (F.obj a.left)))
      (reverseComparison F G y a).hom := by
    dsimp [reverseComparison]
    infer_instance
  exact (congrArg (fun U ↦ S.p.IsHomLift (𝟙 U) (reverseComparison F G y a).hom)
    (F.w_obj a.left)).mp h

/-- The Cartesian comparison factors the original comma arrow. -/
theorem reverseComparison_fac (y : Y.obj) (a : target F G y) :
    (reverseComparison F G y a).hom ≫ G.map (reverseArrow F G y a) = a.hom := by
  letI := reverseArrow_image_isHomLift F G y a
  letI := cartesianOfHomLift S.p (S.p.map a.hom) (G.map (reverseArrow F G y a))
  dsimp [reverseComparison, Functor.IsCartesian.domainUniqueUpToIso]
  exact Functor.IsCartesian.fac _ _ _ _

/-- Reverse comma indices have the original first object, the actual pulled-back second
object, and the specified Cartesian comparison in their common fibre. -/
def reversePair (y : Y.obj) (a : target F G y) : (PseudoPullback F G).obj :=
  PseudoPullback.mk F G (X.p.obj a.left)
    { fst := ⟨a.left, rfl⟩
      snd := ⟨reversePoint F G y a, Functor.IsPreFibered.pullbackObj_proj _ _⟩
      iso :=
        { hom := Functor.Fiber.Hom.mk (reverseComparison F G y a).hom (reverseComparison_isHomLift F G y a)
          inv := Functor.Fiber.Hom.mk (reverseComparison F G y a).inv (by
            have h : S.p.IsHomLift (𝟙 (S.p.obj (F.obj a.left)))
                (reverseComparison F G y a).inv := by
              dsimp [reverseComparison]
              infer_instance
            exact (congrArg (fun U ↦ S.p.IsHomLift (𝟙 U) (reverseComparison F G y a).inv)
              (F.w_obj a.left)).mp h)
          hom_inv_id := by
            apply Functor.Fiber.hom_ext
            exact (reverseComparison F G y a).hom_inv_id
          inv_hom_id := by
            apply Functor.Fiber.hom_ext
            exact (reverseComparison F G y a).inv_hom_id } }

/-- The reverse index over the original second-side object. -/
def reverseObj (y : Y.obj) (a : target F G y) : source F G y :=
  CategoryTheory.CostructuredArrow.mk (Y := reversePair F G y a) (reverseArrow F G y a)

/-- The base arrow needed to map the actual pulled-back second objects. -/
def reverseMapBase (y : Y.obj) {a b : target F G y} (k : a ⟶ b) :
    Y.p.obj (reversePoint F G y a) ⟶ X.p.obj b.left :=
  eqToHom (Functor.IsPreFibered.pullbackObj_proj rfl (reverseBase F G y a)) ≫
    X.p.map k.left

/-- Comma commutativity supplies the base factorization for the Cartesian lift. -/
theorem reverseMapBase_fac (y : Y.obj) {a b : target F G y} (k : a ⟶ b) :
    Y.p.map (reverseArrow F G y a) =
      reverseMapBase F G y k ≫ reverseBase F G y b := by
  letI := reverseArrow_isHomLift F G y a
  letI := BasedFunctor.preserves_isHomLift F (X.p.map k.left) k.left
  have hf := map_eq_of_isHomLift S.p (X.p.map k.left) (F.map k.left)
    (F.w_obj a.left) (F.w_obj b.left)
  have ha := Functor.IsPreFibered.pullbackObj_proj (p := Y.p) rfl (reverseBase F G y a)
  have hw : F.map k.left ≫ b.hom = a.hom := CategoryTheory.CostructuredArrow.w k
  calc
    Y.p.map (reverseArrow F G y a) = eqToHom ha ≫ reverseBase F G y a := by
      simpa using map_eq_of_isHomLift Y.p (reverseBase F G y a)
        (reverseArrow F G y a) ha rfl
    _ = eqToHom ha ≫ eqToHom (F.w_obj a.left).symm ≫
        S.p.map (F.map k.left ≫ b.hom) ≫ eqToHom (G.w_obj y) := by
      simp only [hw, reverseBase]
    _ = reverseMapBase F G y k ≫ reverseBase F G y b := by
      simp only [reverseMapBase, reverseBase, Functor.map_comp, hf, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The second component of a reverse index map is the native Cartesian factor map. -/
def reversePointMap (y : Y.obj) {a b : target F G y} (k : a ⟶ b) :
    reversePoint F G y a ⟶ reversePoint F G y b := by
  letI : Y.p.IsCartesian (reverseBase F G y b) (reverseArrow F G y b) :=
    Functor.IsPreFibered.pullbackMap.IsCartesian rfl (reverseBase F G y b)
  letI : Y.p.IsStronglyCartesian (reverseBase F G y b) (reverseArrow F G y b) :=
    Functor.IsFibered.isStronglyCartesian_of_isCartesian Y.p _ _
  letI : Y.p.IsHomLift (reverseBase F G y a) (reverseArrow F G y a) :=
    inferInstanceAs (Y.p.IsHomLift (reverseBase F G y a)
      (Functor.IsPreFibered.pullbackMap (p := Y.p) rfl (reverseBase F G y a)))
  exact Functor.IsStronglyCartesian.map Y.p (reverseBase F G y b)
    (reverseArrow F G y b) (reverseMapBase_fac F G y k) (reverseArrow F G y a)

/-- The reverse second map has the original first map's base. -/
theorem reversePointMap_isHomLift (y : Y.obj) {a b : target F G y} (k : a ⟶ b) :
    Y.p.IsHomLift (X.p.map k.left) (reversePointMap F G y k) := by
  have h : Y.p.IsHomLift (reverseMapBase F G y k) (reversePointMap F G y k) := by
    dsimp [reversePointMap]
    infer_instance
  simpa only [reverseMapBase, isHomLift_eqToHom_comp_iff] using h

/-- The reverse second map factors the two chosen Cartesian arrows. -/
theorem reversePointMap_fac (y : Y.obj) {a b : target F G y} (k : a ⟶ b) :
    reversePointMap F G y k ≫ reverseArrow F G y b = reverseArrow F G y a := by
  letI := reverseArrow_isHomLift F G y b
  letI := cartesianOfHomLift Y.p (reverseBase F G y b) (reverseArrow F G y b)
  letI := reverseArrow_isHomLift F G y a
  dsimp [reversePointMap]
  exact Functor.IsStronglyCartesian.fac _ _ _ _ _

/-- The actual pair of reverse component maps forms a pseudo-pullback arrow. -/
def reversePairMap (y : Y.obj) {a b : target F G y} (k : a ⟶ b) :
    reversePair F G y a ⟶ reversePair F G y b :=
  PseudoPullback.Hom.mk (X.p.map k.left) k.left (by infer_instance)
    (reversePointMap F G y k) (reversePointMap_isHomLift F G y k) (by
      constructor
      change F.map k.left ≫ (reverseComparison F G y b).hom =
        (reverseComparison F G y a).hom ≫ G.map (reversePointMap F G y k)
      letI := reverseComparison_isHomLift F G y a
      letI := reverseComparison_isHomLift F G y b
      letI := reversePointMap_isHomLift F G y k
      letI := BasedFunctor.preserves_isHomLift F (X.p.map k.left) k.left
      letI := BasedFunctor.preserves_isHomLift G (X.p.map k.left) (reversePointMap F G y k)
      apply hom_ext_of_postcomp S.p (X.p.map k.left) (G.map (reverseArrow F G y b))
      have hw : F.map k.left ≫ b.hom = a.hom := CategoryTheory.CostructuredArrow.w k
      simp only [Category.assoc, reverseComparison_fac, ← G.toFunctor.map_comp,
        reversePointMap_fac, hw])

/-- The reverse comma map stores those two component maps. -/
def reverseMap (y : Y.obj) {a b : target F G y} (k : a ⟶ b) :
    reverseObj F G y a ⟶ reverseObj F G y b :=
  CategoryTheory.CostructuredArrow.homMk (reversePairMap F G y k) (by
    exact reversePointMap_fac F G y k)

/-- The actual reverse functor built from the given Cartesian pullbacks. -/
def reverse (y : Y.obj) : target F G y ⥤ source F G y where
  obj := reverseObj F G y
  map := reverseMap F G y
  map_id a := by
    apply source_hom_ext F G y
    rfl
  map_comp k l := by
    apply source_hom_ext F G y
    rfl

/-- The reverse Cartesian arrow at a forward index lies over the original second arrow. -/
theorem unitArrow_isHomLift (y : Y.obj) (a : source F G y) :
    Y.p.IsHomLift (Y.p.map a.hom)
      (reverseArrow F G y (forwardObj F G y a)) := by
  let b := forwardObj F G y a
  let hx : X.p.obj (fstObj a.left) = Y.p.obj (sndObj a.left) :=
    (fiberObj a.left).fst.2.trans (fiberObj a.left).snd.2.symm
  letI := comparisonIsoApp.hom.isHomLift a.left
  letI := BasedFunctor.preserves_isHomLift G (Y.p.map a.hom) a.hom
  have hc := map_eq_of_isHomLift S.p (𝟙 (baseObj a.left))
    (comparisonIsoApp a.left).hom
    ((F.w_obj _).trans (fiberObj a.left).fst.2)
    ((G.w_obj _).trans (fiberObj a.left).snd.2)
  have hg := map_eq_of_isHomLift S.p (Y.p.map a.hom) (G.map a.hom)
    (G.w_obj _) (G.w_obj _)
  have hb : reverseBase F G y b = eqToHom hx ≫ Y.p.map a.hom := by
    change eqToHom (F.w_obj (fstObj a.left)).symm ≫
      S.p.map ((comparisonIsoApp a.left).hom ≫ G.map a.hom) ≫ eqToHom (G.w_obj y) = _
    simp only [Functor.map_comp, hc, hg, Category.assoc, eqToHom_trans_assoc,
      Category.id_comp, Category.comp_id, eqToHom_trans, eqToHom_refl]
  have h : Y.p.IsHomLift (reverseBase F G y b) (reverseArrow F G y b) := by
    exact reverseArrow_isHomLift F G y b
  simpa only [hb, isHomLift_eqToHom_comp_iff] using h

/-- The original second object and its reconstructed Cartesian pullback have their native
comparison in both directions, supplied by the given groupoid fibration. -/
def unitSecondIso (y : Y.obj) (a : source F G y) :
    sndObj a.left ≅ reversePoint F G y (forwardObj F G y a) := by
  letI originalCartesian : Y.p.IsCartesian (Y.p.map a.hom) a.hom :=
    Functor.IsFibered.InGroupoids.all_isCartesian (p := Y.p) a.hom
  letI reconstructedLift := unitArrow_isHomLift F G y a
  letI reconstructedCartesian := cartesianOfHomLift Y.p (Y.p.map a.hom)
    (reverseArrow F G y (forwardObj F G y a))
  exact @Functor.IsCartesian.domainUniqueUpToIso C Y.obj _ _ Y.p _ _ _ _
    (Y.p.map a.hom) (reverseArrow F G y (forwardObj F G y a))
    reconstructedCartesian _ a.hom originalCartesian

/-- The native unit comparison is vertical over the original second object's base. -/
theorem unitSecondIso_isHomLift (y : Y.obj) (a : source F G y) :
    Y.p.IsHomLift (𝟙 (Y.p.obj (sndObj a.left))) (unitSecondIso F G y a).hom := by
  dsimp [unitSecondIso]
  infer_instance

/-- The native unit comparison factors the original comma arrow. -/
theorem unitSecondIso_fac (y : Y.obj) (a : source F G y) :
    (unitSecondIso F G y a).hom ≫ reverseArrow F G y (forwardObj F G y a) = a.hom := by
  letI := unitArrow_isHomLift F G y a
  letI := cartesianOfHomLift Y.p (Y.p.map a.hom)
    (reverseArrow F G y (forwardObj F G y a))
  dsimp [unitSecondIso, Functor.IsCartesian.domainUniqueUpToIso]
  exact Functor.IsCartesian.fac _ _ _ _

/-- The unit comparison on pseudo-pullback objects keeps the first object and uses the
native Cartesian comparison on the second object. -/
def unitPairIso (y : Y.obj) (a : source F G y) :
    a.left ≅ reversePair F G y (forwardObj F G y a) :=
  PseudoPullback.mkIso (fstBaseIso a.left).symm (Iso.refl _) (unitSecondIso F G y a)
    (by
      change X.p.IsHomLift (eqToHom (fiberObj a.left).fst.2.symm) (𝟙 (fstObj a.left))
      apply (isHomLift_eqToHom_iff X.p _ _).2
      have h : X.p.IsHomLift (𝟙 (X.p.obj (fstObj a.left))) (𝟙 (fstObj a.left)) := by
        infer_instance
      exact (congrArg (fun U ↦ X.p.IsHomLift (𝟙 U) (𝟙 (fstObj a.left)))
        (fiberObj a.left).fst.2).mp h)
    (by
      change Y.p.IsHomLift (eqToHom (fiberObj a.left).fst.2.symm)
        (unitSecondIso F G y a).hom
      apply (isHomLift_eqToHom_iff Y.p _ _).2
      exact (congrArg (fun U ↦ Y.p.IsHomLift (𝟙 U) (unitSecondIso F G y a).hom)
        (fiberObj a.left).snd.2).mp (unitSecondIso_isHomLift F G y a))
    (by
      constructor
      change F.map (𝟙 (fstObj a.left)) ≫
          (reverseComparison F G y (forwardObj F G y a)).hom =
        (comparisonIsoApp a.left).hom ≫ G.map (unitSecondIso F G y a).hom
      simp only [Functor.map_id, Category.id_comp]
      letI : S.p.IsHomLift (𝟙 (X.p.obj (fstObj a.left)))
          (reverseComparison F G y (forwardObj F G y a)).hom :=
        reverseComparison_isHomLift F G y (forwardObj F G y a)
      have hu : Y.p.IsHomLift (𝟙 (X.p.obj (fstObj a.left)))
          (unitSecondIso F G y a).hom := by
        exact (congrArg (fun U ↦ Y.p.IsHomLift (𝟙 U) (unitSecondIso F G y a).hom)
          ((fiberObj a.left).snd.2.trans (fiberObj a.left).fst.2.symm)).mp
          (unitSecondIso_isHomLift F G y a)
      letI := hu
      letI := BasedFunctor.preserves_isHomLift G (𝟙 (X.p.obj (fstObj a.left)))
        (unitSecondIso F G y a).hom
      have hc : S.p.IsHomLift (𝟙 (X.p.obj (fstObj a.left)))
          (comparisonIsoApp a.left).hom := by
        exact (congrArg (fun U ↦ S.p.IsHomLift (𝟙 U) (comparisonIsoApp a.left).hom)
          (fiberObj a.left).fst.2.symm).mp (comparisonIsoApp.hom.isHomLift a.left)
      letI := hc
      apply hom_ext_of_postcomp S.p (𝟙 (X.p.obj (fstObj a.left)))
        (G.map (reverseArrow F G y (forwardObj F G y a)))
      simp only [Category.assoc, reverseComparison_fac, ← G.toFunctor.map_comp,
        unitSecondIso_fac]
      rfl)

/-- The unit of the index equivalence stores those actual pseudo-pullback maps. -/
def unitApp (y : Y.obj) (a : source F G y) :
    a ≅ (forward F G y ⋙ reverse F G y).obj a :=
  CategoryTheory.CostructuredArrow.isoMk (unitPairIso F G y a) (by
    exact unitSecondIso_fac F G y a)

/-- The counit uses the identity of the original first object. Its comma compatibility is
the factorization law of the given Cartesian lifts. -/
def counitApp (y : Y.obj) (a : target F G y) :
    (reverse F G y ⋙ forward F G y).obj a ≅ a :=
  CategoryTheory.CostructuredArrow.isoMk (Iso.refl a.left) (by
    change F.map (𝟙 a.left) ≫ a.hom =
      (reverseComparison F G y a).hom ≫ G.map (reverseArrow F G y a)
    simp only [Functor.map_id, Category.id_comp]
    exact (reverseComparison_fac F G y a).symm)

/-- The unit is natural in the original index. -/
theorem unitApp_naturality (y : Y.obj) {a b : source F G y} (k : a ⟶ b) :
    k ≫ (unitApp F G y b).hom =
      (unitApp F G y a).hom ≫ (forward F G y ⋙ reverse F G y).map k := by
  apply source_hom_ext F G y
  change fstMap k.left ≫ 𝟙 _ = 𝟙 _ ≫ fstMap k.left
  simp

/-- The counit is natural in the original index. -/
theorem counitApp_naturality (y : Y.obj) {a b : target F G y} (k : a ⟶ b) :
    (reverse F G y ⋙ forward F G y).map k ≫ (counitApp F G y b).hom =
      (counitApp F G y a).hom ≫ k := by
  apply CategoryTheory.CostructuredArrow.hom_ext
  change k.left ≫ 𝟙 b.left = 𝟙 a.left ≫ k.left
  simp

/-- Cartesian lifting gives the actual equivalence between the two base-change comma indices. -/
def equivalence (y : Y.obj) : source F G y ≌ target F G y where
  functor := forward F G y
  inverse := reverse F G y
  unitIso := NatIso.ofComponents (unitApp F G y)
    (fun k ↦ unitApp_naturality F G y k)
  counitIso := NatIso.ofComponents (counitApp F G y)
    (fun k ↦ counitApp_naturality F G y k)
  functor_unitIso_comp a := by
    apply CategoryTheory.CostructuredArrow.hom_ext
    change 𝟙 (fstObj a.left) ≫ 𝟙 (fstObj a.left) = 𝟙 (fstObj a.left)
    simp

/-- Forward index transport keeps the first object of the supplied pseudo-pullback index. -/
@[simp]
theorem forward_obj_left (y : Y.obj) (a : source F G y) :
    ((forward F G y).obj a).left = fstObj a.left := rfl

/-- Reverse index transport keeps the original first object; only the second side is pulled
back using the actual fibration input. -/
@[simp]
theorem reverse_obj_fst (y : Y.obj) (a : target F G y) :
    fstObj ((reverse F G y).obj a).left = a.left := rfl

/-- The first component of every reverse index map is the supplied original map. -/
@[simp]
theorem reverse_map_fst (y : Y.obj) {a b : target F G y} (k : a ⟶ b) :
    fstMap ((reverse F G y).map k).left = k.left := rfl

section Limits

universe uA vA
variable {A : Type uA} [Category.{vA} A]

/-- The original coefficient diagram on the comma index of the first functor. -/
abbrev targetDiagram (y : Y.obj) (P : X.objᵒᵖ ⥤ A) : (target F G y)ᵒᵖ ⥤ A :=
  (CategoryTheory.CostructuredArrow.proj F.toFunctor (G.obj y)).op ⋙ P

/-- The coefficient diagram on the pseudo-pullback comma index. -/
abbrev sourceDiagram (y : Y.obj) (P : X.objᵒᵖ ⥤ A) : (source F G y)ᵒᵖ ⥤ A :=
  (CategoryTheory.CostructuredArrow.proj (PseudoPullback.snd F G).toFunctor y).op ⋙
    (PseudoPullback.fst F G).toFunctor.op ⋙ P

/-- Forward index transport retains the actual first coefficient object and every first map. -/
def diagramIso (y : Y.obj) (P : X.objᵒᵖ ⥤ A) :
    (forward F G y).op ⋙ targetDiagram F G y P ≅ sourceDiagram F G y P :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro a b k
    change P.map ((fstMap k.unop.left).op) ≫ 𝟙 _ =
      𝟙 _ ≫ P.map ((fstMap k.unop.left).op)
    simp)

/-- The given original limit supplies the base-changed one by the actual index equivalence,
followed by the specified coefficient comparison. -/
instance sourceDiagram_hasLimit (y : Y.obj) (P : X.objᵒᵖ ⥤ A)
    [Limits.HasLimit (targetDiagram F G y P)] : Limits.HasLimit (sourceDiagram F G y P) := by
  let e := (equivalence F G y).op
  letI : Limits.HasLimit ((forward F G y).op ⋙ targetDiagram F G y P) :=
    Limits.hasLimit_equivalence_comp e
  exact Limits.hasLimit_of_iso (diagramIso F G y P)

/-- Limits of the two actual base-change section diagrams have specified maps both ways.
The native initial-functor comparison is backed by the displayed index equivalence. -/
def limitIso (y : Y.obj) (P : X.objᵒᵖ ⥤ A)
    [Limits.HasLimit (targetDiagram F G y P)] :
    Limits.limit (sourceDiagram F G y P) ≅ Limits.limit (targetDiagram F G y P) := by
  let e := (equivalence F G y).op
  letI : Limits.HasLimit ((forward F G y).op ⋙ targetDiagram F G y P) :=
    Limits.hasLimit_equivalence_comp e
  exact (Limits.HasLimit.isoOfNatIso (diagramIso F G y P)).symm ≪≫
    (Limits.limit.isLimit ((forward F G y).op ⋙ targetDiagram F G y P)).conePointUniqueUpToIso
      ((Limits.limit.isLimit (targetDiagram F G y P)).whiskerEquivalence e)

/-- The forward limit map reads a section at the actual reverse comma index. Its first
coefficient object is the original one, so no additional coefficient transport is required. -/
theorem limitIso_hom_π (y : Y.obj) (P : X.objᵒᵖ ⥤ A)
    [Limits.HasLimit (targetDiagram F G y P)] (a : (target F G y)ᵒᵖ) :
    (limitIso F G y P).hom ≫ Limits.limit.π (targetDiagram F G y P) a =
      Limits.limit.π (sourceDiagram F G y P) (op ((reverse F G y).obj a.unop)) := by
  have hinv : (limitIso F G y P).inv ≫
      Limits.limit.π (sourceDiagram F G y P) (op ((reverse F G y).obj a.unop)) =
      Limits.limit.π (targetDiagram F G y P)
        (op ((forward F G y).obj ((reverse F G y).obj a.unop))) := by
    simp [limitIso, diagramIso, equivalence]
    rfl
  apply (cancel_epi (limitIso F G y P).inv).1
  rw [Iso.inv_hom_id_assoc, hinv]
  have h := Limits.limit.w (targetDiagram F G y P) (counitApp F G y a.unop).hom.op
  change Limits.limit.π (targetDiagram F G y P) a ≫ P.map (𝟙 (op a.unop.left)) =
    Limits.limit.π (targetDiagram F G y P)
      (op ((forward F G y).obj ((reverse F G y).obj a.unop))) at h
  have hp : P.map (𝟙 (op a.unop.left)) = 𝟙 _ := P.map_id _
  rw [hp] at h
  exact (Category.comp_id (Limits.limit.π (targetDiagram F G y P) a)).symm.trans h

/-- The reverse limit map simply reads the given family at the actual forward comma index. -/
theorem limitIso_inv_π (y : Y.obj) (P : X.objᵒᵖ ⥤ A)
    [Limits.HasLimit (targetDiagram F G y P)] (a : (source F G y)ᵒᵖ) :
    (limitIso F G y P).inv ≫ Limits.limit.π (sourceDiagram F G y P) a =
      Limits.limit.π (targetDiagram F G y P) (op ((forward F G y).obj a.unop)) := by
  simp [limitIso, diagramIso, equivalence]
  rfl

end Limits

end Reverse
end CategoryTheory.BasedCategory.PseudoPullback.CostructuredArrow
