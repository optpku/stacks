module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Retract
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.Idempotents.Karoubi.Monoidal
public import ReasLib.AlgebraicGeometry.Correspondence.Category.Linear
public import ReasLib.AlgebraicGeometry.Correspondence.Monoidal
public import ReasLib.AlgebraicGeometry.Correspondence.GradedCategory
public import ReasLib.AlgebraicGeometry.Correspondence.GradedCategory.Linear
public import ReasLib.CategoryTheory.Idempotents.Karoubi.Linear
public import ReasLib.AlgebraicGeometry.Correspondence.ProjectiveLine.Object
public import ReasLib.AlgebraicGeometry.ChowMotive
public import ReasLib.AlgebraicGeometry.ChowMotive.Additive

@[expose] public section

open CategoryTheory CategoryTheory.Idempotents
open scoped CategoryTheory.MonoidalCategory

noncomputable section

universe w v u

namespace ChowMotive

open AlgebraicGeometry AlgebraicGeometry.Correspondence

variable {k : Type u} [Field k]

private theorem castDegree_zero {X Y : SchemeOverField k}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (h : (0 : ℤ) = 0) (c : Rational X Y 0) : castDegree h c = c := by
  cases h
  letI := BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0)
    (CategoryTheory.Limits.prod.snd : X ⨯ Y ⟶ Y) 0
  change castDegree (rfl : (0 : ℤ) = 0) c = c
  induction c using TensorProduct.induction_on with
  | zero => exact (castDegree rfl).map_zero
  | tmul a c => simp [castDegree, BivariantClass.Nonnegative.castGrading]
  | add c d hc hd => simp only [map_add, hc, hd]

/-- The underlying functor placing degree-zero correspondences in Tate degree zero and
then in the Karoubi envelope. -/
def inclusionFunctor (k : Type u) [Field k] :
    Correspondence.Category k ⥤
      Karoubi (Correspondence.GradedCategory k) where
  obj X := (toKaroubi (Correspondence.GradedCategory k)).obj (X, 0)
  map f := (toKaroubi (Correspondence.GradedCategory k)).map
    (Correspondence.GradedCategory.homOfDegreeZero rfl f)
  map_id X := by
    apply Karoubi.hom_ext
    rfl
  map_comp f g := by
    apply Karoubi.hom_ext
    change castDegree _ (f ≫ g) = castDegree _
      (composition _ _ _ 0 0 (castDegree _ f) (castDegree _ g))
    simp only [castDegree_zero]
    rfl

/-- The degree-zero underlying inclusion places an object in Tate degree zero. -/
theorem inclusionFunctor_obj (X : Correspondence.Category k) :
    (inclusionFunctor k).obj X =
      (toKaroubi (Correspondence.GradedCategory k)).obj (X, 0) := rfl

/-- The degree-zero underlying inclusion maps a correspondence by the canonical Karoubi
embedding. -/
theorem inclusionFunctor_map {X Y : Correspondence.Category k} (f : X ⟶ Y) :
    (inclusionFunctor k).map f =
      (toKaroubi (Correspondence.GradedCategory k)).map
        (@Correspondence.GradedCategory.homOfDegreeZero k _ (X, 0) (Y, 0) rfl f) := rfl

/-- The schemes underlying the tensor units used by the graded and degree-zero
correspondence categories are canonically identical. -/
def inclusionUnitSchemeIso (k : Type u) [Field k] :
    (𝟙_ (Karoubi (Correspondence.GradedCategory k))).X.1.scheme ≅
      ((inclusionFunctor k).obj (𝟙_ (Correspondence.Category k))).X.1.scheme :=
  Iso.refl _

/-- The unit-scheme comparison is the unique morphism of terminals from the graded tensor
unit scheme to the image of the degree-zero unit. -/
theorem inclusionUnitSchemeIso_hom (k : Type u) [Field k] :
    (inclusionUnitSchemeIso k).hom =
      CategoryTheory.Limits.IsTerminal.from
        ((Correspondence.Category.scheme_unit k).symm ▸ SchemeOverField.pointIsTerminal k)
        (𝟙_ (Karoubi (Correspondence.GradedCategory k))).X.1.scheme := by
  exact (SchemeOverField.pointIsTerminal k).hom_ext _ _

/-- The two units are definitionally the same degree-zero point motive, so the
canonical unit comparison and its inverse are identity maps. -/
def inclusionUnitIso (k : Type u) [Field k] :
    𝟙_ (Karoubi (Correspondence.GradedCategory k)) ≅
      (inclusionFunctor k).obj (𝟙_ (Correspondence.Category k)) :=
  Iso.refl _

/-- The tensor comparison and its inverse are the graph correspondences of the canonical
identification of the product schemes in Tate degree zero. -/
def inclusionTensoratorIso (X Y : Correspondence.Category k) :
    (inclusionFunctor k).obj X ⊗ (inclusionFunctor k).obj Y ≅
      (inclusionFunctor k).obj (X ⊗ Y) where
  hom :=
    { f := Correspondence.GradedCategory.homOfDegreeZero rfl
        (Correspondence.rationalGraphIso
          (((inclusionFunctor k).obj X ⊗ (inclusionFunctor k).obj Y).X.1)
          ((inclusionFunctor k).obj (X ⊗ Y)).X.1 (Iso.refl _))
      comm := sorry }
  inv :=
    { f := Correspondence.GradedCategory.homOfDegreeZero rfl
        (Correspondence.rationalGraphIso
          ((inclusionFunctor k).obj (X ⊗ Y)).X.1
          (((inclusionFunctor k).obj X ⊗ (inclusionFunctor k).obj Y).X.1)
          (Iso.refl _).symm)
      comm := sorry }
  hom_inv_id := sorry
  inv_hom_id := sorry

/-- The strong symmetric monoidal inclusion of degree-zero Chow correspondences into
Chow motives, placing every object in Tate degree zero with identity projector. -/
def inclusion (k : Type u) [Field k] :
    LaxBraidedFunctor (Correspondence.Category k)
      (Karoubi (Correspondence.GradedCategory k)) where
  toFunctor := inclusionFunctor k
  laxBraided :=
    { ε := (inclusionUnitIso k).hom
      μ := fun X Y ↦ (inclusionTensoratorIso X Y).hom
      μ_natural_left := sorry
      μ_natural_right := sorry
      associativity := sorry
      left_unitality := sorry
      right_unitality := sorry
      braided := sorry }

/-- On objects, `inclusion k` places a correspondence object in Tate degree zero with
identity projector. -/
theorem inclusion_obj (X : Correspondence.Category k) :
    (inclusion k).obj X =
      (toKaroubi (Correspondence.GradedCategory k)).obj (X, 0) := rfl

/-- On morphisms, the underlying graded map of `inclusion k` is the degree-zero
correspondence supplied to it. -/
theorem inclusion_map {X Y : Correspondence.Category k} (f : X ⟶ Y) :
    ((inclusion k).map f).f =
      @Correspondence.GradedCategory.homOfDegreeZero k _ (X, 0) (Y, 0) rfl f := rfl

/-- The degree-zero inclusion is `ℚ`-linear. -/
instance inclusionLinear : (inclusion k).toFunctor.Linear ℚ where
  map_smul f r := by
    apply Karoubi.hom_ext
    change castDegree _ (r • f) = r • castDegree _ f
    exact map_smul _ _ _

/-- The unit comparison of the degree-zero inclusion is an isomorphism. -/
instance inclusionUnitIsIso : IsIso (Functor.LaxMonoidal.ε (inclusion k).toFunctor) :=
  (inclusionUnitIso k).isIso_hom

/-- Every tensor comparison of the degree-zero inclusion is an isomorphism. -/
instance inclusionTensoratorIsIso (X Y : Correspondence.Category k) :
    IsIso (Functor.LaxMonoidal.μ (inclusion k).toFunctor X Y) :=
  (inclusionTensoratorIso X Y).isIso_hom

/-- Restrict a lax braided functor on Chow motives to degree-zero correspondences. -/
def restriction (k : Type u) [Field k] (C : Type v) [Category.{w} C]
    [MonoidalCategory C] [SymmetricCategory C] :
    LaxBraidedFunctor (Karoubi (Correspondence.GradedCategory k)) C ⥤
      LaxBraidedFunctor (Correspondence.Category k) C where
  obj G := LaxBraidedFunctor.of ((inclusion k).toFunctor ⋙ G.toFunctor)
  map α := ⟨⟨Functor.whiskerLeft (inclusion k).toFunctor α.hom.hom, sorry⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Restriction is precomposition with the degree-zero inclusion on underlying functors. -/
theorem restriction_obj (C : Type v) [Category.{w} C] [MonoidalCategory C]
    [SymmetricCategory C]
    (G : LaxBraidedFunctor (Karoubi (Correspondence.GradedCategory k)) C) :
    ((restriction k C).obj G).toFunctor = (inclusion k).toFunctor ⋙ G.toFunctor := rfl

/-- Restriction acts on monoidal natural transformations by left whiskering with the
degree-zero inclusion. -/
theorem restriction_map (C : Type v) [Category.{w} C] [MonoidalCategory C]
    [SymmetricCategory C]
    {G H : LaxBraidedFunctor (Karoubi (Correspondence.GradedCategory k)) C}
    (α : G ⟶ H) :
    ((restriction k C).map α).hom.hom =
      Functor.whiskerLeft (inclusion k).toFunctor α.hom.hom := rfl

/-- A strong symmetric monoidal, `ℚ`-linear extension of a functor from degree-zero
correspondences to Chow motives, together with its comparison after restriction. -/
structure Factorization (k : Type u) [Field k] {C : Type v} [Category.{w} C]
    [Preadditive C] [Linear ℚ C] [MonoidalCategory C] [SymmetricCategory C]
    (F : Correspondence.Category k ⥤ C) [F.Braided] where
  /-- The extension to Chow motives. -/
  lift : LaxBraidedFunctor (Karoubi (Correspondence.GradedCategory k)) C
  /-- The lax unit map of the extension is invertible. -/
  unitIsIso : IsIso (Functor.LaxMonoidal.ε lift.toFunctor)
  /-- The lax tensor maps of the extension are invertible. -/
  tensoratorIsIso : ∀ X Y, IsIso (Functor.LaxMonoidal.μ lift.toFunctor X Y)
  /-- The extension is `ℚ`-linear. -/
  linear : lift.toFunctor.Linear ℚ
  /-- Restricting the extension recovers the original functor monoidally. -/
  comparison : (restriction k C).obj lift ≅ LaxBraidedFunctor.of F

namespace Factorization

variable {C : Type v} [Category.{w} C] [Preadditive C] [Linear ℚ C]
  [MonoidalCategory C] [SymmetricCategory C]
  {F : Correspondence.Category k ⥤ C} [F.Braided]

/-- Package a braided, strong monoidal, `ℚ`-linear extension and its comparison as a
factorization. -/
def of (G : Karoubi (Correspondence.GradedCategory k) ⥤ C)
    [G.Braided] [G.Linear ℚ]
    (comparison : (restriction k C).obj (LaxBraidedFunctor.of G) ≅
      LaxBraidedFunctor.of F) : Factorization k F where
  lift := LaxBraidedFunctor.of G
  unitIsIso := (Functor.Monoidal.εIso G).isIso_hom
  tensoratorIsIso := fun X Y ↦ (Functor.Monoidal.μIso G X Y).isIso_hom
  linear := { map_smul := Functor.Linear.map_smul (F := G) }
  comparison := comparison

/-- The lax structure stored by a factorization canonically determines its strong monoidal
structure. -/
@[implicit_reducible]
def monoidal (P : Factorization k F) : P.lift.toFunctor.Monoidal :=
  @Functor.Monoidal.ofLaxMonoidal _ _ _ _ _ _ P.lift.toFunctor
    P.lift.laxBraided.toLaxMonoidal P.unitIsIso P.tensoratorIsIso

/-- The monoidal structure recovered from a factorization has the stored lax-monoidal
structure. -/
theorem monoidal_toLaxMonoidal (P : Factorization k F) :
    (monoidal P).toLaxMonoidal = P.lift.laxBraided.toLaxMonoidal := rfl

end Factorization

namespace TateStage

/-- The deterministic nonnegative stage assigned to a motive. -/
def objectStage (M : Karoubi (Correspondence.GradedCategory k)) : ℤ :=
  max 0 M.X.2

/-- The deterministic common stage assigned to a pair of motives. -/
def commonStage (M N : Karoubi (Correspondence.GradedCategory k)) : ℤ :=
  max (objectStage M) (objectStage N)

theorem index_le_objectStage (M : Karoubi (Correspondence.GradedCategory k)) :
    M.X.2 ≤ objectStage M := le_max_right _ _

theorem objectStage_nonneg (M : Karoubi (Correspondence.GradedCategory k)) :
    0 ≤ objectStage M := le_max_left _ _

theorem index_le_commonStage_left
    (M N : Karoubi (Correspondence.GradedCategory k)) :
    M.X.2 ≤ commonStage M N :=
  (index_le_objectStage M).trans (le_max_left _ _)

theorem index_le_commonStage_right
    (M N : Karoubi (Correspondence.GradedCategory k)) :
    N.X.2 ≤ commonStage M N :=
  (index_le_objectStage N).trans (le_max_right _ _)

@[simp] theorem commonStage_self (M : Karoubi (Correspondence.GradedCategory k)) :
    commonStage M M = objectStage M := max_self _

/-- The representative obtained by adding enough Lefschetz factors to reach `s`.
The bound in `representative_index` records when this really has Tate index `s`. -/
def representative (M : Karoubi (Correspondence.GradedCategory k)) (s : ℤ) :
    Karoubi (Correspondence.GradedCategory k) :=
  raiseTwistIterate M (s - M.X.2).toNat

/-- Raising to an admissible stage gives exactly the requested Tate index. -/
theorem representative_index (M : Karoubi (Correspondence.GradedCategory k))
    (s : ℤ) (hs : M.X.2 ≤ s) : (representative M s).X.2 = s := by
  have hi (n : ℕ) : (raiseTwistIterate M n).X.2 = M.X.2 + n := by
    induction n with
    | zero => change M.X.2 = M.X.2 + (0 : ℕ); omega
    | succ n hn =>
      change ((raiseTwistIterate M n).X.2 + 0) + 1 = M.X.2 + (n + 1 : ℕ)
      rw [hn]
      omega
  dsimp only [representative]
  rw [hi, Int.toNat_of_nonneg (sub_nonneg.mpr hs)]
  omega

/-- At an admissible stage, the next representative adds exactly one factor. -/
theorem representative_succ (M : Karoubi (Correspondence.GradedCategory k))
    (s : ℤ) (hs : M.X.2 ≤ s) :
    representative M (s + 1) = ChowMotive.raiseTwist (representative M s) := by
  have hn : (s + 1 - M.X.2).toNat = (s - M.X.2).toNat + 1 := by omega
  simp only [representative, hn, ChowMotive.raiseTwistIterate]

/-- The comparison uses the existing explicit iterated Lefschetz maps in both directions. -/
def comparison (M : Karoubi (Correspondence.GradedCategory k)) (s : ℤ) :
    representative M s ≅ M :=
  raiseTwistIterateIso M (s - M.X.2).toNat

/-- A morphism represented at a common Tate stage, by conjugation with the
explicit Lefschetz comparisons. -/
def map {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N) (s : ℤ) :
    representative M s ⟶ representative N s :=
  (comparison M s).hom ≫ f ≫ (comparison N s).inv

/-! Explicit maps induced by changing representatives. -/
def raiseMap {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N) :
    ChowMotive.raiseTwist M ⟶ ChowMotive.raiseTwist N :=
  (ChowMotive.raiseTwistIso M).hom ≫ f ≫ (ChowMotive.raiseTwistIso N).inv

@[reassoc] theorem raiseMap_naturality
    {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N) :
    raiseMap f ≫ (ChowMotive.raiseTwistIso N).hom =
      (ChowMotive.raiseTwistIso M).hom ≫ f := by
  simp [raiseMap, Category.assoc]

@[simp] theorem raiseMap_id (M : Karoubi (Correspondence.GradedCategory k)) :
    raiseMap (𝟙 M) = 𝟙 (ChowMotive.raiseTwist M) := by
  simp [raiseMap]

@[simp] theorem raiseMap_comp
    {M N P : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N) (g : N ⟶ P) :
    raiseMap (f ≫ g) = raiseMap f ≫ raiseMap g := by
  simp [raiseMap, Category.assoc]

def raiseIterateMap {M N : Karoubi (Correspondence.GradedCategory k)}
    (f : M ⟶ N) (n : ℕ) :
    ChowMotive.raiseTwistIterate M n ⟶ ChowMotive.raiseTwistIterate N n :=
  (ChowMotive.raiseTwistIterateIso M n).hom ≫ f ≫
    (ChowMotive.raiseTwistIterateIso N n).inv

@[reassoc] theorem raiseIterateMap_naturality
    {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N) (n : ℕ) :
    raiseIterateMap f n ≫ (ChowMotive.raiseTwistIterateIso N n).hom =
      (ChowMotive.raiseTwistIterateIso M n).hom ≫ f := by
  simp [raiseIterateMap, Category.assoc]

@[simp] theorem raiseIterateMap_id
    (M : Karoubi (Correspondence.GradedCategory k)) (n : ℕ) :
    raiseIterateMap (𝟙 M) n = 𝟙 (ChowMotive.raiseTwistIterate M n) := by
  simp [raiseIterateMap]

@[simp] theorem raiseIterateMap_comp
    {M N P : Karoubi (Correspondence.GradedCategory k)}
    (f : M ⟶ N) (g : N ⟶ P) (n : ℕ) :
    raiseIterateMap (f ≫ g) n = raiseIterateMap f n ≫ raiseIterateMap g n := by
  simp [raiseIterateMap, Category.assoc]

@[simp] theorem map_id (M : Karoubi (Correspondence.GradedCategory k)) (s : ℤ) :
    map (𝟙 M) s = 𝟙 (representative M s) := by
  simp [map]

@[simp] theorem map_comp {M N P : Karoubi (Correspondence.GradedCategory k)}
    (f : M ⟶ N) (g : N ⟶ P) (s : ℤ) :
    map (f ≫ g) s = map f s ≫ map g s := by
  simp [map, Category.assoc]

/-- Passing to representatives is functorial, with no choice of representatives. -/
def functor (s : ℤ) :
    Karoubi (Correspondence.GradedCategory k) ⥤
      Karoubi (Correspondence.GradedCategory k) where
  obj M := representative M s
  map f := map f s
  map_id M := map_id M s
  map_comp f g := map_comp f g s

/-- The staged representative recovers the original motive naturally. -/
def comparisonNatIso (s : ℤ) : functor (k := k) s ≅ 𝟭 _ :=
  NatIso.ofComponents (fun M => comparison M s) (fun f => by
    simp [functor, map, Category.assoc])

/-- The canonical change of representative between any two stages. -/
def transition (M : Karoubi (Correspondence.GradedCategory k)) (s t : ℤ) :
    representative M s ≅ representative M t :=
  comparison M s ≪≫ (comparison M t).symm

/-- Changing a representative to the same stage is the identity comparison. -/
@[simp] theorem transition_refl (M : Karoubi (Correspondence.GradedCategory k))
    (s : ℤ) : transition M s s = Iso.refl _ := by
  apply Iso.ext
  simp [transition]

/-- Successive changes of stage agree with the direct change. -/
@[simp] theorem transition_trans (M : Karoubi (Correspondence.GradedCategory k))
    (s t r : ℤ) : transition M s t ≪≫ transition M t r = transition M s r := by
  apply Iso.ext
  simp [transition]

/-- Computing a morphism at a higher common stage gives the same morphism after
the explicit changes of representatives.  This holds for all stages; the bounds
needed to read both maps as degree-zero correspondences are in `degreeZeroMap`. -/
@[reassoc] theorem map_transition {M N : Karoubi (Correspondence.GradedCategory k)}
    (f : M ⟶ N) (s t : ℤ) :
    map f s ≫ (transition N s t).hom = (transition M s t).hom ≫ map f t := by
  simp [map, transition, Category.assoc]

@[reassoc] theorem map_transition_comp
    {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N)
    (s t r : ℤ) :
    map f s ≫ (transition N s t).hom ≫ (transition N t r).hom =
      (transition M s t).hom ≫ (transition M t r).hom ≫ map f r := by
  simp [map, transition, Category.assoc]

/-- Raising a common representative once agrees with computing the original
morphism at the next common stage, through the specified comparisons. -/
@[reassoc] theorem raiseMap_map_transition
    {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N) (s : ℤ) :
    raiseMap (map f s) ≫
        (ChowMotive.raiseTwistIso (representative N s) ≪≫ transition N s (s + 1)).hom =
      (ChowMotive.raiseTwistIso (representative M s) ≪≫ transition M s (s + 1)).hom ≫
        map f (s + 1) := by
  simp [raiseMap, map, transition, Category.assoc]

/-- Repeatedly raising a common representative agrees with the direct common
stage computation. Admissibility is only needed when reading these maps in degree zero. -/
@[reassoc] theorem raiseIterateMap_map_transition
    {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N)
    (s : ℤ) (n : ℕ) :
    raiseIterateMap (map f s) n ≫
        (ChowMotive.raiseTwistIterateIso (representative N s) n ≪≫
          transition N s (s + n)).hom =
      (ChowMotive.raiseTwistIterateIso (representative M s) n ≪≫
          transition M s (s + n)).hom ≫ map f (s + n) := by
  simp [raiseIterateMap, map, transition, Category.assoc]

/-- Equal Tate indices allow a graded correspondence to be read in degree zero. -/
def degreeZero {X Y : Correspondence.GradedCategory k} (h : X.2 = Y.2)
    (f : X ⟶ Y) : X.1 ⟶ Y.1 :=
  Correspondence.castDegree (by omega : Y.2 - X.2 = 0) f

/-- Reading a correspondence in degree zero and placing it back recovers the
original graded correspondence. -/
@[simp] theorem homOfDegreeZero_degreeZero
    {X Y : Correspondence.GradedCategory k} (h : X.2 = Y.2) (f : X ⟶ Y) :
    Correspondence.GradedCategory.homOfDegreeZero h (degreeZero h f) = f := by
  simp only [degreeZero, Correspondence.GradedCategory.homOfDegreeZero,
    Correspondence.castDegree_trans, Correspondence.castDegree_rfl]

/-- The conversion to degree zero preserves composition. -/
theorem degreeZero_comp {X Y Z : Correspondence.GradedCategory k}
    (hXY : X.2 = Y.2) (hYZ : Y.2 = Z.2) (f : X ⟶ Y) (g : Y ⟶ Z) :
    degreeZero (hXY.trans hYZ) (f ≫ g) = degreeZero hXY f ≫ degreeZero hYZ g := by
  change Correspondence.castDegree _ (Correspondence.castDegree _
      (Correspondence.composition X.1.scheme Y.1.scheme Z.1.scheme _ _ f g)) =
    Correspondence.composition X.1.scheme Y.1.scheme Z.1.scheme 0 0
      (Correspondence.castDegree _ f) (Correspondence.castDegree _ g)
  rw [Correspondence.composition_castDegree, Correspondence.castDegree_trans]

/-- A formal image in one fixed Tate degree, viewed as an effective motive. -/
def effective (M : Karoubi (Correspondence.GradedCategory k)) :
    Karoubi (Correspondence.Category k) where
  X := M.X.1
  p := degreeZero rfl M.p
  idem := by
    rw [← degreeZero_comp rfl rfl, M.idem]

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the Tate index sends the tensor unit to the effective tensor unit. -/
@[simp] theorem effective_unit :
    effective (𝟙_ (Karoubi (Correspondence.GradedCategory k))) =
      𝟙_ (Karoubi (Correspondence.Category k)) := by
  apply Karoubi.ext rfl
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

/-- The fixed formal Lefschetz projector in Tate degree zero. -/
def lefschetzGraded (k : Type u) [Field k] :
    Karoubi (Correspondence.GradedCategory k) :=
    { X := Correspondence.GradedCategory.ofScheme (ProjectiveSpace.schemeOver k 1) 0
      p := (Correspondence.GradedCategory.ProjectiveLine.tateRetract k).r ≫
        (Correspondence.GradedCategory.ProjectiveLine.tateRetract k).i
      idem := by
        simp only [Category.assoc, ← Category.assoc
          (Correspondence.GradedCategory.ProjectiveLine.tateRetract k).i,
          (Correspondence.GradedCategory.ProjectiveLine.tateRetract k).retract,
          Category.id_comp] }

/-- The fixed effective Lefschetz object: the image of the explicit hyperplane
and structure-map projector on the projective line. -/
def lefschetz (k : Type u) [Field k] : Karoubi (Correspondence.Category k) :=
  effective (lefschetzGraded k)

/-- The effective Lefschetz object retains precisely the specified projector. -/
theorem lefschetz_p (k : Type u) [Field k] :
    (lefschetz k).p = degreeZero rfl
      ((Correspondence.GradedCategory.ProjectiveLine.tateRetract k).r ≫
        (Correspondence.GradedCategory.ProjectiveLine.tateRetract k).i) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the Tate index removes a simultaneous twist without altering
the effective projector. -/
theorem effective_twist (M : Karoubi (Correspondence.GradedCategory k)) (n : ℤ) :
    effective (ChowMotive.twist M n) = effective M := by
  apply Karoubi.ext (P := effective (ChowMotive.twist M n)) (Q := effective M) rfl
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  change Correspondence.castDegree _ (Correspondence.castDegree _ M.p) =
    Correspondence.castDegree _ M.p
  rw [Correspondence.castDegree_trans]

set_option backward.isDefEq.respectTransparency false in
/-- Reading equal-index maps in degree zero commutes with tensor products. -/
theorem degreeZero_tensor {X Y Z W : Correspondence.GradedCategory k}
    (hXY : X.2 = Y.2) (hZW : Z.2 = W.2) (f : X ⟶ Y) (g : Z ⟶ W) :
    degreeZero (by change X.2 + Z.2 = Y.2 + W.2; omega) (f ⊗ₘ g) =
      degreeZero hXY f ⊗ₘ degreeZero hZW g := by
  have ht {r s : ℤ} (hr : r = 0) (hs : s = 0)
      (c : Correspondence.Rational X.1.scheme Y.1.scheme r)
      (d : Correspondence.Rational Z.1.scheme W.1.scheme s) :
      Correspondence.castDegree (by omega : r + s = 0) (Correspondence.tensor c d) =
        Correspondence.tensorHom (Correspondence.castDegree hr c)
          (Correspondence.castDegree hs d) := by
    subst r
    subst s
    simp only [castDegree_zero]
    exact (Correspondence.castDegree_eq_transport rfl
      (Correspondence.tensor c d)).trans (Correspondence.tensor_degreeZero c d)
  change Correspondence.castDegree _ (Correspondence.castDegree _
      (Correspondence.tensor f g)) =
    Correspondence.tensorHom (Correspondence.castDegree _ f) (Correspondence.castDegree _ g)
  rw [Correspondence.castDegree_trans]
  exact ht (by omega) (by omega) f g

set_option backward.isDefEq.respectTransparency false in
/-- The effective projector of a tensor product is the tensor of the effective
projectors; the equality retains the actual tensor correspondence. -/
theorem effective_tensor (M N : Karoubi (Correspondence.GradedCategory k)) :
    effective (M ⊗ N) = effective M ⊗ effective N := by
  apply Karoubi.ext (P := effective (M ⊗ N)) (Q := effective M ⊗ effective N) rfl
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact degreeZero_tensor rfl rfl M.p N.p

/-- Raising once adds exactly the fixed effective Lefschetz factor. -/
theorem effective_raiseTwist (M : Karoubi (Correspondence.GradedCategory k)) :
    effective (ChowMotive.raiseTwist M) = effective M ⊗ lefschetz k := by
  change effective (ChowMotive.twist (M ⊗ lefschetzGraded k) 1) = _
  rw [effective_twist, effective_tensor]
  rfl

/-- A map between formal images with equal Tate indices is already an effective map. -/
def effectiveHom {M N : Karoubi (Correspondence.GradedCategory k)}
    (h : M.X.2 = N.X.2) (f : M ⟶ N) : effective M ⟶ effective N where
  f := degreeZero h f.f
  comm := by
    change degreeZero rfl M.p ≫ degreeZero h f.f ≫ degreeZero rfl N.p = degreeZero h f.f
    rw [← degreeZero_comp, ← degreeZero_comp]
    exact congrArg (degreeZero h) f.comm

/-- Conversion to effective motives preserves identity maps. -/
@[simp] theorem effectiveHom_id (M : Karoubi (Correspondence.GradedCategory k)) :
    effectiveHom rfl (𝟙 M) = 𝟙 (effective M) := by
  apply Karoubi.hom_ext
  rfl

/-- Conversion to effective motives preserves composition. -/
@[simp] theorem effectiveHom_comp {M N P : Karoubi (Correspondence.GradedCategory k)}
    (hMN : M.X.2 = N.X.2) (hNP : N.X.2 = P.X.2) (f : M ⟶ N) (g : N ⟶ P) :
    effectiveHom (hMN.trans hNP) (f ≫ g) = effectiveHom hMN f ≫ effectiveHom hNP g := by
  apply Karoubi.hom_ext
  exact degreeZero_comp hMN hNP f.f g.f

set_option backward.isDefEq.respectTransparency false in
/-- Tensoring equal-index maps commutes with passage to effective motives,
including the canonical equalities of tensor projectors. -/
@[reassoc] theorem effectiveHom_tensor
    {M N P Q : Karoubi (Correspondence.GradedCategory k)}
    (hMN : M.X.2 = N.X.2) (hPQ : P.X.2 = Q.X.2) (f : M ⟶ N) (g : P ⟶ Q) :
    effectiveHom (by change M.X.2 + P.X.2 = N.X.2 + Q.X.2; omega) (f ⊗ₘ g) ≫
        eqToHom (effective_tensor N Q) =
      eqToHom (effective_tensor M P) ≫ (effectiveHom hMN f ⊗ₘ effectiveHom hPQ g) := by
  apply Karoubi.hom_ext
  simp only [Karoubi.comp_f, Karoubi.eqToHom_f, eqToHom_refl, Category.comp_id]
  change degreeZero (X := M.X ⊗ P.X) (Y := N.X ⊗ Q.X)
      (by change M.X.2 + P.X.2 = N.X.2 + Q.X.2; omega) (f.f ⊗ₘ g.f) ≫
      degreeZero (X := N.X ⊗ Q.X) (Y := N.X ⊗ Q.X) rfl (N.p ⊗ₘ Q.p) =
    degreeZero (X := M.X ⊗ P.X) (Y := M.X ⊗ P.X) rfl (M.p ⊗ₘ P.p) ≫
      (degreeZero hMN f.f ⊗ₘ degreeZero hPQ g.f)
  rw [degreeZero_tensor hMN hPQ, degreeZero_tensor rfl rfl, degreeZero_tensor rfl rfl]
  exact (Karoubi.comp_p (effectiveHom hMN f ⊗ₘ effectiveHom hPQ g)).trans
    (Karoubi.p_comp (effectiveHom hMN f ⊗ₘ effectiveHom hPQ g)).symm

/-! An isomorphism between equal-stage graded motives descends to the
degree-zero effective motives. -/
def effectiveIso {M N : Karoubi (Correspondence.GradedCategory k)}
    (h : M.X.2 = N.X.2) (e : M ≅ N) : effective M ≅ effective N where
  hom := effectiveHom h e.hom
  inv := effectiveHom h.symm e.inv
  hom_inv_id := by
    rw [← effectiveHom_comp]
    simpa using e.hom_inv_id
  inv_hom_id := by
    rw [← effectiveHom_comp]
    simpa using e.inv_hom_id

/-- Reading a fixed homogeneous Hom in degree zero is injective. -/
theorem degreeZero_injective {X Y : Correspondence.GradedCategory k}
    (h : X.2 = Y.2) : Function.Injective (degreeZero h : (X ⟶ Y) → (X.1 ⟶ Y.1)) := by
  intro f g hfg
  simpa only [homOfDegreeZero_degreeZero] using
    congrArg (Correspondence.GradedCategory.homOfDegreeZero h) hfg

@[simp] theorem degreeZero_homOfDegreeZero {X Y : Correspondence.GradedCategory k}
    (h : X.2 = Y.2) (f : X.1 ⟶ Y.1) :
    degreeZero h (Correspondence.GradedCategory.homOfDegreeZero h f) = f := by
  simp only [degreeZero, Correspondence.GradedCategory.homOfDegreeZero,
    Correspondence.castDegree_trans, castDegree_zero]

@[simp] theorem degreeZero_id (X : Correspondence.GradedCategory k) :
    degreeZero rfl (𝟙 X) = 𝟙 X.1 := by
  exact degreeZero_homOfDegreeZero rfl (𝟙 X.1)

set_option backward.isDefEq.respectTransparency false in
/-- Simultaneous twisting does not change the degree-zero correspondence. -/
@[simp] theorem degreeZero_twistHom {M N : Karoubi (Correspondence.GradedCategory k)}
    (h : M.X.2 = N.X.2) (f : M ⟶ N) (n : ℤ) :
    degreeZero (by change M.X.2 + n = N.X.2 + n; omega) (ChowMotive.twistHom f n).f =
      degreeZero h f.f := by
  exact Correspondence.castDegree_trans (ChowMotive.twistDegree M.X.2 N.X.2 n)
    (by omega : (N.X.2 + n) - (M.X.2 + n) = 0) f.f

@[simp] theorem degreeZero_twist_projector
    (M : Karoubi (Correspondence.GradedCategory k)) (n : ℤ) :
    degreeZero rfl (ChowMotive.twist M n).p = degreeZero rfl M.p :=
  degreeZero_twistHom rfl (𝟙 M) n

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The point-factor cancellation used in `raiseTwistIso` is natural on
equal-index morphisms, by the ordinary degree-zero right unitor. -/
theorem twistTensorPointIso_naturality
    {M N : Karoubi (Correspondence.GradedCategory k)} (h : M.X.2 = N.X.2)
    (f : M ⟶ N) :
    (ChowMotive.twistFunctor k 1).map
        (f ⊗ₘ 𝟙 (ChowMotive.tateTwist (SchemeOverField.point k) (-1))) ≫
        (ChowMotive.twistTensorPointIso N).hom =
      (ChowMotive.twistTensorPointIso M).hom ≫ f := by
  apply Karoubi.hom_ext
  apply degreeZero_injective (by change M.X.2 + -1 + 1 = N.X.2; omega)
  simp only [Karoubi.comp_f]
  rw [degreeZero_comp (by change M.X.2 + -1 + 1 = N.X.2 + -1 + 1; omega)
    (by change N.X.2 + -1 + 1 = N.X.2; omega),
    degreeZero_comp (by change M.X.2 + -1 + 1 = M.X.2; omega) h]
  have hpoint (P : Karoubi (Correspondence.GradedCategory k)) :
      degreeZero (by change P.X.2 + -1 + 1 = P.X.2; omega)
          (ChowMotive.twistTensorPointIso P).hom.f =
        (ρ_ (effective P)).hom.f := by
    let A := (ChowMotive.twist
      (P ⊗ ChowMotive.tateTwist (SchemeOverField.point k) (-1)) 1).X
    have hA : A.2 = P.X.2 := by change P.X.2 + -1 + 1 = P.X.2; omega
    change degreeZero hA (_ ≫ _ ≫ _) = _
    rw [degreeZero_comp (X := A) (Y := A) (Z := P.X) rfl hA,
      degreeZero_comp (X := A) (Y := P.X) (Z := P.X) hA rfl,
      degreeZero_homOfDegreeZero, degreeZero_twist_projector]
    change degreeZero _ (P.p ⊗ₘ 𝟙
      (Correspondence.GradedCategory.ofScheme (SchemeOverField.point k) (-1))) ≫ _ = _
    rw [degreeZero_tensor rfl rfl, degreeZero_id]
    rfl
  rw [hpoint M, hpoint N]
  change degreeZero (show (ChowMotive.twist (M ⊗ ChowMotive.tateTwist (SchemeOverField.point k) (-1)) 1).X.2 =
      (ChowMotive.twist (N ⊗ ChowMotive.tateTwist (SchemeOverField.point k) (-1)) 1).X.2 from by
      change M.X.2 + -1 + 1 = N.X.2 + -1 + 1; omega) (ChowMotive.twistHom _ 1).f ≫ _ = _
  rw [degreeZero_twistHom (by change M.X.2 + -1 = N.X.2 + -1; omega)]
  change degreeZero (show (M.X ⊗ Correspondence.GradedCategory.ofScheme (SchemeOverField.point k) (-1)).2 =
      (N.X ⊗ Correspondence.GradedCategory.ofScheme (SchemeOverField.point k) (-1)).2 from by
      change M.X.2 + -1 = N.X.2 + -1; omega)
      (f.f ⊗ₘ 𝟙 (Correspondence.GradedCategory.ofScheme (SchemeOverField.point k) (-1))) ≫ _ = _
  rw [degreeZero_tensor h rfl f.f
    (𝟙 (Correspondence.GradedCategory.ofScheme (SchemeOverField.point k) (-1)))]
  rw [degreeZero_id (Correspondence.GradedCategory.ofScheme (SchemeOverField.point k) (-1))]
  exact congrArg Karoubi.Hom.f (MonoidalCategory.rightUnitor_naturality (effectiveHom h f))

/-- The explicit map from a Lefschetz factor to the point of index `-1`. -/
def raiseUntwistedHom (M : Karoubi (Correspondence.GradedCategory k)) :
    M ⊗ lefschetzGraded k ⟶ M ⊗ ChowMotive.tateTwist (SchemeOverField.point k) (-1) where
  f := M.p ⊗ₘ (Correspondence.GradedCategory.ProjectiveLine.tateRetract k).r
  comm := by
    change (M.p ⊗ₘ (_ ≫ _)) ≫ (M.p ⊗ₘ _) ≫ (M.p ⊗ₘ 𝟙 _) = _
    simp only [MonoidalCategory.tensorHom_comp_tensorHom, Karoubi.idem,
      Category.assoc, (Correspondence.GradedCategory.ProjectiveLine.tateRetract k).retract,
      Category.comp_id, Category.id_comp]
    erw [(Correspondence.GradedCategory.ProjectiveLine.tateRetract k).retract]
    exact congrArg (fun a => M.p ⊗ₘ a) (Category.comp_id _)

@[reassoc] theorem raiseUntwistedHom_naturality
    {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N) :
    (f ⊗ₘ 𝟙 (lefschetzGraded k)) ≫ raiseUntwistedHom N =
      raiseUntwistedHom M ≫
        (f ⊗ₘ 𝟙 (ChowMotive.tateTwist (SchemeOverField.point k) (-1))) := by
  apply Karoubi.hom_ext
  change (f.f ⊗ₘ (_ ≫ _)) ≫ (N.p ⊗ₘ _) =
    (M.p ⊗ₘ _) ≫ (f.f ⊗ₘ 𝟙 _)
  simp only [MonoidalCategory.tensorHom_comp_tensorHom, Karoubi.comp_p, Karoubi.p_comp,
    Category.assoc, (Correspondence.GradedCategory.ProjectiveLine.tateRetract k).retract,
    Category.id_comp, Category.comp_id]
  erw [(Correspondence.GradedCategory.ProjectiveLine.tateRetract k).retract]
  exact congrArg (fun a => f.f ⊗ₘ a) (Category.comp_id _)

/-- Expose the two explicit factors of the original Lefschetz comparison. -/
theorem raiseTwistIso_hom (M : Karoubi (Correspondence.GradedCategory k)) :
    (ChowMotive.raiseTwistIso M).hom =
      (ChowMotive.twistFunctor k 1).map (raiseUntwistedHom M) ≫
        (ChowMotive.twistTensorPointIso M).hom := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Conjugating by the original Lefschetz comparison is the actual tensor
with the Lefschetz projector, followed by simultaneous twisting. -/
theorem raiseMap_eq_twistHom_tensor
    {M N : Karoubi (Correspondence.GradedCategory k)} (h : M.X.2 = N.X.2)
    (f : M ⟶ N) :
    raiseMap f = ChowMotive.twistHom (f ⊗ₘ 𝟙 (lefschetzGraded k)) 1 := by
  apply (cancel_mono (ChowMotive.raiseTwistIso N).hom).mp
  rw [raiseMap_naturality, raiseTwistIso_hom M, raiseTwistIso_hom N]
  change _ = (ChowMotive.twistFunctor k 1).map _ ≫ _ ≫ _
  have he := congrArg (ChowMotive.twistFunctor k 1).map (raiseUntwistedHom_naturality f)
  simp only [Functor.map_comp] at he
  simp only [Category.assoc]
  rw [← twistTensorPointIso_naturality h f]
  simpa only [Category.assoc] using
    congrArg (fun a => a ≫ (ChowMotive.twistTensorPointIso N).hom) he.symm

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem effective_twist_eqToHom_f
    (M : Karoubi (Correspondence.GradedCategory k)) (n : ℤ) :
    (eqToHom (effective_twist M n)).f = (effective M).p := by
  simp only [Karoubi.eqToHom_f, eqToHom_refl, Category.comp_id]
  exact Correspondence.castDegree_trans (ChowMotive.twistDegree M.X.2 M.X.2 n)
    (by omega : (M.X.2 + n) - (M.X.2 + n) = 0) M.p

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem effective_tensor_eqToHom_f
    (M N : Karoubi (Correspondence.GradedCategory k)) :
    (eqToHom (effective_tensor M N)).f = (effective M ⊗ effective N).p := by
  simp only [Karoubi.eqToHom_f, eqToHom_refl, Category.comp_id]
  exact degreeZero_tensor rfl rfl M.p N.p

set_option backward.isDefEq.respectTransparency false in
@[reassoc] theorem effectiveHom_twist_naturality
    {M N : Karoubi (Correspondence.GradedCategory k)}
    (h : M.X.2 = N.X.2) (f : M ⟶ N) (n : ℤ) :
    effectiveHom (by change M.X.2 + n = N.X.2 + n; omega) (ChowMotive.twistHom f n) ≫
        eqToHom (effective_twist N n) =
      eqToHom (effective_twist M n) ≫ effectiveHom h f := by
  apply Karoubi.hom_ext
  simp only [Karoubi.comp_f, effective_twist_eqToHom_f]
  change degreeZero (show (ChowMotive.twist M n).X.2 =
      (ChowMotive.twist N n).X.2 from by change M.X.2 + n = N.X.2 + n; omega)
      (ChowMotive.twistHom f n).f ≫ (effective N).p =
    (effective M).p ≫ (effectiveHom h f).f
  rw [degreeZero_twistHom h]
  exact (Karoubi.comp_p (effectiveHom h f)).trans (Karoubi.p_comp (effectiveHom h f)).symm

set_option backward.isDefEq.respectTransparency false in
@[reassoc] theorem effectiveHom_tensor_naturality
    {M N P Q : Karoubi (Correspondence.GradedCategory k)}
    (h : M.X.2 = N.X.2) (h' : P.X.2 = Q.X.2) (f : M ⟶ N) (g : P ⟶ Q) :
    effectiveHom (by change M.X.2 + P.X.2 = N.X.2 + Q.X.2; omega) (f ⊗ₘ g) ≫
        eqToHom (effective_tensor N Q) =
      eqToHom (effective_tensor M P) ≫ (effectiveHom h f ⊗ₘ effectiveHom h' g) := by
  apply Karoubi.hom_ext
  simp only [Karoubi.comp_f, effective_tensor_eqToHom_f]
  change degreeZero (show (M.X ⊗ P.X).2 = (N.X ⊗ Q.X).2 from by
      change M.X.2 + P.X.2 = N.X.2 + Q.X.2; omega)
      (f.f ⊗ₘ g.f) ≫ (effective N ⊗ effective Q).p =
    (effective M ⊗ effective P).p ≫ (effectiveHom h f ⊗ₘ effectiveHom h' g).f
  rw [degreeZero_tensor h h']
  exact (Karoubi.comp_p (effectiveHom h f ⊗ₘ effectiveHom h' g)).trans
    (Karoubi.p_comp (effectiveHom h f ⊗ₘ effectiveHom h' g)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The effective raised map tensors with the actual Lefschetz projector. -/
@[reassoc] theorem effectiveHom_raiseMap_naturality
    {M N : Karoubi (Correspondence.GradedCategory k)}
    (h : M.X.2 = N.X.2) (f : M ⟶ N) :
    effectiveHom (by change M.X.2 + 0 + 1 = N.X.2 + 0 + 1; omega) (raiseMap f) ≫
        eqToHom (effective_raiseTwist N) =
      eqToHom (effective_raiseTwist M) ≫ (effectiveHom h f ⊗ₘ 𝟙 (lefschetz k)) := by
  rw [raiseMap_eq_twistHom_tensor h f]
  change effectiveHom _ (ChowMotive.twistHom _ 1) ≫
      eqToHom ((effective_twist (N ⊗ lefschetzGraded k) 1).trans
        (effective_tensor N (lefschetzGraded k))) =
    eqToHom ((effective_twist (M ⊗ lefschetzGraded k) 1).trans
      (effective_tensor M (lefschetzGraded k))) ≫ _
  rw [← eqToHom_trans (effective_twist (N ⊗ lefschetzGraded k) 1)
      (effective_tensor N (lefschetzGraded k)),
    ← eqToHom_trans (effective_twist (M ⊗ lefschetzGraded k) 1)
      (effective_tensor M (lefschetzGraded k))]
  simp only [Category.assoc]
  rw [effectiveHom_twist_naturality_assoc
    (by change M.X.2 + 0 = N.X.2 + 0; omega) (f ⊗ₘ 𝟙 (lefschetzGraded k)) 1]
  rw [effectiveHom_tensor_naturality h rfl f (𝟙 (lefschetzGraded k)), effectiveHom_id]
  rfl

/-- The recursive representative comparison retains its original last
Lefschetz map, including the equality identifying the next representative. -/
theorem comparison_succ (M : Karoubi (Correspondence.GradedCategory k))
    (s : ℤ) (hM : M.X.2 ≤ s) :
    eqToIso (representative_succ M s hM) ≪≫
        ChowMotive.raiseTwistIso (representative M s) ≪≫ comparison M s =
      comparison M (s + 1) := by
  have hn : (s + 1 - M.X.2).toNat = (s - M.X.2).toNat + 1 := by omega
  have hrec (n m : ℕ) (h : m = n + 1) :
      eqToIso (congrArg (ChowMotive.raiseTwistIterate M) h) ≪≫
          ChowMotive.raiseTwistIso (ChowMotive.raiseTwistIterate M n) ≪≫
          ChowMotive.raiseTwistIterateIso M n = ChowMotive.raiseTwistIterateIso M m := by
    subst m
    simp only [eqToIso_refl, Iso.refl_trans, ChowMotive.raiseTwistIterateIso]
  exact hrec _ _ hn

@[reassoc] theorem map_succ
    {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N) (s : ℤ)
    (hM : M.X.2 ≤ s) (hN : N.X.2 ≤ s) :
    map f (s + 1) ≫ eqToHom (representative_succ N s hN) =
      eqToHom (representative_succ M s hM) ≫ raiseMap (map f s) := by
  unfold map
  rw [← comparison_succ M s hM, ← comparison_succ N s hN]
  simp [raiseMap, Category.assoc]

@[simp] theorem effectiveHom_eqToHom {M N : Karoubi (Correspondence.GradedCategory k)}
    (h : M = N) :
    effectiveHom (congrArg (fun P => P.X.2) h) (eqToHom h) =
      eqToHom (congrArg effective h) := by
  subst N
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Consecutive common-stage maps differ by tensoring with the specified
Lefschetz projector, through the canonical representative equalities. -/
@[reassoc] theorem effectiveMap_succ_tensor
    {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N) (s : ℤ)
    (hM : M.X.2 ≤ s) (hN : N.X.2 ≤ s) :
    effectiveHom ((representative_index M (s + 1) (by omega)).trans
        (representative_index N (s + 1) (by omega)).symm) (map f (s + 1)) ≫
        eqToHom ((congrArg effective (representative_succ N s hN)).trans
          (effective_raiseTwist (representative N s))) =
      eqToHom ((congrArg effective (representative_succ M s hM)).trans
          (effective_raiseTwist (representative M s))) ≫
        (effectiveHom ((representative_index M s hM).trans
          (representative_index N s hN).symm) (map f s) ⊗ₘ 𝟙 (lefschetz k)) := by
  have he := congrArg (effectiveHom (show
      (representative M (s + 1)).X.2 = (ChowMotive.raiseTwist (representative N s)).X.2 by
        rw [representative_index M (s + 1) (by omega)]
        change s + 1 = (representative N s).X.2 + 0 + 1
        rw [representative_index N s hN]
        omega)) (map_succ f s hM hN)
  rw [effectiveHom_comp
    ((representative_index M (s + 1) (by omega)).trans
      (representative_index N (s + 1) (by omega)).symm)
    (congrArg (fun P => P.X.2) (representative_succ N s hN)),
    effectiveHom_comp (congrArg (fun P => P.X.2) (representative_succ M s hM))
      (by change (representative M s).X.2 + 0 + 1 = (representative N s).X.2 + 0 + 1
          rw [representative_index M s hM, representative_index N s hN]),
    effectiveHom_eqToHom, effectiveHom_eqToHom] at he
  have ht := effectiveHom_raiseMap_naturality
    ((representative_index M s hM).trans (representative_index N s hN).symm) (map f s)
  calc
    _ = eqToHom (congrArg effective (representative_succ M s hM)) ≫
        effectiveHom (by
          change (representative M s).X.2 + 0 + 1 = (representative N s).X.2 + 0 + 1
          rw [representative_index M s hM, representative_index N s hN]) (raiseMap (map f s)) ≫
        eqToHom (effective_raiseTwist (representative N s)) := by
      simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] using
        congrArg (fun a => a ≫ eqToHom (effective_raiseTwist (representative N s))) he
    _ = _ := by
      simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] using
        congrArg (fun a => eqToHom (congrArg effective (representative_succ M s hM)) ≫ a) ht

/-! Comparison of the two effective representatives obtained at one common
stage, after raising the original motive once. -/
def raiseStageIso (M : Karoubi (Correspondence.GradedCategory k)) (s : ℤ)
    (hM : M.X.2 ≤ s) (hRaise : (ChowMotive.raiseTwist M).X.2 ≤ s) :
    effective (representative (ChowMotive.raiseTwist M) s) ≅
      effective (representative M s) :=
  effectiveIso
    ((representative_index (ChowMotive.raiseTwist M) s hRaise).trans
      (representative_index M s hM).symm)
    (comparison (ChowMotive.raiseTwist M) s ≪≫
      ChowMotive.raiseTwistIso M ≪≫ (comparison M s).symm)

/-- The motives for which `s` is an admissible common stage. -/
def below (s : ℤ) : ObjectProperty (Karoubi (Correspondence.GradedCategory k)) :=
  fun M => M.X.2 ≤ s

/-- At a fixed admissible stage every motive and every morphism can be read using
only degree-zero correspondences, including its actual projector. -/
def effectiveFunctor (s : ℤ) :
    (below (k := k) s).FullSubcategory ⥤ Karoubi (Correspondence.Category k) where
  obj M := effective (representative M.obj s)
  map {M N} f := effectiveHom
    ((representative_index M.obj s M.property).trans
      (representative_index N.obj s N.property).symm) (map f.hom s)
  map_id M := by
    change effectiveHom _ (map (𝟙 M.obj) s) = _
    rw [map_id]
    exact effectiveHom_id _
  map_comp {M N P} f g := by
    change effectiveHom _ (map (f.hom ≫ g.hom) s) = _
    rw [map_comp]
    exact effectiveHom_comp _ _ _ _

/-- The actual degree-zero correspondence at an admissible common stage. -/
def degreeZeroMap {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N)
    (s : ℤ) (hM : M.X.2 ≤ s) (hN : N.X.2 ≤ s) :
    (representative M s).X.1 ⟶ (representative N s).X.1 :=
  degreeZero ((representative_index M s hM).trans (representative_index N s hN).symm)
    (map f s).f

/-- The effective map has exactly the original degree-zero representative as its
underlying correspondence, also when the original Tate indices differ. -/
theorem effectiveHom_f_degreeZeroMap
    {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N)
    (s : ℤ) (hM : M.X.2 ≤ s) (hN : N.X.2 ≤ s) :
    (effectiveHom ((representative_index M s hM).trans
      (representative_index N s hN).symm) (map f s)).f =
        degreeZeroMap f s hM hN := rfl

/-- At a common stage the identity acts by the representative's projector. -/
@[simp] theorem degreeZeroMap_id
    (M : Karoubi (Correspondence.GradedCategory k)) (s : ℤ) (hM : M.X.2 ≤ s) :
    degreeZeroMap (𝟙 M) s hM hM = (effective (representative M s)).p := by
  unfold degreeZeroMap
  rw [map_id]
  rfl

/-- The effective one-step comparison is the degree-zero representative of the
specified Lefschetz comparison, with no new choice of inverse. -/
theorem raiseStageIso_hom_f
    (M : Karoubi (Correspondence.GradedCategory k)) (s : ℤ)
    (hM : M.X.2 ≤ s) (hRaise : (ChowMotive.raiseTwist M).X.2 ≤ s) :
    (raiseStageIso M s hM hRaise).hom.f =
      degreeZeroMap (ChowMotive.raiseTwistIso M).hom s hRaise hM := rfl

/-- The degree-zero representative retains the original staged correspondence. -/
@[simp] theorem degreeZeroMap_graded
    {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N)
    (s : ℤ) (hM : M.X.2 ≤ s) (hN : N.X.2 ≤ s) :
    Correspondence.GradedCategory.homOfDegreeZero
        ((representative_index M s hM).trans (representative_index N s hN).symm)
        (degreeZeroMap f s hM hN) = (map f s).f :=
  homOfDegreeZero_degreeZero _ _

/-- Composition can be computed entirely using degree-zero correspondences at
any common stage above all three Tate indices. -/
theorem degreeZeroMap_comp {M N P : Karoubi (Correspondence.GradedCategory k)}
    (f : M ⟶ N) (g : N ⟶ P) (s : ℤ)
    (hM : M.X.2 ≤ s) (hN : N.X.2 ≤ s) (hP : P.X.2 ≤ s) :
    degreeZeroMap (f ≫ g) s hM hP =
      degreeZeroMap f s hM hN ≫ degreeZeroMap g s hN hP := by
  unfold degreeZeroMap
  rw [map_comp]
  exact degreeZero_comp _ _ _ _

/-- Raising the original morphism commutes with its degree-zero representative
at any admissible common stage. No equality of the original Tate indices is needed. -/
@[reassoc] theorem degreeZeroMap_raiseMap_naturality
    {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N) (s : ℤ)
    (hM : M.X.2 ≤ s) (hN : N.X.2 ≤ s)
    (hRaiseM : (ChowMotive.raiseTwist M).X.2 ≤ s)
    (hRaiseN : (ChowMotive.raiseTwist N).X.2 ≤ s) :
    degreeZeroMap (raiseMap f) s hRaiseM hRaiseN ≫
        degreeZeroMap (ChowMotive.raiseTwistIso N).hom s hRaiseN hN =
      degreeZeroMap (ChowMotive.raiseTwistIso M).hom s hRaiseM hM ≫
        degreeZeroMap f s hM hN := by
  rw [← degreeZeroMap_comp, ← degreeZeroMap_comp, raiseMap_naturality]

/-- The same degree-zero square commutes for any number of Lefschetz factors. -/
@[reassoc] theorem degreeZeroMap_raiseIterateMap_naturality
    {M N : Karoubi (Correspondence.GradedCategory k)} (f : M ⟶ N) (s : ℤ)
    (n : ℕ) (hM : M.X.2 ≤ s) (hN : N.X.2 ≤ s)
    (hRaiseM : (ChowMotive.raiseTwistIterate M n).X.2 ≤ s)
    (hRaiseN : (ChowMotive.raiseTwistIterate N n).X.2 ≤ s) :
    degreeZeroMap (raiseIterateMap f n) s hRaiseM hRaiseN ≫
        degreeZeroMap (ChowMotive.raiseTwistIterateIso N n).hom s hRaiseN hN =
      degreeZeroMap (ChowMotive.raiseTwistIterateIso M n).hom s hRaiseM hM ≫
        degreeZeroMap f s hM hN := by
  rw [← degreeZeroMap_comp, ← degreeZeroMap_comp, raiseIterateMap_naturality]

end TateStage

end ChowMotive

namespace ChowMotive.ProjectiveLine

open AlgebraicGeometry AlgebraicGeometry.Correspondence CategoryTheory
open CategoryTheory.Idempotents
open scoped CategoryTheory.MonoidalCategory

/-- A `ℚ`-linear strong symmetric monoidal functor on degree-zero Chow correspondences
whose image of `timesPoint x` splits as a tensor-invertible retract of the image of
`ℙ¹` extends uniquely, up to a unique compatible monoidal isomorphism, to Chow motives. -/
theorem existsUniqueFactorization {k : Type u} [Field k]
    {C : Type v} [Category.{w} C] [Preadditive C] [Linear ℚ C]
    [MonoidalCategory C] [SymmetricCategory C] [IsIdempotentComplete C]
    (F : Correspondence.Category k ⥤ C) [F.Braided] [F.Linear ℚ]
    (x : SchemeOverField.point k ⟶ ProjectiveSpace.schemeOver k 1)
    (U : C) [MonoidalCategory.isInvertibleObject U]
    (r : Retract U (F.obj (Correspondence.ProjectiveLine.asObject k)))
    (h_c2 : let c₂ : Correspondence.ProjectiveLine.asObject k ⟶
        Correspondence.ProjectiveLine.asObject k :=
      Correspondence.ProjectiveLine.timesPoint x
      r.r ≫ r.i = F.map c₂) :
    ∃ P : ChowMotive.Factorization k F, ∀ Q : ChowMotive.Factorization k F,
      ∃! e : P.lift ≅ Q.lift,
        (ChowMotive.restriction k C).mapIso e ≪≫ Q.comparison = P.comparison := sorry

end ChowMotive.ProjectiveLine
