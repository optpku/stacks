module

public import ReasLib.AlgebraicGeometry.BivariantClass.Additive
public import ReasLib.AlgebraicGeometry.ChowCohomology.Restriction
public import ReasLib.AlgebraicGeometry.BivariantClass.Composition
public import ReasLib.AlgebraicGeometry.BivariantClass.ProperPushforward

/-!
# Homogeneous cutoff bivariant classes

The carrier is ambient below the cutoff and relative from the cutoff onward.
The three mixed operations are the actual bivariant composition and restriction
maps. No associative multiplication on an arbitrary fixed cutoff is asserted.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

/-- The degree-`n` part of the cutoff family: ambient Chow cohomology below `p`, and
bivariant classes on the closed immersion from degree `p` onward. -/
def Cutoff
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {Z X : Over S} [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType X.hom]
    (i : Z ⟶ X) [IsClosedImmersion i.left] (p : ℕ) (n : ℤ) : Type (u + 1) :=
  if n < (p : ℤ) then ChowCohomology.degree δ X.hom n else BivariantClass δ i n

/-- The cutoff family is the stated degreewise conditional. -/
theorem cutoff_def
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {Z X : Over S} [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType X.hom]
    (i : Z ⟶ X) [IsClosedImmersion i.left] (p : ℕ) (n : ℤ) :
    Cutoff δ i p n =
      (if n < (p : ℤ) then ChowCohomology.degree δ X.hom n
        else BivariantClass δ i n) := by
  rfl

namespace Cutoff

private theorem cap_ext
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    {f : X ⟶ Y} {p : ℤ} {c d : BivariantClass δ f p}
    (h : (c.cap : CapFamily δ f p) = (d.cap : CapFamily δ f p)) : c = d := by
  exact BivariantClass.ext δ h
private theorem cast_zero
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    {f g : X ⟶ Y} (e : f = g) (p : ℤ) :
    (e ▸ pointwiseZero δ f p) = pointwiseZero δ g p := by
  cases e
  rfl

private theorem cast_add
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    {f g : X ⟶ Y} (e : f = g) (p : ℤ) (c d : BivariantClass δ f p) :
    (e ▸ pointwiseAdd δ f p c d) = pointwiseAdd δ g p (e ▸ c) (e ▸ d) := by
  cases e
  rfl

private theorem comp_zero_right
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X Y Z : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType Z.hom] (f : X ⟶ Y) (g : Y ⟶ Z) (p q : ℤ)
    (c : BivariantClass δ f p) :
    BivariantClass.comp δ f g c (pointwiseZero δ g q) =
      pointwiseZero δ (f ≫ g) (p + q) := by
  apply cap_ext δ
  funext X' Z' _ _ i fg' h _ square k
  dsimp [BivariantClass.comp, compCap, pointwiseZero]
  simp

private theorem comp_zero_left
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X Y Z : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType Z.hom] (f : X ⟶ Y) (g : Y ⟶ Z) (p q : ℤ)
    (d : BivariantClass δ g q) :
    BivariantClass.comp δ f g (pointwiseZero δ f p) d =
      pointwiseZero δ (f ≫ g) (p + q) := by
  apply cap_ext δ
  funext X' Z' _ _ i fg' h _ square k
  dsimp [BivariantClass.comp, compCap, pointwiseZero]
  simp

private theorem comp_add_right
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X Y Z : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType Z.hom] (f : X ⟶ Y) (g : Y ⟶ Z) (p q : ℤ)
    (c : BivariantClass δ f p) (d e : BivariantClass δ g q) :
    BivariantClass.comp δ f g c (pointwiseAdd δ g q d e) =
      pointwiseAdd δ (f ≫ g) (p + q)
        (BivariantClass.comp δ f g c d) (BivariantClass.comp δ f g c e) := by
  apply cap_ext δ
  funext X' Z' _ _ i fg' h _ square k
  dsimp [BivariantClass.comp, compCap, pointwiseAdd]
  simp only [AddMonoidHom.comp_add]

private theorem comp_add_left
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {X Y Z : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType Z.hom] (f : X ⟶ Y) (g : Y ⟶ Z) (p q : ℤ)
    (c d : BivariantClass δ f p) (e : BivariantClass δ g q) :
    BivariantClass.comp δ f g (pointwiseAdd δ f p c d) e =
      pointwiseAdd δ (f ≫ g) (p + q)
        (BivariantClass.comp δ f g c e) (BivariantClass.comp δ f g d e) := by
  apply cap_ext δ
  funext X' Z' _ _ i fg' h _ square k
  dsimp [BivariantClass.comp, compCap, pointwiseAdd]
  simp only [AddMonoidHom.add_comp, AddMonoidHom.comp_add]

private theorem castGroup_zero {A B : Type (u + 1)} (e : A = B)
    (G : AddCommGroup A) (H : AddCommGroup B) (h : HEq G H) :
    letI := G
    letI := H
    Eq.mp e (0 : A) = (0 : B) := by
  cases e
  cases h
  rfl

private theorem castGroup_add {A B : Type (u + 1)} (e : A = B)
    (G : AddCommGroup A) (H : AddCommGroup B) (h : HEq G H) :
    letI := G
    letI := H
    ∀ x y : A, Eq.mp e (x + y) = Eq.mp e x + Eq.mp e y := by
  cases e
  cases h
  intros
  rfl

/-- Every homogeneous cutoff degree has its canonical additive commutative group. -/
instance instAddCommGroup
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {Z X : Over S} [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType X.hom]
    (i : Z ⟶ X) [IsClosedImmersion i.left] (p : ℕ) (n : ℤ) :
    AddCommGroup (Cutoff δ i p n) :=
  if h : n < (p : ℤ) then
    Eq.mpr (congrArg AddCommGroup (if_pos h))
      (inferInstance : AddCommGroup (ChowCohomology.degree δ X.hom n))
  else
    Eq.mpr (congrArg AddCommGroup (if_neg h))
      (inferInstance : AddCommGroup (BivariantClass δ i n))

/-- Insert an ambient class into a cutoff degree known to lie below the cutoff. -/
def ofAmbient
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {Z X : Over S} [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType X.hom]
    (i : Z ⟶ X) [IsClosedImmersion i.left] {p : ℕ} {n : ℤ}
    (h : n < (p : ℤ)) :
    ChowCohomology.degree δ X.hom n →+ Cutoff δ i p n where
  toFun := fun c ↦ Eq.mpr (if_pos h) c
  map_zero' := by
    apply castGroup_zero (if_pos h).symm
    change HEq _ (instAddCommGroup δ i p n)
    rw [instAddCommGroup, dif_pos h]
    exact (cast_heq _ _).symm
  map_add' := by
    apply castGroup_add (if_pos h).symm
    change HEq _ (instAddCommGroup δ i p n)
    rw [instAddCommGroup, dif_pos h]
    exact (cast_heq _ _).symm

/-- Recover the ambient class represented by a cutoff degree below the cutoff. -/
def toAmbient
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {Z X : Over S} [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType X.hom]
    (i : Z ⟶ X) [IsClosedImmersion i.left] {p : ℕ} {n : ℤ}
    (h : n < (p : ℤ)) :
    Cutoff δ i p n →+ ChowCohomology.degree δ X.hom n where
  toFun := fun c ↦ Eq.mp (if_pos h) c
  map_zero' := by
    apply castGroup_zero (if_pos h)
    change HEq  (instAddCommGroup δ i p n) _
    rw [instAddCommGroup, dif_pos h]
    exact (cast_heq _ _)
  map_add' := by
    apply castGroup_add (if_pos h)
    change HEq  (instAddCommGroup δ i p n) _
    rw [instAddCommGroup, dif_pos h]
    exact (cast_heq _ _)

/-- Ambient insertion followed by ambient projection is the identity. -/
theorem toAmbient_ofAmbient
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {Z X : Over S} [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType X.hom]
    (i : Z ⟶ X) [IsClosedImmersion i.left] {p : ℕ} {n : ℤ}
    (h : n < (p : ℤ)) (c : ChowCohomology.degree δ X.hom n) :
    toAmbient δ i h (ofAmbient δ i h c) = c := by
  apply eq_of_heq
  exact (cast_heq _ _).trans (cast_heq _ _)

/-- Insert a relative bivariant class into a cutoff degree at or above the cutoff. -/
def ofRelative
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {Z X : Over S} [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType X.hom]
    (i : Z ⟶ X) [IsClosedImmersion i.left] {p : ℕ} {n : ℤ}
    (h : ¬n < (p : ℤ)) :=
  ({ toFun := fun c ↦ Eq.mpr (if_neg h) c
     map_zero' := by
       apply castGroup_zero (if_neg h).symm
       change HEq _ (instAddCommGroup δ i p n)
       rw [instAddCommGroup, dif_neg h]
       exact (cast_heq _ _).symm
     map_add' := by
       apply castGroup_add (if_neg h).symm
       change HEq _ (instAddCommGroup δ i p n)
       rw [instAddCommGroup, dif_neg h]
       exact (cast_heq _ _).symm } : BivariantClass δ i n →+ Cutoff δ i p n)

/-- Recover the relative class represented by a cutoff degree at or above the cutoff. -/
def toRelative
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {Z X : Over S} [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType X.hom]
    (i : Z ⟶ X) [IsClosedImmersion i.left] {p : ℕ} {n : ℤ}
    (h : ¬n < (p : ℤ)) :=
  ({ toFun := fun c ↦ Eq.mp (if_neg h) c
     map_zero' := by
       apply castGroup_zero (if_neg h)
       change HEq  (instAddCommGroup δ i p n) _
       rw [instAddCommGroup, dif_neg h]
       exact (cast_heq _ _)
     map_add' := by
       apply castGroup_add (if_neg h)
       change HEq  (instAddCommGroup δ i p n) _
       rw [instAddCommGroup, dif_neg h]
       exact (cast_heq _ _) } : Cutoff δ i p n →+ BivariantClass δ i n)

/-- Relative insertion followed by relative projection is the identity. -/
theorem toRelative_ofRelative
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {Z X : Over S} [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType X.hom]
    (i : Z ⟶ X) [IsClosedImmersion i.left] {p : ℕ} {n : ℤ}
    (h : ¬n < (p : ℤ)) (c : BivariantClass δ i n) :
    toRelative δ i h (ofRelative δ i h c) = c := by
  apply eq_of_heq
  exact (cast_heq _ _).trans (cast_heq _ _)

/-- Restriction of an ambient class on `X` to an ambient class on `Z`. -/
def ambientRestriction
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {Z X : Over S} [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType X.hom]
    (i : Z ⟶ X) [IsClosedImmersion i.left] (n : ℤ) :
    ChowCohomology.degree δ X.hom n →+ ChowCohomology.degree δ Z.hom n where
  toFun := BivariantClass.restrict δ i (𝟙 Z) i IsPullback.of_id_snd n
  map_zero' := by rfl
  map_add' := by intros; rfl

/-- Ambient restriction is the identity-square specialization of bivariant restriction. -/
theorem ambientRestriction_apply
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {Z X : Over S} [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType X.hom]
    (i : Z ⟶ X) [IsClosedImmersion i.left] (n : ℤ)
    (c : ChowCohomology.degree δ X.hom n) :
    ambientRestriction δ i n c =
      BivariantClass.restrict δ i (𝟙 Z) i IsPullback.of_id_snd n c := by
  rfl

/-- The self-intersection square of a closed immersion is cartesian. -/
theorem relativeRestrictionSquare
    {S : Scheme.{u}} {Z X : Over S} (i : Z ⟶ X) [IsClosedImmersion i.left] :
    IsPullback (𝟙 Z : Z ⟶ Z).left (𝟙 Z : Z ⟶ Z).left i.left i.left := by
  exact (mono_iff_isPullback i.left).mp inferInstance

/-- Restriction of a relative bivariant class to the identity of its source. -/
def relativeRestriction
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {Z X : Over S} [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType X.hom]
    (i : Z ⟶ X) [IsClosedImmersion i.left] (n : ℤ) :=
  ({ toFun := BivariantClass.restrictToSource δ i n
     map_zero' := by rfl
     map_add' := by intros; rfl } : BivariantClass δ i n →+ ChowCohomology.degree δ Z.hom n)

/-- Relative restriction is restriction of a closed-immersion class to its source. -/
theorem relativeRestriction_apply
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {Z X : Over S} [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType X.hom]
    (i : Z ⟶ X) [IsClosedImmersion i.left] (n : ℤ) (c : BivariantClass δ i n) :
    relativeRestriction δ i n c = BivariantClass.restrictToSource δ i n c := by
  rfl

/-- Proper pushforward of a relative class to an ambient class on the target. -/
def relativePushforward
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {Z X : Over S} [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType X.hom]
    (i : Z ⟶ X) [IsClosedImmersion i.left] (n : ℤ) :=
  ({ toFun := BivariantClass.properPushforwardToTarget δ i n
     map_zero' := by
       apply BivariantClass.ext δ
       funext X' Y' _ _ j f' h _ square k
       dsimp [BivariantClass.properPushforwardToTarget, BivariantClass.properPushforward,
         BivariantClass.properPushforwardCap, pointwiseZero]
       ext alpha
       change (ChowGroup.map δ (pullback i j) X' (pullback.snd i j) (k - n)) 0 = 0
       simp
     map_add' := by
       intro c d
       change BivariantClass.properPushforwardToTarget δ i n
           ((Category.comp_id i).symm ▸ pointwiseAdd δ i n c d) = _
       rw [cast_add δ (Category.comp_id i).symm n c d]
       apply BivariantClass.ext δ
       funext X' Y' _ _ j f' h _ square k
       ext alpha
       dsimp [BivariantClass.properPushforwardToTarget, BivariantClass.properPushforward,
         BivariantClass.properPushforwardCap, pointwiseAdd]
       change _ = (ChowCohomology.addClass δ X.hom _ _).cap j f' h square k alpha
       rw [ChowCohomology.addClass_apply]
       simp [BivariantClass.properPushforwardCap] } :
      BivariantClass δ i n →+ ChowCohomology.degree δ X.hom n)

/-- Relative pushforward is the proper pushforward to the target identity. -/
theorem relativePushforward_apply
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {Z X : Over S} [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType X.hom]
    (i : Z ⟶ X) [IsClosedImmersion i.left] (n : ℤ) (c : BivariantClass δ i n) :
    relativePushforward δ i n c = BivariantClass.properPushforwardToTarget δ i n c := rfl

/-- Composition gives the product of a relative class and an ambient class. -/
def relativeMulAmbient
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {Z X : Over S} [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType X.hom]
    (i : Z ⟶ X) [IsClosedImmersion i.left] (a b : ℤ) :=
  ({ toFun := fun c ↦
      { toFun := fun d ↦ (Category.comp_id i) ▸ BivariantClass.comp δ i (𝟙 X) c d
        map_zero' := by
          change (Category.comp_id i) ▸
              BivariantClass.comp δ i (𝟙 X) c
                (pointwiseZero δ (𝟙 X) b) =
            pointwiseZero δ i (a + b)
          rw [comp_zero_right]
          exact cast_zero δ (Category.comp_id i) (a + b)
        map_add' := by
          intro d e
          change (Category.comp_id i) ▸
              BivariantClass.comp δ i (𝟙 X)
                c (pointwiseAdd δ (𝟙 X) b d e) =
            pointwiseAdd δ i (a + b)
              ((Category.comp_id i) ▸ BivariantClass.comp δ i (𝟙 X) c d)
              ((Category.comp_id i) ▸ BivariantClass.comp δ i (𝟙 X) c e)
          rw [comp_add_right]
          exact cast_add δ (Category.comp_id i) (a + b)
            (BivariantClass.comp δ i (𝟙 X) c d)
            (BivariantClass.comp δ i (𝟙 X) c e) }
     map_zero' := by
       apply DFunLike.ext _ _
       intro d
       change (Category.comp_id i) ▸
           BivariantClass.comp δ i (𝟙 X)
             (pointwiseZero δ i a) d =
         pointwiseZero δ i (a + b)
       rw [comp_zero_left]
       exact cast_zero δ (Category.comp_id i) (a + b)
     map_add' := by
       intro c d
       apply DFunLike.ext _ _
       intro e
       change (Category.comp_id i) ▸
           BivariantClass.comp δ i (𝟙 X)
             (pointwiseAdd δ i a c d) e =
         pointwiseAdd δ i (a + b)
           ((Category.comp_id i) ▸ BivariantClass.comp δ i (𝟙 X) c e)
           ((Category.comp_id i) ▸ BivariantClass.comp δ i (𝟙 X) d e)
       rw [comp_add_left]
       exact cast_add δ (Category.comp_id i) (a + b)
         (BivariantClass.comp δ i (𝟙 X) c e)
         (BivariantClass.comp δ i (𝟙 X) d e) } :
    BivariantClass δ i a →+ ChowCohomology.degree δ X.hom b →+
      BivariantClass δ i (a + b))

/-- The relative-ambient product is bivariant composition followed by identity transport. -/
theorem relativeMulAmbient_apply
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {Z X : Over S} [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType X.hom]
    (i : Z ⟶ X) [IsClosedImmersion i.left] {a b : ℤ}
    (c : BivariantClass δ i a) (d : ChowCohomology.degree δ X.hom b) :
    relativeMulAmbient δ i a b c d =
      (Category.comp_id i) ▸ BivariantClass.comp δ i (𝟙 X) c d := by
  rfl

/-- Restriction to `Z`, followed by composition, gives the product of an ambient class
and a relative class. -/
def ambientMulRelative
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {Z X : Over S} [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType X.hom]
    (i : Z ⟶ X) [IsClosedImmersion i.left] (a b : ℤ) :=
  ({ toFun := fun c ↦
      { toFun := fun d ↦ (Category.id_comp i) ▸
          BivariantClass.comp δ (𝟙 Z) i (ambientRestriction δ i a c) d
        map_zero' := by
          change (Category.id_comp i) ▸
              BivariantClass.comp δ (𝟙 Z) i
                (ambientRestriction δ i a c)
                (pointwiseZero δ i b) =
            pointwiseZero δ i (a + b)
          rw [comp_zero_right]
          exact cast_zero δ (Category.id_comp i) (a + b)
        map_add' := by
          intro d e
          change (Category.id_comp i) ▸
              BivariantClass.comp δ (𝟙 Z) i
                (ambientRestriction δ i a c)
                (pointwiseAdd δ i b d e) =
            pointwiseAdd δ i (a + b)
              ((Category.id_comp i) ▸
                BivariantClass.comp δ (𝟙 Z) i
                  (ambientRestriction δ i a c) d)
              ((Category.id_comp i) ▸
                BivariantClass.comp δ (𝟙 Z) i
                  (ambientRestriction δ i a c) e)
          rw [comp_add_right]
          exact cast_add δ (Category.id_comp i) (a + b)
            (BivariantClass.comp δ (𝟙 Z) i (ambientRestriction δ i a c) d)
            (BivariantClass.comp δ (𝟙 Z) i (ambientRestriction δ i a c) e) }
     map_zero' := by
       apply DFunLike.ext _ _
       intro d
       change (Category.id_comp i) ▸
           BivariantClass.comp δ (𝟙 Z) i
             (ambientRestriction δ i a
               (0 : ChowCohomology.degree δ X.hom a)) d =
         pointwiseZero δ i (a + b)
       rw [(ambientRestriction δ i a).map_zero]
       change (Category.id_comp i) ▸
           BivariantClass.comp δ (𝟙 Z) i
             (pointwiseZero δ (𝟙 Z) a) d =
         pointwiseZero δ i (a + b)
       rw [comp_zero_left]
       exact cast_zero δ (Category.id_comp i) (a + b)
     map_add' := by
       intro c d
       apply DFunLike.ext _ _
       intro e
       change (Category.id_comp i) ▸
           BivariantClass.comp δ (𝟙 Z) i
             (ambientRestriction δ i a (c + d)) e =
         pointwiseAdd δ i (a + b)
           ((Category.id_comp i) ▸
             BivariantClass.comp δ (𝟙 Z) i (ambientRestriction δ i a c) e)
           ((Category.id_comp i) ▸
             BivariantClass.comp δ (𝟙 Z) i (ambientRestriction δ i a d) e)
       rw [(ambientRestriction δ i a).map_add]
       change (Category.id_comp i) ▸
           BivariantClass.comp δ (𝟙 Z) i
             (pointwiseAdd δ (𝟙 Z) a
               (ambientRestriction δ i a c)
               (ambientRestriction δ i a d)) e =
         pointwiseAdd δ i (a + b)
           ((Category.id_comp i) ▸
             BivariantClass.comp δ (𝟙 Z) i (ambientRestriction δ i a c) e)
           ((Category.id_comp i) ▸
             BivariantClass.comp δ (𝟙 Z) i (ambientRestriction δ i a d) e)
       rw [comp_add_left]
       exact cast_add δ (Category.id_comp i) (a + b)
         (BivariantClass.comp δ (𝟙 Z) i (ambientRestriction δ i a c) e)
         (BivariantClass.comp δ (𝟙 Z) i (ambientRestriction δ i a d) e) } :
    ChowCohomology.degree δ X.hom a →+ BivariantClass δ i b →+
      BivariantClass δ i (a + b))

/-- The ambient-relative product restricts the ambient factor and then composes. -/
theorem ambientMulRelative_apply
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {Z X : Over S} [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType X.hom]
    (i : Z ⟶ X) [IsClosedImmersion i.left] {a b : ℤ}
    (c : ChowCohomology.degree δ X.hom a) (d : BivariantClass δ i b) :
    ambientMulRelative δ i a b c d = (Category.id_comp i) ▸
      BivariantClass.comp δ (𝟙 Z) i (ambientRestriction δ i a c) d := by
  rfl

/-- Restricting the first relative factor to `Z` and composing gives the product of two
relative classes. -/
def relativeMul
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {Z X : Over S} [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType X.hom]
    (i : Z ⟶ X) [IsClosedImmersion i.left] (a b : ℤ) :=
  ({ toFun := fun c ↦
      { toFun := fun d ↦ (Category.id_comp i) ▸
          BivariantClass.comp δ (𝟙 Z) i (relativeRestriction δ i a c) d
        map_zero' := by
          change (Category.id_comp i) ▸
              BivariantClass.comp δ (𝟙 Z) i
                (relativeRestriction δ i a c)
                (pointwiseZero δ i b) =
            pointwiseZero δ i (a + b)
          rw [comp_zero_right]
          exact cast_zero δ (Category.id_comp i) (a + b)
        map_add' := by
          intro d e
          change (Category.id_comp i) ▸
              BivariantClass.comp δ (𝟙 Z) i
                (relativeRestriction δ i a c)
                (pointwiseAdd δ i b d e) =
            pointwiseAdd δ i (a + b)
              ((Category.id_comp i) ▸
                BivariantClass.comp δ (𝟙 Z) i
                  (relativeRestriction δ i a c) d)
              ((Category.id_comp i) ▸
                BivariantClass.comp δ (𝟙 Z) i
                  (relativeRestriction δ i a c) e)
          rw [comp_add_right]
          exact cast_add δ (Category.id_comp i) (a + b)
            (BivariantClass.comp δ (𝟙 Z) i (relativeRestriction δ i a c) d)
            (BivariantClass.comp δ (𝟙 Z) i (relativeRestriction δ i a c) e) }
     map_zero' := by
       apply DFunLike.ext _ _
       intro d
       change (Category.id_comp i) ▸
           BivariantClass.comp δ (𝟙 Z) i
             (pointwiseZero δ (𝟙 Z) a) d =
         pointwiseZero δ i (a + b)
       rw [comp_zero_left]
       exact cast_zero δ (Category.id_comp i) (a + b)
     map_add' := by
       intro c d
       apply DFunLike.ext _ _
       intro e
       change (Category.id_comp i) ▸
           BivariantClass.comp δ (𝟙 Z) i
             (relativeRestriction δ i a
               (pointwiseAdd δ i a c d)) e =
         pointwiseAdd δ i (a + b)
           ((Category.id_comp i) ▸
             BivariantClass.comp δ (𝟙 Z) i (relativeRestriction δ i a c) e)
           ((Category.id_comp i) ▸
             BivariantClass.comp δ (𝟙 Z) i (relativeRestriction δ i a d) e)
       change (Category.id_comp i) ▸
           BivariantClass.comp δ (𝟙 Z) i
             (pointwiseAdd δ (𝟙 Z) a
               (relativeRestriction δ i a c)
               (relativeRestriction δ i a d)) e =
         pointwiseAdd δ i (a + b)
           ((Category.id_comp i) ▸
             BivariantClass.comp δ (𝟙 Z) i (relativeRestriction δ i a c) e)
           ((Category.id_comp i) ▸
             BivariantClass.comp δ (𝟙 Z) i (relativeRestriction δ i a d) e)
       rw [comp_add_left]
       exact cast_add δ (Category.id_comp i) (a + b)
         (BivariantClass.comp δ (𝟙 Z) i (relativeRestriction δ i a c) e)
         (BivariantClass.comp δ (𝟙 Z) i (relativeRestriction δ i a d) e) } :
    BivariantClass δ i a →+ BivariantClass δ i b →+
      BivariantClass δ i (a + b))

/-- The relative-relative product is restriction to the source followed by composition. -/
theorem relativeMul_apply
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    {Z X : Over S} [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType X.hom]
    (i : Z ⟶ X) [IsClosedImmersion i.left] {a b : ℤ}
    (c : BivariantClass δ i a) (d : BivariantClass δ i b) :
    relativeMul δ i a b c d = (Category.id_comp i) ▸
      BivariantClass.comp δ (𝟙 Z) i (relativeRestriction δ i a c) d := by
  rfl

end Cutoff

end AlgebraicGeometry.BivariantClass
