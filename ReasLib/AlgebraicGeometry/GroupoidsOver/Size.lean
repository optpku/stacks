module

public import Mathlib.AlgebraicGeometry.Scheme
public import ReasLib.CategoryTheory.Fibered.InSets.Slice
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.ULift
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import Mathlib.CategoryTheory.EssentiallySmall
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Basic

/-!
# Groupoid fibrations with independent size capacities

Only the total category is resized. The base scheme and its site stay fixed.
The object capacity includes the Hom capacity, as required by two-fibre products.
-/

@[expose] public section

open CategoryTheory
open scoped BasedFunctor

universe u w v

namespace AlgebraicGeometry

set_option linter.checkUnivs false in
/-- Groupoid fibrations over `S`, with extra object capacity `w` and Hom capacity `v`.
The zero capacities recover the original owner definitionally. -/
abbrev GroupoidsOverOfSize (S : Scheme.{u}) :=
  FiberedCategoryOver.Groupoids.{u + 1, u, max (u + 1) (max w v), max u v} (Over S)

namespace GroupoidsOverOfSize

namespace HomShrink

universe uC vC uX vX vSmall

variable {C : Type uC} [Category.{vC} C]

noncomputable section

/-- Shrinking Homs requires local smallness, independently of the size of the
objects or their isomorphism classes. Both functors are mathlib's actual Hom
encoding and decoding, not inverses selected from an equivalence proposition. -/
def isoCat (D : Type uX) [Category.{vX} D] [LocallySmall.{vSmall} D] :
    @IsoCat D (ShrinkHoms D) _ (inferInstance : Category.{vSmall} _) where
  functor := ShrinkHoms.functor D
  inverse := ShrinkHoms.inverse D
  unit_eq := CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦ by
    change f = 𝟙 _ ≫ ((equivShrink _).symm ((equivShrink _) f)) ≫ 𝟙 _
    simp)
  counit_eq := CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦ by
    change ((equivShrink _) ((equivShrink _).symm f)) = 𝟙 _ ≫ f ≫ 𝟙 _
    simp)

/-- Decode a small Hom and then apply the original projection. The base and
the objects are retained; no small model of objects is selected. -/
def projection (X : BasedCategory.{vX, uX} C) [LocallySmall.{vSmall} X.obj] :
    @CategoryTheory.Functor (ShrinkHoms X.obj) (inferInstance : Category.{vSmall} _) C _ :=
  ShrinkHoms.inverse X.obj ⋙ X.p

/-- Hom shrinking over the original base. -/
def based (X : BasedCategory.{vX, uX} C) [LocallySmall.{vSmall} X.obj] :
    BasedCategory.{vSmall, uX} C :=
  BasedCategory.ofFunctor (projection.{uC, vC, uX, vX, vSmall} X)

/-- The strict comparison retains the supplied projection on both objects and
arrows. Its inverse is the explicit Hom decoder. -/
def strictIso (X : BasedCategory.{vX, uX} C) [LocallySmall.{vSmall} X.obj] :
    BasedCategory.StrictIso X (based.{uC, vC, uX, vX, vSmall} X) :=
  BasedCategory.StrictIso.ofIsoCat (isoCat X.obj) (by
    change (isoCat X.obj).functor ⋙ ((isoCat X.obj).inverse ⋙ X.p) = X.p
    rw [← Functor.assoc, ← (isoCat X.obj).unit_eq, Functor.id_comp])

/-- Explicit equivalence over the base, allowing different Hom universes. -/
def comparison (X : BasedCategory.{vX, uX} C) [LocallySmall.{vSmall} X.obj] :
    BasedFunctor.QuasiInverse (strictIso.{uC, vC, uX, vX, vSmall} X).hom where
  inverse := { toFunctor := ShrinkHoms.inverse X.obj, w := rfl }
  unitIso := BasedNatIso.mkNatIso (ShrinkHoms.equivalence X.obj).unitIso
    (fun _ ↦ IsHomLift.id rfl)
  counitIso := BasedNatIso.mkNatIso (ShrinkHoms.equivalence X.obj).counitIso
    (fun _ ↦ IsHomLift.id rfl)

universe uY vY

/-- Transport a given based functor by decoding its source Homs and encoding
its target Homs. Both categories use the same small Hom universe. -/
def map {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}
    [LocallySmall.{vSmall} X.obj] [LocallySmall.{vSmall} Y.obj] (F : X ⥤ᵇ Y) :
    based.{uC, vC, uX, vX, vSmall} X ⥤ᵇ based.{uC, vC, uY, vY, vSmall} Y :=
  (comparison X).inverse ⋙ F ⋙ (strictIso Y).hom

@[simp]
theorem map_toFunctor {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}
    [LocallySmall.{vSmall} X.obj] [LocallySmall.{vSmall} Y.obj] (F : X ⥤ᵇ Y) :
    (map.{uC, vC, uX, vX, vSmall, uY, vY} F).toFunctor =
      ShrinkHoms.inverse X.obj ⋙ F.toFunctor ⋙ ShrinkHoms.functor Y.obj := rfl

@[simp]
theorem projection_obj (X : BasedCategory.{vX, uX} C) [LocallySmall.{vSmall} X.obj]
    (x : ShrinkHoms X.obj) :
    (projection X).obj x = X.p.obj (ShrinkHoms.fromShrinkHoms x) := rfl

@[simp]
theorem projection_map (X : BasedCategory.{vX, uX} C) [LocallySmall.{vSmall} X.obj]
    {x y : ShrinkHoms X.obj} (f : x ⟶ y) :
    (projection X).map f = X.p.map ((ShrinkHoms.inverse X.obj).map f) := rfl

end

end HomShrink

namespace UniverseLift

universe uC vC uX vX wX vL

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uX} [Category.{vX} D]

/-- Forgetting the two lift wrappers preserves and reflects the displayed base arrow. -/
theorem down_isHomLift_iff (p : D ⥤ C) {R T : C}
    {a b : Cat.twoULift.{uX, vX, wX, vL} D} (f : R ⟶ T) (φ : a ⟶ b) :
    (Cat.TwoULift.down D ⋙ p).IsHomLift f φ ↔ p.IsHomLift f φ.down := by
  constructor
  · intro h
    cases h
    exact .map _
  · intro h
    cases h
    exact .map _

/-- Cartesian factorization is transported by wrapping the supplied factor arrow. -/
theorem down_isCartesian (p : D ⥤ C) {R T : C}
    {a b : Cat.twoULift.{uX, vX, wX, vL} D} (f : R ⟶ T) (φ : a ⟶ b)
    [p.IsCartesian f φ.down] :
    (Cat.TwoULift.down D ⋙ p).IsCartesian f φ := by
  refine { toIsHomLift := ?_, universal_property := ?_ }
  · exact (down_isHomLift_iff p f φ).mpr inferInstance
  · intro a' φ' hφ'
    letI := (down_isHomLift_iff p f φ').mp hφ'
    obtain ⟨χ, hχ, huniq⟩ :=
      Functor.IsCartesian.universal_property (p := p) (f := f) (φ := φ.down) φ'.down
    refine ⟨⟨χ⟩, ⟨(down_isHomLift_iff p (𝟙 R) _).mpr hχ.1, ?_⟩, ?_⟩
    · exact ULift.ext _ _ hχ.2
    · intro ψ hψ
      apply ULift.ext
      exact huniq ψ.down ⟨(down_isHomLift_iff p (𝟙 R) ψ).mp hψ.1,
        congrArg ULift.down hψ.2⟩

/-- Resizing a groupoid fibration uses its given Cartesian lifts. This proof does
not select an equivalence or appeal to an admitted equivalence-transport theorem. -/
theorem down_comp_inGroupoids (p : D ⥤ C) [Functor.IsFibered.InGroupoids p] :
    Functor.IsFibered.InGroupoids
      (Cat.TwoULift.down.{uX, vX, wX, vL} D ⋙ p) := by
  have cartesian {R T : C} {a b : Cat.twoULift.{uX, vX, wX, vL} D}
      (f : R ⟶ T) (φ : a ⟶ b)
      (h : (Cat.TwoULift.down D ⋙ p).IsHomLift f φ) :
      (Cat.TwoULift.down D ⋙ p).IsCartesian f φ := by
    have h' := (down_isHomLift_iff p f φ).mp h
    cases h'
    exact down_isCartesian p _ φ
  refine { exists_isCartesian' := ?_, comp := ?_, all_isCartesian := ?_ }
  · intro a R f
    obtain ⟨b, φ, hφ⟩ := IsPreFibered.exists_isCartesian p (a := (Cat.TwoULift.down D).obj a) rfl f
    letI := hφ
    exact ⟨(Cat.TwoULift.up D).obj b, (Cat.TwoULift.up D).map φ,
      @down_isCartesian C _ D _ p _ _ _ _ f _ hφ⟩
  · intro R T V f g a b c φ ψ hφ hψ
    exact cartesian (f ≫ g) (φ ≫ ψ) (IsHomLift.comp (Cat.TwoULift.down D ⋙ p) f g φ ψ)
  · intro a b φ
    exact cartesian _ φ (IsHomLift.map (Cat.TwoULift.down D ⋙ p) φ)

end UniverseLift

/-- The explicit universe-resized slice projection. -/
def sliceProjection {S : Scheme.{u}} (U : Over S) :
    Cat.twoULift.{u + 1, u, max (u + 1) (max w v), max u v} (Over U) ⥤ Over S :=
  Cat.TwoULift.down (Over U) ⋙ Over.forget U

/-- The resized slice projection is fibred in groupoids. -/
instance sliceProjection.inGroupoids {S : Scheme.{u}} (U : Over S) :
    Functor.IsFibered.InGroupoids (sliceProjection.{u, w, v} U) := by
  exact UniverseLift.down_comp_inGroupoids (Over.forget U)

/-- The canonical slice, using actual two-universe lift data. -/
def slice {S : Scheme.{u}} (U : Over S) : GroupoidsOverOfSize.{u, w, v} S :=
  FiberedCategoryOver.Groupoids.ofFunctor (sliceProjection.{u, w, v} U)

@[simp]
theorem slice.p {S : Scheme.{u}} (U : Over S) :
    (slice.{u, w, v} U).p = sliceProjection.{u, w, v} U := rfl

/-- Postcomposition on slices, surrounded by the canonical down/up functors. -/
def slice.map {S : Scheme.{u}} {U V : Over S} (f : U ⟶ V) :
    slice.{u, w, v} U ⟶ slice.{u, w, v} V :=
  FiberedCategoryOver.Groupoids.ofBasedFunctor
    { toFunctor := Cat.TwoULift.down (Over U) ⋙ Over.map f ⋙
        Cat.TwoULift.up (Over V)
      w := rfl }

@[simp]
theorem slice.map_toFunctor {S : Scheme.{u}} {U V : Over S} (f : U ⟶ V) :
    FiberedCategoryOver.Groupoids.toFunctor (slice.map.{u, w, v} f) =
      Cat.TwoULift.down (Over U) ⋙ Over.map f ⋙ Cat.TwoULift.up (Over V) := rfl

end GroupoidsOverOfSize
end AlgebraicGeometry
