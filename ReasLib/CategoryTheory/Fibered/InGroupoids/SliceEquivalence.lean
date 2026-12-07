module
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Over
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Equivalence

@[expose] public section
open CategoryTheory CategoryTheory.Functor
noncomputable section
universe u v u' v'
namespace CategoryTheory.FiberedSliceEquivalence
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
variable (p : D ⥤ C) [Functor.IsFibered.InGroupoids p] (x : D)

/-- Every arrow is strongly Cartesian using the input fibration and the
proved Mathlib upgrade from Cartesian to strongly Cartesian. -/
theorem strong {a b : D} (f : a ⟶ b) : p.IsStronglyCartesian (p.map f) f :=
  Functor.IsFibered.isStronglyCartesian_of_isCartesian p _ f

/-- Lift an actual arrow of the base slice by the Cartesian universal property. -/
def lift {a b : Over x} (f : (Over.post p).obj a ⟶ (Over.post p).obj b) : a ⟶ b := by
  -- Local instance justification (proof-local temporary data): this lifting problem is over the specific Cartesian arrow b.hom.
  letI := strong p b.hom
  have w : p.map a.hom = f.left ≫ p.map b.hom := (Over.w f).symm
  -- Local instance justification (defeq pin): record the actual image of a.hom for the same Cartesian lifting problem.
  letI : p.IsHomLift (p.map a.hom) a.hom := IsHomLift.map p a.hom
  exact Over.homMk
    (Functor.IsStronglyCartesian.map p (p.map b.hom) b.hom w a.hom)
    (Functor.IsStronglyCartesian.fac p (p.map b.hom) b.hom w a.hom)

theorem lift_map {a b : Over x} (f : (Over.post p).obj a ⟶ (Over.post p).obj b) :
    (Over.post p).map (lift p x f) = f := by
  apply Over.OverMorphism.ext
  -- Local instance justification (proof-local temporary data): read the image equation of the lift through the fixed arrow b.hom.
  letI := strong p b.hom
  change p.map (Functor.IsStronglyCartesian.map p (p.map b.hom) b.hom
    (show p.map a.hom = f.left ≫ p.map b.hom from (Over.w f).symm) a.hom) = f.left
  exact (IsHomLift.eq_of_isHomLift _ _ _).symm

/-- Faithfulness compatibility projection from the canonical certificate. -/
theorem post_faithful : (Over.post p : Over x ⥤ Over (p.obj x)).Faithful :=
  (Functor.IsFibered.InGroupoids.overPost.isEquivalence p x).faithful

/-- Fullness compatibility projection from the canonical certificate. -/
theorem post_full : (Over.post p : Over x ⥤ Over (p.obj x)).Full :=
  (Functor.IsFibered.InGroupoids.overPost.isEquivalence p x).full

/-- Essential-surjectivity compatibility projection from the canonical certificate. -/
theorem post_essSurj : (Over.post p : Over x ⥤ Over (p.obj x)).EssSurj :=
  (Functor.IsFibered.InGroupoids.overPost.isEquivalence p x).essSurj

/-- Compatibility alias for the canonical slice equivalence certificate. -/
theorem post_isEquivalence : (Over.post p : Over x ⥤ Over (p.obj x)).IsEquivalence :=
  Functor.IsFibered.InGroupoids.overPost.isEquivalence p x

/-- Mathlib may now select inverse data from the canonical slice equivalence certificate. -/
def equivalence : Over x ≌ Over (p.obj x) := by
  -- Local instance justification (proof-local temporary data): use the canonical equivalence certificate.
  letI := Functor.IsFibered.InGroupoids.overPost.isEquivalence p x
  exact (Over.post p).asEquivalence

end CategoryTheory.FiberedSliceEquivalence
