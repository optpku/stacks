module

public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.CategoryTheory.Fibered.InGroupoids
public import Mathlib.CategoryTheory.Equivalence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Slice categories of categories fibred in groupoids

For a category fibred in groupoids, slicing at an object is equivalent to slicing the base at
its image.  This is a property of the projection functor itself, independently of a topology or
of the bundled `FiberedCategoryOver` bicategory.

## Main declarations

* `CategoryTheory.Functor.IsFibered.InGroupoids.overPost.isEquivalence` — the slice equivalence
  induced by a groupoid-fibred projection.
-/

@[expose] public section

universe uC uS vC vS

namespace CategoryTheory

namespace Functor.IsFibered.InGroupoids

variable {C : Type uC} {S : Type uS}
variable [Category.{vC} C] [Category.{vS} S]

namespace overPost

private theorem strong {a b : S} (p : S ⥤ C) [Functor.IsFibered.InGroupoids p]
    (f : a ⟶ b) : p.IsStronglyCartesian (p.map f) f :=
  Functor.IsFibered.isStronglyCartesian_of_isCartesian p _ f

private noncomputable def lift (p : S ⥤ C) [Functor.IsFibered.InGroupoids p] (x : S)
    {a b : Over x} (f : (Over.post p).obj a ⟶ (Over.post p).obj b) : a ⟶ b := by
  letI := strong p b.hom
  have w : p.map a.hom = f.left ≫ p.map b.hom := (Over.w f).symm
  letI : p.IsHomLift (p.map a.hom) a.hom := Functor.IsHomLift.map (p := p) a.hom
  exact Over.homMk
    (Functor.IsStronglyCartesian.map p (p.map b.hom) b.hom w a.hom)
    (Functor.IsStronglyCartesian.fac p (p.map b.hom) b.hom w a.hom)

private theorem lift_map (p : S ⥤ C) [Functor.IsFibered.InGroupoids p] (x : S)
    {a b : Over x} (f : (Over.post p).obj a ⟶ (Over.post p).obj b) :
    (Over.post p).map (lift p x f) = f := by
  apply Over.OverMorphism.ext
  letI := strong p b.hom
  dsimp [lift]
  change p.map (Functor.IsStronglyCartesian.map p (p.map b.hom) b.hom
    (show p.map a.hom = f.left ≫ p.map b.hom from (Over.w f).symm) a.hom) = f.left
  exact (IsHomLift.eq_of_isHomLift _ _ _).symm

private theorem faithful (p : S ⥤ C) [Functor.IsFibered.InGroupoids p] (x : S) :
    (Over.post p : Over x ⥤ Over (p.obj x)).Faithful where
  map_injective {a b} {f g} h := by
    have hfg : p.map f.left = p.map g.left := congrArg (fun h => h.left) h
    letI := strong p b.hom
    letI : p.IsHomLift (p.map f.left) g.left := hfg.symm ▸
      Functor.IsHomLift.map (p := p) g.left
    apply Over.OverMorphism.ext
    exact Functor.IsStronglyCartesian.ext p (p.map b.hom) b.hom (p.map f.left)
      ((Over.w f).trans (Over.w g).symm)

private theorem full (p : S ⥤ C) [Functor.IsFibered.InGroupoids p] (x : S) :
    (Over.post p : Over x ⥤ Over (p.obj x)).Full where
  map_surjective f := ⟨lift p x f, lift_map p x f⟩

private theorem essSurj (p : S ⥤ C) [Functor.IsFibered.InGroupoids p] (x : S) :
    (Over.post p : Over x ⥤ Over (p.obj x)).EssSurj where
  mem_essImage y := by
    obtain ⟨a, φ, hφ⟩ := IsPreFibered.exists_isCartesian p (a := x) rfl y.hom
    letI : p.IsCartesian y.hom φ := hφ
    letI : p.IsHomLift y.hom φ := hφ.toIsHomLift
    have hdom : p.obj a = y.left := IsHomLift.domain_eq p y.hom φ
    refine ⟨Over.mk φ, ⟨Over.isoMk (eqToIso hdom) ?_⟩⟩
    change eqToHom hdom ≫ y.hom = p.map φ
    simpa using (IsHomLift.fac' p y.hom φ).symm

end overPost

/-- Lemma 8.10.4 (tag 0CN0): if `p` is fibred in groupoids, postcomposition with `p` induces an
equivalence from the slice category `S/x` to the slice category `C/p(x)`. -/
@[stacks 0CN0]
theorem overPost.isEquivalence (p : S ⥤ C) [Functor.IsFibered.InGroupoids p] (x : S) :
    (Over.post p : Over x ⥤ Over (p.obj x)).IsEquivalence where
  faithful := overPost.faithful p x
  full := overPost.full p x
  essSurj := overPost.essSurj p x

end Functor.IsFibered.InGroupoids

end CategoryTheory
