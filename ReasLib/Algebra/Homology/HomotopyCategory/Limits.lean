module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Products and Coproducts in Homotopy Categories

Products and coproducts of homological complexes descend through the quotient by homotopy.
This is specific to discrete diagram shapes: it does not assert that a homotopy category has
general limits or colimits.
-/

open CategoryTheory
open CategoryTheory.Limits

universe v u w t

namespace HomotopyCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {ι : Type w} (c : ComplexShape ι) (J : Type t)

section Coproducts

variable [HasCoproductsOfShape J C]
variable {F : Discrete J ⥤ HomologicalComplex C c}
variable (s : Cocone F) (hs : IsColimit s)

/-- Assemble component homotopies using the coproduct in each degree. -/
noncomputable def coproductHomotopy {K : HomologicalComplex C c}
    (f g : s.pt ⟶ K) (h : ∀ j, Homotopy (s.ι.app j ≫ f) (s.ι.app j ≫ g)) :
    Homotopy f g where
  hom i k := (isColimitOfPreserves (HomologicalComplex.eval C c i) hs).desc
    { pt := K.X k
      ι := Discrete.natTrans (fun j => (h j).hom i k) }
  zero i k hik := by
    apply (isColimitOfPreserves (HomologicalComplex.eval C c i) hs).hom_ext
    intro j
    have fac := (isColimitOfPreserves (HomologicalComplex.eval C c i) hs).fac
      ({ pt := K.X k, ι := Discrete.natTrans (fun j => (h j).hom i k) }) j
    dsimp at fac ⊢
    rw [fac, comp_zero]
    exact (h j).zero i k hik
  comm i := by
    apply (isColimitOfPreserves (HomologicalComplex.eval C c i) hs).hom_ext
    intro j
    have fac (a b : ι) :=
      (isColimitOfPreserves (HomologicalComplex.eval C c a) hs).fac
        ({ pt := K.X b, ι := Discrete.natTrans (fun j => (h j).hom a b) }) j
    dsimp [dNext, prevD, fromNext, toPrev,
      HomologicalComplex.dFrom, HomologicalComplex.dTo] at fac ⊢
    simp only [Preadditive.comp_add, ← Category.assoc]
    have comm := (s.ι.app j).comm i (c.next i)
    change (s.ι.app j).f i ≫ s.pt.d i (c.next i) =
      (F.obj j).d i (c.next i) ≫ (s.ι.app j).f (c.next i) at comm
    rw [comm, Category.assoc, fac, fac]
    exact (h j).comm i

/-- The actual cocone in the quotient, with the images of the complex injections. -/
def quotientCofan : Cocone (F ⋙ quotient C c) := (quotient C c).mapCocone s

/-- Descend by taking representatives and using the coproduct of complexes.
The representative choice is the established quotient representative, not an
unproved existence assertion. Independence is proved below. -/
noncomputable def quotientCofanDesc (t : Cocone (F ⋙ quotient C c)) :
    (quotientCofan c J s).pt ⟶ t.pt :=
  (quotient C c).map (hs.desc
    { pt := t.pt.as
      ι := Discrete.natTrans (fun j => (t.ι.app j).out) })

@[reassoc (attr := simp)]
theorem quotientCofanDesc_fac (t : Cocone (F ⋙ quotient C c)) (j : Discrete J) :
    (quotientCofan c J s).ι.app j ≫ quotientCofanDesc c J s hs t = t.ι.app j := by
  change (quotient C c).map (s.ι.app j) ≫ (quotient C c).map _ = _
  rw [← Functor.map_comp, hs.fac]
  exact quotient_map_out _

/-- The quotient cocone is a coproduct, without assuming preservation. -/
noncomputable def quotientCofanIsColimit : IsColimit (quotientCofan c J s) where
  desc := quotientCofanDesc c J s hs
  fac := quotientCofanDesc_fac c J s hs
  uniq t m hm := by
    rw [← quotient_map_out m]
    apply eq_of_homotopy
    apply coproductHomotopy c J s hs
    intro j
    apply homotopyOfEq
    have hm' := hm j
    change (quotient C c).map (s.ι.app j) ≫ m = t.ι.app j at hm'
    rw [Functor.map_comp, quotient_map_out, hm', hs.fac]
    exact (quotient_map_out _).symm

/-- Descending any family of representatives gives the same morphism. -/
theorem quotientCofanDesc_eq (t : Cocone (F ⋙ quotient C c))
    (r : Cocone F) (hr : r.pt = t.pt.as)
    (e : ∀ j, (quotient C c).map (r.ι.app j) ≫
      (quotient C c).map (eqToHom hr) = t.ι.app j) :
    (quotient C c).map (hs.desc r ≫ eqToHom hr) = quotientCofanDesc c J s hs t := by
  apply (quotientCofanIsColimit c J s hs).hom_ext
  intro j
  change (quotient C c).map (s.ι.app j) ≫ _ = _
  rw [← Functor.map_comp, ← Category.assoc, hs.fac, Functor.map_comp]
  exact (e j).trans (quotientCofanDesc_fac c J s hs t j).symm

end Coproducts

/-- The degreewise universal property of a coproduct of complexes. -/
def coproductEvalIsColimit [HasCoproductsOfShape J C]
    (K : J → HomologicalComplex C c) (i : ι) :
    IsColimit (Cofan.mk ((∐ K).X i) (fun j => (Sigma.ι K j).f i)) :=
  isColimitOfHasCoproductOfPreservesColimit (HomologicalComplex.eval C c i) K

@[reassoc (attr := simp)]
theorem coproductEval_fac [HasCoproductsOfShape J C]
    (K : J → HomologicalComplex C c) (i : ι) {Y : C}
    (f : ∀ j, (K j).X i ⟶ Y) (j : J) :
    (Sigma.ι K j).f i ≫ (coproductEvalIsColimit c J K i).desc (Cofan.mk Y f) = f j :=
  (coproductEvalIsColimit c J K i).fac _ ⟨j⟩

/-- The canonical-family specialization of `coproductHomotopy`. -/
def coproductHomotopyOfFamily [HasCoproductsOfShape J C]
    (K : J → HomologicalComplex C c) {Y : HomologicalComplex C c}
    (f g : ∐ K ⟶ Y) (h : ∀ j, Homotopy (Sigma.ι K j ≫ f) (Sigma.ι K j ≫ g)) :
    Homotopy f g :=
  coproductHomotopy c J (colimit.cocone (Discrete.functor K))
    (colimit.isColimit _) f g (fun j => h j.as)

/-- The coproduct cofan in the homotopy category uses the actual representative complexes. -/
def coproductCofan [HasCoproductsOfShape J C] (X : J → HomotopyCategory C c) : Cofan X :=
  Cofan.mk ((quotient C c).obj (∐ fun j => (X j).as))
    (fun j => (quotient C c).map (Sigma.ι (fun j => (X j).as) j))

/-- Its descent map is the homotopy class of the coproduct of representative chain maps. -/
def coproductCofanIsColimit [HasCoproductsOfShape J C]
    (X : J → HomotopyCategory C c) : IsColimit (coproductCofan c J X) :=
  Cofan.IsColimit.mk _
    (fun s => (quotient C c).map (Sigma.desc (fun j => (s.inj j).out)))
    (by
      intro s j
      change (quotient C c).map _ ≫ (quotient C c).map _ = _
      rw [← Functor.map_comp, Sigma.ι_desc]
      exact quotient_map_out _)
    (by
      intro s m hm
      rw [← quotient_map_out m]
      apply eq_of_homotopy
      apply coproductHomotopyOfFamily c J
      intro j
      apply homotopyOfEq
      rw [Functor.map_comp, Sigma.ι_desc, quotient_map_out]
      have hmj := hm j
      change (quotient C c).map (Sigma.ι (fun j => (X j).as) j) ≫ m = s.inj j at hmj
      simpa only [quotient_map_out] using hmj)

/-- Stacks 09JR: coproducts in a preadditive category induce coproducts in the homotopy
category of complexes. -/
@[stacks 09JR "coproducts in homotopy categories"]
instance hasCoproductsOfShape [HasCoproductsOfShape J C] :
    HasCoproductsOfShape J (HomotopyCategory C c) where
  has_colimit F := by
    let X := F.obj ∘ Discrete.mk
    letI : HasColimit (Discrete.functor X) :=
      ⟨⟨⟨coproductCofan c J X, coproductCofanIsColimit c J X⟩⟩⟩
    exact hasColimit_of_iso (Discrete.natIsoFunctor (F := F))

/-- Stacks 09JR: a preadditive category with arbitrary coproducts has a homotopy category with
arbitrary coproducts. -/
@[stacks 09JR "arbitrary coproducts in homotopy categories"]
instance hasCoproducts [HasCoproducts.{t} C] :
    HasCoproducts.{t} (HomotopyCategory C c) := fun J => hasCoproductsOfShape c J

/-- Stacks 09JR: the quotient from complexes to their homotopy category preserves
coproducts. -/
@[stacks 09JR "homotopy quotient preserves coproducts"]
instance quotient_preservesCoproductsOfShape [HasCoproductsOfShape J C] :
    PreservesColimitsOfShape (Discrete J) (quotient C c) := by
  letI (K : J → HomologicalComplex C c) :
      PreservesColimit (Discrete.functor K) (quotient C c) :=
    preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct K)
      ((isColimitMapCoconeCofanMkEquiv (quotient C c) K _).symm
        (coproductCofanIsColimit c J (fun j => (quotient C c).obj (K j))))
  exact preservesColimitsOfShape_of_discrete _

/-- Stacks 09JR: products in a preadditive category induce products in the homotopy category
of complexes. -/
@[stacks 09JR "products in homotopy categories"]
instance hasProductsOfShape [HasProductsOfShape J C] :
    HasProductsOfShape J (HomotopyCategory C c) := sorry

/-- Stacks 09JR: a preadditive category with arbitrary products has a homotopy category with
arbitrary products. -/
@[stacks 09JR "arbitrary products in homotopy categories"]
instance hasProducts [HasProducts.{t} C] :
    HasProducts.{t} (HomotopyCategory C c) := sorry

/-- Stacks 09JR: the quotient from complexes to their homotopy category preserves products. -/
@[stacks 09JR "homotopy quotient preserves products"]
instance quotient_preservesProductsOfShape [HasProductsOfShape J C] :
    PreservesLimitsOfShape (Discrete J) (quotient C c) := sorry

end

end HomotopyCategory
