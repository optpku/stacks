module

public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.Over
public import ReasLib.AlgebraicTopology.SimplicialObject.Evaluation
public import ReasLib.Algebra.PolynomialSite
public import ReasLib.AlgebraicTopology.SimplicialSet.TrivialKanFibration.HomotopyEquiv

/-!
# Cosimplicial evaluation on polynomial augmentations

A simplicial polynomial `A`-algebra augmented to `B` determines a cosimplicial object
of `PolynomialSite A B`. A trivial Kan fibration on underlying simplicial sets gives
pointlike mapping spaces.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.SimplicialObject
open CategoryTheory.Limits Opposite
open SSet.modelCategoryQuillen

universe u

namespace Algebra.PolynomialSite

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {P : SimplicialObject (CommAlgCat.{u} A)}
variable (ε : P ⟶ (const (CommAlgCat.{u} A)).obj (CommAlgCat.of A B))
variable (hP : ∀ n, IsPolynomial A (P.obj n))

/-- The underlying simplicial-set map of an augmentation of simplicial `A`-algebras. -/
def underlyingSSetMap :
    P ⋙ forget (CommAlgCat.{u} A) ⟶
      (const (CommAlgCat.{u} A)).obj (CommAlgCat.of A B) ⋙ forget (CommAlgCat.{u} A) :=
  Functor.whiskerRight ε (forget (CommAlgCat.{u} A))

/-- Components of `underlyingSSetMap` are the underlying maps of the algebra augmentation. -/
theorem underlyingSSetMap_app (n : SimplexCategoryᵒᵖ) :
    (underlyingSSetMap ε).app n = (forget (CommAlgCat.{u} A)).map (ε.app n) := rfl

/-- The simplicial object of `PolynomialOver A B` associated to a simplicial polynomial
`A`-algebra with augmentation to `B`. -/
def asPolynomialSimplicial : SimplicialObject (PolynomialOver A B) :=
  (isPolynomialOver A B).lift (Augmented.toOver (Augmentation.toAugmented ε)) hP

/-- Degreewise, `asPolynomialSimplicial` is the over-object given by the augmentation
component. -/
theorem asPolynomialSimplicial_obj (n : SimplexCategoryᵒᵖ) :
    ((asPolynomialSimplicial ε hP).obj n).obj = Over.mk (ε.app n) := rfl

/-- The cosimplicial object of `PolynomialSite A B` associated to a simplicial polynomial
augmentation. -/
noncomputable def asCosimplicial : CosimplicialObject (PolynomialSite A B) :=
  (asPolynomialSimplicial ε hP).rightOp

/-- Unpacking `asCosimplicial` in each degree recovers the corresponding augmentation
component. -/
theorem asCosimplicial_obj (n : SimplexCategory) :
    ((asCosimplicial ε hP).obj n).unop.obj = Over.mk (ε.app (Opposite.op n)) := rfl

/-- Forget the polynomial property and the augmentation target, degreewise. -/
private abbrev polynomialUnderlying (R : SimplicialObject (PolynomialOver A B)) :
    SimplicialObject (CommAlgCat A) :=
  R ⋙ (isPolynomialOver A B).ι ⋙ Over.forget (CommAlgCat.of A B)

/-- The augmentation already carried by a simplicial object of the polynomial over category. -/
private def polynomialAugmentation (R : SimplicialObject (PolynomialOver A B)) :
    polynomialUnderlying R ⟶ (const (CommAlgCat A)).obj (CommAlgCat.of A B) where
  app n := (R.obj n).obj.hom
  naturality n m f := by
    change (R.map f).hom.left ≫ (R.obj m).obj.hom = (R.obj n).obj.hom ≫ 𝟙 _
    simpa only [Category.comp_id] using (R.map f).hom.w

set_option backward.isDefEq.respectTransparency false in
private theorem polynomialHomSSet_trivialKan
    (R : SimplicialObject (PolynomialOver A B))
    (hR : I.rlp (underlyingSSetMap (polynomialAugmentation R))) (U : PolynomialSite A B) :
    I.rlp (SSet.stdSimplex.isTerminalObj₀.from
      (CosimplicialObject.Pointlike.homSSet R.rightOp U)) := by
  classical
  rw [← SSet.rlp_monomorphisms]
  intro X Y f hf
  letI : Mono f := hf
  letI := (SSet.rlp_monomorphisms.symm.le _ hR) f hf
  constructor
  intro top bot sq
  let Q := U.unop
  let S := CosimplicialObject.Pointlike.homSSet R.rightOp U
  let topEval (j : PolynomialOver.presentationVariables Q) :
      X ⟶ polynomialUnderlying R ⋙ forget (CommAlgCat A) :=
    { app := fun n ↦ ↾fun x ↦ (top.app n x).unop.hom.left.hom
        ((PolynomialOver.presentation Q).symm (MvPolynomial.X j))
      naturality := by
        intro n m g
        apply ConcreteCategory.hom_ext
        intro x
        exact congrArg
          (fun z : S.obj m ↦ z.unop.hom.left.hom
            ((PolynomialOver.presentation Q).symm (MvPolynomial.X j)))
          (NatTrans.naturality_apply top g x) }
  let botEval (j : PolynomialOver.presentationVariables Q) :
      Y ⟶ (const (CommAlgCat A)).obj (CommAlgCat.of A B) ⋙ forget (CommAlgCat A) :=
    { app := fun _ ↦ ↾fun _ ↦ PolynomialOver.generatorValue (B := B) Q j
      naturality := fun _ _ _ ↦ rfl }
  have evalSq (j : PolynomialOver.presentationVariables Q) :
      CommSq (topEval j) f (underlyingSSetMap (polynomialAugmentation R)) (botEval j) := by
    constructor
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    change (R.obj n).obj.hom.hom ((top.app n x).unop.hom.left.hom
      ((PolynomialOver.presentation Q).symm (MvPolynomial.X j))) =
        PolynomialOver.generatorValue Q j
    exact congrArg (fun k : Q.obj.left →ₐ[A] B ↦
      k ((PolynomialOver.presentation Q).symm (MvPolynomial.X j)))
      (congrArg CommAlgCat.Hom.hom (top.app n x).unop.hom.w)
  let images (n : SimplexCategoryᵒᵖ) (y : Y.obj n)
      (j : PolynomialOver.presentationVariables Q) := (evalSq j).lift.app n y
  have himages (n : SimplexCategoryᵒᵖ) (y : Y.obj n)
      (j : PolynomialOver.presentationVariables Q) :
      (R.obj n).obj.hom.hom (images n y j) =
        PolynomialOver.generatorValue Q j := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (evalSq j).fac_right n) y
    change (R.obj n).obj.hom.hom ((evalSq j).lift.app n y) =
      PolynomialOver.generatorValue Q j at h
    exact h
  let lift : Y ⟶ S :=
    { app := fun n ↦ ↾fun y ↦
        (PolynomialOver.homOfImages Q (R.obj n)
          (images n y) (himages n y)).op
      naturality := by
        intro n m g
        apply ConcreteCategory.hom_ext
        intro y
        apply Quiver.Hom.unop_inj
        apply PolynomialOver.hom_ext_on_generators
        intro j
        change (PolynomialOver.homOfImages Q (R.obj m) (images m (Y.map g y)) (himages m (Y.map g y))).hom.left.hom
            ((PolynomialOver.presentation Q).symm (MvPolynomial.X j)) =
          (R.map g).hom.left.hom
            ((PolynomialOver.homOfImages Q (R.obj n) (images n y) (himages n y)).hom.left.hom
              ((PolynomialOver.presentation Q).symm (MvPolynomial.X j)))
        simp only [PolynomialOver.homOfImages_generator]
        exact NatTrans.naturality_apply (evalSq j).lift g y }
  apply CommSq.HasLift.mk'
  refine { l := lift, fac_left := ?_, fac_right := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  apply Quiver.Hom.unop_inj
  apply PolynomialOver.hom_ext_on_generators
  intro j
  change (PolynomialOver.homOfImages Q (R.obj n) (images n (f.app n x)) (himages n (f.app n x))).hom.left.hom
      ((PolynomialOver.presentation Q).symm (MvPolynomial.X j)) = _
  rw [PolynomialOver.homOfImages_generator]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (evalSq j).fac_left n) x

/-- Polynomial freeness transports the boundary lifting property of the augmentation
  to each mapping simplicial set. The proof lifts each polynomial generator against the
  same monomorphism, then extends by the polynomial universal property. -/
theorem asCosimplicial_homSSet_trivialKan
    (hε : I.rlp (underlyingSSetMap ε)) (U : PolynomialSite A B) :
    I.rlp (SSet.stdSimplex.isTerminalObj₀.from
      (CosimplicialObject.Pointlike.homSSet (asCosimplicial ε hP) U)) := by
  exact polynomialHomSSet_trivialKan (asPolynomialSimplicial ε hP) hε U

/-- A trivial Kan fibration on underlying simplicial sets makes `asCosimplicial` pointlike. -/
theorem asCosimplicial_hasHomSpaces (hε : I.rlp (underlyingSSetMap ε)) :
    CosimplicialObject.Pointlike.HasHomSpaces (asCosimplicial ε hP) := by
  intro U
  exact ⟨I.rlp.homotopyEquiv (asCosimplicial_homSSet_trivialKan ε hP hε U)⟩

/-- The polynomial trivial Kan condition makes the canonical evaluation augmentation
of a free abelian representable a quasi-isomorphism. -/
theorem resolution_chainAugmentation_quasiIso_free_abelian
    (hε : I.rlp (underlyingSSetMap ε)) (U : PolynomialSite A B) :
    QuasiIso ((CosimplicialObject.Evaluation.chainAugmentation AddCommGrpCat.{u}
      (asCosimplicial ε hP)).app (yoneda.obj U ⋙ AddCommGrpCat.free)) :=
  CosimplicialObject.Evaluation.chainAugmentation_quasiIso_free_abelian
    (asCosimplicial ε hP) (asCosimplicial_hasHomSpaces ε hP hε) U

/-- The same free-representable computation for module coefficients. -/
theorem resolution_chainAugmentation_quasiIso_free_module
    (hε : I.rlp (underlyingSSetMap ε)) (U : PolynomialSite A B) :
    QuasiIso ((CosimplicialObject.Evaluation.chainAugmentation (ModuleCat.{u} B)
      (asCosimplicial ε hP)).app (yoneda.obj U ⋙ ModuleCat.free B)) :=
  CosimplicialObject.Evaluation.chainAugmentation_quasiIso_free_module B
    (asCosimplicial ε hP) (asCosimplicial_hasHomSpaces ε hP hε) U

/-- For projective abelian presheaves, the trivial Kan condition makes the actual
polynomial evaluation augmentation a quasi-isomorphism. This is the row-acyclicity input
for the resolution double-complex argument, without a total-derived-functor assumption. -/
theorem resolution_chainAugmentation_quasiIso_abelian
    (hε : I.rlp (underlyingSSetMap ε))
    (F : (PolynomialSite A B)ᵒᵖ ⥤ AddCommGrpCat.{u}) [Projective F] :
    QuasiIso ((CosimplicialObject.Evaluation.chainAugmentation AddCommGrpCat.{u}
      (asCosimplicial ε hP)).app F) :=
  CosimplicialObject.Evaluation.chainAugmentation_quasiIso_of_projective_abelian
    (asCosimplicial ε hP) (asCosimplicial_hasHomSpaces ε hP hε) F

/-- Module coefficients have the same canonical row-acyclicity comparison. -/
theorem resolution_chainAugmentation_quasiIso_module
    (hε : I.rlp (underlyingSSetMap ε))
    (F : (PolynomialSite A B)ᵒᵖ ⥤ ModuleCat.{u} B) [Projective F] :
    QuasiIso ((CosimplicialObject.Evaluation.chainAugmentation (ModuleCat.{u} B)
      (asCosimplicial ε hP)).app F) :=
  CosimplicialObject.Evaluation.chainAugmentation_quasiIso_of_projective_module B
    (asCosimplicial ε hP) (asCosimplicial_hasHomSpaces ε hP hε) F

end Algebra.PolynomialSite
