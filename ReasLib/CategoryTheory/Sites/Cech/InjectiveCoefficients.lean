module

public import ReasLib.CategoryTheory.Sites.Cech.DeltaFunctor
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Abelian.Injective.Basic
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import Mathlib.Logic.Small.Basic

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace CategoryTheory.Cech.FixedTarget

variable {C : Type u} [Category.{v} C] {U : C} {I : Type w}
variable (family : I → Over U) [HasIteratedFiberProducts family]
variable [HasProducts.{w} AddCommGrpCat.{max u v}]
variable (ℐ : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) [Injective ℐ]

/-- An injective additive presheaf has vanishing fixed-target Čech cohomology in every positive degree. -/
theorem cechCohomology_isZero_of_injective_pos
    (p : ℕ) (hp : 0 < p) :
    IsZero (cohomology family ℐ p) := sorry

end CategoryTheory.Cech.FixedTarget

namespace CategoryTheory.Cech.ModuleCoefficients

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (A : Type (max u v)) [Ring A]

/-- Free module presheaves on the raised representables.  In particular this is a construction
in module presheaves, rather than an assertion that forgetting scalars preserves injectives. -/
abbrev freeRepresentable : C ⥤ Cᵒᵖ ⥤ ModuleCat.{max u v} A :=
  uliftYoneda.{u} ⋙
    (Functor.whiskeringRight Cᵒᵖ (Type (max u v)) (ModuleCat A)).obj (ModuleCat.free A)

variable [HasSheafify J (ModuleCat.{max u v} A)]

/-- The free module sheaf representing sections at a site object. -/
abbrev freeSheaf : C ⥤ Sheaf J (ModuleCat.{max u v} A) :=
  freeRepresentable A ⋙ presheafToSheaf J (ModuleCat A)

/-- The free module sheaf on `U` represents the sections of an actual module sheaf at `U`.
Both directions come from the free-module and sheafification adjunctions and Yoneda. -/
def freeSheafHomEquiv (U : C) (ℱ : Sheaf J (ModuleCat.{max u v} A)) :
    ((freeSheaf (J := J) A).obj U ⟶ ℱ) ≃ ℱ.obj.obj (op U) :=
  ((sheafificationAdjunction J (ModuleCat A)).homEquiv _ ℱ).trans
    ((((ModuleCat.adj A).whiskerRight Cᵒᵖ).homEquiv _ _).trans uliftYonedaEquiv)

/-- The representing equivalence evaluates the underlying presheaf morphism at the free
generator corresponding to the identity of `U`. -/
@[simp]
theorem freeSheafHomEquiv_apply (U : C) (ℱ : Sheaf J (ModuleCat.{max u v} A))
    (φ : (freeSheaf (J := J) A).obj U ⟶ ℱ) :
    freeSheafHomEquiv A U ℱ φ =
      (((sheafificationAdjunction J (ModuleCat A)).homEquiv _ ℱ φ).app (op U))
        (ModuleCat.freeMk (ULift.up (𝟙 U))) := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The representing equivalence is additive, with the same explicit inverse. -/
def freeSheafHomAddEquiv (U : C) (ℱ : Sheaf J (ModuleCat.{max u v} A)) :
    ((freeSheaf (J := J) A).obj U ⟶ ℱ) ≃+ ℱ.obj.obj (op U) where
  toEquiv := freeSheafHomEquiv A U ℱ
  map_add' := by
    intro φ ψ
    change freeSheafHomEquiv A U ℱ (φ + ψ) =
      freeSheafHomEquiv A U ℱ φ + freeSheafHomEquiv A U ℱ ψ
    rw [freeSheafHomEquiv_apply, freeSheafHomEquiv_apply, freeSheafHomEquiv_apply]
    simp only [Adjunction.homEquiv_unit, Functor.map_add, Preadditive.comp_add]
    rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Pulling back a section corresponds to precomposing with the map of free sheaves. -/
theorem freeSheafHomEquiv_naturality {V W : C} (f : V ⟶ W)
    (ℱ : Sheaf J (ModuleCat.{max u v} A))
    (φ : (freeSheaf (J := J) A).obj W ⟶ ℱ) :
    freeSheafHomEquiv A V ℱ ((freeSheaf (J := J) A).map f ≫ φ) =
      ℱ.obj.map f.op (freeSheafHomEquiv A W ℱ φ) := by
  have h₁ : (sheafificationAdjunction J (ModuleCat A)).homEquiv _ ℱ
      ((freeSheaf (J := J) A).map f ≫ φ) =
      (freeRepresentable A).map f ≫
        (sheafificationAdjunction J (ModuleCat A)).homEquiv _ ℱ φ :=
    (sheafificationAdjunction J (ModuleCat A)).homEquiv_naturality_left _ _
  have h₂ (ψ : (freeRepresentable A).obj W ⟶ ℱ.obj) :
      ((ModuleCat.adj A).whiskerRight Cᵒᵖ).homEquiv _ _
        ((freeRepresentable A).map f ≫ ψ) =
      uliftYoneda.map f ≫ ((ModuleCat.adj A).whiskerRight Cᵒᵖ).homEquiv _ _ ψ :=
    ((ModuleCat.adj A).whiskerRight Cᵒᵖ).homEquiv_naturality_left _ _
  exact (congrArg
    (fun ψ : (freeRepresentable A).obj V ⟶ ℱ.obj ↦
      uliftYonedaEquiv (((ModuleCat.adj A).whiskerRight Cᵒᵖ).homEquiv _ _ ψ)) h₁).trans
    ((congrArg (fun ψ ↦ uliftYonedaEquiv ψ) (h₂ _)).trans
      (uliftYonedaEquiv_naturality _ f.op).symm)

/-- An injective module sheaf is injective as a module presheaf.  The adjunction used here is
module sheafification; it does not forget the coefficient ring. -/
theorem injective_underlying_modulePresheaf
    (ℐ : Sheaf J (ModuleCat.{max u v} A)) [Injective ℐ] : Injective ℐ.obj :=
  Injective.injective_of_adjoint (sheafificationAdjunction J (ModuleCat A)) ℐ

variable {U : C} {ι : Type w} (family : ι → Over U)
variable [HasIteratedFiberProducts family]
variable [HasCoproducts.{w} (Sheaf J (ModuleCat.{max u v} A))]

/-- Augment a formal family by the structure map of each of its entries. -/
def formalAugmentation (X : FormalCoproduct.{w} (Over U)) :
    ((FormalCoproduct.eval.{w} C (Sheaf J (ModuleCat A))).obj (freeSheaf (J := J) A)).obj
      ((FormalCoproduct.forgetOver U).obj X) ⟶ (freeSheaf (J := J) A).obj U :=
  Sigma.desc fun i ↦ (freeSheaf (J := J) A).map (X.obj i).hom

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Structure maps to the target commute with every morphism of formal families over it. -/
theorem formalAugmentation_naturality
    {X Y : FormalCoproduct.{w} (Over U)} (φ : X ⟶ Y) :
    ((FormalCoproduct.eval.{w} C (Sheaf J (ModuleCat A))).obj (freeSheaf (J := J) A)).map
        ((FormalCoproduct.forgetOver U).map φ) ≫ formalAugmentation (J := J) A Y =
      formalAugmentation (J := J) A X := by
  apply Sigma.hom_ext
  intro i
  simp only [FormalCoproduct.eval_obj_map, formalAugmentation,
    Sigma.ι_desc_assoc, Sigma.ι_desc]
  rw [Category.assoc, Sigma.ι_desc]
  change (freeSheaf (J := J) A).map (φ.φ i).left ≫
    (freeSheaf (J := J) A).map (Y.obj (φ.f i)).hom =
      (freeSheaf (J := J) A).map (X.obj i).hom
  rw [← Functor.map_comp, Over.w]

section HomSections

variable [HasProducts.{w} AddCommGrpCat.{max u v}]

/-- The values of the underlying additive sheaf on a formal family. -/
abbrev sectionFamily (ℱ : Sheaf J (ModuleCat.{max u v} A))
    (X : FormalCoproduct.{w} C) : X.I → AddCommGrpCat.{max u v} :=
  fun i ↦ (ℱ.obj ⋙ forget₂ (ModuleCat A) AddCommGrpCat).obj (op (X.obj i))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of a module-sheaf Hom on one free summand. -/
def formalHomSectionsComponent (ℱ : Sheaf J (ModuleCat.{max u v} A))
    (X : FormalCoproduct.{w} C) (i : X.I) :
    AddCommGrpCat.of
      (((FormalCoproduct.eval.{w} C (Sheaf J (ModuleCat A))).obj
        (freeSheaf (J := J) A)).obj X ⟶ ℱ) ⟶ sectionFamily A ℱ X i :=
  AddCommGrpCat.ofHom
    { toFun := fun φ ↦ freeSheafHomAddEquiv A (X.obj i) ℱ
        (Sigma.ι (fun i : X.I ↦ (freeSheaf (J := J) A).obj (X.obj i)) i ≫ φ)
      map_zero' := by simp
      map_add' := by intros; simp [Preadditive.comp_add] }

/-- The canonical Hom-to-sections map on a formal family. -/
def formalHomSections (ℱ : Sheaf J (ModuleCat.{max u v} A))
    (X : FormalCoproduct.{w} C) :
    AddCommGrpCat.of
      (((FormalCoproduct.eval.{w} C (Sheaf J (ModuleCat A))).obj
        (freeSheaf (J := J) A)).obj X ⟶ ℱ) ⟶ ∏ᶜ sectionFamily A ℱ X :=
  Pi.lift (formalHomSectionsComponent A ℱ X)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse descends the Yoneda maps of the given sections through the coproduct. -/
def formalHomSectionsInverse (ℱ : Sheaf J (ModuleCat.{max u v} A))
    (X : FormalCoproduct.{w} C) :
    ∏ᶜ sectionFamily A ℱ X ⟶ AddCommGrpCat.of
      (((FormalCoproduct.eval.{w} C (Sheaf J (ModuleCat A))).obj
        (freeSheaf (J := J) A)).obj X ⟶ ℱ) :=
  AddCommGrpCat.ofHom
    { toFun := fun x ↦ Sigma.desc fun i ↦
        (freeSheafHomAddEquiv A (X.obj i) ℱ).symm (Pi.π (sectionFamily A ℱ X) i x)
      map_zero' := by
        apply Sigma.hom_ext
        intro i
        change Sigma.ι _ i ≫ Sigma.desc _ = Sigma.ι _ i ≫ 0
        rw [Sigma.ι_desc, comp_zero]
        change (freeSheafHomAddEquiv A (X.obj i) ℱ).symm
          ((Pi.π (sectionFamily A ℱ X) i).hom 0) = 0
        rw [(Pi.π (sectionFamily A ℱ X) i).hom.map_zero]
        exact (freeSheafHomAddEquiv A (X.obj i) ℱ).symm.map_zero
      map_add' := by
        intro x y
        apply Sigma.hom_ext
        intro i
        change Sigma.ι _ i ≫ Sigma.desc _ = Sigma.ι _ i ≫ (Sigma.desc _ + Sigma.desc _)
        rw [Sigma.ι_desc, Preadditive.comp_add, Sigma.ι_desc, Sigma.ι_desc]
        change (freeSheafHomAddEquiv A (X.obj i) ℱ).symm
          ((Pi.π (sectionFamily A ℱ X) i).hom (x + y)) = _
        rw [(Pi.π (sectionFamily A ℱ X) i).hom.map_add]
        exact (freeSheafHomAddEquiv A (X.obj i) ℱ).symm.map_add _ _ }

set_option maxHeartbeats 800000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The coproduct of free sheaves represents the product of sections on a formal family.
Both maps are explicit and do not use an invertibility assertion to obtain the inverse. -/
def formalHomSectionsIso (ℱ : Sheaf J (ModuleCat.{max u v} A))
    (X : FormalCoproduct.{w} C) :
    AddCommGrpCat.of
      (((FormalCoproduct.eval.{w} C (Sheaf J (ModuleCat A))).obj
        (freeSheaf (J := J) A)).obj X ⟶ ℱ) ≅ ∏ᶜ sectionFamily A ℱ X where
  hom := formalHomSections A ℱ X
  inv := formalHomSectionsInverse A ℱ X
  hom_inv_id := by
    apply AddCommGrpCat.hom_ext
    ext φ : 1
    change Sigma.desc _ = φ
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_desc]
    change (freeSheafHomAddEquiv A (X.obj i) ℱ).symm
      ((formalHomSections A ℱ X ≫ Pi.π (sectionFamily A ℱ X) i) φ) = _
    rw [formalHomSections, Pi.lift_π]
    exact (freeSheafHomAddEquiv A (X.obj i) ℱ).symm_apply_apply _
  inv_hom_id := by
    apply Pi.hom_ext
    intro i
    rw [Category.assoc]
    change formalHomSectionsInverse A ℱ X ≫
      (Pi.lift _ ≫ Pi.π (sectionFamily A ℱ X) i) = _
    rw [Pi.lift_π]
    apply AddCommGrpCat.hom_ext
    ext x : 1
    change freeSheafHomAddEquiv A (X.obj i) ℱ (Sigma.ι (fun j : X.I ↦ (freeSheaf (J := J) A).obj (X.obj j)) i ≫ Sigma.desc _) = _
    rw [Sigma.ι_desc]
    exact (freeSheafHomAddEquiv A (X.obj i) ℱ).apply_symm_apply _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The section calculation commutes with every map of formal families. -/
theorem formalHomSectionsIso_naturality
    (ℱ : Sheaf J (ModuleCat.{max u v} A))
    {X Y : FormalCoproduct.{w} C} (f : X ⟶ Y) :
    (preadditiveYoneda.obj ℱ).map
        (((FormalCoproduct.eval.{w} C (Sheaf J (ModuleCat A))).obj
          (freeSheaf (J := J) A)).map f).op ≫ (formalHomSectionsIso A ℱ X).hom =
      (formalHomSectionsIso A ℱ Y).hom ≫
        ((FormalCoproduct.evalOp.{w} C AddCommGrpCat).obj
          (ℱ.obj ⋙ forget₂ (ModuleCat A) AddCommGrpCat)).map f.op := by
  apply Pi.hom_ext
  intro i
  simp only [formalHomSectionsIso, formalHomSections, Category.assoc, Pi.lift_π,
    FormalCoproduct.evalOp_obj_map, Pi.lift_π_assoc]
  apply AddCommGrpCat.hom_ext
  ext φ : 1
  change freeSheafHomEquiv A (X.obj i) ℱ
    (Sigma.ι (fun j : X.I ↦ (freeSheaf (J := J) A).obj (X.obj j)) i ≫ (((FormalCoproduct.eval.{w} C (Sheaf J (ModuleCat A))).obj
      (freeSheaf (J := J) A)).map f ≫ φ)) =
      ℱ.obj.map (f.φ i).op (freeSheafHomEquiv A (Y.obj (f.f i)) ℱ
        (Sigma.ι (fun j : Y.I ↦ (freeSheaf (J := J) A).obj (Y.obj j)) (f.f i) ≫ φ))
  rw [← Category.assoc, FormalCoproduct.eval_obj_map, Sigma.ι_desc, Category.assoc,
    freeSheafHomEquiv_naturality]
  rfl

end HomSections

/-- The Čech covering chain in the actual category of module sheaves.  Its summands are free
module sheaves on the iterated fibre products over `U`. -/
abbrev coverComplex : ChainComplex (Sheaf J (ModuleCat.{max u v} A)) ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex _).obj
    (familyCech family ⋙ FormalCoproduct.forgetOver U ⋙
      (FormalCoproduct.eval.{w} C (Sheaf J (ModuleCat A))).obj (freeSheaf (J := J) A))

/-- The augmentation sends each free intersection summand along its structure map to `U`.
It uses only the coproduct universal property and the free-sheaf functor. -/
def augmentation : (coverComplex (J := J) A family).X 0 ⟶ (freeSheaf (J := J) A).obj U :=
  formalAugmentation (J := J) A ((familyCech family).obj (op (SimplexCategory.mk 0)))

/-- The augmentation is zero on the first Čech boundary. -/
theorem boundary_augmentation :
    (coverComplex (J := J) A family).d 1 0 ≫ augmentation (J := J) A family = 0 := by
  let E := familyCech family ⋙ FormalCoproduct.forgetOver U ⋙
    (FormalCoproduct.eval.{w} C (Sheaf J (ModuleCat A))).obj (freeSheaf (J := J) A)
  have h (j : Fin 2) :
      SimplicialObject.δ E j ≫ augmentation (J := J) A family =
        formalAugmentation (J := J) A ((familyCech family).obj (op (SimplexCategory.mk 1))) :=
    formalAugmentation_naturality A ((familyCech family).map (SimplexCategory.δ j).op)
  change (∑ j : Fin 2, (-1 : ℤ) ^ (j : ℕ) • SimplicialObject.δ E j) ≫ _ = 0
  simp only [Fin.sum_univ_two,
    Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Preadditive.add_comp, Preadditive.neg_comp, h, add_neg_cancel]

/-- The last two arrows of the augmented covering chain, in module sheaves. -/
def augmentedComplex : ShortComplex (Sheaf J (ModuleCat.{max u v} A)) :=
  ShortComplex.mk ((coverComplex (J := J) A family).d 1 0)
    (augmentation (J := J) A family) (boundary_augmentation (J := J) A family)


/-- A nonzero object and all coproducts of a given size bound that index universe by the
morphism universe. The injection sends an index to its Kronecker projection. -/
theorem indexUniverseLE_of_nonzero (X : Sheaf J (ModuleCat.{max u v} A))
    (hX : ¬ IsZero X) : UnivLE.{w, max u v} := by
  classical
  constructor
  intro S
  let e : S → ((∐ fun _ : S ↦ X) ⟶ X) :=
    fun i ↦ Sigma.desc (fun j ↦ if j = i then 𝟙 X else 0)
  refine small_of_injective (f := e) ?_
  intro i j hij
  by_contra hne
  have h := congrArg (fun f ↦ Sigma.ι (fun _ : S ↦ X) i ≫ f) hij
  have hz : 𝟙 X = 0 := by
    simpa only [e, Sigma.ι_desc, if_pos rfl, if_neg hne, if_true] using h
  exact hX ((IsZero.iff_id_eq_zero X).mpr hz)

/-! The following proof works in the coefficient universe.  The fibre decomposition is
explicit on generators and uses no tensor-product exactness assumption. -/
section FiberExactness

variable [UnivLE.{w, max u v}]

local instance moduleColimits : HasColimitsOfSize.{w, w} (ModuleCat.{max u v} A) :=
  hasColimitsOfSizeOfUnivLE.{max u v, max u v, w, w} _

open AlgebraicTopology Simplicial


/-- Free module chains on tuples, with alternating deletion boundary. -/
abbrev tupleComplex (S : Type (max u v)) : ChainComplex (ModuleCat.{max u v} A) ℕ :=
  (alternatingFaceMapComplex _).obj
    (CategoryTheory.Cech.FreeAbelian.SliceContraction.tuples.{max u v} S ⋙ ModuleCat.free A)

omit [UnivLE.{w, max u v}] in
/-- In a nonempty fibre, insertion of a supplied element contracts the free module complex.
An empty fibre is zero. This argument holds over any ring. -/
theorem tupleComplex_exactAt_succ (S : Type (max u v)) (n : ℕ) :
    (tupleComplex.{v, u} A S).ExactAt (n + 1) := by
  classical
  cases isEmpty_or_nonempty S with
  | inl h =>
    letI := h
    apply HomologicalComplex.ExactAt.of_isZero
    rw [IsZero.iff_id_eq_zero]
    apply ModuleCat.free_hom_ext
    intro r
    exact (isEmptyElim (r 0))
  | inr h =>
    obtain ⟨s⟩ := h
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact IsZero.of_iso
      (HomologicalComplex.isZero_single_obj_homology (ComplexShape.down ℕ) 0
        ((ModuleCat.free A).obj PUnit.{max u v + 1}) (n + 1) (Nat.succ_ne_zero n))
      (((CategoryTheory.Cech.FreeAbelian.SliceContraction.tupleExtraDegeneracy.{max u v} s).map
        (ModuleCat.free A)).homotopyEquiv.toHomologyIso (n + 1))

namespace FiberDecomposition


/-- A free module representable on an actual intersection. -/
abbrev summand (n : ℕ) (i : CategoryTheory.Cech.FreeAbelian.index family n) :=
  (freeRepresentable A).obj (CategoryTheory.Cech.FreeAbelian.intersection family n i)

/-- The evaluated free-module Čech object, with module coefficients. -/
abbrev originalSimplicial (V : C) : SimplicialObject (ModuleCat.{max u v} A) :=
  familyCech family ⋙ FormalCoproduct.forgetOver U ⋙
    (FormalCoproduct.eval.{w} C (Cᵒᵖ ⥤ ModuleCat.{max u v} A)).obj
      (freeRepresentable A) ⋙
    (evaluation Cᵒᵖ (ModuleCat.{max u v} A)).obj (op V)

/-- A degree of the evaluation of the original-site complex. -/
abbrev X (V : C) (n : ℕ) := (originalSimplicial A family V).obj (op ⦋n⦌)

/-- The evaluation of the original coproduct injection. -/
def inclusion (V : C) (n : ℕ) (i : CategoryTheory.Cech.FreeAbelian.index family n) :
    (summand A family n i).obj (op V) ⟶
      X A family V n :=
  (Sigma.ι (summand A family n) i).app (op V)

/-- The original degree as a cofan of free representable summands. -/
def cofan (V : C) (n : ℕ) :
    Cofan (fun i : CategoryTheory.Cech.FreeAbelian.index family n ↦
      (summand A family n i).obj (op V)) :=
  Cofan.mk (X A family V n) (inclusion A family V n)

/-- Evaluation preserves the given coproduct. -/
def isColimit (V : C) (n : ℕ) : IsColimit (cofan A family V n) :=
  (Cofan.isColimitMapCoconeEquiv
    ((evaluation Cᵒᵖ (ModuleCat.{max u v} A)).obj (op V))
    (summand A family n) (Cofan.mk _ (Sigma.ι (summand A family n))))
    (isColimitOfPreserves _ (coproductIsCoproduct (summand A family n)))

/-- The original generator associated to an actual arrow into a selected intersection. -/
def generator (V : C) (n : ℕ) (i : CategoryTheory.Cech.FreeAbelian.index family n)
    (f : ULift.{u} (V ⟶ CategoryTheory.Cech.FreeAbelian.intersection family n i)) : X A family V n :=
  inclusion A family V n i (ModuleCat.freeMk f)

/-- Maps from an evaluated degree are determined by its intersection generators. -/
theorem hom_ext (V : C) (n : ℕ) {M : ModuleCat.{max u v} A}
    (a b : X A family V n ⟶ M)
    (h : ∀ i f, a (generator A family V n i f) = b (generator A family V n i f)) : a = b := by
  apply Cofan.IsColimit.hom_ext (isColimit A family V n)
  intro i
  apply ModuleCat.free_hom_ext
  exact h i

/-- All lifts of the actual morphism `φ` to members of the family, in the universe. -/
abbrev Lift (V : C) (φ : V ⟶ U) :=
  Shrink.{max u v} (ULift.{u} (Σ i : ι, Over.mk φ ⟶ family i))
/-- Shrinking a fibre retains every lift via its genuine universe equivalence. -/
def tupleEquiv (V : C) (n : ℕ) :
    (Σ i : CategoryTheory.Cech.FreeAbelian.index family n,
      ULift.{u} (V ⟶ CategoryTheory.Cech.FreeAbelian.intersection family n i)) ≃
      (Σ φ : V ⟶ U, Fin (n + 1) → Lift family V φ) :=
  (CategoryTheory.Cech.FreeAbelian.sectionFiberTupleEquiv family V n).trans
    (Equiv.sigmaCongrRight (fun φ ↦ Equiv.piCongrRight
      (fun _ ↦ equivShrink (ULift.{u} (Σ i : ι, Over.mk φ ⟶ family i)))))

/-- The universe equivalence commutes with deleting or repeating coordinates. -/
theorem tupleEquiv_reindex (V : C) {p q : ℕ} (g : Fin (p + 1) → Fin (q + 1))
    (t : Σ i : CategoryTheory.Cech.FreeAbelian.index family q,
      ULift.{u} (V ⟶ CategoryTheory.Cech.FreeAbelian.intersection family q i)) :
    tupleEquiv family V p
        ⟨(familyMapPower family g).f t.1,
          ULift.up (t.2.down ≫ ((familyMapPower family g).φ t.1).left)⟩ =
      let a := tupleEquiv family V q t
      ⟨a.1, a.2 ∘ g⟩ := by
  dsimp only [tupleEquiv, Equiv.trans_apply]
  rw [CategoryTheory.Cech.FreeAbelian.sectionFiberTupleEquiv_reindex]
  rfl

/-- The fibre over `φ`, identified with the free tuple object in `SliceContraction`. -/
abbrev fiberSimplicial (V : C) (φ : V ⟶ U) :=
  CategoryTheory.Cech.FreeAbelian.SliceContraction.tuples.{max u v} (Lift family V φ) ⋙ (ModuleCat.free A)
/-- The free module on tuples in one actual fibre. -/
abbrev fiberX (V : C) (n : ℕ) (φ : V ⟶ U) := (fiberSimplicial A family V φ).obj (op ⦋n⦌)

/-- The diagram of fibre simplicial modules, indexed by actual morphisms `V ⟶ U`. -/
def diagram (V : C) : SimplicialObject ((Discrete (V ⟶ U)) ⥤ ModuleCat.{max u v} A) where
  obj n := Discrete.functor (fun φ ↦ (fiberSimplicial A family V φ).obj n)
  map f := Discrete.natTrans (fun φ ↦ (fiberSimplicial A family V φ.as).map f)
  map_id n := by
    apply NatTrans.ext
    funext φ
    exact (fiberSimplicial A family V φ.as).map_id n
  map_comp f g := by
    apply NatTrans.ext
    funext φ
    exact (fiberSimplicial A family V φ.as).map_comp f g

/-- The degreewise coproduct of all actual fibres. -/
abbrev totalSimplicial (V : C) : SimplicialObject (ModuleCat.{max u v} A) :=
  diagram A family V ⋙ colim
/-- One degree of the coproduct of the fibre complexes. -/
abbrev totalX (V : C) (n : ℕ) := (totalSimplicial A family V).obj (op ⦋n⦌)

/-- A free generator in the summand with the specified actual fibre label. -/
def totalGenerator (V : C) (n : ℕ)
    (a : Σ φ : V ⟶ U, Fin (n + 1) → Lift family V φ) : totalX A family V n :=
  Sigma.ι (fiberX A family V n) a.1 (ModuleCat.freeMk a.2)

/-- Split an CategoryTheory.Cech.FreeAbelian.intersection summand by the actual composites of its free generators. -/
def degreeHomComponent (V : C) (n : ℕ) (i : CategoryTheory.Cech.FreeAbelian.index family n) :
    (summand A family n i).obj (op V) ⟶
      totalX A family V n :=
  ModuleCat.freeDesc (↾fun f : ULift.{u} (V ⟶ CategoryTheory.Cech.FreeAbelian.intersection family n i) ↦
    totalGenerator A family V n (tupleEquiv family V n ⟨i, f⟩))

/-- The degreewise fibre decomposition, defined by the coproduct universal property. -/
def degreeHom (V : C) (n : ℕ) : X A family V n ⟶ totalX A family V n :=
  Cofan.IsColimit.desc (isColimit A family V n) (degreeHomComponent A family V n)

/-- A tuple of lifts induces the universal morphism into its selected intersection. -/
def degreeInvComponent (V : C) (n : ℕ) (φ : V ⟶ U) :
    fiberX A family V n φ ⟶ X A family V n :=
  ModuleCat.freeDesc (↾fun r ↦
    let a := (tupleEquiv family V n).symm ⟨φ, r⟩
    generator A family V n a.1 a.2)

/-- Forget the fibre label after constructing the arrow into the selected intersection. -/
def degreeInv (V : C) (n : ℕ) : totalX A family V n ⟶ X A family V n :=
  Sigma.desc (degreeInvComponent A family V n)

/-- The forward decomposition sends each generator to its actual fibre and projection tuple. -/
@[simp] theorem degreeHom_generator (V : C) (n : ℕ) (i : CategoryTheory.Cech.FreeAbelian.index family n)
    (f : ULift.{u} (V ⟶ CategoryTheory.Cech.FreeAbelian.intersection family n i)) :
    degreeHom A family V n (generator A family V n i f) =
      totalGenerator A family V n (tupleEquiv family V n ⟨i, f⟩) := by
  exact (ConcreteCategory.congr_hom
    (Cofan.IsColimit.fac (isColimit A family V n) (degreeHomComponent A family V n) i)
      (ModuleCat.freeMk f)).trans (ModuleCat.freeDesc_apply _ _)

/-- The inverse decomposition applies the explicit inverse of the tuple-of-lifts equivalence. -/
@[simp] theorem degreeInv_totalGenerator (V : C) (n : ℕ)
    (a : Σ φ : V ⟶ U, Fin (n + 1) → Lift family V φ) :
    degreeInv A family V n (totalGenerator A family V n a) =
      generator A family V n ((tupleEquiv family V n).symm a).1
        ((tupleEquiv family V n).symm a).2 := by
  exact (ConcreteCategory.congr_hom (Sigma.ι_desc (degreeInvComponent A family V n) a.1)
    (ModuleCat.freeMk a.2)).trans (ModuleCat.freeDesc_apply _ _)

/-- The degreewise decomposition, with both maps specified on generators. -/
def degreeIso (V : C) (n : ℕ) : X A family V n ≅ totalX A family V n where
  hom := degreeHom A family V n
  inv := degreeInv A family V n
  hom_inv_id := by
    apply hom_ext A family V n
    intro i f
    change degreeInv A family V n (degreeHom A family V n (generator A family V n i f)) = _
    rw [degreeHom_generator, degreeInv_totalGenerator, Equiv.symm_apply_apply]
    rfl
  inv_hom_id := by
    apply Sigma.hom_ext
    intro φ
    apply ModuleCat.free_hom_ext
    intro r
    change degreeHom A family V n (degreeInv A family V n (totalGenerator A family V n ⟨φ, r⟩)) = _
    rw [degreeInv_totalGenerator, degreeHom_generator]
    change totalGenerator A family V n
      ((tupleEquiv family V n) ((tupleEquiv family V n).symm ⟨φ, r⟩)) = _
    rw [Equiv.apply_symm_apply]
    rfl

/-- The original-site map induced by reindexing the selected intersections. -/
abbrev mapPower (V : C) {p q : ℕ} (g : Fin (p + 1) → Fin (q + 1)) :
    X A family V q ⟶ X A family V p :=
  (((FormalCoproduct.eval C (Cᵒᵖ ⥤ ModuleCat.{max u v} A)).obj
    (freeRepresentable A)).map
      ((FormalCoproduct.forgetOver U).map (familyMapPower family g))).app (op V)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Reindexing an original generator composes its arrow with the canonical product map. -/
theorem mapPower_generator (V : C) {p q : ℕ} (g : Fin (p + 1) → Fin (q + 1))
    (i : CategoryTheory.Cech.FreeAbelian.index family q) (f : ULift.{u} (V ⟶ CategoryTheory.Cech.FreeAbelian.intersection family q i)) :
    mapPower A family V g (generator A family V q i f) =
      generator A family V p (i ∘ g)
        (ULift.up (f.down ≫ ((familyMapPower family g).φ i).left)) := by
  have h : inclusion A family V q i ≫ mapPower A family V g =
      ((freeRepresentable A).map ((familyMapPower family g).φ i).left).app (op V) ≫
        inclusion A family V p (i ∘ g) := by
    change ((Sigma.ι (summand A family q) i) ≫ Sigma.desc _).app (op V) = _
    rw [Sigma.ι_desc]
    rfl
  have h' := ConcreteCategory.congr_hom h (ModuleCat.freeMk f)
  change _ = inclusion A family V p (i ∘ g)
    ((ModuleCat.free A).map
      (↾fun k : ULift.{u} (V ⟶ CategoryTheory.Cech.FreeAbelian.intersection family q i) ↦
        ULift.up (k.down ≫ ((familyMapPower family g).φ i).left)) (ModuleCat.freeMk f)) at h'
  rw [ModuleCat.free_map_apply] at h'
  exact h'

/-- Reindex the tuple in each fibre while retaining the actual morphism `V ⟶ U`. -/
def totalMapPower (V : C) {p q : ℕ} (g : Fin (p + 1) → Fin (q + 1)) :
    totalX A family V q ⟶ totalX A family V p :=
  Sigma.desc (fun φ ↦ (ModuleCat.free A).map (↾fun r ↦ r ∘ g) ≫
    Sigma.ι (fiberX A family V p) φ)

omit [HasIteratedFiberProducts family] in
/-- Reindexing on the fibre coproduct acts by precomposition on each generating tuple. -/
@[simp] theorem totalMapPower_generator (V : C) {p q : ℕ}
    (g : Fin (p + 1) → Fin (q + 1))
    (a : Σ φ : V ⟶ U, Fin (q + 1) → Lift family V φ) :
    totalMapPower A family V g (totalGenerator A family V q a) =
      totalGenerator A family V p ⟨a.1, a.2 ∘ g⟩ := by
  change ((Sigma.ι (fiberX A family V q) a.1) ≫ Sigma.desc _) (ModuleCat.freeMk a.2) = _
  rw [Sigma.ι_desc]
  change Sigma.ι (fiberX A family V p) a.1
    ((ModuleCat.free A).map (↾fun r : Fin (q + 1) → Lift family V a.1 ↦ r ∘ g)
      (ModuleCat.freeMk a.2)) = _
  rw [ModuleCat.free_map_apply]
  rfl

/-- The explicit degreewise decomposition intertwines every reindexing map. -/
theorem degreeHom_mapPower (V : C) {p q : ℕ} (g : Fin (p + 1) → Fin (q + 1)) :
    degreeHom A family V q ≫ totalMapPower A family V g =
      mapPower A family V g ≫ degreeHom A family V p := by
  apply hom_ext A family V q
  intro i f
  change totalMapPower A family V g (degreeHom A family V q (generator A family V q i f)) =
    degreeHom A family V p (mapPower A family V g (generator A family V q i f))
  rw [degreeHom_generator, totalMapPower_generator, mapPower_generator, degreeHom_generator]
  exact congrArg (totalGenerator A family V p)
    (tupleEquiv_reindex family V g ⟨i, f⟩).symm

omit [HasIteratedFiberProducts family] in
/-- The coproduct simplicial map is the explicit fibrewise reindexing map. -/
theorem totalSimplicial_map (V : C) {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b) :
    (totalSimplicial A family V).map f = totalMapPower A family V f.unop.toOrderHom := by
  apply Sigma.hom_ext
  intro φ
  change colimit.ι ((diagram A family V).obj a) (Discrete.mk φ) ≫
    colim.map ((diagram A family V).map f) = Sigma.ι (fiberX A family V a.unop.len) φ ≫ Sigma.desc _
  rw [colimit.ι_map, Sigma.ι_desc]
  rfl

/-- The generator decomposition and its explicit inverse form a simplicial isomorphism. -/
def simplicialIso (V : C) : originalSimplicial A family V ≅ totalSimplicial A family V :=
  NatIso.ofComponents (fun n ↦ degreeIso A family V n.unop.len) (by
    intro a b f
    symm
    change degreeHom A family V a.unop.len ≫ (totalSimplicial A family V).map f =
      mapPower A family V f.unop.toOrderHom ≫ degreeHom A family V b.unop.len
    rw [totalSimplicial_map A family V f]
    exact degreeHom_mapPower A family V f.unop.toOrderHom)

/-- The coproduct of the free tuple chain complexes of the actual fibres. -/
abbrev totalComplex (V : C) :=
  (alternatingFaceMapComplex (ModuleCat.{max u v} A)).obj (totalSimplicial A family V)

/-- The decomposition as a chain isomorphism, induced by the explicit simplicial isomorphism. -/
abbrev chainIso (V : C) :=
  (alternatingFaceMapComplex (ModuleCat.{max u v} A)).mapIso (simplicialIso A family V)

omit [HasIteratedFiberProducts family] in
/-- Each fibre contracts or is zero; exact coproducts preserve its positive exactness. -/
theorem totalComplex_exactAt_succ (V : C) (n : ℕ) :
    (totalComplex A family V).ExactAt (n + 1) := by
  letI : AB4OfSize.{v} (ModuleCat.{max u v} A) := AB4OfSize_shrink.{v, max u v} _
  let hE : JointlyReflectIsomorphisms (fun φ : Discrete (V ⟶ U) ↦
      (evaluation (Discrete (V ⟶ U)) (ModuleCat.{max u v} A)).obj φ) :=
    { isIso η hη := by
        letI : ∀ φ, IsIso (η.app φ) := hη
        exact NatIso.isIso_of_isIso_app η }
  have hd : ((alternatingFaceMapComplex _).obj (diagram A family V)).ExactAt (n + 1) := by
    apply (hE.exactAt_iff _ _).2
    intro φ
    change ((alternatingFaceMapComplex _ ⋙
      ((evaluation _ _).obj φ).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (diagram A family V)).ExactAt (n + 1)
    rw [map_alternatingFaceMapComplex]
    exact tupleComplex_exactAt_succ.{v, u} A (Lift family V φ.as) n
  have h := hd.map (colim (J := Discrete (V ⟶ U)) (C := ModuleCat.{max u v} A))
  change ((alternatingFaceMapComplex _ ⋙
    (colim (J := Discrete (V ⟶ U)) (C := ModuleCat.{max u v} A)).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (diagram A family V)).ExactAt (n + 1) at h
  rw [map_alternatingFaceMapComplex] at h
  exact h

/-- Transfer positive exactness through the explicit chain decomposition. -/
theorem original_exactAt_succ (V : C) (n : ℕ) :
    ((alternatingFaceMapComplex _).obj (originalSimplicial A family V)).ExactAt (n + 1) :=
  (totalComplex_exactAt_succ A family V n).of_iso (chainIso A family V).symm


/-- The free module covering complex before sheafification. -/
abbrev presheafComplex : ChainComplex (Cᵒᵖ ⥤ ModuleCat.{max u v} A) ℕ :=
  (alternatingFaceMapComplex _).obj
    (familyCech family ⋙ FormalCoproduct.forgetOver U ⋙
      (FormalCoproduct.eval C (Cᵒᵖ ⥤ ModuleCat.{max u v} A)).obj (freeRepresentable A))

/-- Evaluation commutes with the alternating boundary. -/
theorem evaluated_eq (V : C) :
    (((evaluation Cᵒᵖ (ModuleCat.{max u v} A)).obj (op V)).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (presheafComplex A family) =
        (alternatingFaceMapComplex _).obj (originalSimplicial A family V) := by
  change ((alternatingFaceMapComplex _ ⋙
    ((evaluation Cᵒᵖ (ModuleCat.{max u v} A)).obj (op V)).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj _) = _
  rw [map_alternatingFaceMapComplex]
  rfl

/-- The generator decomposition proves exactness of the actual module presheaf complex. -/
theorem presheafComplex_exactAt_succ (n : ℕ) :
    (presheafComplex A family).ExactAt (n + 1) := by
  let hE : JointlyReflectIsomorphisms (fun V : Cᵒᵖ ↦
      (evaluation Cᵒᵖ (ModuleCat.{max u v} A)).obj V) :=
    { isIso η hη := by
        letI : ∀ V, IsIso (η.app V) := hη
        exact NatIso.isIso_of_isIso_app η }
  apply (hE.exactAt_iff _ _).2
  intro V
  change ((((evaluation Cᵒᵖ (ModuleCat.{max u v} A)).obj V).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj (presheafComplex A family)).ExactAt (n + 1)
  rw [evaluated_eq]
  exact original_exactAt_succ A family V.unop n

end FiberDecomposition

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Sheafification commutes with the explicit coproduct of free representables. -/
def formalSheafificationIso :
    (FormalCoproduct.eval.{w} C (Sheaf J (ModuleCat.{max u v} A))).obj (freeSheaf (J := J) A) ≅
      (FormalCoproduct.eval C (Cᵒᵖ ⥤ ModuleCat.{max u v} A)).obj (freeRepresentable A) ⋙
        presheafToSheaf J (ModuleCat A) :=
  NatIso.ofComponents
    (fun X ↦ (PreservesCoproduct.iso (presheafToSheaf J (ModuleCat A))
      (fun i : X.I ↦ (freeRepresentable A).obj (X.obj i))).symm)
    (by
      intro X Y f
      apply Sigma.hom_ext
      intro i
      simp only [FormalCoproduct.eval_obj_map, Iso.symm_hom, PreservesCoproduct.inv_hom,
        freeSheaf, Functor.comp_obj, Functor.comp_map, Category.assoc,
        Sigma.ι_desc_assoc, ι_comp_sigmaComparison, ι_comp_sigmaComparison_assoc,
        ← Functor.map_comp, Sigma.ι_desc]
      rw [Functor.map_comp]
      congr 1
      exact ι_comp_sigmaComparison (presheafToSheaf J (ModuleCat A))
        (fun j : Y.I ↦ (freeRepresentable A).obj (Y.obj j)) (f.f i))

/-- The mapped presheaf complex is the actual module-sheaf covering complex. -/
def sheafifiedCoverIso :
    ((presheafToSheaf J (ModuleCat.{max u v} A)).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj
        (FiberDecomposition.presheafComplex A family) ≅
      coverComplex (J := J) A family := by
  change ((alternatingFaceMapComplex _ ⋙
    (presheafToSheaf J (ModuleCat.{max u v} A)).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj _) ≅ _
  rw [map_alternatingFaceMapComplex]
  exact (alternatingFaceMapComplex _).mapIso
    (Functor.isoWhiskerLeft (familyCech family ⋙ FormalCoproduct.forgetOver U)
      (formalSheafificationIso (J := J) A)).symm

/-- Positive exactness when the index universe fits in the coefficient universe, without a covering
condition or a flatness assumption on the coefficient ring. -/
theorem coverComplex_exactAt_pos_of_univLE (p : ℕ) (hp : 0 < p) :
    (coverComplex (J := J) A family).ExactAt p := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  have h : (((presheafToSheaf J (ModuleCat.{max u v} A)).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj
        (FiberDecomposition.presheafComplex A family)).ExactAt (n + 1) :=
    (FiberDecomposition.presheafComplex_exactAt_succ A family n).map
      (presheafToSheaf J (ModuleCat A))
  exact h.of_iso (sheafifiedCoverIso (J := J) A family)

end FiberExactness

/-- The free module covering chain is exact in positive degrees over any ring.
The zero coefficient category is immediate; otherwise its existing coproducts provide the
size bound used for the explicit presheaf decomposition and sheafification. -/
theorem coverComplex_exactAt_pos (p : ℕ) (hp : 0 < p) :
    (coverComplex (J := J) A family).ExactAt p := by
  classical
  by_cases h : ∀ X : Sheaf J (ModuleCat.{max u v} A), IsZero X
  · exact HomologicalComplex.ExactAt.of_isZero (h _)
  · obtain ⟨X, hX⟩ := not_forall.mp h
    letI : UnivLE.{w, max u v} := indexUniverseLE_of_nonzero A X hX
    exact coverComplex_exactAt_pos_of_univLE A family p hp

/-- Applying module-sheaf Hom degreewise to the simplicial covering object. -/
abbrev homCosimplicial (ℱ : Sheaf J (ModuleCat.{max u v} A)) :
    CosimplicialObject AddCommGrpCat.{max u v} :=
  (familyCech family ⋙ FormalCoproduct.forgetOver U ⋙
    (FormalCoproduct.eval.{w} C (Sheaf J (ModuleCat A))).obj
      (freeSheaf (J := J) A)).rightOp ⋙ preadditiveYoneda.obj ℱ

/-- The Hom/sections calculation is an isomorphism of cosimplicial objects,
so in particular respects every face map. -/
def homCosimplicialIso [HasProducts.{w} AddCommGrpCat.{max u v}]
    (ℱ : Sheaf J (ModuleCat.{max u v} A)) :
    homCosimplicial A family ℱ ≅
      (FormalCoproduct.cosimplicialObjectFunctor (familyCech family)).obj
        ((restrictPresheafToOver U).obj (ℱ.obj ⋙ forget₂ (ModuleCat A) AddCommGrpCat)) :=
  NatIso.ofComponents
    (fun n ↦ formalHomSectionsIso A ℱ
      ((FormalCoproduct.forgetOver U).obj ((familyCech family).obj (op n))))
    (fun f ↦ formalHomSectionsIso_naturality A ℱ
      ((FormalCoproduct.forgetOver U).map ((familyCech family).map f.op)))

/-- The additive Hom complex formed inside the category of module sheaves. -/
abbrev homCochain (ℱ : Sheaf J (ModuleCat.{max u v} A)) :
    CochainComplex AddCommGrpCat.{max u v} ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).obj (homCosimplicial A family ℱ)

/-- The actual Hom complex is the underlying additive Čech complex. Both directions
are assembled from the explicit coproduct/sections equivalences. -/
def homCochainIso [HasProducts.{w} AddCommGrpCat.{max u v}]
    (ℱ : Sheaf J (ModuleCat.{max u v} A)) :
    homCochain A family ℱ ≅
      (FixedTarget.cochainFunctor family).obj (ℱ.obj ⋙ forget₂ (ModuleCat A) AddCommGrpCat) :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).mapIso (homCosimplicialIso A family ℱ)

set_option maxHeartbeats 800000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The Hom differential is precomposition by the actual module covering boundary. -/
theorem homCochain_d (ℱ : Sheaf J (ModuleCat.{max u v} A)) (n : ℕ) :
    (homCochain A family ℱ).d n (n + 1) =
      (preadditiveYoneda.obj ℱ).map ((coverComplex (J := J) A family).d (n + 1) n).op := by
  let E := familyCech family ⋙ FormalCoproduct.forgetOver U ⋙
    (FormalCoproduct.eval.{w} C (Sheaf J (ModuleCat A))).obj (freeSheaf (J := J) A)
  calc
    _ = AlgebraicTopology.AlternatingCofaceMapComplex.objD
        (homCosimplicial A family ℱ) n :=
      CochainComplex.of_d
        (fun k ↦ (homCosimplicial A family ℱ).obj (SimplexCategory.mk k))
        (AlgebraicTopology.AlternatingCofaceMapComplex.objD (homCosimplicial A family ℱ)) n
    _ = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (preadditiveYoneda.obj ℱ).map (SimplicialObject.δ E i).op := rfl
    _ = (preadditiveYoneda.obj ℱ).map
        (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • SimplicialObject.δ E i).op := by
      simp only [op_sum, op_zsmul, Functor.map_sum, Functor.map_zsmul]
    _ = _ := congrArg (fun d : E.obj (op (SimplexCategory.mk (n + 1))) ⟶
      E.obj (op (SimplexCategory.mk n)) ↦ (preadditiveYoneda.obj ℱ).map d.op)
      (AlgebraicTopology.alternatingFaceMapComplex_obj_d E n).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- An exact place in the covering chain stays exact after Hom into an actual
injective module sheaf. This uses injectivity before forgetting scalars. -/
theorem homCochain_exactAt_of_injective
    (ℐ : Sheaf J (ModuleCat.{max u v} A)) [Injective ℐ] (p : ℕ) (hp : 0 < p)
    (hcomplex : (coverComplex (J := J) A family).ExactAt p) :
    (homCochain A family ℐ).ExactAt p := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  let H := preadditiveYoneda.obj ℐ
  letI : H.PreservesHomology := by
    change (preadditiveYonedaObj ℐ ⋙ forget₂ _ AddCommGrpCat).PreservesHomology
    infer_instance
  have he := ((HomologicalComplex.exactAt_iff'
    (coverComplex (J := J) A family).op n (n + 1) (n + 2)
      (by apply ComplexShape.prev_eq'; rfl) (by apply ComplexShape.next_eq'; rfl)).mp
      hcomplex.op).map H
  apply (HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2)
      (by apply ComplexShape.prev_eq'; rfl) (by apply ComplexShape.next_eq'; rfl)).mpr
  apply ShortComplex.exact_of_iso _ he
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · change (homCochain A family ℐ).d n (n + 1) = H.map _
    exact homCochain_d A family ℐ n
  · change (homCochain A family ℐ).d (n + 1) (n + 2) = H.map _
    exact homCochain_d A family ℐ (n + 1)

/-- Exactness of the free module covering chain gives Čech vanishing after applying module-Hom
into an injective module sheaf.  This is the Hom/sections calculation using
`freeSheafHomEquiv`, not injectivity of the underlying additive presheaf. -/
theorem underlying_cechCohomology_isZero_of_exact_coverComplex
    [HasProducts.{w} AddCommGrpCat.{max u v}]
    (ℐ : Sheaf J (ModuleCat.{max u v} A)) [Injective ℐ] (p : ℕ) (hp : 0 < p)
    (hcomplex : (coverComplex (J := J) A family).ExactAt p) :
    IsZero (FixedTarget.cohomology family
      (ℐ.obj ⋙ forget₂ (ModuleCat A) AddCommGrpCat) p) := by
  exact ((homCochain_exactAt_of_injective A family ℐ p hp hcomplex).of_iso
    (homCochainIso A family ℐ)).isZero_homology

/-- Positive Čech cohomology of an injective module sheaf vanishes for any fixed-target family.
Injectivity is used in module sheaves, before passing to the underlying additive complex. -/
theorem underlying_cechCohomology_isZero_of_injective_pos
    [HasProducts.{w} AddCommGrpCat.{max u v}]
    (ℐ : Sheaf J (ModuleCat.{max u v} A)) [Injective ℐ] (p : ℕ) (hp : 0 < p) :
    IsZero (FixedTarget.cohomology family
      (ℐ.obj ⋙ forget₂ (ModuleCat A) AddCommGrpCat) p) :=
  underlying_cechCohomology_isZero_of_exact_coverComplex A family ℐ p hp
    (coverComplex_exactAt_pos A family p hp)

end CategoryTheory.Cech.ModuleCoefficients

end
