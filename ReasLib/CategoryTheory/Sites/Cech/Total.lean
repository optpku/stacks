module

public import ReasLib.CategoryTheory.Sites.Cech.Additive
public import ReasLib.CategoryTheory.Sites.Cech.FreeAbelian
public import ReasLib.CategoryTheory.Sites.Cech.Refinement
public import Mathlib.Algebra.Homology.Single
public import ReasLib.Algebra.Homology.ComplexShapeSigns.Nat
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Tactic.CrossRefAttribute

/-!
# Total complexes of Cech complexes

@stack 07MB

This leaf owns the coefficient-independent row, double-complex, and total-complex composites
used by Cech comparison maps.  Product or Alexander--Whitney structure is deliberately kept in
separate leaves: these functors only package the canonical total-complex construction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ComplexShape HomologicalComplex HomologicalComplex₂

noncomputable section

universe w vA uA v u

namespace CategoryTheory.Cech.Total

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
variable {A : Type uA} [Category.{vA} A] [Preadditive A] [HasProducts A]
variable [HasZeroObject A] [HasCoproducts A]
variable {ι : Type w}

/-- The integer-indexed row Cech functor obtained by extending the ordinary Cech complex by zero.
-/
@[stacks 07MB "row Cech infrastructure for total cup-product constructions"]
abbrev rowCechFunctor (U : ι → C) :
    (Cᵒᵖ ⥤ A) ⥤ CochainComplex A ℤ :=
  cechComplexFunctor U ⋙ ComplexShape.embeddingUpNat.extendFunctor A

/-- The rowwise Cech double-complex functor on integer-indexed presheaf complexes. -/
@[stacks 07MB "double Cech infrastructure for total cup-product constructions"]
abbrev doubleCechFunctor (U : ι → C) :
    CochainComplex (Cᵒᵖ ⥤ A) ℤ ⥤ HomologicalComplex₂ A (up ℤ) (up ℤ) :=
  (rowCechFunctor (A := A) U).mapHomologicalComplex (up ℤ)

/-- The total Cech complex functor obtained from the canonical double-complex totalization.
-/
@[stacks 07MB "total Cech-complex infrastructure"]
abbrev totalCechFunctor (U : ι → C) :
    CochainComplex (Cᵒᵖ ⥤ A) ℤ ⥤ CochainComplex A ℤ :=
  doubleCechFunctor (A := A) U ⋙
    (HomologicalComplex₂.totalFunctor A (up ℤ) (up ℤ) (up ℤ) :
      HomologicalComplex₂ A (up ℤ) (up ℤ) ⥤ HomologicalComplex A (up ℤ))

end CategoryTheory.Cech.Total

end

noncomputable section

universe w vA uA v u

namespace CategoryTheory.Cech.Total.Augmentation

open Opposite

variable {C : Type u} [Category.{v} C] {U : C}
variable {A : Type uA} [Category.{vA} A] [Preadditive A] [HasProducts A]
variable {ι : Type w}

/-- The Čech coefficient functor needs only products of tuples in the selected family. -/
abbrev cochain (family : ι → Over U) [HasIteratedFiberProducts family] :
    (Cᵒᵖ ⥤ A) ⥤ CochainComplex A ℕ :=
  restrictPresheafToOver U ⋙ FormalCoproduct.cochainComplexFunctor (familyCech family)

/-- Additivity follows componentwise from the product projections. -/
instance cochain_additive (family : ι → Over U) [HasIteratedFiberProducts family] :
    (cochain (A := A) family).Additive where
  map_add := by
    intro F G f g
    ext n : 1
    apply Pi.hom_ext
    intro i
    let P := fun i : (familyPower family n).I ↦ G.obj (op ((familyPower family n).obj i).left)
    change Limits.Pi.map (fun i : (familyPower family n).I ↦
      (f + g).app (op ((familyPower family n).obj i).left)) ≫ Pi.π P i =
        (Limits.Pi.map (fun i : (familyPower family n).I ↦
          f.app (op ((familyPower family n).obj i).left)) +
        Limits.Pi.map (fun i : (familyPower family n).I ↦
          g.app (op ((familyPower family n).obj i).left))) ≫ Pi.π P i
    rw [Limits.Pi.map_π, Preadditive.add_comp, Limits.Pi.map_π, Limits.Pi.map_π]
    exact Preadditive.comp_add _ _ _
      (Pi.π (fun j : (familyPower family n).I ↦
        F.obj (op ((familyPower family n).obj j).left)) i)
      (f.app (op ((familyPower family n).obj i).left))
      (g.app (op ((familyPower family n).obj i).left))

/-- Restriction from `U` to every actual fibre product in the Čech nerve.
In degree zero these are the restrictions defining the Čech augmentation. -/
def restriction (family : ι → Over U) [HasIteratedFiberProducts family] (F : Cᵒᵖ ⥤ A) (p : ℕ) :
    F.obj (op U) ⟶ ((cochain family).obj F).X p :=
  Pi.lift (fun i : (familyPower family p).I ↦
    F.map (((familyCech family).obj
      (op (SimplexCategory.mk p))).obj i).hom.op)

/-- Projection recovers restriction along the actual structure map of the intersection. -/
@[reassoc (attr := simp)]
theorem restriction_π (family : ι → Over U) [HasIteratedFiberProducts family] (F : Cᵒᵖ ⥤ A) (p : ℕ)
    (i : (familyPower family p).I) :
    restriction family F p ≫
      Pi.π (fun i : (familyPower family p).I ↦
        F.obj (op (((familyPower family p).obj i).left))) i =
      F.map (((familyCech family).obj
        (op (SimplexCategory.mk p))).obj i).hom.op :=
  Pi.lift_π _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction is natural in the coefficient presheaf. -/
@[reassoc]
theorem restriction_naturality (family : ι → Over U) [HasIteratedFiberProducts family] {F G : Cᵒᵖ ⥤ A}
    (f : F ⟶ G) (p : ℕ) :
    f.app (op U) ≫ restriction family G p =
      restriction family F p ≫ ((cochain family).map f).f p := by
  apply Pi.hom_ext
  intro i
  change (f.app (op U) ≫ restriction family G p) ≫ Pi.π _ i =
    (restriction family F p ≫ Limits.Pi.map
      (f := fun i : (familyPower family p).I ↦
        F.obj (op (((familyPower family p).obj i).left)))
      (g := fun i : (familyPower family p).I ↦
        G.obj (op (((familyPower family p).obj i).left)))
      (fun i ↦ f.app
        (op (((familyPower family p).obj i).left)))) ≫ Pi.π _ i
  rw [Category.assoc, Category.assoc, Limits.Pi.map_π]
  dsimp only [restriction]
  rw [Pi.lift_π, ← Category.assoc]
  erw [Pi.lift_π]
  exact (f.naturality _).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction commutes with every simplex map of the Čech nerve. -/
theorem restriction_simplex (family : ι → Over U) [HasIteratedFiberProducts family] (F : Cᵒᵖ ⥤ A)
    {p q : ℕ} (f : SimplexCategory.mk p ⟶ SimplexCategory.mk q) :
    restriction family F p ≫
      ((FormalCoproduct.cosimplicialObjectFunctor
        (familyCech family)).obj
          ((restrictPresheafToOver U).obj F)).map f = restriction family F q := by
  let t := (familyCech family).map f.op
  apply Pi.hom_ext
  intro i
  change (restriction family F p ≫ Pi.lift
    (fun i ↦ Pi.π _ (t.f i) ≫ F.map (t.φ i).left.op)) ≫ Pi.π _ i =
    restriction family F q ≫ Pi.π _ i
  rw [Category.assoc, Pi.lift_π]
  dsimp only [restriction]
  rw [← Category.assoc, Pi.lift_π, ← F.map_comp, Pi.lift_π]
  exact congrArg (fun k ↦ F.map k.op) (Over.w (t.φ i))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The restriction family is a Čech zero cocycle. -/
theorem restriction_d (family : ι → Over U) [HasIteratedFiberProducts family] (F : Cᵒᵖ ⥤ A) :
    restriction family F 0 ≫ ((cochain family).obj F).d 0 1 = 0 := by
  let X := (FormalCoproduct.cosimplicialObjectFunctor
    (familyCech family)).obj ((restrictPresheafToOver U).obj F)
  have h0 : restriction family F 0 ≫ X.δ (0 : Fin 2) = restriction family F 1 :=
    restriction_simplex family F (SimplexCategory.δ 0)
  have h1 : restriction family F 0 ≫ X.δ (1 : Fin 2) = restriction family F 1 :=
    restriction_simplex family F (SimplexCategory.δ 1)
  change restriction family F 0 ≫ CochainComplex.of.d
    (fun n : ℕ ↦ X.obj (SimplexCategory.mk n))
    (AlgebraicTopology.AlternatingCofaceMapComplex.objD X) 0 1 = 0
  erw [CochainComplex.of_d]
  change restriction family F 0 ≫ (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • X.δ i) = 0
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_smul, neg_one_smul, Preadditive.comp_add, Preadditive.comp_neg, h0, h1,
    add_neg_cancel]

section

variable [HasZeroObject A]

/-- The actual Čech augmentation, as a map from the single complex of sections. -/
def augmentation (family : ι → Over U) [HasIteratedFiberProducts family] (F : Cᵒᵖ ⥤ A) :
    (CochainComplex.single₀ A).obj (F.obj (op U)) ⟶
      (cochain family).obj F :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨restriction family F 0, restriction_d family F⟩

/-- The augmentation has precisely the restriction map in degree zero. -/
@[simp]
theorem augmentation_f_zero (family : ι → Over U) [HasIteratedFiberProducts family] (F : Cᵒᵖ ⥤ A) :
    (augmentation family F).f 0 = restriction family F 0 := by
  apply CochainComplex.fromSingle₀Equiv_symm_apply_f_zero

end

/-- The resolution direction is the outer index, and the Čech direction is the inner index. -/
abbrev double (family : ι → Over U) [HasIteratedFiberProducts family] (K : CochainComplex (Cᵒᵖ ⥤ A) ℕ) :
    HomologicalComplex₂ A (up ℕ) (up ℕ) :=
  ((cochain family).mapHomologicalComplex (up ℕ)).obj K

variable [HasCoproducts A]

/-- The first-quadrant Čech total complex. -/
abbrev total (family : ι → Over U) [HasIteratedFiberProducts family] (K : CochainComplex (Cᵒᵖ ⥤ A) ℕ) :
    CochainComplex A ℕ :=
  (double family K).total (up ℕ)

/-- The sections complex of a presheaf complex. -/
abbrev sections (K : CochainComplex (Cᵒᵖ ⥤ A) ℕ) : CochainComplex A ℕ :=
  (((evaluation Cᵒᵖ A).obj (op U)).mapHomologicalComplex (up ℕ)).obj K

/-- The components of Stacks' `α`, given by restrictions followed by total inclusions. -/
def alphaComponent (family : ι → Over U) [HasIteratedFiberProducts family] (K : CochainComplex (Cᵒᵖ ⥤ A) ℕ) (n : ℕ) :
    (sections (U := U) K).X n ⟶ (total family K).X n :=
  restriction family (K.X n) 0 ≫ (double family K).ιTotal (up ℕ) n 0 n (Nat.add_zero n)

set_option backward.isDefEq.respectTransparency false in
/-- The augmented sections maps commute with the total differential. -/
theorem alphaComponent_comm (family : ι → Over U) [HasIteratedFiberProducts family]
    (K : CochainComplex (Cᵒᵖ ⥤ A) ℕ) (i j : ℕ) (hij : (up ℕ).Rel i j) :
    alphaComponent family K i ≫ (total family K).d i j =
      (sections (U := U) K).d i j ≫ alphaComponent family K j := by
  let D := double family K
  let T := cochain (A := A) family
  dsimp [alphaComponent, total]
  simp only [total_d, Preadditive.comp_add, Category.assoc, ι_D₁, ι_D₂]
  rw [D.d₁_eq (up ℕ) hij 0 j (Nat.add_zero j),
    D.d₂_eq' (up ℕ) i (show (up ℕ).Rel 0 1 from rfl) j]
  simp only [show ComplexShape.ε₁ (up ℕ) (up ℕ) (up ℕ) (i, 0) = 1 from rfl,
    one_smul]
  change restriction family (K.X i) 0 ≫ ((T.map (K.d i j)).f 0 ≫ _) +
    restriction family (K.X i) 0 ≫
      ((up ℕ).ε i • ((T.obj (K.X i)).d 0 1 ≫ _)) = _
  have hz : restriction family (K.X i) 0 ≫ (T.obj (K.X i)).d 0 1 = 0 :=
    restriction_d family (K.X i)
  simp only [CategoryTheory.Linear.comp_units_smul, ← Category.assoc, hz,
    zero_comp, smul_zero, add_zero]
  exact congrArg (fun k ↦ k ≫ D.ιTotal (up ℕ) j 0 j (Nat.add_zero j))
    (restriction_naturality family (K.d i j) 0).symm

/-- Stacks' `α`: the actual augmented sections map, with no comparison input. -/
def alpha (family : ι → Over U) [HasIteratedFiberProducts family] (K : CochainComplex (Cᵒᵖ ⥤ A) ℕ) :
    sections (U := U) K ⟶ total family K where
  f := alphaComponent family K
  comm' := alphaComponent_comm family K

/-- The components of Stacks' `β`, induced by a resolution augmentation in degree zero. -/
def betaComponent (family : ι → Over U) [HasIteratedFiberProducts family] (K : CochainComplex (Cᵒᵖ ⥤ A) ℕ)
    {F : Cᵒᵖ ⥤ A} (g : F ⟶ K.X 0) (n : ℕ) :
    ((cochain family).obj F).X n ⟶ (total family K).X n :=
  ((cochain family).map g).f n ≫
    (double family K).ιTotal (up ℕ) 0 n n (Nat.zero_add n)

set_option backward.isDefEq.respectTransparency false in
/-- A resolution augmentation lands in cycles in the resolution direction. -/
theorem betaComponent_comm (family : ι → Over U) [HasIteratedFiberProducts family]
    (K : CochainComplex (Cᵒᵖ ⥤ A) ℕ) {F : Cᵒᵖ ⥤ A} (g : F ⟶ K.X 0)
    (hg : g ≫ K.d 0 1 = 0) (i j : ℕ) (hij : (up ℕ).Rel i j) :
    betaComponent family K g i ≫ (total family K).d i j =
      ((cochain family).obj F).d i j ≫
        betaComponent family K g j := by
  let D := double family K
  let T := cochain (A := A) family
  have hz : (T.map g).f i ≫ (T.map (K.d 0 1)).f i = 0 := by
    rw [← HomologicalComplex.comp_f, ← Functor.map_comp, hg,
      Functor.map_zero, HomologicalComplex.zero_f]
  dsimp [betaComponent, total]
  simp only [total_d, Preadditive.comp_add, Category.assoc, ι_D₁, ι_D₂]
  rw [D.d₁_eq' (up ℕ) (show (up ℕ).Rel 0 1 from rfl) i j,
    D.d₂_eq (up ℕ) 0 hij j (Nat.zero_add j)]
  simp only [show ComplexShape.ε₁ (up ℕ) (up ℕ) (up ℕ) (0, i) = 1 from rfl,
    show ComplexShape.ε₂ (up ℕ) (up ℕ) (up ℕ) (0, i) = 1 from rfl, one_smul]
  change (T.map g).f i ≫ ((T.map (K.d 0 1)).f i ≫ _) +
    (T.map g).f i ≫ ((T.obj (K.X 0)).d i j ≫ _) = _
  rw [← Category.assoc, hz, zero_comp, zero_add, ← Category.assoc,
    (T.map g).comm i j, Category.assoc]
  rfl

/-- Stacks' `β`, with its actual degreewise formula. -/
def beta (family : ι → Over U) [HasIteratedFiberProducts family] (K : CochainComplex (Cᵒᵖ ⥤ A) ℕ)
    {F : Cᵒᵖ ⥤ A} (g : F ⟶ K.X 0) (hg : g ≫ K.d 0 1 = 0) :
    (cochain family).obj F ⟶ total family K where
  f := betaComponent family K g
  comm' := betaComponent_comm family K g hg

/-- The `α` formula is visible without unfolding a morphism constructor. -/
@[simp]
theorem alpha_f (family : ι → Over U) [HasIteratedFiberProducts family] (K : CochainComplex (Cᵒᵖ ⥤ A) ℕ) (n : ℕ) :
    (alpha family K).f n = restriction family (K.X n) 0 ≫
      (double family K).ιTotal (up ℕ) n 0 n (Nat.add_zero n) := rfl

/-- The `β` formula is visible without unfolding a morphism constructor. -/
@[simp]
theorem beta_f (family : ι → Over U) [HasIteratedFiberProducts family] (K : CochainComplex (Cᵒᵖ ⥤ A) ℕ)
    {F : Cᵒᵖ ⥤ A} (g : F ⟶ K.X 0) (hg : g ≫ K.d 0 1 = 0) (n : ℕ) :
    (beta family K g hg).f n = ((cochain family).map g).f n ≫
      (double family K).ιTotal (up ℕ) 0 n n (Nat.zero_add n) := rfl

/-- The total map induced by an actual morphism of presheaf complexes. -/
def map (family : ι → Over U) [HasIteratedFiberProducts family] {K L : CochainComplex (Cᵒᵖ ⥤ A) ℕ} (f : K ⟶ L) :
    total family K ⟶ total family L :=
  HomologicalComplex₂.total.map
    (((cochain family).mapHomologicalComplex (up ℕ)).map f) (up ℕ)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The augmented sections map is natural in the presheaf complex. -/
@[reassoc]
theorem alpha_naturality (family : ι → Over U) [HasIteratedFiberProducts family]
    {K L : CochainComplex (Cᵒᵖ ⥤ A) ℕ} (f : K ⟶ L) :
    (((evaluation Cᵒᵖ A).obj (op U)).mapHomologicalComplex (up ℕ)).map f ≫
        alpha family L = alpha family K ≫ map family f := by
  ext n
  change (f.f n).app (op U) ≫
      (restriction family (L.X n) 0 ≫ (double family L).ιTotal (up ℕ) n 0 n _) =
    (restriction family (K.X n) 0 ≫ (double family K).ιTotal (up ℕ) n 0 n _) ≫ _
  dsimp only [map]
  erw [Category.assoc, HomologicalComplex₂.ιTotal_map]
  change (f.f n).app (op U) ≫ restriction family (L.X n) 0 ≫
      (double family L).ιTotal (up ℕ) n 0 n _ =
    restriction family (K.X n) 0 ≫
      ((cochain family).map (f.f n)).f 0 ≫
      (double family L).ιTotal (up ℕ) n 0 n _
  rw [← Category.assoc, restriction_naturality, Category.assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The resolution-induced Čech map is natural in an augmented presheaf complex. -/
@[reassoc]
theorem beta_naturality (family : ι → Over U) [HasIteratedFiberProducts family]
    {K L : CochainComplex (Cᵒᵖ ⥤ A) ℕ} (f : K ⟶ L)
    {F G : Cᵒᵖ ⥤ A} (s : F ⟶ G) (g : F ⟶ K.X 0) (h : G ⟶ L.X 0)
    (hg : g ≫ K.d 0 1 = 0) (hh : h ≫ L.d 0 1 = 0)
    (comm : g ≫ f.f 0 = s ≫ h) :
    (cochain family).map s ≫ beta family L h hh =
      beta family K g hg ≫ map family f := by
  ext n
  change ((cochain family).map s).f n ≫
      (((cochain family).map h).f n ≫
        (double family L).ιTotal (up ℕ) 0 n n _) =
    (((cochain family).map g).f n ≫
        (double family K).ιTotal (up ℕ) 0 n n _) ≫ _
  dsimp only [map]
  erw [Category.assoc, HomologicalComplex₂.ιTotal_map, ← Category.assoc,
    ← Category.assoc, ← HomologicalComplex.comp_f, ← Functor.map_comp,
    ← HomologicalComplex.comp_f, ← Functor.map_comp, comm]

section Refinement

variable [HasFiniteProducts (Over U)]

variable {κ : Type w} (family : ι → Over U) (refinement : κ → Over U)
variable (σ : (FormalCoproduct.mk κ refinement : FormalCoproduct (Over U)) ⟶
  (FormalCoproduct.mk ι family : FormalCoproduct (Over U)))

omit [HasCoproducts A] in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting a section and then refining is restriction to the refined intersections. -/
@[reassoc]
theorem restriction_refinement (F : Cᵒᵖ ⥤ A) (p : ℕ) :
    restriction family F p ≫ (cechComplexMapOfRefinement U family refinement σ F).f p =
      restriction refinement F p := by
  let t := (FormalCoproduct.cechFunctor.map σ).app (op (SimplexCategory.mk p))
  apply Pi.hom_ext
  intro i
  change (restriction family F p ≫ Pi.lift
    (fun i ↦ Pi.π _ (t.f i) ≫ F.map (t.φ i).left.op)) ≫ Pi.π _ i =
      restriction refinement F p ≫ Pi.π _ i
  erw [Category.assoc, Pi.lift_π]
  dsimp only [restriction]
  erw [← Category.assoc, Pi.lift_π, ← F.map_comp, Pi.lift_π]
  exact congrArg (fun k ↦ F.map k.op) (Over.w (t.φ i))

/-- Refinement of the actual Čech double complexes, followed by totalization. -/
def refinementMap (K : CochainComplex (Cᵒᵖ ⥤ A) ℕ) :
    total family K ⟶ total refinement K :=
  HomologicalComplex₂.total.map
    ((NatTrans.mapHomologicalComplex
      (cechComplexMapOfRefinementNatTrans (A := A) U family refinement σ) (up ℕ)).app K)
    (up ℕ)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Refinement preserves the augmented sections map. -/
@[reassoc]
theorem alpha_refinement (K : CochainComplex (Cᵒᵖ ⥤ A) ℕ) :
    alpha family K ≫ refinementMap family refinement σ K = alpha refinement K := by
  ext n
  change (restriction family (K.X n) 0 ≫
      (double family K).ιTotal (up ℕ) n 0 n _) ≫ _ = _
  dsimp only [refinementMap]
  erw [Category.assoc, HomologicalComplex₂.ιTotal_map]
  change restriction family (K.X n) 0 ≫
      ((cechComplexMapOfRefinement U family refinement σ (K.X n)).f 0 ≫ _) = _
  rw [← Category.assoc, restriction_refinement]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Refinement commutes with the Čech map induced by a resolution augmentation. -/
@[reassoc]
theorem beta_refinement (K : CochainComplex (Cᵒᵖ ⥤ A) ℕ)
    {F : Cᵒᵖ ⥤ A} (g : F ⟶ K.X 0) (hg : g ≫ K.d 0 1 = 0) :
    cechComplexMapOfRefinement U family refinement σ F ≫ beta refinement K g hg =
      beta family K g hg ≫ refinementMap family refinement σ K := by
  ext n
  change (cechComplexMapOfRefinement U family refinement σ F).f n ≫
      (((cechComplexOnPresheaves U refinement).map g).f n ≫ _) =
    (((cechComplexOnPresheaves U family).map g).f n ≫
      (double family K).ιTotal (up ℕ) 0 n n _) ≫ _
  dsimp only [refinementMap]
  erw [Category.assoc, HomologicalComplex₂.ιTotal_map, ← Category.assoc, ← Category.assoc]
  exact congrArg (fun k ↦ k ≫ (double refinement K).ιTotal (up ℕ) 0 n n _)
    (HomologicalComplex.congr_hom
      ((cechComplexMapOfRefinementNatTrans U family refinement σ).naturality g).symm n)

end Refinement

end CategoryTheory.Cech.Total.Augmentation

end
