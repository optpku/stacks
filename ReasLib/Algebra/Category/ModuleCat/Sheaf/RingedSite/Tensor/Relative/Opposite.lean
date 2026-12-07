module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Relative
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CellReplacement.RelativeKFlat
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.Relative.QuasiIso

/-!
# Opposite-ring transport and tensor reversal

The double-opposite identification transports left modules to right modules
over the opposite ring.  Swapping the two balanced generators gives explicit
inverse quotient maps, compatible with restrictions and both differentials.
Together with Mathlib's signed totalization flip, this lets the existing
opposite-ring cell model supply the right-module tests needed for tensor
acyclicity of acyclic relative K-flat complexes.
-/

@[expose] public section
open CategoryTheory
open SheafOfModules.RingedSite.Noncommutative
open SheafOfModules.RingedSite.Tensor.Relative

noncomputable section

universe u v w z

namespace SheafOfModules.RingedSite.Tensor.Relative.ScalarExtension

namespace Opposite

section Algebra

variable (A : RingCat.{w})

/-- Regard a left module as a right module over the opposite ring.  The
double-opposite action is transported by `unop ∘ unop`. -/
abbrev doubleRightModule (N : ModuleCat.{z} A) : ModuleCat.{z} (Aᵐᵒᵖ)ᵐᵒᵖ :=
  (ModuleCat.restrictScalars (doubleOppositeIso A).inv.hom).obj N

variable (M : ModuleCat.{z} Aᵐᵒᵖ) (N : ModuleCat.{z} A)

/-- Reverse the balanced factors over the opposite ring: `m ⊗ n ↦ n ⊗ m`.
This is descent through the actual balancing quotient. -/
def moduleReverseHom :
    AddCommGrpCat.of (Product A M N) ⟶
      AddCommGrpCat.of (Product Aᵐᵒᵖ (doubleRightModule A N) M) :=
  AddCommGrpCat.ofHom
    (lift ((mapPair (B := Aᵐᵒᵖ) (M' := doubleRightModule A N) (N' := M)
      (AddMonoidHom.id _) (AddMonoidHom.id _)).flip)
      (fun a m n ↦ (balance (A := Aᵐᵒᵖ) (M := doubleRightModule A N)
        (MulOpposite.op a) n m).symm)).toAddMonoidHom

/-- The reverse quotient map has the same swap formula. -/
def moduleReverseInv :
    AddCommGrpCat.of (Product Aᵐᵒᵖ (doubleRightModule A N) M) ⟶
      AddCommGrpCat.of (Product A M N) :=
  AddCommGrpCat.ofHom
    (lift (A := Aᵐᵒᵖ) (M := doubleRightModule A N) (N := M)
      ((mapPair (B := A) (M' := M) (N' := N)
      (AddMonoidHom.id _) (AddMonoidHom.id _)).flip)
      (fun a n m ↦ (balance (A := A) a.unop m n).symm)).toAddMonoidHom

@[simp]
theorem moduleReverseHom_tmul (m : M) (n : N) :
    moduleReverseHom A M N (tmul A M N m n) =
      tmul Aᵐᵒᵖ (doubleRightModule A N) M n m := rfl

@[simp]
theorem moduleReverseInv_tmul (n : N) (m : M) :
    moduleReverseInv A M N (tmul Aᵐᵒᵖ (doubleRightModule A N) M n m) =
      tmul A M N m n := rfl

/-- Balanced tensor reversal, with both maps specified before their inverse laws. -/
def moduleReverseIso :
    AddCommGrpCat.of (Product A M N) ≅
      AddCommGrpCat.of (Product Aᵐᵒᵖ (doubleRightModule A N) M) where
  hom := moduleReverseHom A M N
  inv := moduleReverseInv A M N
  hom_inv_id := by
    apply AddCommGrpCat.hom_ext
    apply hom_ext
    intros
    rfl
  inv_hom_id := by
    apply AddCommGrpCat.hom_ext
    apply hom_ext
    intros
    rfl

end Algebra

section Presheaves

variable {C : Type u} [Category.{v} C]
variable {R S : Cᵒᵖ ⥤ RingCat.{w}} (α : R ⟶ S)

/-- The componentwise opposite map of a presheaf ring morphism. -/
abbrev presheafRingHom : oppositePresheaf R ⟶ oppositePresheaf S :=
  ScalarExtension.oppositeMap α

/-- Restriction of right presheaves is restriction along `presheafRingHom`. -/
abbrev rightPresheafRestriction :
    RightPresheaf.{u, v, w, max w z} S ⥤
      RightPresheaf.{u, v, w, max w z} R :=
  ScalarExtension.restrictRightPresheaf α

end Presheaves

section DoubleOpposite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (R : Sheaf J RingCat.{w})

/-- The double-opposite ring sheaf identification is componentwise `op ∘ op`,
with explicit inverse `unop ∘ unop`. -/
def doubleOppositeSheafIso : R ≅ oppositeSheaf (oppositeSheaf R) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun U ↦ doubleOppositeIso (R.obj.obj U)) (by intros; ext x; rfl))

/-- The canonical transport of left modules to right modules over the
opposite ring sheaf reuses restriction along the double-opposite isomorphism. -/
def doubleRightEquivalence :
    LeftModule.{u, v, w, z} R ≌ RightModule.{u, v, w, z} (oppositeSheaf R) :=
  SheafOfModules.Restriction.equivalenceOfIso (doubleOppositeSheafIso R)

instance doubleRightEquivalence_functor_additive :
    (doubleRightEquivalence.{u, v, w, z} R).functor.Additive where
  map_add := by intros; ext U m; rfl

instance doubleRightEquivalence_inverse_additive :
    (doubleRightEquivalence.{u, v, w, z} R).inverse.Additive where
  map_add := by intros; ext U m; rfl

variable (M : RightModule.{u, v, w, z} R) (N : LeftModule.{u, v, w, z} R)

/-- Tensor reversal commutes with every restriction map because both quotient
maps exchange the actual local factors. -/
def presheafReverseIso :
    presheaf R.obj M.val N.val ≅
      presheaf (oppositeSheaf R).obj
        ((doubleRightEquivalence R).functor.obj N).val M.val :=
  NatIso.ofComponents
    (fun U ↦ moduleReverseIso (R.obj.obj U) (M.val.obj U) (N.val.obj U)) (by
      intro U V i
      apply AddCommGrpCat.hom_ext
      apply hom_ext
      intros
      rfl)

variable [HasWeakSheafify J AddCommGrpCat.{z}]

/-- Reversal of right-left tensor over the opposite ring, followed by the
existing additive sheafification. -/
def sheafReverseIso :
    sheaf R M N ≅
      sheaf (oppositeSheaf R) ((doubleRightEquivalence R).functor.obj N) M :=
  (presheafToSheaf J AddCommGrpCat.{z}).mapIso (presheafReverseIso R M N)

/-- The sheaf comparison still exchanges the specified pure tensor sections. -/
theorem sheafReverseIso_hom_tmul (U : Cᵒᵖ) (m : M.val.obj U) (n : N.val.obj U) :
    (sheafReverseIso R M N).hom.hom.app U (sheafTmul R M N U m n) =
      sheafTmul (oppositeSheaf R) ((doubleRightEquivalence R).functor.obj N) M U n m := by
  exact (ConcreteCategory.congr_hom
    (congr_app ((sheafificationAdjunction J AddCommGrpCat.{z}).unit.naturality
      (presheafReverseIso R M N).hom) U)
    (tmul (R.obj.obj U) (M.val.obj U) (N.val.obj U) m n)).symm

/-- The reversal comparison is natural in both module factors. -/
theorem sheafReverseIso_naturality
    {M M' : RightModule.{u, v, w, z} R} {N N' : LeftModule.{u, v, w, z} R}
    (f : M ⟶ M') (g : N ⟶ N') :
    (bifunctor R).map (X := (M, N)) (Y := (M', N')) (f, g) ≫
        (sheafReverseIso R M' N').hom =
      (sheafReverseIso R M N).hom ≫
        (bifunctor (oppositeSheaf R)).map
          (X := ((doubleRightEquivalence R).functor.obj N, M))
          (Y := ((doubleRightEquivalence R).functor.obj N', M'))
          ((doubleRightEquivalence R).functor.map g, f) := by
  change (presheafToSheaf J AddCommGrpCat.{z}).map _ ≫
      (presheafToSheaf J AddCommGrpCat.{z}).map _ =
    (presheafToSheaf J AddCommGrpCat.{z}).map _ ≫
      (presheafToSheaf J AddCommGrpCat.{z}).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply hom_ext
  intros
  rfl

end DoubleOpposite

section Complexes

open ComplexShape

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (R : Sheaf J RingCat.{w})
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The sectionwise reversal identifies the two actual bicomplexes before
totalization.  Both differential identities follow from its two-variable
naturality. -/
def reverseBicomplexIso
    (M : CochainComplex (RightModule.{u, v, w, w} R) ℤ)
    (N : CochainComplex (LeftModule.{u, v, w, w} R) ℤ) :
    ((((CellReplacement.relativeTensorCurried (R := R)).flip).mapBifunctorHomologicalComplex
      (up ℤ) (up ℤ)).obj N).obj M ≅
    (((CellReplacement.relativeTensorCurried (R := oppositeSheaf R)).mapBifunctorHomologicalComplex
      (up ℤ) (up ℤ)).obj
        ((((doubleRightEquivalence R).functor).mapHomologicalComplex (up ℤ)).obj N)).obj M := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ HomologicalComplex.Hom.isoOfComponents
      (fun j ↦ sheafReverseIso R (M.X j) (N.X i)) ?_) ?_
  · rename_i i
    intro j j' hj
    have h := sheafReverseIso_naturality R (M.d j j') (𝟙 (N.X i))
    rw [CategoryTheory.Functor.map_id] at h
    exact h.symm
  · intro i i' hi
    ext j : 1
    have h := sheafReverseIso_naturality R (𝟙 (M.X j)) (N.d i i')
    exact h.symm

/-- After reversal of the bicomplex, Mathlib's total flip inserts exactly
the signs required to compare the actual right-left tensor complexes. -/
def reverseTensorComplexIso
    (M : CochainComplex (RightModule.{u, v, w, w} R) ℤ)
    (N : CochainComplex (LeftModule.{u, v, w, w} R) ℤ) :
    CellReplacement.tensorComplex M N ≅
      CellReplacement.tensorComplex
        ((((doubleRightEquivalence R).functor).mapHomologicalComplex (up ℤ)).obj N) M :=
  (HomologicalComplex.mapBifunctorFlipIso M N
    (CellReplacement.relativeTensorCurried (R := R)) (up ℤ)).symm ≪≫
      HomologicalComplex₂.total.mapIso (reverseBicomplexIso R M N) (up ℤ)

/-- Transport of relative K-flatness from the opposite ring keeps the acyclic
test in the first variable.  Only the coefficients of that test are transported
by the explicit double-opposite equivalence. -/
theorem isKFlatFor_flip_of_opposite
    (M : CochainComplex (RightModule.{u, v, w, w} R) ℤ)
    (hM : M.IsKFlatFor (CellReplacement.relativeTensorCurried (R := oppositeSheaf R))) :
    M.IsKFlatFor (CellReplacement.relativeTensorCurried (R := R)).flip := by
  intro N _ hN
  letI : CategoryTheory.Limits.PreservesFiniteColimits (doubleRightEquivalence R).functor := by
    letI : CategoryTheory.Limits.PreservesColimitsOfSize.{0, 0}
        (doubleRightEquivalence R).functor :=
      (doubleRightEquivalence R).toAdjunction.leftAdjoint_preservesColimits
    exact CategoryTheory.Limits.PreservesColimitsOfSize.preservesFiniteColimits
      (doubleRightEquivalence R).functor
  have hNa :
      ((((doubleRightEquivalence R).functor).mapHomologicalComplex (up ℤ)).obj N).Acyclic :=
    fun n ↦ (hN n).map (doubleRightEquivalence R).functor
  have ht := hM hNa
  let e := HomologicalComplex₂.total.mapIso (reverseBicomplexIso R M N) (up ℤ)
  exact fun n ↦ (ht n).of_iso e.symm

/-- The existing cell model of a right-module complex over `R` is relatively
K-flat for the flipped right-left tensor.  Its object and augmentation are
exactly the existing cell owner over the opposite ring. -/
theorem rightModel_isKFlatFor_flip
    (M : CochainComplex (RightModule.{u, v, w, w} R) ℤ) :
    (CellReplacement.model M).IsKFlatFor (CellReplacement.relativeTensorCurried (R := R)).flip :=
  isKFlatFor_flip_of_opposite R _ (CellReplacement.model_isKFlatFor M)

/-- An acyclic relatively K-flat left complex has acyclic tensor with every
right-module complex.  The actual opposite-ring cell model supplies the test
replacement; its augmentation is used only inside this Prop proof. -/
theorem acyclic_tensor_of_acyclic_isKFlatFor
    (K : CochainComplex (LeftModule.{u, v, w, w} R) ℤ)
    (hK : K.IsKFlatFor (CellReplacement.relativeTensorCurried (R := R)))
    (hKa : K.Acyclic)
    (M : CochainComplex (RightModule.{u, v, w, w} R) ℤ) :
    (CellReplacement.tensorComplex M K).Acyclic :=
  CochainComplex.IsKFlatFor.acyclic_mapBifunctor_of_resolution
    (CellReplacement.relativeTensorCurried (R := R)) hK hKa
    (CellReplacement.augmentation M) (CellReplacement.augmentation_quasiIso M)
    (rightModel_isKFlatFor_flip R M)

end Complexes

section Sheaves

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R S : Sheaf J RingCat.{w}} (α : R ⟶ S)

/-- The canonical opposite map of ring sheaves, with no selected inverse. -/
abbrev sheafRingHom : oppositeSheaf R ⟶ oppositeSheaf S :=
  ScalarExtension.oppositeSheafMap α

/-- Restriction of right module sheaves along the opposite ring-sheaf map. -/
abbrev rightSheafRestriction :
    RightModule.{u, v, w, z} S ⥤ RightModule.{u, v, w, z} R :=
  ScalarExtension.rightRestrictScalars α

end Sheaves

end Opposite

section

variable {A B : Type w} [Ring A] [Ring B] (φ : A →+* B)

/-- The canonical opposite ring map attached to a ring homomorphism. -/
abbrev oppositeRingHom : Aᵐᵒᵖ →+* Bᵐᵒᵖ := φ.op

@[simp]
theorem oppositeRingHom_apply (a : Aᵐᵒᵖ) : oppositeRingHom φ a = MulOpposite.op (φ a.unop) := rfl

variable (N : Type (max w z)) [AddCommGroup N] [Module Bᵐᵒᵖ N]

/-- Restriction of a right `B`-module to a right `A`-module, by the explicit opposite map. -/
abbrev rightRestrictModule : ModuleCat.{max w z} Aᵐᵒᵖ :=
  restrictRightModule φ N

end

end SheafOfModules.RingedSite.Tensor.Relative.ScalarExtension
