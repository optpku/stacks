module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.OnSheaf
public import ReasLib.CategoryTheory.Sites.AlgebraicSheaf.FreeAlgebra
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
public import ReasLib.CategoryTheory.Monoidal.Flat
public import Mathlib.RingTheory.Flat.CategoryTheory
public import ReasLib.CategoryTheory.Adjunction.FullyFaithful
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TrivSqZeroExt
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings

/-!
# Free module sheaves and the differentials of free algebra sheaves

The free module on a sheaf of generators is obtained by sheafifying the pointwise free
module presheaf. Its flatness does not require a basis of global sections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe c v w

namespace SheafOfModules.RingedSite.RelativeDifferentials.Free

variable {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Sheafification carries a pointwise flat module presheaf to a flat module sheaf. -/
theorem isFlat_sheafification (O : Sheaf J CommRingCat.{w})
    (P : PresheafOfModules.{w} (ringSheaf J O).obj)
    (hflat : ∀ V : Cᵒᵖ, Module.Flat (O.obj.obj V) (P.obj V)) :
    IsFlat ((PresheafOfModules.sheafification (𝟙 (ringSheaf J O).obj)).obj P) := by
  letI : PreservesFiniteLimits (tensorRight P) :=
    ⟨fun _ _ _ ↦ ⟨⟨fun hc ↦ ⟨PresheafOfModules.evaluationJointlyReflectsLimits _ _ (fun V ↦ by
      letI := hflat V
      exact isLimitOfPreserves (tensorRight (show ModuleCat (O.obj.obj V) from P.obj V))
        (isLimitOfPreserves (PresheafOfModules.evaluation _ V) hc))⟩⟩⟩⟩
  let L := PresheafOfModules.sheafification (𝟙 (ringSheaf J O).obj)
  let R := SheafOfModules.forget (ringSheaf J O) ⋙
    PresheafOfModules.restrictScalars (𝟙 (ringSheaf J O).obj)
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J O).obj)
  letI : R.IsRightAdjoint := adj.isRightAdjoint
  letI : PreservesFiniteLimits (R ⋙ tensorRight P) := comp_preservesFiniteLimits _ _
  letI : PreservesFiniteLimits ((R ⋙ tensorRight P) ⋙ L) := comp_preservesFiniteLimits _ _
  let counitIso := asIso adj.counit
  let e : tensorRight (L.obj P) ≅ (R ⋙ tensorRight P) ⋙ L :=
    (tensorRight (L.obj P)).leftUnitor.symm ≪≫
      Functor.isoWhiskerRight counitIso.symm _ ≪≫
      Functor.associator R L _ ≪≫
      Functor.isoWhiskerLeft R (Functor.Monoidal.commTensorRight L P) ≪≫
      (Functor.associator R (tensorRight P) L).symm
  refine ⟨?_, ?_⟩
  · exact preservesFiniteLimits_of_natIso e.symm
  · exact (inferInstance : PreservesFiniteColimits (tensorRight (L.obj P)))

/-- The free module sheaf on any sheaf of sets is flat. -/
theorem freeOnSheaf_isFlat (O : Sheaf J CommRingCat.{w}) (E : Sheaf J (Type w)) :
    IsFlat ((SheafOfModules.freeOnSheaf (ringSheaf J O)).obj E) := by
  apply isFlat_sheafification O (SheafOfModules.freePresheafOnSheaf (ringSheaf J O) E)
  intro V
  change Module.Flat (O.obj.obj V) (E.obj.obj V →₀ O.obj.obj V)
  infer_instance

/-- The Hom equivalence of the actual free module sheaf, with local generator assignments. -/
def moduleHomEquiv (O : Sheaf J CommRingCat.{w}) (E : Sheaf J (Type w))
    (N : SheafOfModules.{w} (ringSheaf J O)) :
    (((SheafOfModules.freeOnSheaf (ringSheaf J O)).obj E) ⟶ N) ≃
      (E.obj ⟶ N.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 (ringSheaf J O).obj)).trans
    PresheafOfModules.freeHomEquiv

/-- The universal assignment of local generators to the free module sheaf. -/
def moduleGenerator (O : Sheaf J CommRingCat.{w}) (E : Sheaf J (Type w)) :
    E.obj ⟶ ((SheafOfModules.freeOnSheaf (ringSheaf J O)).obj E).val.presheaf ⋙
      CategoryTheory.forget AddCommGrpCat :=
  moduleHomEquiv O E _ (𝟙 _)

/-- The free-module Hom equivalence evaluates a morphism on the universal local generators. -/
theorem moduleHomEquiv_apply (O : Sheaf J CommRingCat.{w}) (E : Sheaf J (Type w))
    {N : SheafOfModules.{w} (ringSheaf J O)}
    (f : ((SheafOfModules.freeOnSheaf (ringSheaf J O)).obj E) ⟶ N)
    (U : Cᵒᵖ) (e : E.obj.obj U) :
    (moduleHomEquiv O E N f).app U e = f.val.app U ((moduleGenerator O E).app U e) :=
  rfl

omit [HasSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- A local generator assignment commutes with module restriction. This form avoids
unfolding the coefficient ring when the ring is itself a free algebra. -/
theorem assignment_naturality (O : Sheaf J CommRingCat.{w}) (E : Sheaf J (Type w))
    (N : SheafOfModules.{w} (ringSheaf J O))
    (s : E.obj ⟶ N.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
    {U V : Cᵒᵖ} (f : U ⟶ V) (e : E.obj.obj U) :
    s.app V (E.obj.map f e) = N.val.map f (s.app U e) := by
  exact NatTrans.naturality_apply s f e

omit [HasSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- Ring-valued generator assignments commute with restriction without expanding their target. -/
theorem ringAssignment_naturality (O : Sheaf J CommRingCat.{w}) (E : Sheaf J (Type w))
    (t : E.obj ⟶ O.obj ⋙ CategoryTheory.forget CommRingCat.{w})
    {U V : Cᵒᵖ} (f : U ⟶ V) (e : E.obj.obj U) :
    t.app V (E.obj.map f e) = O.obj.map f (t.app U e) := by
  exact NatTrans.naturality_apply t f e

omit [HasSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The module coordinate of a square-zero section satisfies Leibniz. -/
theorem squareZero_snd_mul (O : Sheaf J CommRingCat.{w})
    (N : SheafOfModules.{w} (ringSheaf J O))
    (q : O ⟶ TrivSqZeroExt.trivSqZeroExt O N)
    (hq : ∀ (U : Cᵒᵖ) (x : O.obj.obj U), (q.hom.app U x).1 = x)
    (U : Cᵒᵖ) (x y : O.obj.obj U) :
    (q.hom.app U (x * y)).2 = x • (q.hom.app U y).2 + y • (q.hom.app U x).2 := by
  calc
    _ = (q.hom.app U x * q.hom.app U y).2 :=
      congrArg (fun z ↦ z.2) (map_mul (q.hom.app U).hom x y)
    _ = _ := by
      change (q.hom.app U x).1 • (q.hom.app U y).2 +
        MulOpposite.op (q.hom.app U y).1 • (q.hom.app U x).2 = _
      rw [hq U x, hq U y]
      rfl

section Extension

variable (O O' : Sheaf J CommRingCat.{w}) (α : O ⟶ O')
variable [(SheafOfModules.restrictScalars.{w} (ringSheafMap α)).IsRightAdjoint]
variable (E : Sheaf J (Type w))

/-- The Hom equivalence of an extended free module keeps the same generator assignments. -/
def extendHomEquiv (N : SheafOfModules.{w} (ringSheaf J O')) :
    ((ChangeOfRings.extendScalars (ringSheafMap α)).obj
      ((SheafOfModules.freeOnSheaf (ringSheaf J O)).obj E) ⟶ N) ≃
      (E.obj ⟶ N.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) :=
  ((ChangeOfRings.extendRestrictAdjunction (ringSheafMap α)).homEquiv _ N).trans
    (moduleHomEquiv O E _)

/-- The universal generator assignment after scalar extension is the adjunction unit. -/
def extendGenerator :
    E.obj ⟶ ((ChangeOfRings.extendScalars (ringSheafMap α)).obj
      ((SheafOfModules.freeOnSheaf (ringSheaf J O)).obj E)).val.presheaf ⋙
        CategoryTheory.forget AddCommGrpCat :=
  extendHomEquiv O O' α E _ (𝟙 _)

/-- Evaluation on generators computes the extended free-module Hom equivalence. -/
theorem extendHomEquiv_apply {N : SheafOfModules.{w} (ringSheaf J O')}
    (f : (ChangeOfRings.extendScalars (ringSheafMap α)).obj
      ((SheafOfModules.freeOnSheaf (ringSheaf J O)).obj E) ⟶ N)
    (U : Cᵒᵖ) (e : E.obj.obj U) :
    (extendHomEquiv O O' α E N f).app U e =
      f.val.app U ((extendGenerator O O' α E).app U e) := by
  change (moduleHomEquiv O E _
    (((ChangeOfRings.extendRestrictAdjunction (ringSheafMap α)).homEquiv _ N) f)).app U e = _
  rw [Adjunction.homEquiv_unit, moduleHomEquiv_apply]
  change f.val.app U _ = f.val.app U _
  rfl

/-- The forward comparison of extended free modules preserves their local generators. -/
def extendHom :
    (ChangeOfRings.extendScalars (ringSheafMap α)).obj
      ((SheafOfModules.freeOnSheaf (ringSheaf J O)).obj E) ⟶
        (SheafOfModules.freeOnSheaf (ringSheaf J O')).obj E :=
  (extendHomEquiv O O' α E _).symm (moduleGenerator O' E)

/-- The inverse comparison also preserves local generators. -/
def extendInv :
    (SheafOfModules.freeOnSheaf (ringSheaf J O')).obj E ⟶
      (ChangeOfRings.extendScalars (ringSheafMap α)).obj
        ((SheafOfModules.freeOnSheaf (ringSheaf J O)).obj E) :=
  (moduleHomEquiv O' E _).symm (extendGenerator O O' α E)

/-- The extension comparison is computed on the universal local generators. -/
theorem extendHom_generator (U : Cᵒᵖ) (e : E.obj.obj U) :
    (extendHom O O' α E).val.app U ((extendGenerator O O' α E).app U e) =
      (moduleGenerator O' E).app U e := by
  rw [← extendHomEquiv_apply]
  exact congrArg (fun k ↦ k.app U e)
    ((extendHomEquiv O O' α E ((SheafOfModules.freeOnSheaf (ringSheaf J O')).obj E)).apply_symm_apply
      (moduleGenerator O' E))

/-- The inverse extension comparison is computed on the universal local generators. -/
theorem extendInv_generator (U : Cᵒᵖ) (e : E.obj.obj U) :
    (extendInv O O' α E).val.app U ((moduleGenerator O' E).app U e) =
      (extendGenerator O O' α E).app U e := by
  rw [← moduleHomEquiv_apply]
  exact congrArg (fun k ↦ k.app U e)
    ((moduleHomEquiv O' E ((ChangeOfRings.extendScalars (ringSheafMap α)).obj
      ((SheafOfModules.freeOnSheaf (ringSheaf J O)).obj E))).apply_symm_apply
        (extendGenerator O O' α E))

/-- Scalar extension of the free module sheaf is the free module sheaf over the target. -/
def extendIso :
    (ChangeOfRings.extendScalars (ringSheafMap α)).obj
      ((SheafOfModules.freeOnSheaf (ringSheaf J O)).obj E) ≅
        (SheafOfModules.freeOnSheaf (ringSheaf J O')).obj E where
  hom := extendHom O O' α E
  inv := extendInv O O' α E
  hom_inv_id := by
    apply (extendHomEquiv O O' α E _).injective
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro e
    rw [extendHomEquiv_apply, extendHomEquiv_apply]
    change (extendInv O O' α E).val.app U
      ((extendHom O O' α E).val.app U ((extendGenerator O O' α E).app U e)) = _
    rw [extendHom_generator, extendInv_generator]
    rfl
  inv_hom_id := by
    apply (moduleHomEquiv O' E _).injective
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro e
    rw [moduleHomEquiv_apply, moduleHomEquiv_apply]
    change (extendHom O O' α E).val.app U
      ((extendInv O O' α E).val.app U ((moduleGenerator O' E).app U e)) = _
    rw [extendInv_generator, extendHom_generator]
    rfl

end Extension

variable [HasWeakSheafify J CommRingCat.{w}]

/-- The canonical map sends a free generator labelled by `e` to `d[e]`. -/
def toDifferentials (A : Sheaf J CommRingCat.{w}) (E : Sheaf J (Type w)) :
    (SheafOfModules.freeOnSheaf
      (ringSheaf J (Sheaf.FreeAlgebra.underlying A E))).obj E ⟶
        relativeDifferentials (Sheaf.FreeAlgebra.base A E) :=
  (moduleHomEquiv _ E _).symm
    { app U := TypeCat.ofHom fun e ↦ (relativeDifferential (Sheaf.FreeAlgebra.base A E)).d
        ((Sheaf.FreeAlgebra.generator A E).hom.app U e)
      naturality := by
        intro U V f
        apply ConcreteCategory.hom_ext
        intro e
        change (relativeDifferential (Sheaf.FreeAlgebra.base A E)).d
            ((Sheaf.FreeAlgebra.generator A E).hom.app V (E.obj.map f e)) =
          (relativeDifferentials (Sheaf.FreeAlgebra.base A E)).val.map f
            ((relativeDifferential (Sheaf.FreeAlgebra.base A E)).d
              ((Sheaf.FreeAlgebra.generator A E).hom.app U e))
        rw [NatTrans.naturality_apply (Sheaf.FreeAlgebra.generator A E).hom f e]
        exact PresheafOfModules.Derivation.d_map _ f _ }


open Sheaf.FreeAlgebra

variable (A : Sheaf J CommRingCat.{w}) (E : Sheaf J (Type w))

set_option backward.isDefEq.respectTransparency false in
/-- The square-zero generator assignment records the universal generator and its prescribed
infinitesimal value as the two coordinates. -/
def generatorAssignment (N : SheafOfModules.{w} (ringSheaf J (underlying A E)))
    (s : E.obj ⟶ N.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) :
    E ⟶ (sheafForget J).obj (TrivSqZeroExt.trivSqZeroExt (underlying A E) N) :=
  ObjectProperty.homMk
    { app U := TypeCat.ofHom fun e ↦ ((generator A E).hom.app U e, s.app U e)
      naturality := by
        intro U V f
        apply ConcreteCategory.hom_ext
        intro e
        change ((generator A E).hom.app V (E.obj.map f e), s.app V (E.obj.map f e)) =
          ((underlying A E).obj.map f ((generator A E).hom.app U e),
            N.val.map f (s.app U e))
        apply Prod.ext
        · exact ringAssignment_naturality (underlying A E) E (generator A E).hom f e
        · exact assignment_naturality (underlying A E) E N s f e }

/-- Evaluate a free algebra in the square-zero extension at the prescribed infinitesimal
values of its generators. -/
def lift (N : SheafOfModules.{w} (ringSheaf J (underlying A E)))
    (s : E.obj ⟶ N.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) :
    obj A E ⟶ Under.mk (base A E ≫ TrivSqZeroExt.inl (underlying A E) N) :=
  CategoryTheory.Sheaf.FreeAlgebra.evaluation _ E (generatorAssignment A E N s)

omit [HasSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The square-zero lift is a section over the free algebra. -/
theorem lift_fst (N : SheafOfModules.{w} (ringSheaf J (underlying A E)))
    (s : E.obj ⟶ N.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) :
    (lift A E N s).right ≫ TrivSqZeroExt.fst (underlying A E) N = 𝟙 _ := by
  let q : obj A E ⟶ obj A E := Under.homMk
    ((lift A E N s).right ≫ TrivSqZeroExt.fst (underlying A E) N) (by
      rw [← Category.assoc, (lift A E N s).w]
      change (base A E ≫ TrivSqZeroExt.inl (underlying A E) N) ≫
        TrivSqZeroExt.fst (underlying A E) N = base A E
      rw [Category.assoc, TrivSqZeroExt.fst_comp_inl, Category.comp_id])
  have h : q = 𝟙 _ := by
    apply CategoryTheory.Sheaf.FreeAlgebra.hom_ext
    change generator A E ≫ (sheafForget J).map
      ((lift A E N s).right ≫ TrivSqZeroExt.fst (underlying A E) N) = _
    rw [Functor.map_comp, ← Category.assoc,
      lift, CategoryTheory.Sheaf.FreeAlgebra.evaluation_generator]
    rfl
  exact congrArg Under.Hom.right h

omit [HasSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The square-zero lift has the specified values on the polynomial generators. -/
theorem lift_generator (N : SheafOfModules.{w} (ringSheaf J (underlying A E)))
    (s : E.obj ⟶ N.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
    (U : Cᵒᵖ) (e : E.obj.obj U) :
    (lift A E N s).right.hom.app U ((generator A E).hom.app U e) =
      ((generator A E).hom.app U e, s.app U e) :=
  congrArg (fun k ↦ k.hom.app U e)
    (CategoryTheory.Sheaf.FreeAlgebra.evaluation_generator
      (Under.mk (base A E ≫ TrivSqZeroExt.inl (underlying A E) N)) E
      (generatorAssignment A E N s))

/-- A local assignment of infinitesimal generator values extends by free algebra evaluation. -/
def derivation (N : SheafOfModules.{w} (ringSheaf J (underlying A E)))
    (s : E.obj ⟶ N.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) :
    SheafOfModules.RelativeDerivation (base A E) N where
  d {U} :=
    { toFun := fun x ↦ ((lift A E N s).right.hom.app U x).2
      map_zero' := congrArg (fun x ↦ x.2) (map_zero ((lift A E N s).right.hom.app U).hom)
      map_add' := fun x y ↦ congrArg (fun x ↦ x.2)
        (map_add ((lift A E N s).right.hom.app U).hom x y) }
  d_mul {U} x y := by
    exact squareZero_snd_mul (underlying A E) N (lift A E N s).right
      (fun U z ↦ congrArg (fun k ↦ k.hom.app U z) (lift_fst A E N s)) U x y
  d_map {U V} f x := by
    exact congrArg (fun z ↦ z.2)
      (NatTrans.naturality_apply (lift A E N s).right.hom f x)
  d_app {U} a := by
    exact congrArg (fun k ↦ (k.hom.app U a).2) (lift A E N s).w

omit [HasSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The derivative constructed by square-zero evaluation realizes its generator assignment. -/
theorem derivation_generator
    (N : SheafOfModules.{w} (ringSheaf J (underlying A E)))
    (s : E.obj ⟶ N.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
    (U : Cᵒᵖ) (e : E.obj.obj U) :
    (derivation A E N s).d ((generator A E).hom.app U e) = s.app U e :=
  congrArg (fun z ↦ z.2) (lift_generator A E N s U e)

/-- Regard a derivation as its explicit square-zero section. -/
def sectionOfDerivation
    (N : SheafOfModules.{w} (ringSheaf J (underlying A E)))
    (D : SheafOfModules.RelativeDerivation (base A E) N) :
    obj A E ⟶ Under.mk (base A E ≫ TrivSqZeroExt.inl (underlying A E) N) :=
  Under.homMk (ObjectProperty.homMk
    { app U := CommRingCat.ofHom
        { toFun := fun x ↦ (x, D.d x)
          map_zero' := by
            apply Prod.ext
            · rfl
            · exact map_zero D.d
          map_one' := by
            apply Prod.ext
            · rfl
            · exact PresheafOfModules.Derivation.d_one D U
          map_add' := fun x y ↦ by
            apply Prod.ext
            · rfl
            · exact map_add D.d x y
          map_mul' := fun x y ↦ by
            apply Prod.ext
            · rfl
            · exact D.d_mul x y }
      naturality := by
        intro U V f
        ext x
        apply Prod.ext
        · rfl
        · exact D.d_map f x }) (by
          ext U a
          apply Prod.ext
          · rfl
          · exact D.d_app a)

omit [HasSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- A derivation on a free algebra is determined by the values of its free generators. -/
theorem derivation_ext
    (N : SheafOfModules.{w} (ringSheaf J (underlying A E)))
    (D D' : SheafOfModules.RelativeDerivation (base A E) N)
    (h : ∀ (U : Cᵒᵖ) (e : E.obj.obj U),
      D.d ((generator A E).hom.app U e) = D'.d ((generator A E).hom.app U e)) :
    D = D' := by
  have hs : sectionOfDerivation A E N D = sectionOfDerivation A E N D' := by
    apply CategoryTheory.Sheaf.FreeAlgebra.hom_ext
    ext U e
    apply Prod.ext
    · rfl
    · exact h U e
  ext U x
  exact congrArg (fun k ↦ (k.right.hom.app U x).2) hs

/-- The inverse comparison is universal descent of the derivative whose generator values
are the universal generators of the free module sheaf. -/
def fromDifferentials :
    relativeDifferentials (base A E) ⟶
      (SheafOfModules.freeOnSheaf (ringSheaf J (underlying A E))).obj E :=
  relativeDifferentialDesc (base A E)
    (derivation A E _ (moduleGenerator (underlying A E) E))

/-- The canonical comparison takes each universal module generator to the differential
of the corresponding polynomial generator. -/
theorem toDifferentials_generator (U : Cᵒᵖ) (e : E.obj.obj U) :
    (toDifferentials A E).val.app U ((moduleGenerator (underlying A E) E).app U e) =
      (relativeDifferential (base A E)).d ((generator A E).hom.app U e) := by
  rw [← moduleHomEquiv_apply]
  exact congrArg (fun k ↦ k.app U e)
    ((moduleHomEquiv (underlying A E) E (relativeDifferentials (base A E))).apply_symm_apply
      { app U := TypeCat.ofHom fun e ↦ (relativeDifferential (base A E)).d
          ((generator A E).hom.app U e)
        naturality := by
          intro U V f
          apply ConcreteCategory.hom_ext
          intro e
          change (relativeDifferential (base A E)).d
              ((generator A E).hom.app V (E.obj.map f e)) = _
          rw [NatTrans.naturality_apply (generator A E).hom f e]
          exact PresheafOfModules.Derivation.d_map _ f _ })

/-- Universal descent sends `d[e]` to the corresponding free module generator. -/
theorem fromDifferentials_generator (U : Cᵒᵖ) (e : E.obj.obj U) :
    (fromDifferentials A E).val.app U
      ((relativeDifferential (base A E)).d ((generator A E).hom.app U e)) =
        (moduleGenerator (underlying A E) E).app U e := by
  have h := congrArg (fun D ↦ D.d ((generator A E).hom.app U e))
    (relativeDifferentialDesc_fac (base A E)
      (derivation A E _ (moduleGenerator (underlying A E) E)))
  exact h.trans (derivation_generator A E _ _ U e)

/-- The two explicit comparisons are inverse on the free module. -/
theorem to_from : toDifferentials A E ≫ fromDifferentials A E = 𝟙 _ := by
  apply (moduleHomEquiv (underlying A E) E _).injective
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro e
  rw [moduleHomEquiv_apply, moduleHomEquiv_apply]
  change (fromDifferentials A E).val.app U
    ((toDifferentials A E).val.app U ((moduleGenerator (underlying A E) E).app U e)) = _
  rw [toDifferentials_generator, fromDifferentials_generator]
  rfl

/-- The two explicit comparisons are inverse on relative differentials. -/
theorem from_to : fromDifferentials A E ≫ toDifferentials A E = 𝟙 _ := by
  apply relativeDifferential_postcomp_injective (base A E)
  apply derivation_ext A E
  intro U e
  change (toDifferentials A E).val.app U
    ((fromDifferentials A E).val.app U
      ((relativeDifferential (base A E)).d ((generator A E).hom.app U e))) = _
  rw [fromDifferentials_generator, toDifferentials_generator]
  rfl

/-- The differentials of a free algebra are the free module sheaf on its actual generators.
Both maps are explicit, so this isomorphism does not select inverse data from an IsIso claim. -/
def iso :
    (SheafOfModules.freeOnSheaf (ringSheaf J (underlying A E))).obj E ≅
      relativeDifferentials (base A E) where
  hom := toDifferentials A E
  inv := fromDifferentials A E
  hom_inv_id := to_from A E
  inv_hom_id := from_to A E

section ExtendedDifferentials

variable (B : Sheaf J CommRingCat.{w}) (α : underlying A E ⟶ B)
variable [(SheafOfModules.restrictScalars.{w} (ringSheafMap α)).IsRightAdjoint]

/-- Scalar extension of free-algebra differentials is the free module over the target ring.
The maps are composites of the explicit free-differential and free-extension comparisons. -/
def extendedIso :
    (ChangeOfRings.extendScalars (ringSheafMap α)).obj
      (relativeDifferentials (base A E)) ≅
        (SheafOfModules.freeOnSheaf (ringSheaf J B)).obj E :=
  (ChangeOfRings.extendScalars (ringSheafMap α)).mapIso (iso A E).symm ≪≫
    extendIso (underlying A E) B α E

/-- The inverse comparison sends a target free generator to the scalar-extension image of
`d[e]`. The unit here is the canonical scalar-extension unit. -/
theorem extendedIso_inv_generator (U : Cᵒᵖ) (e : E.obj.obj U) :
    (extendedIso A E B α).inv.val.app U ((moduleGenerator B E).app U e) =
      ((ChangeOfRings.extendRestrictAdjunction (ringSheafMap α)).unit.app
        (relativeDifferentials (base A E))).val.app U
          ((relativeDifferential (base A E)).d ((generator A E).hom.app U e)) := by
  change ((ChangeOfRings.extendScalars (ringSheafMap α)).map
    (toDifferentials A E)).val.app U
      ((extendInv (underlying A E) B α E).val.app U
        ((moduleGenerator B E).app U e)) = _
  rw [extendInv_generator]
  have h := congrArg
    (fun f ↦ f.val.app U ((moduleGenerator (underlying A E) E).app U e))
    ((ChangeOfRings.extendRestrictAdjunction (ringSheafMap α)).unit.naturality
      (toDifferentials A E)).symm
  change ((ChangeOfRings.extendScalars (ringSheafMap α)).map
      (toDifferentials A E)).val.app U
        ((extendGenerator (underlying A E) B α E).app U e) =
    ((ChangeOfRings.extendRestrictAdjunction (ringSheafMap α)).unit.app
      (relativeDifferentials (base A E))).val.app U
        ((toDifferentials A E).val.app U
          ((moduleGenerator (underlying A E) E).app U e)) at h
  rw [toDifferentials_generator] at h
  exact h

/-- The forward comparison computes the scalar-extension image of `d[e]` as the
corresponding target free generator. -/
theorem extendedIso_hom_d (U : Cᵒᵖ) (e : E.obj.obj U) :
    (extendedIso A E B α).hom.val.app U
      (((ChangeOfRings.extendRestrictAdjunction (ringSheafMap α)).unit.app
        (relativeDifferentials (base A E))).val.app U
          ((relativeDifferential (base A E)).d ((generator A E).hom.app U e))) =
      (moduleGenerator B E).app U e := by
  rw [← extendedIso_inv_generator A E B α U e]
  exact congrArg (fun f ↦ f.val.app U ((moduleGenerator B E).app U e))
    (extendedIso A E B α).inv_hom_id

end ExtendedDifferentials

/-- The relative differentials of a free algebra sheaf are flat. -/
theorem isFlat : CategoryTheory.MonoidalCategory.IsFlat
    (relativeDifferentials (base A E)) :=
  (freeOnSheaf_isFlat (underlying A E) E).ofIso (iso A E)

/-- After any scalar extension the relative differentials of a free algebra remain flat. -/
theorem isFlat_extend (B : Sheaf J CommRingCat.{w}) (α : underlying A E ⟶ B)
    [(SheafOfModules.restrictScalars.{w} (ringSheafMap α)).IsRightAdjoint] :
    CategoryTheory.MonoidalCategory.IsFlat
      ((ChangeOfRings.extendScalars (ringSheafMap α)).obj
        (relativeDifferentials (base A E))) := by
  exact (freeOnSheaf_isFlat B E).ofIso
    ((extendIso (underlying A E) B α E).symm ≪≫
      (ChangeOfRings.extendScalars (ringSheafMap α)).mapIso (iso A E))


end SheafOfModules.RingedSite.RelativeDifferentials.Free
