module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.CategoryTheory.Sites.Cech.Basic
public import ReasLib.CategoryTheory.Sites.Cech.Exact
public import ReasLib.CategoryTheory.Sites.Cech.FreeAbelian.Comparison
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.Tactic.CrossRefAttribute

/-!
# Čech cohomology on abelian sheaves

This leaf owns the sheaf-level view of the additive Čech cohomology construction.  The
construction is defined directly from the reusable slice Čech complex, so later developments do
not need to import a numbered chapter merely to obtain its degreewise functor or its standard
acyclicity consequences.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe a w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {U : C} {ι : Type w}
variable [Limits.HasFiniteProducts (Over U)]
variable [HasProducts AddCommGrpCat.{v}]

/-- The degree-`p` Čech cohomology functor of a covering family, restricted from abelian
presheaves to abelian sheaves. -/
@[stacks 03AW "Čech cohomology functor on abelian sheaves"]
noncomputable def cechCohomologyOnSheaves
    (J : GrothendieckTopology C) (family : ι → Over U) (p : ℕ) :
    Sheaf J AddCommGrpCat.{v} ⥤ AddCommGrpCat.{v} :=
  sheafToPresheaf J AddCommGrpCat.{v} ⋙
    (cechComplexOnPresheaves U family ⋙
      HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℕ) p)

/-- Evaluating `cechCohomologyOnSheaves J family p` recovers the degree-`p` Čech cohomology
object of the underlying abelian presheaf. -/
@[simp]
theorem cechCohomologyOnSheaves_obj_obj
    (family : ι → Over U) (p : ℕ) (F : Sheaf J AddCommGrpCat.{v}) :
    (cechCohomologyOnSheaves J family p).obj F =
      cechCohomology U family ((sheafToPresheaf J AddCommGrpCat.{v}).obj F) p :=
  rfl

/-- For a covering family of `U`, degree-zero Čech cohomology of an abelian sheaf is isomorphic
to its sections over `U`. -/
@[stacks 03AW "degree-zero Čech cohomology of a sheaf"]
theorem cechCohomology_zero_of_sheaf
    (J : GrothendieckTopology C) (family : ι → Over U)
    (hfamily : (J.over U).CoversTop family)
    (F : Sheaf J AddCommGrpCat.{v}) :
    IsIsomorphic
      (cechCohomology U family ((sheafToPresheaf J AddCommGrpCat.{v}).obj F) 0)
      (((sheafSections J AddCommGrpCat.{v}).obj (op U)).obj F) :=
  sorry

/-- The sheaf-level form of the degree-zero Čech/sections comparison. -/
theorem cechCohomologyOnSheaves_zero_of_sheaf
    (J : GrothendieckTopology C) (family : ι → Over U)
    (hfamily : (J.over U).CoversTop family)
    (F : Sheaf J AddCommGrpCat.{v}) :
    IsIsomorphic ((cechCohomologyOnSheaves J family 0).obj F)
      (((sheafSections J AddCommGrpCat.{v}).obj (op U)).obj F) :=
  cechCohomology_zero_of_sheaf J family hfamily F

/-- Positive successor degrees of Čech cohomology vanish on an injective abelian sheaf. -/
@[stacks 03AW "positive Čech acyclicity of injective sheaves"]
theorem cechCohomology_isZero_of_injective_succ
    (J : GrothendieckTopology C) (family : ι → Over U)
    (F : Sheaf J AddCommGrpCat.{v}) [Injective F] (p : ℕ) :
    IsZero (cechCohomology U family
      ((sheafToPresheaf J AddCommGrpCat.{v}).obj F) (p + 1)) :=
  sorry

/-- The sheaf-level form of positive-degree Čech acyclicity for an injective coefficient. -/
theorem cechCohomologyOnSheaves_isZero_of_injective_succ
    (J : GrothendieckTopology C) (family : ι → Over U)
    (F : Sheaf J AddCommGrpCat.{v}) [Injective F] (p : ℕ) :
    IsZero ((cechCohomologyOnSheaves J family (p + 1)).obj F) :=
  cechCohomology_isZero_of_injective_succ J family F p

/-- Positive-degree form of Čech acyclicity for an injective abelian sheaf. -/
theorem cechCohomology_isZero_of_pos_of_injective
    (J : GrothendieckTopology C) (family : ι → Over U)
    (F : Sheaf J AddCommGrpCat.{v}) [Injective F] (p : ℕ) (hp : 0 < p) :
    IsZero (cechCohomology U family
      ((sheafToPresheaf J AddCommGrpCat.{v}).obj F) p) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  exact cechCohomology_isZero_of_injective_succ J family F n

/-- Sheaf-level positive-degree form of Čech acyclicity for an injective coefficient. -/
theorem cechCohomologyOnSheaves_isZero_of_pos_of_injective
    (J : GrothendieckTopology C) (family : ι → Over U)
    (F : Sheaf J AddCommGrpCat.{v}) [Injective F] (p : ℕ) (hp : 0 < p) :
    IsZero ((cechCohomologyOnSheaves J family p).obj F) :=
  cechCohomology_isZero_of_pos_of_injective J family F p hp

end CategoryTheory

/- Universe-polymorphic restrictions and sheaf gluing are owned by `Coefficients`.
The `FixedTarget` API below specializes its coefficient universe. -/
namespace CategoryTheory.Cech.Coefficients

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C] {U : C} {ι : Type w}
variable (family : ι → Over U) [HasIteratedFiberProducts family]
variable [HasProducts.{w} AddCommGrpCat.{a}]

/-- Restriction from `U` to the actual selected intersections. -/
def restriction (F : Cᵒᵖ ⥤ AddCommGrpCat.{a}) (n : ℕ) :
    F.obj (op U) ⟶ ((cochainFunctor family).obj F).X n :=
  Pi.lift (fun i : FreeAbelian.index family n ↦
    F.map (((familyPower family n).obj i).hom.op))

/-- Projection of the restriction map is pullback along the structure morphism. -/
@[reassoc (attr := simp)]
theorem restriction_π (F : Cᵒᵖ ⥤ AddCommGrpCat.{a}) (n : ℕ)
    (i : FreeAbelian.index family n) :
    restriction family F n ≫
      Pi.π (fun i : FreeAbelian.index family n ↦
        F.obj (op (FreeAbelian.intersection family n i))) i =
      F.map (((familyPower family n).obj i).hom.op) := Pi.lift_π _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction commutes with every simplex map, since these are slice morphisms. -/
theorem restriction_simplex (F : Cᵒᵖ ⥤ AddCommGrpCat.{a})
    {p q : ℕ} (f : SimplexCategory.mk p ⟶ SimplexCategory.mk q) :
    restriction family F p ≫
      ((FormalCoproduct.cosimplicialObjectFunctor (familyCech family)).obj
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
/-- A global section restricts to a zero cocycle. -/
theorem restriction_d (F : Cᵒᵖ ⥤ AddCommGrpCat.{a}) :
    restriction family F 0 ≫ ((cochainFunctor family).obj F).d 0 1 = 0 := by
  let X := (FormalCoproduct.cosimplicialObjectFunctor (familyCech family)).obj
    ((restrictPresheafToOver U).obj F)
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

/-- The specified sections-to-zero-cocycles map. -/
def sectionsToCycles (F : Cᵒᵖ ⥤ AddCommGrpCat.{a}) :
    F.obj (op U) ⟶ ((cochainFunctor family).obj F).cycles 0 :=
  ((cochainFunctor family).obj F).liftCycles (restriction family F 0) 1 (by simp)
    (restriction_d family F)

/-- The zero-cocycle comparison is exactly restriction after forgetting the cycle condition. -/
@[reassoc (attr := simp)]
theorem sectionsToCycles_i (F : Cᵒᵖ ⥤ AddCommGrpCat.{a}) :
    sectionsToCycles family F ≫ ((cochainFunctor family).obj F).iCycles 0 =
      restriction family F 0 :=
  ((cochainFunctor family).obj F).liftCycles_i (restriction family F 0) 1 (by simp)
    (restriction_d family F)

/-- The restriction maps are natural in the coefficient. -/
@[reassoc]
theorem restriction_naturality {F G : Cᵒᵖ ⥤ AddCommGrpCat.{a}}
    (f : F ⟶ G) (n : ℕ) :
    f.app (op U) ≫ restriction family G n =
      restriction family F n ≫ ((cochainFunctor family).map f).f n := by
  apply Pi.hom_ext
  intro i
  change (f.app (op U) ≫ restriction family G n) ≫ Pi.π _ i =
    (restriction family F n ≫ Limits.Pi.map
      (f := fun i : FreeAbelian.index family n ↦
        F.obj (op (FreeAbelian.intersection family n i)))
      (g := fun i : FreeAbelian.index family n ↦
        G.obj (op (FreeAbelian.intersection family n i)))
      (fun i ↦ f.app (op (FreeAbelian.intersection family n i)))) ≫ Pi.π _ i
  rw [Category.assoc, Category.assoc, Limits.Pi.map_π]
  dsimp only [restriction]
  rw [Pi.lift_π, ← Category.assoc]
  erw [Pi.lift_π]
  exact (f.naturality _).symm

/-- Covering and separatedness make restriction to selected degree-zero intersections monic. -/
theorem restriction_mono_of_sheaf (J : GrothendieckTopology C)
    (hfamily : (J.over U).CoversTop family)
    (F : Sheaf J AddCommGrpCat.{a}) : Mono (restriction family F.obj 0) := by
  refine ⟨fun {Z} f g h ↦ ?_⟩
  let G := (J.overPullback AddCommGrpCat.{a} U).obj F
  apply G.property.hom_ext (hfamily.cover (Over.mk (𝟙 U))) f g
  rintro ⟨V, k, ⟨i, ⟨l⟩⟩⟩
  let t : Fin 1 → ι := fun _ ↦ i
  letI := familyHasProduct family 0 t
  let q : V ⟶ (familyPower family 0).obj t := Pi.lift (fun _ ↦ l)
  have h0 := h =≫ Pi.π (fun i : FreeAbelian.index family 0 ↦
    F.obj.obj (op (FreeAbelian.intersection family 0 i))) t
  simp only [Category.assoc, restriction_π] at h0
  have h1 := h0 =≫ F.obj.map q.left.op
  change f ≫ F.obj.map k.left.op = g ≫ F.obj.map k.left.op
  rw [show k.left = V.hom from by simpa using Over.w k]
  simpa only [Category.assoc, ← F.obj.map_comp, ← op_comp, Over.w q] using h1

/-- A zero cocycle is a compatible family on the selected degree-zero intersections. -/
theorem zeroCocycle_compatible (F : Cᵒᵖ ⥤ AddCommGrpCat.{a})
    (x : ((cochainFunctor family).obj F).X 0)
    (hx : ((cochainFunctor family).obj F).d 0 1 x = 0) :
    (show Presheaf.FamilyOfElementsOnObjects
      (((restrictPresheafToOver U).obj F) ⋙ forget AddCommGrpCat)
      (familyPower family 0).obj from
        fun i ↦ Pi.π (fun i : FreeAbelian.index family 0 ↦
          F.obj (op (FreeAbelian.intersection family 0 i))) i x).IsCompatible := by
  let P := (restrictPresheafToOver U).obj F
  let E := (FormalCoproduct.cosimplicialObjectFunctor (familyCech family)).obj P
  have hfaces : E.δ (0 : Fin 2) x = E.δ (1 : Fin 2) x := by
    change (CochainComplex.of.d (fun n : ℕ ↦ E.obj (SimplexCategory.mk n))
      (AlgebraicTopology.AlternatingCofaceMapComplex.objD E) 0 1) x = 0 at hx
    erw [CochainComplex.of_d] at hx
    change (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • E.δ i) x = 0 at hx
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      one_smul, neg_one_smul] at hx
    change (E.δ (0 : Fin 2) + -E.δ (1 : Fin 2)).hom x = 0 at hx
    rw [AddCommGrpCat.hom_add, AddCommGrpCat.hom_neg] at hx
    change (E.δ (0 : Fin 2)).hom x = (E.δ (1 : Fin 2)).hom x
    apply sub_eq_zero.mp
    simpa only [AddMonoidHom.add_apply, AddMonoidHom.neg_apply, sub_eq_add_neg] using hx
  intro Z i j a b
  let r0 := familyPowerSectionsEquiv family Z 0 ⟨i, a⟩
  let r1 := familyPowerSectionsEquiv family Z 0 ⟨j, b⟩
  let r : Fin 2 → Σ k : ι, Z ⟶ family k := Fin.cases (r0 0) (fun _ ↦ r1 0)
  let q := (familyPowerSectionsEquiv family Z 1).symm r
  let value (t : Σ k : FreeAbelian.index family 0, Z ⟶ (familyPower family 0).obj k) :=
    P.map t.2.op (Pi.π (fun k : FreeAbelian.index family 0 ↦
      F.obj (op (FreeAbelian.intersection family 0 k))) t.1 x)
  have hδ (d : Fin 2) :
      value ⟨((familyCech family).δ d).f q.1, q.2 ≫ ((familyCech family).δ d).φ q.1⟩ =
        P.map q.2.op (Pi.π (fun k : FreeAbelian.index family 1 ↦
          F.obj (op (FreeAbelian.intersection family 1 k))) q.1 (E.δ d x)) := by
    let t := (familyCech family).δ d
    have h : E.δ d ≫ Pi.π (fun k : FreeAbelian.index family 1 ↦
          F.obj (op (FreeAbelian.intersection family 1 k))) q.1 =
        Pi.π (fun k : FreeAbelian.index family 0 ↦
          F.obj (op (FreeAbelian.intersection family 0 k))) (t.f q.1) ≫
            P.map (t.φ q.1).op := Pi.lift_π _ _
    have h' := ConcreteCategory.congr_hom h x
    change Pi.π (fun k : FreeAbelian.index family 1 ↦
        F.obj (op (FreeAbelian.intersection family 1 k))) q.1 (E.δ d x) =
      P.map (t.φ q.1).op (Pi.π (fun k : FreeAbelian.index family 0 ↦
        F.obj (op (FreeAbelian.intersection family 0 k))) (t.f q.1) x) at h'
    dsimp only [value]
    rw [h']
    simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    rfl
  have hi :
      (⟨((familyCech family).δ (1 : Fin 2)).f q.1,
        q.2 ≫ ((familyCech family).δ (1 : Fin 2)).φ q.1⟩ :
        Σ k : FreeAbelian.index family 0, Z ⟶ (familyPower family 0).obj k) = ⟨i, a⟩ := by
    apply (familyPowerSectionsEquiv family Z 0).injective
    rw [familyCech_face, familyPowerSectionsEquiv_reindex]
    change (familyPowerSectionsEquiv family Z 1 ((familyPowerSectionsEquiv family Z 1).symm r)) ∘
      (SimplexCategory.δ (1 : Fin 2)).toOrderHom = r0
    rw [Equiv.apply_symm_apply]
    funext k
    obtain rfl : k = 0 := (inferInstance : Subsingleton (Fin 1)).elim _ _
    rfl
  have hj :
      (⟨((familyCech family).δ (0 : Fin 2)).f q.1,
        q.2 ≫ ((familyCech family).δ (0 : Fin 2)).φ q.1⟩ :
        Σ k : FreeAbelian.index family 0, Z ⟶ (familyPower family 0).obj k) = ⟨j, b⟩ := by
    apply (familyPowerSectionsEquiv family Z 0).injective
    rw [familyCech_face, familyPowerSectionsEquiv_reindex]
    change (familyPowerSectionsEquiv family Z 1 ((familyPowerSectionsEquiv family Z 1).symm r)) ∘
      (SimplexCategory.δ (0 : Fin 2)).toOrderHom = r1
    rw [Equiv.apply_symm_apply]
    funext k
    obtain rfl : k = 0 := (inferInstance : Subsingleton (Fin 1)).elim _ _
    rfl
  change value ⟨i, a⟩ = value ⟨j, b⟩
  rw [← hi, ← hj, hδ, hδ, hfaces]

omit [HasProducts.{w} AddCommGrpCat.{a}] in
/-- The selected singleton intersections cover whenever the original family covers. -/
theorem zeroFamily_coversTop (J : GrothendieckTopology C)
    (hfamily : (J.over U).CoversTop family) :
    (J.over U).CoversTop (familyPower family 0).obj := by
  intro V
  apply (J.over U).superset_covering _ (hfamily V)
  rintro Z f ⟨i, ⟨l⟩⟩
  let t : Fin 1 → ι := fun _ ↦ i
  letI := familyHasProduct family 0 t
  exact ⟨t, ⟨Pi.lift (fun _ ↦ l)⟩⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The gluing part of the sheaf condition makes the specified map onto zero cocycles. -/
theorem sectionsToCycles_epi_of_sheaf (J : GrothendieckTopology C)
    (hfamily : (J.over U).CoversTop family)
    (F : Sheaf J AddCommGrpCat.{a}) : Epi (sectionsToCycles family F.obj) := by
  rw [AddCommGrpCat.epi_iff_surjective]
  intro x
  let K := (cochainFunctor family).obj F.obj
  let y := K.iCycles 0 x
  have hy := ConcreteCategory.congr_hom (K.iCycles_d 0 1) x
  change K.d 0 1 y = 0 at hy
  let P := (restrictPresheafToOver U).obj F.obj
  have hP : Presheaf.IsSheaf (J.over U) (P ⋙ forget AddCommGrpCat) :=
    Presheaf.isSheaf_comp_of_isSheaf _ _ _ ((J.overPullback AddCommGrpCat.{a} U).obj F).property
  obtain ⟨s, hs, _⟩ := (zeroCocycle_compatible family F.obj y hy).existsUnique_section
    (zeroFamily_coversTop family J hfamily) hP
  let a : F.obj.obj (op U) := s.val (op (Over.mk (𝟙 U)))
  refine ⟨a, ?_⟩
  apply ((AddCommGrpCat.mono_iff_injective (K.iCycles 0)).mp inferInstance)
  have hsec := ConcreteCategory.congr_hom
    (K.liftCycles_i (restriction family F.obj 0) 1 (by simp) (restriction_d family F.obj)) a
  change K.iCycles 0 (sectionsToCycles family F.obj a) = restriction family F.obj 0 a at hsec
  change K.iCycles 0 (sectionsToCycles family F.obj a) = y
  rw [hsec]
  apply Concrete.limit_ext (Discrete.functor (fun i : FreeAbelian.index family 0 ↦
    F.obj.obj (op (FreeAbelian.intersection family 0 i))))
  intro ⟨i⟩
  have hr := ConcreteCategory.congr_hom (restriction_π family F.obj 0 i) a
  change Pi.π (fun i : FreeAbelian.index family 0 ↦
      F.obj.obj (op (FreeAbelian.intersection family 0 i))) i (restriction family F.obj 0 a) =
    F.obj.map (((familyPower family 0).obj i).hom.op) a at hr
  change Pi.π (fun i : FreeAbelian.index family 0 ↦
      F.obj.obj (op (FreeAbelian.intersection family 0 i))) i (restriction family F.obj 0 a) =
    Pi.π (fun i : FreeAbelian.index family 0 ↦
      F.obj.obj (op (FreeAbelian.intersection family 0 i))) i y
  rw [hr]
  let k : (familyPower family 0).obj i ⟶ Over.mk (𝟙 U) :=
    Over.homMk ((familyPower family 0).obj i).hom (by simp)
  exact (s.property k.op).trans (hs i)

/-- A zero cochain which is a cocycle glues to an actual section. The existence certificate
is the proved epimorphism onto zero cocycles, not the admitted legacy H⁰ comparison. -/
theorem exists_section_of_zeroCochain (J : GrothendieckTopology C)
    (hfamily : (J.over U).CoversTop family) (F : Sheaf J AddCommGrpCat.{a})
    (y : ((cochainFunctor family).obj F.obj).X 0)
    (hy : ((cochainFunctor family).obj F.obj).d 0 1 y = 0) :
    ∃ s : F.obj.obj (op U), restriction family F.obj 0 s = y := by
  let K := (cochainFunctor family).obj F.obj
  change K.d 0 1 y = 0 at hy
  have hy' : y ∈ (K.sc 0).g.hom.ker := by
    change K.d 0 ((ComplexShape.up ℕ).next 0) y = 0
    have hn : (ComplexShape.up ℕ).next 0 = 1 :=
      (ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 0 1 from rfl)
    rw [hn]
    exact hy
  let x : K.cycles 0 := (K.sc 0).abCyclesIso.inv ⟨y, hy'⟩
  have hx : K.iCycles 0 x = y :=
    (K.sc 0).abCyclesIso_inv_apply_iCycles ⟨y, hy'⟩
  obtain ⟨s, hs⟩ := (AddCommGrpCat.epi_iff_surjective _).1
    (sectionsToCycles_epi_of_sheaf family J hfamily F) x
  refine ⟨s, ?_⟩
  have h := ConcreteCategory.congr_hom (sectionsToCycles_i family F.obj) s
  calc
    restriction family F.obj 0 s = K.iCycles 0 (sectionsToCycles family F.obj s) := h.symm
    _ = K.iCycles 0 x := congrArg (K.iCycles 0) hs
    _ = y := hx

/-- Kernelwise exactness of a sheaf sequence survives in every selected Čech degree. -/
theorem cochain_degree_exact_of_shortExact
    {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{a}]
    (S : ShortComplex (Sheaf J AddCommGrpCat.{a})) (hS : S.ShortExact) (n : ℕ) :
    (((S.map (sheafToPresheaf J AddCommGrpCat.{a})).map
      (cochainFunctor family)).map
        (HomologicalComplex.eval AddCommGrpCat.{a} (ComplexShape.up ℕ) n)).Exact := by
  apply cochainFunctor_degree_exact
  intro i
  let E := sheafToPresheaf J AddCommGrpCat.{a} ⋙
    (evaluation Cᵒᵖ AddCommGrpCat.{a}).obj (op ((familyPower family n).obj i).left)
  change (S.map E).Exact
  letI : PreservesFiniteLimits E := by dsimp only [E]; infer_instance
  letI := hS.mono_f
  exact hS.exact.map_of_mono_of_preservesKernel E inferInstance inferInstance

/-- The first map of a short exact sheaf sequence is monic in every selected Čech degree. -/
theorem cochain_degree_mono_of_shortExact
    {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{a}]
    (S : ShortComplex (Sheaf J AddCommGrpCat.{a})) (hS : S.ShortExact) (n : ℕ) :
    Mono (((cochainFunctor family).map S.f.hom).f n) := by
  apply cochainFunctor_degree_mono
  intro i
  let E := sheafToPresheaf J AddCommGrpCat.{a} ⋙
    (evaluation Cᵒᵖ AddCommGrpCat.{a}).obj (op ((familyPower family n).obj i).left)
  letI : PreservesFiniteLimits E := by dsimp only [E]; infer_instance
  letI := hS.mono_f
  exact (inferInstance : Mono (E.map S.f))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Local lifts on the original cover give a degree-zero cochain above the restriction of the
specified target section, including the actual selected singleton intersections. -/
theorem zeroCochainOfSections_map_of_lifts
    {F G : Cᵒᵖ ⥤ AddCommGrpCat.{a}} (f : F ⟶ G) (s : G.obj (op U))
    (x : ∀ i : ι, F.obj (op (family i).left))
    (hx : ∀ i, f.app (op (family i).left) (x i) = G.map (family i).hom.op s) :
    ((cochainFunctor family).map f).f 0 (zeroCochainOfSections family F x) =
      restriction family G 0 s := by
  let P := fun i : (familyPower family 0).I ↦ G.obj (op ((familyPower family 0).obj i).left)
  apply Concrete.limit_ext (Discrete.functor P)
  intro ⟨i⟩
  change Fin 1 → ι at i
  change (Limits.Pi.map (fun i : (familyPower family 0).I ↦
    f.app (op ((familyPower family 0).obj i).left)) ≫ Pi.π P i)
      (zeroCochainOfSections family F x) = Pi.π P i (restriction family G 0 s)
  rw [Limits.Pi.map_π]
  change f.app (op ((familyPower family 0).obj i).left)
    (Pi.π (fun j : (familyPower family 0).I ↦
      F.obj (op ((familyPower family 0).obj j).left)) i (zeroCochainOfSections family F x)) =
      Pi.π P i (restriction family G 0 s)
  rw [zeroCochainOfSections_π, NatTrans.naturality_apply]
  refine (congrArg (G.map (((familyPowerProjection family 0 (0 : Fin 1)).φ i).left.op))
    (hx (i 0))).trans ?_
  have hr := ConcreteCategory.congr_hom (restriction_π family G 0 i) s
  change Pi.π P i (restriction family G 0 s) =
    G.map (((familyPower family 0).obj i).hom.op) s at hr
  let φ : (familyPower family 0).obj i ⟶ family (i 0) :=
    (familyPowerProjection family 0 (0 : Fin 1)).φ i
  have hw : φ.left ≫ (family (i 0)).hom = ((familyPower family 0).obj i).hom := Over.w φ
  have hm : G.map (family (i 0)).hom.op ≫ G.map φ.left.op =
      G.map (((familyPower family 0).obj i).hom.op) :=
    (G.map_comp (family (i 0)).hom.op φ.left.op).symm.trans
      (congrArg (fun k ↦ G.map k.op) hw)
  exact (ConcreteCategory.congr_hom hm s).trans hr.symm

/-- Vanishing of H¹ removes the obstruction to gluing a degree-zero local lift of one section.
All preimages are obtained from proved exactness and the sheaf gluing certificate. -/
theorem lift_section_of_isZero_cohomology_one
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{a}]
    (hfamily : (J.over U).CoversTop family)
    (S : ShortComplex (Sheaf J AddCommGrpCat.{a})) (hS : S.ShortExact)
    (hzero : IsZero (((cochainFunctor family).obj S.X₁.obj).homology 1))
    (s : S.X₃.obj.obj (op U))
    (t : ((cochainFunctor family).obj S.X₂.obj).X 0)
    (ht : ((cochainFunctor family).map S.g.hom).f 0 t = restriction family S.X₃.obj 0 s) :
    ∃ u : S.X₂.obj.obj (op U), S.g.hom.app (op U) u = s := by
  let T := (S.map (sheafToPresheaf J AddCommGrpCat.{a})).map (cochainFunctor family)
  let K₁ := (cochainFunctor family).obj S.X₁.obj
  let K₂ := (cochainFunctor family).obj S.X₂.obj
  let K₃ := (cochainFunctor family).obj S.X₃.obj
  let f := (cochainFunctor family).map S.f.hom
  let g := (cochainFunctor family).map S.g.hom
  change g.f 0 t = restriction family S.X₃.obj 0 s at ht
  have hmid := cochain_degree_exact_of_shortExact family S hS 1
  have hx : g.f 1 (K₂.d 0 1 t) = 0 := by
    have h := ConcreteCategory.congr_hom (g.comm 0 1) t
    change K₃.d 0 1 (g.f 0 t) = g.f 1 (K₂.d 0 1 t) at h
    rw [ht] at h
    have hr := ConcreteCategory.congr_hom (restriction_d family S.X₃.obj) s
    exact h.symm.trans hr
  obtain ⟨b, hb⟩ := (ShortComplex.ab_exact_iff _).1 hmid (K₂.d 0 1 t) hx
  change f.f 1 b = K₂.d 0 1 t at hb
  have hclosed : K₁.d 1 2 b = 0 := by
    apply (AddCommGrpCat.mono_iff_injective (f.f 2)).1
      (cochain_degree_mono_of_shortExact family S hS 2)
    rw [map_zero]
    have h := ConcreteCategory.congr_hom (f.comm 1 2) b
    change K₂.d 1 2 (f.f 1 b) = f.f 2 (K₁.d 1 2 b) at h
    rw [hb] at h
    exact h.symm.trans (ConcreteCategory.congr_hom (K₂.d_comp_d 0 1 2) t)
  have hexact : (K₁.sc' 0 1 2).Exact :=
    (K₁.exactAt_iff' 0 1 2 ((ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel 0 1 from rfl))
      ((ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 1 2 from rfl))).1
      ((K₁.exactAt_iff_isZero_homology 1).2 hzero)
  obtain ⟨c, hc⟩ := (ShortComplex.ab_exact_iff _).1 hexact b hclosed
  change K₁.d 0 1 c = b at hc
  have hy : K₂.d 0 1 (t - f.f 0 c) = 0 := by
    rw [map_sub]
    have h := ConcreteCategory.congr_hom (f.comm 0 1) c
    change K₂.d 0 1 (f.f 0 c) = f.f 1 (K₁.d 0 1 c) at h
    rw [hc, hb] at h
    exact sub_eq_zero.mpr h.symm
  obtain ⟨u, hu⟩ := exists_section_of_zeroCochain family J hfamily S.X₂ (t - f.f 0 c) hy
  refine ⟨u, ?_⟩
  apply (AddCommGrpCat.mono_iff_injective (restriction family S.X₃.obj 0)).1
    (restriction_mono_of_sheaf family J hfamily S.X₃)
  calc
    restriction family S.X₃.obj 0 (S.g.hom.app (op U) u) =
        g.f 0 (restriction family S.X₂.obj 0 u) :=
      ConcreteCategory.congr_hom (restriction_naturality family S.g.hom 0) u
    _ = g.f 0 (t - f.f 0 c) := congrArg (g.f 0) hu
    _ = restriction family S.X₃.obj 0 s := by
      rw [map_sub, ht]
      have hz := (T.map (HomologicalComplex.eval AddCommGrpCat (ComplexShape.up ℕ) 0)).ab_zero_apply c
      change g.f 0 (f.f 0 c) = 0 at hz
      rw [hz, sub_zero]

end CategoryTheory.Cech.Coefficients

namespace CategoryTheory.Cech.FixedTarget

variable {C : Type u} [Category.{v} C] {U : C} {ι : Type w}
variable (family : ι → Over U) [HasIteratedFiberProducts family]
variable [HasProducts.{w} AddCommGrpCat.{max u v}]

/-- The selected-family Čech cohomology functor on abelian sheaves. -/
abbrev sheafCohomologyFunctor (J : GrothendieckTopology C) (n : ℕ) :
    Sheaf J AddCommGrpCat.{max u v} ⥤ AddCommGrpCat.{max u v} :=
  sheafToPresheaf J AddCommGrpCat.{max u v} ⋙ cochainFunctor family ⋙
    HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n

/-- In the presence of slice finite products, the selected API computes the original
Čech cohomology object with coefficients in the same raised universe. -/
@[simp]
theorem sheafCohomologyFunctor_obj_eq_cechCohomology [HasFiniteProducts (Over U)]
    (J : GrothendieckTopology C) (n : ℕ) (F : Sheaf J AddCommGrpCat.{max u v}) :
    (sheafCohomologyFunctor family J n).obj F = cechCohomology U family F.obj n := by
  change ((cochainFunctor family).obj F.obj).homology n = _
  rw [cochainFunctor_eq_cechComplexOnPresheaves]
  rfl

omit [HasProducts.{w} AddCommGrpCat.{max u v}] in
/-- A sheaf injective remains injective as a presheaf, by the left exact
sheafification adjunction. This does not involve the selected family or its covering property. -/
theorem underlying_injective (J : GrothendieckTopology C)
    (F : Sheaf J AddCommGrpCat.{max u v}) [Injective F] : Injective F.obj :=
  (sheafificationAdjunction J AddCommGrpCat.{max u v}).map_injective F inferInstance

/-- The selected-family positive Čech vanishing theorem. The sole geometric hypothesis
is the existence of the iterated fibre products; the family need not cover. -/
theorem sheafCohomologyFunctor_isZero_succ_of_injective
    [HasCoproducts.{w} (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})] (J : GrothendieckTopology C)
    (F : Sheaf J AddCommGrpCat.{max u v}) [Injective F] (n : ℕ) :
    IsZero ((sheafCohomologyFunctor family J (n + 1)).obj F) := by
  letI := underlying_injective J F
  exact FreeAbelian.cochain_homology_isZero_succ_of_injective family F.obj n

/-- The positive-degree version of selected-family vanishing. -/
theorem sheafCohomologyFunctor_isZero_of_pos_of_injective
    [HasCoproducts.{w} (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})] (J : GrothendieckTopology C)
    (F : Sheaf J AddCommGrpCat.{max u v}) [Injective F] (n : ℕ) (hn : 0 < n) :
    IsZero ((sheafCohomologyFunctor family J n).obj F) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact sheafCohomologyFunctor_isZero_succ_of_injective family J F m

/-- Restriction from `U` to the actual selected intersections. -/
abbrev restriction (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) (n : ℕ) :
    F.obj (op U) ⟶ ((cochainFunctor family).obj F).X n :=
  Coefficients.restriction family F n

/-- Projection of the restriction map is pullback along the structure morphism. -/
@[reassoc (attr := simp)]
theorem restriction_π (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) (n : ℕ)
    (i : FreeAbelian.index family n) :
    restriction family F n ≫
      Pi.π (fun i : FreeAbelian.index family n ↦
        F.obj (op (FreeAbelian.intersection family n i))) i =
      F.map (((familyPower family n).obj i).hom.op) :=
  Coefficients.restriction_π family F n i

/-- Restriction commutes with every simplex map, since these are slice morphisms. -/
theorem restriction_simplex (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v})
    {p q : ℕ} (f : SimplexCategory.mk p ⟶ SimplexCategory.mk q) :
    restriction family F p ≫
      ((FormalCoproduct.cosimplicialObjectFunctor (familyCech family)).obj
        ((restrictPresheafToOver U).obj F)).map f = restriction family F q :=
  Coefficients.restriction_simplex family F f

/-- A global section restricts to a zero cocycle. -/
theorem restriction_d (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) :
    restriction family F 0 ≫ ((cochainFunctor family).obj F).d 0 1 = 0 :=
  Coefficients.restriction_d family F

/-- The specified sections-to-zero-cocycles map. -/
abbrev sectionsToCycles (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) :
    F.obj (op U) ⟶ ((cochainFunctor family).obj F).cycles 0 :=
  Coefficients.sectionsToCycles family F

/-- The zero-cocycle comparison is exactly restriction after forgetting the cycle condition. -/
@[reassoc (attr := simp)]
theorem sectionsToCycles_i (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) :
    sectionsToCycles family F ≫ ((cochainFunctor family).obj F).iCycles 0 =
      restriction family F 0 :=
  Coefficients.sectionsToCycles_i family F

/-- The specified sections-to-Čech-H⁰ comparison, defined without any covering hypothesis. -/
def sectionsToH0 (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) :
    F.obj (op U) ⟶ ((cochainFunctor family).obj F).homology 0 :=
  sectionsToCycles family F ≫ ((cochainFunctor family).obj F).homologyπ 0

/-- The restriction maps are natural in the coefficient. -/
@[reassoc]
theorem restriction_naturality {F G : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}}
    (f : F ⟶ G) (n : ℕ) :
    f.app (op U) ≫ restriction family G n =
      restriction family F n ≫ ((cochainFunctor family).map f).f n :=
  Coefficients.restriction_naturality family f n

/-- Naturality already holds on zero cocycles. -/
@[reassoc]
theorem sectionsToCycles_naturality {F G : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}}
    (f : F ⟶ G) :
    f.app (op U) ≫ sectionsToCycles family G =
      sectionsToCycles family F ≫ HomologicalComplex.cyclesMap ((cochainFunctor family).map f) 0 := by
  apply (cancel_mono (((cochainFunctor family).obj G).iCycles 0)).1
  simpa only [Category.assoc, HomologicalComplex.cyclesMap_i, sectionsToCycles_i,
    sectionsToCycles_i_assoc] using restriction_naturality family f 0

/-- The specified H⁰ comparison is natural before imposing a covering or sheaf condition. -/
@[reassoc]
theorem sectionsToH0_naturality {F G : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}}
    (f : F ⟶ G) :
    f.app (op U) ≫ sectionsToH0 family G =
      sectionsToH0 family F ≫ HomologicalComplex.homologyMap ((cochainFunctor family).map f) 0 := by
  simpa only [sectionsToH0, Category.assoc, HomologicalComplex.homologyπ_naturality] using
    congrArg (fun k ↦ k ≫ ((cochainFunctor family).obj G).homologyπ 0)
      (sectionsToCycles_naturality family f)

/-- Covering and separatedness make restriction to selected degree-zero intersections monic. -/
theorem restriction_mono_of_sheaf (J : GrothendieckTopology C)
    (hfamily : (J.over U).CoversTop family)
    (F : Sheaf J AddCommGrpCat.{max u v}) : Mono (restriction family F.obj 0) :=
  Coefficients.restriction_mono_of_sheaf family J hfamily F

/-- The specified map to zero cocycles is monic by the separated part of the sheaf condition. -/
theorem sectionsToCycles_mono_of_sheaf (J : GrothendieckTopology C)
    (hfamily : (J.over U).CoversTop family)
    (F : Sheaf J AddCommGrpCat.{max u v}) : Mono (sectionsToCycles family F.obj) := by
  letI := restriction_mono_of_sheaf family J hfamily F
  exact mono_of_mono_fac
    (((cochainFunctor family).obj F.obj).liftCycles_i (restriction family F.obj 0) 1 (by simp)
      (restriction_d family F.obj))

/-- A zero cocycle is a compatible family on the selected degree-zero intersections. -/
theorem zeroCocycle_compatible (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v})
    (x : ((cochainFunctor family).obj F).X 0)
    (hx : ((cochainFunctor family).obj F).d 0 1 x = 0) :
    (show Presheaf.FamilyOfElementsOnObjects
      (((restrictPresheafToOver U).obj F) ⋙ forget AddCommGrpCat)
      (familyPower family 0).obj from
        fun i ↦ Pi.π (fun i : FreeAbelian.index family 0 ↦
          F.obj (op (FreeAbelian.intersection family 0 i))) i x).IsCompatible :=
  Coefficients.zeroCocycle_compatible family F x hx

omit [HasProducts.{w} AddCommGrpCat.{max u v}] in
/-- The selected singleton intersections cover whenever the original family covers. -/
theorem zeroFamily_coversTop (J : GrothendieckTopology C)
    (hfamily : (J.over U).CoversTop family) :
    (J.over U).CoversTop (familyPower family 0).obj :=
  Coefficients.zeroFamily_coversTop family J hfamily

/-- The gluing part of the sheaf condition makes the specified map onto zero cocycles. -/
theorem sectionsToCycles_epi_of_sheaf (J : GrothendieckTopology C)
    (hfamily : (J.over U).CoversTop family)
    (F : Sheaf J AddCommGrpCat.{max u v}) : Epi (sectionsToCycles family F.obj) :=
  Coefficients.sectionsToCycles_epi_of_sheaf family J hfamily F

/-- The covering assumption is used precisely to glue zero cocycles uniquely. -/
theorem sectionsToCycles_isIso_of_sheaf (J : GrothendieckTopology C)
    (hfamily : (J.over U).CoversTop family)
    (F : Sheaf J AddCommGrpCat.{max u v}) :
    IsIso (sectionsToCycles family F.obj) := by
  letI := sectionsToCycles_mono_of_sheaf family J hfamily F
  letI := sectionsToCycles_epi_of_sheaf family J hfamily F
  exact isIso_of_mono_of_epi _

/-- The canonical comparison becomes invertible for a covering family and sheaf coefficients. -/
theorem sectionsToH0_isIso_of_sheaf (J : GrothendieckTopology C)
    (hfamily : (J.over U).CoversTop family)
    (F : Sheaf J AddCommGrpCat.{max u v}) :
    IsIso (sectionsToH0 family F.obj) := by
  letI := sectionsToCycles_isIso_of_sheaf family J hfamily F
  exact inferInstanceAs (IsIso (sectionsToCycles family F.obj ≫
    ((cochainFunctor family).obj F.obj).homologyπ 0))

/-- The inverse of the specified comparison; its uniqueness is fixed by `sectionsToH0`. -/
def h0IsoSections (J : GrothendieckTopology C)
    (hfamily : (J.over U).CoversTop family)
    (F : Sheaf J AddCommGrpCat.{max u v}) :
    ((cochainFunctor family).obj F.obj).homology 0 ≅ F.obj.obj (op U) := by
  letI := sectionsToH0_isIso_of_sheaf family J hfamily F
  exact (asIso (sectionsToH0 family F.obj)).symm

/-- The inverse of `h0IsoSections` is the specified restriction comparison. -/
@[simp]
theorem h0IsoSections_inv (J : GrothendieckTopology C)
    (hfamily : (J.over U).CoversTop family) (F : Sheaf J AddCommGrpCat.{max u v}) :
    (h0IsoSections family J hfamily F).inv = sectionsToH0 family F.obj := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the degree-zero identification in the sheaf coefficient. -/
@[reassoc]
theorem h0IsoSections_naturality (J : GrothendieckTopology C)
    (hfamily : (J.over U).CoversTop family)
    {F G : Sheaf J AddCommGrpCat.{max u v}} (f : F ⟶ G) :
    (sheafCohomologyFunctor family J 0).map f ≫ (h0IsoSections family J hfamily G).hom =
      (h0IsoSections family J hfamily F).hom ≫ f.hom.app (op U) := by
  have h := sectionsToH0_naturality family f.hom
  change f.hom.app (op U) ≫ (h0IsoSections family J hfamily G).inv =
    (h0IsoSections family J hfamily F).inv ≫ (sheafCohomologyFunctor family J 0).map f at h
  calc
    _ = (h0IsoSections family J hfamily F).hom ≫
        ((h0IsoSections family J hfamily F).inv ≫ (sheafCohomologyFunctor family J 0).map f) ≫
          (h0IsoSections family J hfamily G).hom := by
            simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    _ = (h0IsoSections family J hfamily F).hom ≫
        (f.hom.app (op U) ≫ (h0IsoSections family J hfamily G).inv) ≫
          (h0IsoSections family J hfamily G).hom := by rw [← h]
    _ = _ := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A zero cochain which is a cocycle glues to an actual section. The existence certificate
is the proved epimorphism onto zero cocycles, not the admitted legacy H⁰ comparison. -/
theorem exists_section_of_zeroCochain (J : GrothendieckTopology C)
    (hfamily : (J.over U).CoversTop family) (F : Sheaf J AddCommGrpCat.{max u v})
    (y : ((cochainFunctor family).obj F.obj).X 0)
    (hy : ((cochainFunctor family).obj F.obj).d 0 1 y = 0) :
    ∃ s : F.obj.obj (op U), restriction family F.obj 0 s = y :=
  Coefficients.exists_section_of_zeroCochain family J hfamily F y hy

/-- Kernelwise exactness of a sheaf sequence survives in every selected Čech degree. -/
theorem cochain_degree_exact_of_shortExact
    {J : GrothendieckTopology C}
    (S : ShortComplex (Sheaf J AddCommGrpCat.{max u v})) (hS : S.ShortExact) (n : ℕ) :
    (((S.map (sheafToPresheaf J AddCommGrpCat.{max u v})).map
      (cochainFunctor family)).map
        (HomologicalComplex.eval AddCommGrpCat.{max u v} (ComplexShape.up ℕ) n)).Exact :=
  Coefficients.cochain_degree_exact_of_shortExact family S hS n

/-- The first map of a short exact sheaf sequence is monic in every selected Čech degree. -/
theorem cochain_degree_mono_of_shortExact
    {J : GrothendieckTopology C}
    (S : ShortComplex (Sheaf J AddCommGrpCat.{max u v})) (hS : S.ShortExact) (n : ℕ) :
    Mono (((cochainFunctor family).map S.f.hom).f n) :=
  Coefficients.cochain_degree_mono_of_shortExact family S hS n

/-- Local lifts on the original cover give a degree-zero cochain above the restriction of the
specified target section, including the actual selected singleton intersections. -/
theorem zeroCochainOfSections_map_of_lifts
    {F G : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}} (f : F ⟶ G) (s : G.obj (op U))
    (x : ∀ i : ι, F.obj (op (family i).left))
    (hx : ∀ i, f.app (op (family i).left) (x i) = G.map (family i).hom.op s) :
    ((cochainFunctor family).map f).f 0 (zeroCochainOfSections family F x) =
      restriction family G 0 s :=
  Coefficients.zeroCochainOfSections_map_of_lifts family f s x hx

/-- Vanishing of H¹ removes the obstruction to gluing a degree-zero local lift of one section.
All preimages are obtained from proved exactness and the sheaf gluing certificate. -/
theorem lift_section_of_isZero_cohomology_one
    (J : GrothendieckTopology C) (hfamily : (J.over U).CoversTop family)
    (S : ShortComplex (Sheaf J AddCommGrpCat.{max u v})) (hS : S.ShortExact)
    (hzero : IsZero (((cochainFunctor family).obj S.X₁.obj).homology 1))
    (s : S.X₃.obj.obj (op U))
    (t : ((cochainFunctor family).obj S.X₂.obj).X 0)
    (ht : ((cochainFunctor family).map S.g.hom).f 0 t = restriction family S.X₃.obj 0 s) :
    ∃ u : S.X₂.obj.obj (op U), S.g.hom.app (op U) u = s :=
  Coefficients.lift_section_of_isZero_cohomology_one family J hfamily S hS hzero s t ht

end CategoryTheory.Cech.FixedTarget
