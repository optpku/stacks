module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import ReasLib.CategoryTheory.Pro.HomColimit
public import ReasLib.CategoryTheory.InverseSystem.Positive.ModuleCat.Limits

/-!
# Module-valued realization of presented pro-morphisms

A compatible family in the source limit evaluates every Hom-colimit class.
Precomposition by the actual pro-morphism and evaluation on target identity
classes then gives the target family. No representative of a pro-morphism is
chosen, and no realization functor is supplied as an input.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
universe u w

namespace CategoryTheory.Pro.ModuleLimit

variable {k : Type u} [Field k] {C : Type w} [Category.{u + 1} C]
variable (H : C ⥤ ModuleCat.{u} k)

/-- The module functor with its underlying carrier lifted to the Hom universe
of C, so it can be evaluated on Hom-colimit classes without a smallness cast. -/
def carrierFunctor : C ⥤ Type (u + 1) :=
  H ⋙ forget (ModuleCat.{u} k) ⋙ uliftFunctor.{u + 1, u}

/-- A source limit element evaluates a stage morphism by applying H and the
corresponding limit projection. Coyoneda supplies target naturality. -/
def evaluationCocone (A : PNatInverseSystem C)
    (x : (limit (A ⋙ H) : ModuleCat.{u} k)) : Cocone (A.op ⋙ coyoneda) where
  pt := carrierFunctor H
  ι :=
    { app := fun n ↦ coyonedaEquiv.symm
        (ULift.up ((limit.π (A ⋙ H) n.unop).hom x))
      naturality := by
        intro i j f
        ext Y g
        change ULift.up ((H.map (A.map f.unop ≫ g)).hom
          ((limit.π (A ⋙ H) j.unop).hom x)) =
            ULift.up ((H.map g).hom ((limit.π (A ⋙ H) i.unop).hom x))
        rw [H.map_comp]
        exact congrArg (fun z ↦ ULift.up ((H.map g).hom z))
          (ConcreteCategory.congr_hom (limit.w (A ⋙ H) f.unop) x) }

/-- Evaluation of Hom-colimit classes is the descent of the actual stage
evaluation cocone. -/
def evaluation (A : PNatInverseSystem C)
    (x : (limit (A ⋙ H) : ModuleCat.{u} k)) :
    Pro.homColimit A ⟶ carrierFunctor H :=
  colimit.desc (A.op ⋙ coyoneda) (evaluationCocone H A x)

/-- Evaluation of a stage class is the original stage evaluation. -/
@[simp]
theorem evaluation_ι (A : PNatInverseSystem C)
    (x : (limit (A ⋙ H) : ModuleCat.{u} k)) (i : (OrderDual ℕ+)ᵒᵖ)
    (Y : C) (g : A.obj i.unop ⟶ Y) :
    (evaluation H A x).app Y ((colimit.ι (A.op ⋙ coyoneda) i).app Y g) =
      ULift.up ((H.map g).hom ((limit.π (A ⋙ H) i.unop).hom x)) := by
  exact ConcreteCategory.congr_hom (colimit.ι_desc_app (A.op ⋙ coyoneda)
    (evaluationCocone H A x) i Y) g

/-- Evaluation on the identity class recovers the limit projection. -/
theorem evaluation_identity (A : PNatInverseSystem C)
    (x : (limit (A ⋙ H) : ModuleCat.{u} k)) (i : (OrderDual ℕ+)ᵒᵖ) :
    (evaluation H A x).app (A.obj i.unop)
        ((colimit.ι (A.op ⋙ coyoneda) i).app (A.obj i.unop) (𝟙 (A.obj i.unop))) =
      ULift.up ((limit.π (A ⋙ H) i.unop).hom x) := by
  simpa only [H.map_id, ModuleCat.hom_id, LinearMap.id_apply] using
    evaluation_ι H A x i (A.obj i.unop) (𝟙 _)

/-- Every Hom-colimit class has a stage representative. -/
theorem exists_stage (A : PNatInverseSystem C) (Y : C)
    (z : (Pro.homColimit A).obj Y) :
    ∃ (i : (OrderDual ℕ+)ᵒᵖ) (g : A.obj i.unop ⟶ Y),
      (colimit.ι (A.op ⋙ coyoneda) i).app Y g = z := by
  exact Types.jointly_surjective _
    (isColimitOfPreserves ((CategoryTheory.evaluation C (Type (u + 1))).obj Y)
      (colimit.isColimit (A.op ⋙ coyoneda))) z

/-- At each target stage, evaluate the pro-morphism on its identity class,
then evaluate the resulting source Hom-colimit class on x. -/
def componentFun {A B : PNatInverseSystem C}
    (f : (@Pro.lim C _ (OrderDual ℕ+) _ _ _ _).obj A ⟶ (@Pro.lim C _ (OrderDual ℕ+) _ _ _ _).obj B)
    (n : OrderDual ℕ+) (x : (limit (A ⋙ H) : ModuleCat.{u} k)) : H.obj (B.obj n) :=
  ((evaluation H A x).app (B.obj n)
    ((Pro.homColimit.map f).app (B.obj n)
      ((colimit.ι (B.op ⋙ coyoneda) (op n)).app (B.obj n) (𝟙 (B.obj n))))).down

/-- A stage representative computes the component on every source family. -/
theorem componentFun_eq_stage {A B : PNatInverseSystem C}
    (f : (@Pro.lim C _ (OrderDual ℕ+) _ _ _ _).obj A ⟶ (@Pro.lim C _ (OrderDual ℕ+) _ _ _ _).obj B)
    (n : OrderDual ℕ+) (i : (OrderDual ℕ+)ᵒᵖ) (g : A.obj i.unop ⟶ B.obj n)
    (hg : (colimit.ι (A.op ⋙ coyoneda) i).app (B.obj n) g =
      (Pro.homColimit.map f).app (B.obj n)
        ((colimit.ι (B.op ⋙ coyoneda) (op n)).app (B.obj n) (𝟙 (B.obj n))))
    (x : (limit (A ⋙ H) : ModuleCat.{u} k)) :
    componentFun H f n x = (H.map g).hom ((limit.π (A ⋙ H) i.unop).hom x) := by
  exact (congrArg (fun z ↦ ((evaluation H A x).app (B.obj n) z).down) hg).symm.trans
    (congrArg ULift.down (evaluation_ι H A x i (B.obj n) g))

/-- Evaluation on a fixed pro-morphism class is additive in the source family. -/
theorem componentFun_add {A B : PNatInverseSystem C}
    (f : (@Pro.lim C _ (OrderDual ℕ+) _ _ _ _).obj A ⟶ (@Pro.lim C _ (OrderDual ℕ+) _ _ _ _).obj B)
    (n : OrderDual ℕ+) (x y : (limit (A ⋙ H) : ModuleCat.{u} k)) :
    componentFun H f n (x + y) = componentFun H f n x + componentFun H f n y := by
  obtain ⟨i, g, hg⟩ := exists_stage A (B.obj n)
    ((Pro.homColimit.map f).app (B.obj n)
      ((colimit.ι (B.op ⋙ coyoneda) (op n)).app (B.obj n) (𝟙 _)))
  rw [componentFun_eq_stage H f n i g hg, componentFun_eq_stage H f n i g hg,
    componentFun_eq_stage H f n i g hg]
  simp only [map_add]

/-- Evaluation on a fixed pro-morphism class preserves the ground-field action. -/
theorem componentFun_smul {A B : PNatInverseSystem C}
    (f : (@Pro.lim C _ (OrderDual ℕ+) _ _ _ _).obj A ⟶ (@Pro.lim C _ (OrderDual ℕ+) _ _ _ _).obj B)
    (n : OrderDual ℕ+) (a : k) (x : (limit (A ⋙ H) : ModuleCat.{u} k)) :
    componentFun H f n (a • x) = a • componentFun H f n x := by
  obtain ⟨i, g, hg⟩ := exists_stage A (B.obj n)
    ((Pro.homColimit.map f).app (B.obj n)
      ((colimit.ι (B.op ⋙ coyoneda) (op n)).app (B.obj n) (𝟙 _)))
  rw [componentFun_eq_stage H f n i g hg, componentFun_eq_stage H f n i g hg]
  simp only [map_smul]

/-- The specified target component of the realized morphism is linear. -/
def component {A B : PNatInverseSystem C}
    (f : (@Pro.lim C _ (OrderDual ℕ+) _ _ _ _).obj A ⟶ (@Pro.lim C _ (OrderDual ℕ+) _ _ _ _).obj B)
    (n : OrderDual ℕ+) : limit (A ⋙ H) ⟶ H.obj (B.obj n) :=
  ModuleCat.ofHom
    { toFun := componentFun H f n
      map_add' := componentFun_add H f n
      map_smul' := componentFun_smul H f n }

/-- Identity classes evaluated by a transformation give a compatible family. -/
theorem identity_class_naturality (B : PNatInverseSystem C)
    {F : C ⥤ Type (u + 1)} (η : Pro.homColimit B ⟶ F)
    {n m : OrderDual ℕ+} (b : n ⟶ m) :
    F.map (B.map b)
        ((colimit.ι (B.op ⋙ coyoneda) (op n) ≫ η).app (B.obj n) (𝟙 _)) =
      (colimit.ι (B.op ⋙ coyoneda) (op m) ≫ η).app (B.obj m) (𝟙 _) := by
  change F.map (B.map b)
    (coyonedaEquiv (colimit.ι (B.op ⋙ coyoneda) (op n) ≫ η)) =
      coyonedaEquiv (colimit.ι (B.op ⋙ coyoneda) (op m) ≫ η)
  rw [coyonedaEquiv_naturality, ← Category.assoc]
  congr 1
  exact congrArg (fun t ↦ t ≫ η) (colimit.w (B.op ⋙ coyoneda) b.op)

/-- The actual target components form a cone; compatibility is a law of the
represented-Hom action, not a premise imposed on the pro-morphism. -/
def targetCone {A B : PNatInverseSystem C}
    (f : (@Pro.lim C _ (OrderDual ℕ+) _ _ _ _).obj A ⟶ (@Pro.lim C _ (OrderDual ℕ+) _ _ _ _).obj B) :
    Cone (B ⋙ H) where
  pt := limit (A ⋙ H)
  π :=
    { app := component H f
      naturality := by
        intro n m b
        ext x
        exact congrArg ULift.down
          (identity_class_naturality B (Pro.homColimit.map f ≫ evaluation H A x) b).symm }

/-- The module-limit map of an actual presented pro-morphism. -/
def map {A B : PNatInverseSystem C}
    (f : (@Pro.lim C _ (OrderDual ℕ+) _ _ _ _).obj A ⟶ (@Pro.lim C _ (OrderDual ℕ+) _ _ _ _).obj B) :
    limit (A ⋙ H) ⟶ limit (B ⋙ H) :=
  limit.lift (B ⋙ H) (targetCone H f)

/-- The realized map has the specified stage components. -/
@[reassoc (attr := simp)]
theorem map_π {A B : PNatInverseSystem C}
    (f : (@Pro.lim C _ (OrderDual ℕ+) _ _ _ _).obj A ⟶ (@Pro.lim C _ (OrderDual ℕ+) _ _ _ _).obj B)
    (n : OrderDual ℕ+) :
    map H f ≫ limit.π (B ⋙ H) n = component H f n :=
  limit.lift_π _ n

/-- Evaluation commutes with the realized map on a compatible source family. -/
theorem evaluation_map {A B : PNatInverseSystem C}
    (f : (@Pro.lim C _ (OrderDual ℕ+) _ _ _ _).obj A ⟶ (@Pro.lim C _ (OrderDual ℕ+) _ _ _ _).obj B)
    (x : (limit (A ⋙ H) : ModuleCat.{u} k)) :
    evaluation H B ((map H f).hom x) = Pro.homColimit.map f ≫ evaluation H A x := by
  apply colimit.hom_ext
  intro i
  apply coyonedaEquiv.injective
  exact (evaluation_identity H B ((map H f).hom x) i).trans
    (congrArg ULift.up (ConcreteCategory.congr_hom (map_π H f i.unop) x))

/-- Realization on a pro-morphism represented by a natural transformation is
the ordinary limit map of its postcomposition with H. -/
theorem map_of_natTrans {A B : PNatInverseSystem C} (a : A ⟶ B) :
    map H ((@Pro.lim C _ (OrderDual ℕ+) _ _ _ _).map a) = limMap (Functor.whiskerRight a H) := sorry

/-- Presented identity pro-morphisms realize as identity module maps. -/
theorem map_id (A : PNatInverseSystem C) :
    map H (𝟙 ((@Pro.lim C _ (OrderDual ℕ+) _ _ _ _).obj A)) = 𝟙 (limit (A ⋙ H)) := by
  apply limit.hom_ext
  intro n
  rw [map_π]
  ext x
  change componentFun H (𝟙 _) n x = (limit.π (A ⋙ H) n).hom x
  unfold componentFun
  rw [Pro.homColimit.map_id]
  exact congrArg ULift.down (evaluation_identity H A x (op n))

set_option maxHeartbeats 800000 in
/-- Realization preserves composition of actual pro-morphisms. -/
theorem map_comp {A B D : PNatInverseSystem C}
    (f : (@Pro.lim C _ (OrderDual ℕ+) _ _ _ _).obj A ⟶ (@Pro.lim C _ (OrderDual ℕ+) _ _ _ _).obj B)
    (g : (@Pro.lim C _ (OrderDual ℕ+) _ _ _ _).obj B ⟶ (@Pro.lim C _ (OrderDual ℕ+) _ _ _ _).obj D) :
    map H (f ≫ g) = map H f ≫ map H g := by
  have hc (n : OrderDual ℕ+) :
      component H (f ≫ g) n = map H f ≫ component H g n := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact
      (congrArg (fun t : Pro.homColimit D ⟶ Pro.homColimit A ↦
        ((evaluation H A x).app (D.obj n)
          (t.app (D.obj n)
            ((colimit.ι (D.op ⋙ coyoneda) (op n)).app (D.obj n) (𝟙 (D.obj n))))).down)
        (Pro.homColimit.map_comp (F := A) (G := B) (H := D) f g)).trans
      (congrArg (fun t : Pro.homColimit B ⟶ carrierFunctor H ↦
        (t.app (D.obj n)
          ((Pro.homColimit.map (F := B) (G := D) g).app (D.obj n)
            ((colimit.ι (D.op ⋙ coyoneda) (op n)).app (D.obj n) (𝟙 (D.obj n))))).down)
        (evaluation_map H (A := A) (B := B) f x)).symm
  apply limit.hom_ext
  intro n
  calc
    map H (f ≫ g) ≫ limit.π (D ⋙ H) n = component H (f ≫ g) n := map_π H _ n
    _ = map H f ≫ component H g n := hc n
    _ = map H f ≫ (map H g ≫ limit.π (D ⋙ H) n) :=
      congrArg (fun t ↦ map H f ≫ t) (map_π H g n).symm
    _ = (map H f ≫ map H g) ≫ limit.π (D ⋙ H) n := (Category.assoc _ _ _).symm

/-- A specified pro-isomorphism induces a module-limit isomorphism through
the realized forward and inverse morphisms. -/
def mapIso {A B : PNatInverseSystem C}
    (e : (@Pro.lim C _ (OrderDual ℕ+) _ _ _ _).obj A ≅ (@Pro.lim C _ (OrderDual ℕ+) _ _ _ _).obj B) :
    limit (A ⋙ H) ≅ limit (B ⋙ H) where
  hom := map H e.hom
  inv := map H e.inv
  hom_inv_id := by rw [← map_comp, e.hom_inv_id, map_id]
  inv_hom_id := by rw [← map_comp, e.inv_hom_id, map_id]

end CategoryTheory.Pro.ModuleLimit
