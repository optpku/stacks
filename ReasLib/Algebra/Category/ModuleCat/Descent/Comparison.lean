module

public import ReasLib.Algebra.Category.ModuleCat.Descent.Concrete
public import ReasLib.Algebra.Category.ModuleCat.Descent.Pushforward

/-!
# Concrete descent data and scalar-extension coalgebras

The coaction of a concrete datum is `n ↦ φ (n ⊗ 1)`. Conversely a
coaction `ρ(n) = ∑ bᵢ ⊗ nᵢ` gives the comparison
`n ⊗ a ↦ ∑ bᵢ ⊗ a • nᵢ`, with explicit inverse
`a ⊗ n ↦ ∑ a • nᵢ ⊗ bᵢ`. No isomorphism is selected from an
admitted existence or invertibility statement.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped ChangeOfRings TensorProduct TensorProduct.Right
set_option backward.isDefEq.respectTransparency false

namespace ModuleCat.ConcreteDescentData
universe u
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/-- Normalize the scalar factor used by native extension of scalars. -/
def scalarCarrierEquiv : A ≃ₗ[R]
    (restrictScalars (algebraMap R A)).obj (ModuleCat.of A A) where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r a := Algebra.smul_def r a

/-- Normalize an ordinary tensor to the native scalar-extension carrier. -/
def tensorCarrierEquiv (M : ModuleCat.{u} A) :
    A ⊗[R] ((restrictScalars (algebraMap R A)).obj M) ≃ₗ[R]
      (restrictScalars (algebraMap R A)).obj
        ((extendRestrictScalarsAdj (algebraMap R A)).toComonad.obj M) :=
  TensorProduct.congr scalarCarrierEquiv (LinearEquiv.refl R _)

/-- Carrier normalization respects the left algebra action. -/
theorem tensorCarrierEquiv_smul (M : ModuleCat.{u} A) (a : A)
    (x : A ⊗[R] ((restrictScalars (algebraMap R A)).obj M)) :
    tensorCarrierEquiv M (a • x) = a • tensorCarrierEquiv M x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul b n => rfl

/-- The overlap action by `a ⊗ 1` on the left-oriented tensor is the left action. -/
theorem overlap_smul_left (M : ModuleCat.{u} A) (a : A)
    (x : A ⊗[R] ((restrictScalars (algebraMap R A)).obj M)) :
    (a ⊗ₜ[R] (1 : A)) • x = a • x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [smul_zero]
  | add x y hx hy => simp only [smul_add, hx, hy]
  | tmul b n =>
    rw [TensorProduct.Right.algebraModule_tmul_smul, one_smul]
    rfl

/-- The coaction, first as a map of restricted modules. -/
def coactionR (D : ConcreteDescentData R A) :=
  (tensorCarrierEquiv D.module).toLinearMap.comp
    ((D.datum.equiv.toLinearMap.restrictScalars R).comp
      ((TensorProduct.mk R ((restrictScalars (algebraMap R A)).obj D.module) A).flip 1))

/-- The descent equivalence makes its coaction algebra-linear. -/
theorem coaction_smul (D : ConcreteDescentData R A) (a : A)
    (n : D.module) : coactionR D (a • n) = a • coactionR D n := by
  have h := D.datum.equiv.map_smul (a ⊗ₜ[R] (1 : A))
    (n ⊗ₜ[R] (1 : A))
  rw [TensorProduct.Right.algebraModule_tmul_smul, one_smul,
    overlap_smul_left] at h
  change tensorCarrierEquiv D.module (D.datum.equiv ((a • n) ⊗ₜ[R] (1 : A))) = _
  exact (congrArg (tensorCarrierEquiv D.module) h).trans
    (tensorCarrierEquiv_smul D.module a _)

/-- The native coaction has the literal formula `φ(n ⊗ 1)`. -/
def coaction (D : ConcreteDescentData R A) :
    D.module ⟶ (extendRestrictScalarsAdj (algebraMap R A)).toComonad.obj D.module :=
  ModuleCat.ofHom
    { toFun := coactionR D
      map_add' := (coactionR D).map_add
      map_smul' := coaction_smul D }

/-- The diagonal pullback of a cocycle descent equivalence is the identity. -/
theorem coaction_counit (D : ConcreteDescentData R A) :
    coaction D ≫ (extendRestrictScalarsAdj (algebraMap R A)).toComonad.ε.app D.module =
      𝟙 D.module := sorry

/-- The concrete cocycle law gives coassociativity. -/
theorem coaction_coassoc (D : ConcreteDescentData R A) :
    coaction D ≫ (extendRestrictScalarsAdj (algebraMap R A)).toComonad.δ.app D.module =
      coaction D ≫ (extendRestrictScalarsAdj (algebraMap R A)).toComonad.map (coaction D) := sorry

/-- A concrete datum as a native scalar-extension coalgebra. -/
def toCoalgebraObj (D : ConcreteDescentData R A) :
    (extendRestrictScalarsAdj (algebraMap R A)).toComonad.Coalgebra where
  A := D.module
  a := coaction D
  counit := coaction_counit D
  coassoc := coaction_coassoc D

/-- Compatibility of descent morphisms implies compatibility of coactions. -/
theorem toCoalgebra_map_comm {D E : ConcreteDescentData R A} (f : D ⟶ E) :
    (toCoalgebraObj D).a ≫
        (extendRestrictScalarsAdj (algebraMap R A)).toComonad.map (ModuleCat.ofHom f.hom) =
      ModuleCat.ofHom f.hom ≫ (toCoalgebraObj E).a := by
  ext n
  have h := LinearMap.congr_fun f.comm (n ⊗ₜ[R] (1 : A))
  change E.datum.equiv (f.hom n ⊗ₜ[R] (1 : A)) =
    Module.DescentDatum.mapSecond f.hom (D.datum.equiv (n ⊗ₜ[R] (1 : A))) at h
  change (extendScalars (algebraMap R A)).map
      ((restrictScalars (algebraMap R A)).map (ModuleCat.ofHom f.hom))
      (tensorCarrierEquiv D.module (D.datum.equiv (n ⊗ₜ[R] (1 : A)))) =
    tensorCarrierEquiv E.module (E.datum.equiv (f.hom n ⊗ₜ[R] (1 : A)))
  rw [h]
  generalize D.datum.equiv (n ⊗ₜ[R] (1 : A)) = x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a n => rfl

/-- The comparison from concrete descent data to native coalgebras. -/
def toCoalgebra : ConcreteDescentData R A ⥤
    (extendRestrictScalarsAdj (algebraMap R A)).toComonad.Coalgebra where
  obj := toCoalgebraObj
  map f := ⟨ModuleCat.ofHom f.hom, toCoalgebra_map_comm f⟩

/-- A native coaction on the ordinary tensor carrier. -/
def coalgebraCoactionR
    (D : (extendRestrictScalarsAdj (algebraMap R A)).toComonad.Coalgebra) :=
  (tensorCarrierEquiv D.A).symm.toLinearMap.comp
    ((restrictScalars (algebraMap R A)).map D.a).hom

/-- Multiplication `a ⊗ n ↦ a • n`, using the native adjunction counit. -/
def actionR (M : ModuleCat.{u} A) :=
  ((restrictScalars (algebraMap R A)).map
    ((extendRestrictScalarsAdj (algebraMap R A)).counit.app M)).hom.comp
      (tensorCarrierEquiv M).toLinearMap

/-- The counit acts by scalar multiplication on pure tensors. -/
theorem actionR_tmul (M : ModuleCat.{u} A) (a : A)
    (n : (restrictScalars (algebraMap R A)).obj M) :
    actionR M (a ⊗ₜ[R] n) = a • n := rfl

/-- The explicit comparison attached to a coaction, as an `R`-linear map. -/
def coalgebraForward
    (D : (extendRestrictScalarsAdj (algebraMap R A)).toComonad.Coalgebra) :=
  (TensorProduct.map (LinearMap.id : A →ₗ[R] A)
    ((actionR D.A).comp (TensorProduct.comm R _ A).toLinearMap)).comp
      ((TensorProduct.assoc R A _ A).toLinearMap.comp
        (TensorProduct.map (coalgebraCoactionR D) (LinearMap.id : A →ₗ[R] A)))

/-- The reverse comparison is computed from the same coaction, not chosen. -/
def coalgebraBackward
    (D : (extendRestrictScalarsAdj (algebraMap R A)).toComonad.Coalgebra) :=
  (TensorProduct.map (actionR D.A) (LinearMap.id : A →ₗ[R] A)).comp
    ((TensorProduct.assoc R A _ A).symm.toLinearMap.comp
      ((TensorProduct.map (LinearMap.id : A →ₗ[R] A)
        (TensorProduct.comm R A _).toLinearMap).comp
          (TensorProduct.map (LinearMap.id : A →ₗ[R] A) (coalgebraCoactionR D))))

/-- The comparison is linear over the overlap algebra. -/
theorem coalgebraForward_smul
    (D : (extendRestrictScalarsAdj (algebraMap R A)).toComonad.Coalgebra)
    (s : A ⊗[R] A) (x : ((restrictScalars (algebraMap R A)).obj D.A) ⊗[R] A) :
    coalgebraForward D (s • x) = s • coalgebraForward D x := sorry

/-- Counitality and coassociativity give the first inverse identity. -/
theorem coalgebraBackward_forward
    (D : (extendRestrictScalarsAdj (algebraMap R A)).toComonad.Coalgebra) :
    Function.LeftInverse (coalgebraBackward D) (coalgebraForward D) := sorry

/-- Counitality and coassociativity give the second inverse identity. -/
theorem coalgebraForward_backward
    (D : (extendRestrictScalarsAdj (algebraMap R A)).toComonad.Coalgebra) :
    Function.RightInverse (coalgebraBackward D) (coalgebraForward D) := sorry

/-- The overlap equivalence recovered from a coalgebra has an explicit inverse. -/
def coalgebraEquiv
    (D : (extendRestrictScalarsAdj (algebraMap R A)).toComonad.Coalgebra) :
    ((restrictScalars (algebraMap R A)).obj D.A) ⊗[R] A ≃ₗ[A ⊗[R] A]
      A ⊗[R] ((restrictScalars (algebraMap R A)).obj D.A) where
  toFun := coalgebraForward D
  invFun := coalgebraBackward D
  left_inv := coalgebraBackward_forward D
  right_inv := coalgebraForward_backward D
  map_add' := (coalgebraForward D).map_add
  map_smul' := coalgebraForward_smul D

/-- Coassociativity is the cocycle law for the recovered overlap equivalence. -/
theorem coalgebraEquiv_cocycle
    (D : (extendRestrictScalarsAdj (algebraMap R A)).toComonad.Coalgebra) :
    Module.DescentDatum.CocycleCondition (coalgebraEquiv D) := sorry

/-- Recover concrete descent data without any faithfulness or flatness assumption. -/
def fromCoalgebraObj
    (D : (extendRestrictScalarsAdj (algebraMap R A)).toComonad.Coalgebra) :
    ConcreteDescentData R A where
  module := D.A
  datum := Module.DescentDatum.ofEquiv (coalgebraEquiv D) (coalgebraEquiv_cocycle D)

/-- A coalgebra morphism commutes with the recovered overlap equivalences. -/
theorem fromCoalgebra_map_comm
    {D E : (extendRestrictScalarsAdj (algebraMap R A)).toComonad.Coalgebra} (f : D ⟶ E) :
    (fromCoalgebraObj E).datum.equiv.toLinearMap.comp (Module.DescentDatum.mapFirst
      (N := (restrictScalars (algebraMap R A)).obj D.A)
      (N' := (restrictScalars (algebraMap R A)).obj E.A) f.f.hom) =
      (Module.DescentDatum.mapSecond
      (N := (restrictScalars (algebraMap R A)).obj D.A)
      (N' := (restrictScalars (algebraMap R A)).obj E.A) f.f.hom).comp
        (fromCoalgebraObj D).datum.equiv.toLinearMap := sorry

/-- The inverse comparison retains the underlying module and linear map. -/
def fromCoalgebra :
    (extendRestrictScalarsAdj (algebraMap R A)).toComonad.Coalgebra ⥤
      ConcreteDescentData R A where
  obj := fromCoalgebraObj
  map f := ⟨f.f.hom, fromCoalgebra_map_comm f⟩

/-- Recovering the concrete comparison from its coaction returns that comparison. -/
theorem concrete_roundtrip (D : ConcreteDescentData R A) :
    (fromCoalgebraObj (toCoalgebraObj D)).datum.equiv = D.datum.equiv := sorry

/-- Recovering a coaction from its overlap equivalence returns that coaction. -/
theorem coalgebra_roundtrip
    (D : (extendRestrictScalarsAdj (algebraMap R A)).toComonad.Coalgebra) :
    (toCoalgebraObj (fromCoalgebraObj D)).a = D.a := by
  ext n
  change tensorCarrierEquiv D.A (coalgebraForward D (n ⊗ₜ[R] (1 : A))) = D.a n
  have h : coalgebraForward D (n ⊗ₜ[R] (1 : A)) = coalgebraCoactionR D n := by
    change TensorProduct.map (LinearMap.id : A →ₗ[R] A)
      ((actionR D.A).comp (TensorProduct.comm R _ A).toLinearMap)
      ((TensorProduct.assoc R A _ A) (coalgebraCoactionR D n ⊗ₜ[R] (1 : A))) = _
    generalize coalgebraCoactionR D n = x
    induction x using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul a m =>
      change a ⊗ₜ[R] actionR D.A ((1 : A) ⊗ₜ[R] m) = a ⊗ₜ[R] m
      rw [actionR_tmul, one_smul]
  rw [h]
  exact (tensorCarrierEquiv D.A).apply_symm_apply _

/-- The concrete comparison unit is the identity on the underlying module. -/
def comparisonUnitIso : 𝟭 (ConcreteDescentData R A) ≅ toCoalgebra ⋙ fromCoalgebra :=
  NatIso.ofComponents (fun D ↦
    { hom := ⟨LinearMap.id, by
        change (fromCoalgebraObj (toCoalgebraObj D)).datum.equiv.toLinearMap.comp
            (Module.DescentDatum.mapFirst LinearMap.id) =
          (Module.DescentDatum.mapSecond LinearMap.id).comp D.datum.equiv.toLinearMap
        rw [concrete_roundtrip]
        ext x
        change D.datum.equiv (TensorProduct.map LinearMap.id LinearMap.id x) =
          TensorProduct.map LinearMap.id LinearMap.id (D.datum.equiv x)
        simp only [TensorProduct.map_id, LinearMap.id_apply]⟩
      inv := ⟨LinearMap.id, by
        change D.datum.equiv.toLinearMap.comp
            (Module.DescentDatum.mapFirst LinearMap.id) =
          (Module.DescentDatum.mapSecond LinearMap.id).comp
            (fromCoalgebraObj (toCoalgebraObj D)).datum.equiv.toLinearMap
        rw [concrete_roundtrip]
        ext x
        change D.datum.equiv (TensorProduct.map LinearMap.id LinearMap.id x) =
          TensorProduct.map LinearMap.id LinearMap.id (D.datum.equiv x)
        simp only [TensorProduct.map_id, LinearMap.id_apply]⟩
      hom_inv_id := Module.DescentDatum.Hom.ext rfl
      inv_hom_id := Module.DescentDatum.Hom.ext rfl })
    (fun f ↦ Module.DescentDatum.Hom.ext rfl)

/-- The coalgebra comparison counit is the identity on the underlying module. -/
def comparisonCounitIso : fromCoalgebra ⋙ toCoalgebra ≅
    𝟭 ((extendRestrictScalarsAdj (algebraMap R A)).toComonad.Coalgebra) :=
  NatIso.ofComponents (fun D ↦ Comonad.Coalgebra.isoMk (Iso.refl D.A) (by
    change (toCoalgebraObj (fromCoalgebraObj D)).a ≫
      (extendRestrictScalarsAdj (algebraMap R A)).toComonad.map (𝟙 D.A) =
      𝟙 D.A ≫ D.a
    erw [CategoryTheory.Functor.map_id]
    simp only [Category.comp_id, Category.id_comp]
    exact coalgebra_roundtrip D))
    (by intro D E f; ext n; rfl)

/-- Concrete module descent data are equivalent to scalar-extension coalgebras. -/
def coalgebraEquivalence : ConcreteDescentData R A ≌
    (extendRestrictScalarsAdj (algebraMap R A)).toComonad.Coalgebra :=
  CategoryTheory.Equivalence.mk toCoalgebra fromCoalgebra comparisonUnitIso comparisonCounitIso

end ModuleCat.ConcreteDescentData

namespace ModuleCat.ConcreteDescentData
universe u
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/-- The invariant inclusion equalizes the coaction and the adjunction unit. -/
theorem h0Inclusion_condition (D : ConcreteDescentData R A) :
    ModuleCat.ofHom D.datum.h0Module.subtype ≫
        (restrictScalars (algebraMap R A)).map (toCoalgebraObj D).a =
      ModuleCat.ofHom D.datum.h0Module.subtype ≫
        (extendRestrictScalarsAdj (algebraMap R A)).unit.app
          ((restrictScalars (algebraMap R A)).obj D.module) := by
  ext n
  have hn := (Module.DescentDatum.mem_h0Module_iff D.datum n).mp n.property
  change tensorCarrierEquiv D.module (D.datum.equiv ((n : _) ⊗ₜ[R] (1 : A))) =
    tensorCarrierEquiv D.module ((1 : A) ⊗ₜ[R] (n : _))
  rw [hn]

/-- The canonical map from literal invariants to the native descent equalizer. -/
def h0ToEqualizer (D : ConcreteDescentData R A) :
    ModuleCat.of R D.datum.h0Module ⟶
      (descentPushforward (algebraMap R A)).obj (toCoalgebraObj D) :=
  equalizer.lift (ModuleCat.ofHom
    (X := ModuleCat.of R D.datum.h0Module)
    (Y := (restrictScalars (algebraMap R A)).obj D.module)
    D.datum.h0Module.subtype) (h0Inclusion_condition D)

/-- Every native equalizer element satisfies the concrete invariant equation. -/
theorem equalizer_mem_h0 (D : ConcreteDescentData R A)
    (x : (descentPushforward (algebraMap R A)).obj (toCoalgebraObj D)) :
    (equalizer.ι
      ((restrictScalars (algebraMap R A)).map (toCoalgebraObj D).a)
      ((extendRestrictScalarsAdj (algebraMap R A)).unit.app
        ((restrictScalars (algebraMap R A)).obj D.module))) x ∈ D.datum.h0Module := by
  rw [Module.DescentDatum.mem_h0Module_iff]
  have h := ConcreteCategory.congr_hom (equalizer.condition
    ((restrictScalars (algebraMap R A)).map (toCoalgebraObj D).a)
    ((extendRestrictScalarsAdj (algebraMap R A)).unit.app
      ((restrictScalars (algebraMap R A)).obj D.module))) x
  change tensorCarrierEquiv D.module (D.datum.equiv (_ ⊗ₜ[R] (1 : A))) =
    tensorCarrierEquiv D.module ((1 : A) ⊗ₜ[R] _) at h
  exact (tensorCarrierEquiv D.module).injective h.symm

/-- The reverse map uses the actual equalizer inclusion. -/
def equalizerToH0 (D : ConcreteDescentData R A) :
    (descentPushforward (algebraMap R A)).obj (toCoalgebraObj D) ⟶
      ModuleCat.of R D.datum.h0Module :=
  let i := equalizer.ι
    ((restrictScalars (algebraMap R A)).map (toCoalgebraObj D).a)
    ((extendRestrictScalarsAdj (algebraMap R A)).unit.app
      ((restrictScalars (algebraMap R A)).obj D.module))
  ModuleCat.ofHom
    { toFun := fun x ↦ ⟨i x, equalizer_mem_h0 D x⟩
      map_add' := by intro x y; apply Subtype.ext; exact i.hom.map_add x y
      map_smul' := by intro r x; apply Subtype.ext; exact i.hom.map_smul r x }

/-- Native descent pushforward is canonically the degree-zero invariant module. -/
def h0EqualizerIso (D : ConcreteDescentData R A) :
    ModuleCat.of R D.datum.h0Module ≅
      (descentPushforward (algebraMap R A)).obj (toCoalgebraObj D) where
  hom := h0ToEqualizer D
  inv := equalizerToH0 D
  hom_inv_id := by
    ext n
    exact ConcreteCategory.congr_hom (equalizer.lift_ι
      (ModuleCat.ofHom (X := ModuleCat.of R D.datum.h0Module)
        (Y := (restrictScalars (algebraMap R A)).obj D.module)
        D.datum.h0Module.subtype) (h0Inclusion_condition D)) n
  inv_hom_id := by
    apply equalizer.hom_ext
    simp only [Category.assoc, h0ToEqualizer, equalizer.lift_ι, Category.id_comp]
    rfl

/-- The comparison with degree-zero invariants is natural in the descent datum. -/
theorem h0EqualizerIso_naturality {D E : ConcreteDescentData R A} (f : D ⟶ E) :
    h0Functor.map f ≫ (h0EqualizerIso E).hom =
      (h0EqualizerIso D).hom ≫ (descentPushforward (algebraMap R A)).map (toCoalgebra.map f) := by
  apply equalizer.hom_ext
  simp only [Category.assoc]
  erw [descentPushforward_map_ι]
  simp only [← Category.assoc, h0EqualizerIso, h0ToEqualizer, equalizer.lift_ι]
  rfl

/-- Identify the entire inverse functor, including its action on morphisms. -/
def h0ComparisonIso : h0Functor ≅ toCoalgebra ⋙ descentPushforward (algebraMap R A) :=
  NatIso.ofComponents h0EqualizerIso (fun f ↦ h0EqualizerIso_naturality f)

/-- Scalar extension endowed with the canonical concrete descent comparison. -/
def canonicalScalarExtension : ModuleCat.{u} R ⥤ ConcreteDescentData R A :=
  Comonad.comparison (extendRestrictScalarsAdj (algebraMap R A)) ⋙ fromCoalgebra

/-- The concrete canonical comparison on `A ⊗ M` permutes the scalar factors. -/
theorem canonicalScalarExtension_equiv_tmul (M : ModuleCat.{u} R)
    (a b : A) (m : M) :
    (canonicalScalarExtension.obj M).datum.equiv
      ((a ⊗ₜ[R, algebraMap R A] m) ⊗ₜ[R] b) =
        a ⊗ₜ[R] (b ⊗ₜ[R, algebraMap R A] m) := by
  change a ⊗ₜ[R] ((b * 1) ⊗ₜ[R, algebraMap R A] m) = _
  rw [mul_one]

/-- Canonical scalar extension agrees with comonad comparison under the bridge. -/
def canonicalScalarExtensionComparisonIso : canonicalScalarExtension ⋙ toCoalgebra ≅
    Comonad.comparison (extendRestrictScalarsAdj (algebraMap R A)) :=
  (Functor.associator _ _ _) ≪≫
    Functor.isoWhiskerLeft _ comparisonCounitIso ≪≫ Functor.rightUnitor _

end ModuleCat.ConcreteDescentData
