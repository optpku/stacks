module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Commutative
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Multiplication
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.NatMonoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSiteTensorUnit
public import ReasLib.CategoryTheory.GradedObject.Monoid
public import ReasLib.CategoryTheory.GradedObject.Total.Monoidal

/-!
# Total algebras of graded algebra sheaves

This file constructs the commutative algebra sheaf obtained by taking the coproduct of the
homogeneous pieces of an ordinarily commutative naturally graded algebra sheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonObj

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.GradedAlgebraSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (O : Sheaf J CommRingCat.{max u v})

/-- The coproduct underlying totalization, for either natural or integer degrees. -/
noncomputable abbrev totalModule {I : Type} [AddMonoid I]
    (A : GradedAlgebraSheaf O I) : ringedSiteModuleCategory J O :=
  ∐ A.toGradedObject

/-- The zero-degree unit followed by its coproduct inclusion. -/
noncomputable def totalUnit {I : Type} [AddMonoid I]
    (A : GradedAlgebraSheaf O I) :
    𝟙_ (ringedSiteModuleCategory J O) ⟶ totalModule O A :=
  (unitIsoTensorUnit (J := J) (𝒪 := O)).inv ≫
    (A 0).unitHomEquiv.symm
      (PresheafOfModules.sectionsMk (fun U => A.one U) (fun {_ _} f => A.map_one f)) ≫
    Sigma.ι A.toGradedObject 0

/-- Multiply two totals by distributing tensor over the two coproducts, multiplying
homogeneous pieces, and including the result in degree `i + j`. No graded monoidal
structure or choice of algebra presentation is needed. -/
noncomputable def totalMultiplication {I : Type} [AddMonoid I]
    (A : GradedAlgebraSheaf O I) :
    tensorObj (totalModule O A) (totalModule O A) ⟶ totalModule O A :=
  (PreservesCoproduct.iso
    ((curriedTensor (ringedSiteModuleCategory J O)).flip.obj (totalModule O A))
    A.toGradedObject).hom ≫
  Limits.Sigma.map (fun i => (PreservesCoproduct.iso
    ((curriedTensor (ringedSiteModuleCategory J O)).obj (A i)) A.toGradedObject).hom) ≫
  Sigma.desc fun i => Sigma.desc fun j =>
    mulHom A i j ≫ Sigma.ι A.toGradedObject (i + j)

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
/-- A homogeneous product in the total is included in the sum of its degrees. -/
@[reassoc]
theorem ι_totalMultiplication {I : Type} [AddMonoid I]
    (A : GradedAlgebraSheaf O I) (i j : I) :
    (Sigma.ι A.toGradedObject i ⊗ₘ Sigma.ι A.toGradedObject j) ≫
        totalMultiplication O A =
      mulHom A i j ≫ Sigma.ι A.toGradedObject (i + j) := by
  let F := ((curriedTensor (ringedSiteModuleCategory J O)).flip.obj (totalModule O A))
  let G := ((curriedTensor (ringedSiteModuleCategory J O)).obj (A i))
  have hi : F.map (Sigma.ι A.toGradedObject i) ≫
      (PreservesCoproduct.iso F A.toGradedObject).hom = Sigma.ι (fun j => F.obj (A.toGradedObject j)) i := by
    apply (cancel_mono (PreservesCoproduct.iso F A.toGradedObject).inv).mp
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [PreservesCoproduct.inv_hom, ι_comp_sigmaComparison]
  have hj : G.map (Sigma.ι A.toGradedObject j) ≫
      (PreservesCoproduct.iso G A.toGradedObject).hom = Sigma.ι (fun k => G.obj (A.toGradedObject k)) j := by
    apply (cancel_mono (PreservesCoproduct.iso G A.toGradedObject).inv).mp
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [PreservesCoproduct.inv_hom, ι_comp_sigmaComparison]
  simp only [totalMultiplication, tensorHom_def', Category.assoc]
  change G.map (Sigma.ι A.toGradedObject j) ≫
    F.map (Sigma.ι A.toGradedObject i) ≫ _ = _
  rw (config := { transparency := .all }) [← Category.assoc (F.map _), hi]
  simp only [Sigma.ι_map_assoc, Sigma.ι_desc]
  rw (config := { transparency := .all }) [← Category.assoc, hj, Sigma.ι_desc]
  rfl


namespace IndexedTotal

variable {I : Type} [AddCommMonoid I] (A : GradedAlgebraSheaf O I) [hcomm : A.IsCommutative]


/-- Total multiplication on sections, induced by the coproduct tensor map. -/
noncomputable def mul (U : Cᵒᵖ) (x y : (totalModule O A).val.obj U) :
    (totalModule O A).val.obj U :=
  ((totalMultiplication O A).val.app U).hom (tensorSection O U x y)

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] hcomm in
/-- Total multiplication is linear in its first argument. -/
theorem mul_smul_left (U : Cᵒᵖ) (r : O.obj.obj U)
    (x y : (totalModule O A).val.obj U) :
    mul O A U (r • x) y = r • mul O A U x y := by
  unfold mul
  change ((totalMultiplication O A).val.app U).hom
    (tensorSectionLinear O _ _ U (r • x) y) = _
  rw [map_smul, LinearMap.smul_apply, map_smul]
  rfl

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] hcomm in
/-- Total multiplication is linear in its second argument. -/
theorem mul_smul_right (U : Cᵒᵖ) (r : O.obj.obj U)
    (x y : (totalModule O A).val.obj U) :
    mul O A U x (r • y) = r • mul O A U x y := by
  unfold mul
  rw [tensorSection_smul_right, map_smul]
  rfl

/-- The unit section comes from the homogeneous degree-zero unit. -/
noncomputable def one (U : Cᵒᵖ) : (totalModule O A).val.obj U :=
  ((Sigma.ι A.toGradedObject 0).val.app U).hom (A.one U)

/-- The sectionwise total product satisfies `mul_assoc`. -/
theorem mul_assoc (U : Cᵒᵖ) : ∀ x y z, mul O A U (mul O A U x y) z = mul O A U x (mul O A U y z) := sorry

/-- The sectionwise total product satisfies `one_mul`. -/
theorem one_mul (U : Cᵒᵖ) : ∀ x, mul O A U (one O A U) x = x := sorry

/-- The sectionwise total product satisfies `mul_one`. -/
theorem mul_one (U : Cᵒᵖ) : ∀ x, mul O A U x (one O A U) = x := sorry

/-- The sectionwise total product satisfies `zero_mul`. -/
theorem zero_mul (U : Cᵒᵖ) : ∀ x, mul O A U 0 x = 0 := by
  intro x
  unfold mul tensorSection
  rw (config := { transparency := .all })
    [TensorProduct.zero_tmul, map_zero, map_zero, map_zero]

/-- The sectionwise total product satisfies `mul_zero`. -/
theorem mul_zero (U : Cᵒᵖ) : ∀ x, mul O A U x 0 = 0 := by
  intro x
  unfold mul tensorSection
  rw (config := { transparency := .all })
    [TensorProduct.tmul_zero, map_zero, map_zero, map_zero]

/-- The sectionwise total product satisfies `left_distrib`. -/
theorem left_distrib (U : Cᵒᵖ) : ∀ x y z, mul O A U x (y + z) = mul O A U x y + mul O A U x z := by
  intro x y z
  unfold mul tensorSection
  rw (config := { transparency := .all })
    [TensorProduct.tmul_add, map_add, map_add, map_add]

/-- The sectionwise total product satisfies `right_distrib`. -/
theorem right_distrib (U : Cᵒᵖ) : ∀ x y z, mul O A U (x + y) z = mul O A U x z + mul O A U y z := by
  intro x y z
  unfold mul tensorSection
  rw (config := { transparency := .all })
    [TensorProduct.add_tmul, map_add, map_add, map_add]

include hcomm in
/-- The sectionwise total product satisfies `mul_comm`. -/
theorem mul_comm (U : Cᵒᵖ) : ∀ x y, mul O A U x y = mul O A U y x := sorry

/-- Ring structure with explicitly specified operations on the coproduct. -/
noncomputable def sectionRing (U : Cᵒᵖ) : CommRing ((totalModule O A).val.obj U) :=
  { (inferInstance : AddCommGroup ((totalModule O A).val.obj U)) with
    mul := mul O A U
    one := one O A U
    mul_assoc := mul_assoc O A U
    one_mul := one_mul O A U
    mul_one := mul_one O A U
    zero_mul := zero_mul O A U
    mul_zero := mul_zero O A U
    left_distrib := left_distrib O A U
    right_distrib := right_distrib O A U
    mul_comm := mul_comm O A U
  }

/-- The total commutative ring on an object of the site. -/
noncomputable def obj (U : Cᵒᵖ) : CommRingCat.{max u v} :=
  @CommRingCat.of ((totalModule O A).val.obj U) (sectionRing O A U)

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] hcomm in
/-- Restriction preserves the degree-zero total unit. -/
theorem map_one {U V : Cᵒᵖ} (f : U ⟶ V) :
    ((totalModule O A).val.map f).hom (one O A U) = one O A V := by
  unfold one
  rw [← PresheafOfModules.naturality_apply, A.map_one]

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] hcomm in
/-- Restriction preserves the coproduct total product. -/
theorem map_mul {U V : Cᵒᵖ} (f : U ⟶ V) (x y : (totalModule O A).val.obj U) :
    ((totalModule O A).val.map f).hom (mul O A U x y) =
      mul O A V (((totalModule O A).val.map f).hom x)
        (((totalModule O A).val.map f).hom y) := by
  unfold mul
  rw [← PresheafOfModules.naturality_apply, tensorSection_map]

/-- The ring homomorphism on sections is the original coproduct restriction map. -/
noncomputable def map {U V : Cᵒᵖ} (f : U ⟶ V) : obj O A U ⟶ obj O A V :=
  CommRingCat.ofHom (R := obj O A U) (S := obj O A V)
    { toFun := fun x => ((totalModule O A).val.map f).hom x
      map_zero' := ((totalModule O A).val.map f).hom.map_zero
      map_one' := map_one O A f
      map_add' := ((totalModule O A).val.map f).hom.map_add
      map_mul' := map_mul O A f }

/-- Identity restriction is the identity ring map. -/
theorem map_id (U : Cᵒᵖ) : map O A (𝟙 U) = 𝟙 (obj O A U) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change ((totalModule O A).val.map (𝟙 U)).hom x = x
  rw [PresheafOfModules.map_id]
  rfl

/-- Composition of restrictions agrees with composition of ring maps. -/
theorem map_comp {U V W : Cᵒᵖ} (f : U ⟶ V) (g : V ⟶ W) :
    map O A (f ≫ g) = map O A f ≫ map O A g := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change ((totalModule O A).val.map (f ≫ g)).hom x =
    ((totalModule O A).val.map g).hom (((totalModule O A).val.map f).hom x)
  exact PresheafOfModules.map_comp_apply _ f g x

/-- The commutative ring presheaf on the coproduct module. -/
noncomputable def presheaf : Cᵒᵖ ⥤ CommRingCat.{max u v} where
  obj := obj O A
  map := fun f => map O A f
  map_id := map_id O A
  map_comp := fun f g => map_comp O A f g

/-- The ring presheaf has the same underlying additive sheaf as the coproduct module. -/
theorem isSheaf : Presheaf.IsSheaf J (presheaf O A) := by
  apply (Presheaf.isSheaf_iff_isSheaf_forget J _ (CategoryTheory.forget CommRingCat)).2
  exact (Presheaf.isSheaf_iff_isSheaf_forget J _ (CategoryTheory.forget AddCommGrpCat)).1
    (totalModule O A).isSheaf

/-- The commutative ring sheaf obtained from the coproduct of homogeneous pieces. -/
noncomputable def sheaf : Sheaf J CommRingCat.{max u v} :=
  ⟨presheaf O A, isSheaf O A⟩

/-- Scalar multiplication of the total unit preserves products. -/
theorem scalar_mul (U : Cᵒᵖ) (r s : O.obj.obj U) :
    (r * s) • one O A U = mul O A U (r • one O A U) (s • one O A U) := by
  rw [mul_smul_left, mul_smul_right, one_mul, mul_smul]

/-- Scalars times the unit give the canonical structure map. -/
noncomputable def scalarMap (U : Cᵒᵖ) : O.obj.obj U ⟶ obj O A U :=
  CommRingCat.ofHom (R := O.obj.obj U) (S := obj O A U)
    { toFun := fun r => r • one O A U
      map_zero' := zero_smul (O.obj.obj U) (one O A U)
      map_one' := one_smul (O.obj.obj U) (one O A U)
      map_add' := fun r s => add_smul r s (one O A U)
      map_mul' := scalar_mul O A U }

/-- Scalar multiplication of the total unit commutes with restriction. -/
theorem scalarMap_naturality {U V : Cᵒᵖ} (f : U ⟶ V) :
    O.obj.map f ≫ scalarMap O A V = scalarMap O A U ≫ map O A f := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change (O.obj.map f).hom r • one O A V =
    ((totalModule O A).val.map f).hom (r • one O A U)
  rw (config := { transparency := .all }) [PresheafOfModules.map_smul, map_one]
  rfl

/-- The canonical total algebra for arbitrary small commutative additive grading,
including integers. Its carrier, multiplication and unit are explicit coproduct data. -/
noncomputable def algebra : Under O :=
  Under.mk (ObjectProperty.homMk
    { app := scalarMap O A
      naturality := fun _ _ f => scalarMap_naturality O A f } : O ⟶ sheaf O A)

/-- The restricted unit module of the total algebra. -/
noncomputable abbrev underlying : ringedSiteModuleCategory J O :=
  (restrictionAlong (algebra O A).hom).obj (unitModule J (algebra O A).right)

/-- Additivity and scalar compatibility for a specified function between bundled modules.
Keeping the two module structures bundled prevents carrier unification from identifying their
scalar actions during elaboration. -/
def CarrierMapLinear {R : Type*} [Ring R] (X Y : ModuleCat R) (f : X → Y) : Prop :=
  (∀ (x y : X), f (x + y) = f x + f y) ∧
    ∀ (r : R) (x : X), f (r • x) = r • f x

/-- Bundle a specified function using its linearity laws. -/
noncomputable def carrierMapHom {R : Type*} [Ring R] (X Y : ModuleCat R)
    (f : X → Y) (h : CarrierMapLinear X Y f) : X ⟶ Y :=
  @ModuleCat.ofHom R _ X Y X.isAddCommGroup X.isModule Y.isAddCommGroup Y.isModule
    { toFun := f
      map_add' := h.1
      map_smul' := h.2 }

/-- The identity on total-section carriers preserves the restricted scalar action. -/
theorem underlying_linear (U : Cᵒᵖ) :
    CarrierMapLinear ((totalModule O A).val.obj U) ((underlying O A).val.obj U)
      (fun x => x) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro r x
  change r • x = mul O A U (r • one O A U) x
  rw (config := { transparency := .all }) [mul_smul_left, one_mul]
  rfl

/-- The identity in the reverse direction preserves the original scalar action. -/
theorem underlying_inv_linear (U : Cᵒᵖ) :
    CarrierMapLinear ((underlying O A).val.obj U) ((totalModule O A).val.obj U)
      (fun x => x) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro r x
  exact (underlying_linear O A U).2 r x |>.symm

/-- The underlying module comparison is the identity on section carriers in both directions. -/
noncomputable def underlyingIso : totalModule O A ≅ underlying O A where
  hom :=
    { val :=
        { app := fun U => carrierMapHom
            ((totalModule O A).val.obj U) ((underlying O A).val.obj U)
            (fun x => x) (underlying_linear O A U)
          naturality := by intros; rfl } }
  inv :=
    { val :=
        { app := fun U => carrierMapHom
            ((underlying O A).val.obj U) ((totalModule O A).val.obj U)
            (fun x => x) (underlying_inv_linear O A U)
          naturality := by intros; rfl } }
  hom_inv_id := by rfl
  inv_hom_id := by rfl

set_option backward.isDefEq.respectTransparency false in
/-- The unit is the inclusion of the degree-zero unit. -/
theorem ι_one (U : Cᵒᵖ) :
    (((Sigma.ι A.toGradedObject 0 ≫ (underlyingIso O A).hom).val.app U).hom
      (A.one U) : (algebra O A).right.obj.obj U) =
      (1 : (algebra O A).right.obj.obj U) := rfl

/-- The total product restricts to the given homogeneous multiplication. -/
theorem ι_mul (U : Cᵒᵖ) (a b : I)
    (x : (A a).val.obj U) (y : (A b).val.obj U) :
    (((Sigma.ι A.toGradedObject (a + b) ≫ (underlyingIso O A).hom).val.app U).hom
      (A.mul U a b x y) : (algebra O A).right.obj.obj U) =
      (fun (x y : (algebra O A).right.obj.obj U) => x * y)
        (((Sigma.ι A.toGradedObject a ≫ (underlyingIso O A).hom).val.app U).hom x)
        (((Sigma.ι A.toGradedObject b ≫ (underlyingIso O A).hom).val.app U).hom y) := by
  change ((Sigma.ι A.toGradedObject (a + b)).val.app U).hom (A.mul U a b x y) =
    mul O A U (((Sigma.ι A.toGradedObject a).val.app U).hom x)
      (((Sigma.ι A.toGradedObject b).val.app U).hom y)
  unfold mul
  rw [← tensorSection_naturality]
  have h := congrArg (fun f => (f.val.app U).hom (tensorSection O U x y))
    (ι_totalMultiplication O A a b)
  simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
    ModuleCat.hom_comp, LinearMap.comp_apply, mulHom_tensorSection] using h.symm

end IndexedTotal

/-- The total commutative algebra of an ordinarily commutative naturally graded algebra sheaf. -/
noncomputable def totalAlgebra
    (A : GradedAlgebraSheaf O ℕ) [A.IsCommutative] : Under O := by
  let s : (A 0).val.sections :=
    PresheafOfModules.sectionsMk (fun U => A.one U) (fun {_ _} f => A.map_one f)
  let one0 : unitModule J O ⟶ A 0 := (A 0).unitHomEquiv.symm s
  let one : 𝟙_ (ringedSiteModuleCategory J O) ⟶ A 0 :=
    (unitIsoTensorUnit (J := J) (𝒪 := O)).inv ≫ one0
  let mon : MonObj A.toGradedObject :=
    GradedObject.Monoidal.monObj A.toGradedObject one (mulHom A)
      (by sorry) (by sorry) (by sorry)
  let comm : @IsCommMonObj _ _ _ _ A.toGradedObject mon := by
    refine { mul_comm := ?_ }
    sorry
  let graded : CommMon (GradedObject ℕ (ringedSiteModuleCategory J O)) :=
    @CommMon.mk _ _ _ _ A.toGradedObject mon comm
  let total : CommMon (ringedSiteModuleCategory J O) :=
    (GradedObject.Total.functor
      (I := ℕ) (C := ringedSiteModuleCategory J O)).mapCommMon.obj graded
  let mulSection (U : Cᵒᵖ) (x y : total.X.val.obj U) : total.X.val.obj U :=
    ((μ[total.X]).val.app U).hom (tensorSection O U x y)
  let oneSection (U : Cᵒᵖ) : total.X.val.obj U :=
    ((η[total.X]).val.app U).hom
      (((unitIsoTensorUnit (J := J) (𝒪 := O)).hom.val.app U).hom (1 : O.obj.obj U))
  let sectionRing (U : Cᵒᵖ) : CommRing (total.X.val.obj U) :=
    { (inferInstance : AddCommGroup (total.X.val.obj U)) with
      mul := mulSection U
      one := oneSection U
      mul_assoc := by sorry
      one_mul := by sorry
      mul_one := by sorry
      zero_mul := by sorry
      mul_zero := by sorry
      left_distrib := by sorry
      right_distrib := by sorry
      mul_comm := by sorry }
  let obj (U : Cᵒᵖ) : CommRingCat.{max u v} :=
    @CommRingCat.of (total.X.val.obj U) (sectionRing U)
  let map {U V : Cᵒᵖ} (f : U ⟶ V) : obj U ⟶ obj V :=
    CommRingCat.ofHom
      { toFun := fun x => (total.X.val.map f).hom x
        map_zero' := by sorry
        map_one' := by sorry
        map_add' := by sorry
        map_mul' := by sorry }
  let presheaf : Cᵒᵖ ⥤ CommRingCat.{max u v} :=
    { obj := obj
      map := fun f => map f
      map_id := by sorry
      map_comp := by sorry }
  let algebraSheaf : Sheaf J CommRingCat.{max u v} :=
    ⟨presheaf, by sorry⟩
  let structureMap : O ⟶ algebraSheaf :=
    ObjectProperty.homMk
      { app := fun U => CommRingCat.ofHom
          { toFun := fun r => r • oneSection U
            map_zero' := by sorry
            map_one' := by sorry
            map_add' := by sorry
            map_mul' := by sorry }
        naturality := by sorry }
  exact Under.mk structureMap

/-- The module underlying the total algebra is the coproduct of its homogeneous pieces. -/
noncomputable def totalUnderlyingModuleIso
    (A : GradedAlgebraSheaf O ℕ) [A.IsCommutative] :
    (GradedObject.Total.functor
        (I := ℕ) (C := ringedSiteModuleCategory J O)).obj A.toGradedObject ≅
      (restrictionAlong (totalAlgebra O A).hom).obj
        (unitModule J (totalAlgebra O A).right) where
  hom :=
    { val :=
        { app := fun U =>
            let X := ((GradedObject.Total.functor
              (I := ℕ) (C := ringedSiteModuleCategory J O)).obj A.toGradedObject).val.obj U
            let Y := ((restrictionAlong (totalAlgebra O A).hom).obj
              (unitModule J (totalAlgebra O A).right)).val.obj U
            @ModuleCat.ofHom _ _ X Y inferInstance inferInstance inferInstance inferInstance
            { toFun := fun x : X => (x : Y)
              map_add' := by sorry
              map_smul' := by sorry }
          naturality := by sorry } }
  inv :=
    { val :=
        { app := fun U =>
            let X := ((restrictionAlong (totalAlgebra O A).hom).obj
              (unitModule J (totalAlgebra O A).right)).val.obj U
            let Y := ((GradedObject.Total.functor
              (I := ℕ) (C := ringedSiteModuleCategory J O)).obj A.toGradedObject).val.obj U
            @ModuleCat.ofHom _ _ X Y inferInstance inferInstance inferInstance inferInstance
            { toFun := fun x : X => (x : Y)
              map_add' := by sorry
              map_smul' := by sorry }
          naturality := by sorry } }
  hom_inv_id := by sorry
  inv_hom_id := by sorry

/-- The comparison with the underlying module carries each homogeneous inclusion to the same
sectionwise inclusion. -/
theorem totalUnderlyingModuleIso_hom_ι
    (A : GradedAlgebraSheaf O ℕ) [A.IsCommutative] (n : ℕ) (U : Cᵒᵖ)
    (x : (A n).val.obj U) :
    (((Sigma.ι A.toGradedObject n ≫ (totalUnderlyingModuleIso O A).hom).val.app U).hom x) =
      ((Sigma.ι A.toGradedObject n).val.app U).hom x := sorry

end SheafOfModules.RingedSite.GradedAlgebraSheaf
