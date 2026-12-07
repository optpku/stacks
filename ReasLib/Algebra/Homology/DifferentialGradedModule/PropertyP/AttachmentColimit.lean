module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.AttachmentTower
public import Mathlib.Algebra.Colimit.DirectLimit

/-!
# Private proposal: the quotient colimit of the actual attachment tower

The carrier is the direct sum of stage carriers modulo the image of `id - shift`.
All descents specify their functions before the well-definedness laws.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open CategoryTheory CategoryTheory.Limits

namespace DifferentialGradedModule.PropertyP.PrivateConstruction

variable {R : Type u} [CommRing R] {A : CochainDGAlgebra.{u, v} R}

/-- The actual direct sum of the actual stages. -/
abbrev towerSum (M : DifferentialGradedModule.{u, v} A) :
    DifferentialGradedModule.{u, v} A :=
  Coproduct.obj (fun k : ℕ ↦ (stage M k).obj)

/-- Include one stage into the actual direct sum. -/
def sumInclusion (M : DifferentialGradedModule.{u, v} A) (k : ℕ) :
    (stage M k).obj ⟶ towerSum M :=
  Coproduct.ι (fun k : ℕ ↦ (stage M k).obj) k

/-- The shift on the direct sum is induced by the tower's actual transition maps. -/
def sumShift (M : DifferentialGradedModule.{u, v} A) : towerSum M ⟶ towerSum M :=
  Coproduct.desc (fun k : ℕ ↦ (stage M k).obj)
    (fun k ↦ step M k ≫ sumInclusion M (k + 1))

/-- Relations identifying a stage element with its image in the next stage. -/
def transitionRelations (M : DifferentialGradedModule.{u, v} A) (n : ℤ) :
    Submodule R ((towerSum M).X n) :=
  LinearMap.range (LinearMap.id - (sumShift M).hom n)

/-- The degreewise quotient carrier of the sequential colimit. -/
abbrev colimitDegree (M : DifferentialGradedModule.{u, v} A) (n : ℤ) : ModuleCat.{v} R :=
  ModuleCat.of R ((towerSum M).X n ⧸ transitionRelations M n)

/-- The actual projection from the direct sum to the quotient. -/
def quotientLinear (M : DifferentialGradedModule.{u, v} A) (n : ℤ) :
    (towerSum M).X n →ₗ[R] colimitDegree M n :=
  (transitionRelations M n).mkQ

/-- The quotient differential descends the coordinatewise stage differential. -/
def colimitDifferential (M : DifferentialGradedModule.{u, v} A) (n : ℤ) :
    colimitDegree M n →ₗ[R] colimitDegree M (n + 1) :=
  (transitionRelations M n).liftQ
    ((quotientLinear M (n + 1)).comp ((towerSum M).d n)) (by
      rintro y ⟨x, rfl⟩
      apply (Submodule.Quotient.mk_eq_zero (transitionRelations M (n + 1))).2
      refine ⟨(towerSum M).d n x, ?_⟩
      change (towerSum M).d n x - (sumShift M).hom (n + 1) ((towerSum M).d n x) =
        (towerSum M).d n (x - (sumShift M).hom n x)
      rw [map_sub, (sumShift M).comm_d])

/-- The actual balanced action on a raw direct-sum element, followed by quotient projection. -/
def rawQuotientAction (M : DifferentialGradedModule.{u, v} A) (p i : ℤ) :
    (towerSum M).X p →ₗ[R] A.X i →ₗ[R] colimitDegree M (p + i) where
  toFun x := (quotientLinear M (p + i)).comp ((towerSum M).smul p i x)
  map_add' := by
    intro x y
    ext a
    change (quotientLinear M (p + i)) ((towerSum M).smul p i (x + y) a) =
      (quotientLinear M (p + i)) ((towerSum M).smul p i x a) +
        (quotientLinear M (p + i)) ((towerSum M).smul p i y a)
    rw [(towerSum M).smul p i |>.map_add x y, LinearMap.add_apply, map_add]
  map_smul' := by
    intro r x
    ext a
    change (quotientLinear M (p + i)) ((towerSum M).smul p i (r • x) a) =
      r • (quotientLinear M (p + i)) ((towerSum M).smul p i x a)
    rw [(towerSum M).smul p i |>.map_smul r x, LinearMap.smul_apply, map_smul]

/-- The quotient right action descends the coordinatewise right action of the stages. -/
def colimitAction (M : DifferentialGradedModule.{u, v} A) (p i : ℤ) :
    colimitDegree M p →ₗ[R] A.X i →ₗ[R] colimitDegree M (p + i) :=
  (transitionRelations M p).liftQ (rawQuotientAction M p i) (by
    rintro y ⟨x, rfl⟩
    ext a
    apply (Submodule.Quotient.mk_eq_zero (transitionRelations M (p + i))).2
    refine ⟨(towerSum M).smul p i x a, ?_⟩
    change (towerSum M).smul p i x a -
        (sumShift M).hom (p + i) ((towerSum M).smul p i x a) =
      (towerSum M).smul p i (x - (sumShift M).hom p x) a
    rw [(towerSum M).smul p i |>.map_sub x ((sumShift M).hom p x),
      LinearMap.sub_apply, (sumShift M).comm_smul])

/-- The quotient differential computes on every raw representative. -/
@[simp] theorem colimitDifferential_quotientLinear
    (M : DifferentialGradedModule.{u, v} A) (n : ℤ) (x : (towerSum M).X n) :
    colimitDifferential M n (quotientLinear M n x) =
      quotientLinear M (n + 1) ((towerSum M).d n x) := rfl

/-- The quotient action computes on every raw representative. -/
@[simp] theorem colimitAction_quotientLinear
    (M : DifferentialGradedModule.{u, v} A) (p i : ℤ)
    (x : (towerSum M).X p) (a : A.X i) :
    colimitAction M p i (quotientLinear M p x) a =
      quotientLinear M (p + i) ((towerSum M).smul p i x a) := rfl

/-- Projection commutes with transport between equal homogeneous degrees. -/
theorem quotientLinear_cast (M : DifferentialGradedModule.{u, v} A)
    {p q : ℤ} (h : p = q) (x : (towerSum M).X p) :
    quotientLinear M q (cast (congrArg (fun n ↦ ((towerSum M).X n : Type v)) h) x) =
      cast (congrArg (fun n ↦ (colimitDegree M n : Type v)) h) (quotientLinear M p x) := by
  subst q
  rfl

/-- The actual omega-stage DG module, with quotient differential and right `A`-action. -/
def omegaObj (M : DifferentialGradedModule.{u, v} A) :
    DifferentialGradedModule.{u, v} A where
  X := colimitDegree M
  d := colimitDifferential M
  smul := colimitAction M
  d_sq := by
    intro n x
    refine Quotient.inductionOn x ?_
    intro y
    change colimitDifferential M (n + 1)
      (colimitDifferential M n (quotientLinear M n y)) = 0
    rw [colimitDifferential_quotientLinear, colimitDifferential_quotientLinear,
      (towerSum M).d_sq, map_zero]
  smul_one := by
    intro r p x
    refine Quotient.inductionOn x ?_
    intro y
    change colimitAction M p 0 (quotientLinear M p y) (r • A.one) =
      cast (DifferentialGradedModule.zeroActionTarget (M := colimitDegree M) p)
        (r • quotientLinear M p y)
    rw [colimitAction_quotientLinear, (towerSum M).smul_one]
    rw [← (quotientLinear M p).map_smul r y]
    exact quotientLinear_cast M (add_zero p).symm (r • y)
  smul_mul := by
    intro p i j x a b
    refine Quotient.inductionOn x ?_
    intro y
    change colimitAction M p (i + j) (quotientLinear M p y) (A.mul i j a b) =
      cast (DifferentialGradedModule.mulActionTarget (M := colimitDegree M) p i j)
        (colimitAction M (p + i) j (colimitAction M p i (quotientLinear M p y) a) b)
    rw [colimitAction_quotientLinear, (towerSum M).smul_mul]
    rw [colimitAction_quotientLinear, colimitAction_quotientLinear]
    exact quotientLinear_cast M (add_assoc p i j)
      ((towerSum M).smul (p + i) j ((towerSum M).smul p i y a) b)
  comm_d := by
    intro p i x a
    refine Quotient.inductionOn x ?_
    intro y
    change colimitDifferential M (p + i)
      (colimitAction M p i (quotientLinear M p y) a) =
      cast (DifferentialGradedModule.dLeftActionTarget (M := colimitDegree M) p i)
        (colimitAction M (p + 1) i (colimitDifferential M p (quotientLinear M p y)) a) +
        (p.negOnePow : R) •
          cast (DifferentialGradedModule.dRightActionTarget (M := colimitDegree M) p i)
            (colimitAction M p (i + 1) (quotientLinear M p y) (A.d i a))
    rw [colimitAction_quotientLinear, colimitDifferential_quotientLinear,
      (towerSum M).comm_d, map_add, map_smul]
    rw [colimitDifferential_quotientLinear, colimitAction_quotientLinear,
      colimitAction_quotientLinear]
    exact congrArg₂ (fun x y ↦ x + (p.negOnePow : R) • y)
        (quotientLinear_cast M (by omega : (p + 1) + i = p + i + 1)
          ((towerSum M).smul (p + 1) i ((towerSum M).d p y) a))
        (quotientLinear_cast M (add_assoc p i 1).symm
          ((towerSum M).smul p (i + 1) y (A.d i a)))

/-- The actual quotient map as a DG morphism. -/
def sumToOmega (M : DifferentialGradedModule.{u, v} A) : towerSum M ⟶ omegaObj M where
  hom := quotientLinear M
  comm_d _ _ := rfl
  comm_smul _ _ _ _ := rfl

/-- The cocone injection is stage inclusion followed by the actual quotient map. -/
def omegaι (M : DifferentialGradedModule.{u, v} A) (k : ℕ) :
    (stage M k).obj ⟶ omegaObj M :=
  sumInclusion M k ≫ sumToOmega M

/-- Projection identifies a raw element with its shifted image. -/
theorem quotientLinear_shift (M : DifferentialGradedModule.{u, v} A) (n : ℤ)
    (x : (towerSum M).X n) :
    quotientLinear M n ((sumShift M).hom n x) = quotientLinear M n x := by
  have h : quotientLinear M n (x - (sumShift M).hom n x) = 0 :=
    (Submodule.Quotient.mk_eq_zero (transitionRelations M n)).2 ⟨x, rfl⟩
  rw [map_sub] at h
  exact (sub_eq_zero.mp h).symm

/-- The quotient map coequalizes the shift. -/
theorem sumShift_sumToOmega (M : DifferentialGradedModule.{u, v} A) :
    sumShift M ≫ sumToOmega M = sumToOmega M := by
  apply DifferentialGradedModule.hom_ext
  exact quotientLinear_shift M

/-- The specified omega cocone commutes with the actual transition maps. -/
theorem step_omegaι (M : DifferentialGradedModule.{u, v} A) (k : ℕ) :
    step M k ≫ omegaι M (k + 1) = omegaι M k := by
  have h : sumInclusion M k ≫ sumShift M = step M k ≫ sumInclusion M (k + 1) :=
    Coproduct.ι_desc _ _ k
  change step M k ≫ (sumInclusion M (k + 1) ≫ sumToOmega M) = _
  rw [← Category.assoc, ← h, Category.assoc, sumShift_sumToOmega]
  rfl

/-- Maps out of the quotient are determined by their restrictions to all stages. -/
theorem omega_hom_ext (M N : DifferentialGradedModule.{u, v} A)
    (f g : omegaObj M ⟶ N)
    (h : ∀ k, omegaι M k ≫ f = omegaι M k ≫ g) : f = g := by
  have hs : sumToOmega M ≫ f = sumToOmega M ≫ g := by
    apply Coproduct.hom_ext
    intro k
    exact h k
  apply DifferentialGradedModule.hom_ext
  intro n x
  refine Quotient.inductionOn x ?_
  intro y
  exact congrArg (fun t ↦ t.hom n y) hs

/-- A compatible family on the stages coequalizes the direct-sum shift. -/
theorem sumShift_desc (M N : DifferentialGradedModule.{u, v} A)
    (f : ∀ k, (stage M k).obj ⟶ N)
    (hf : ∀ k, step M k ≫ f (k + 1) = f k) :
    sumShift M ≫ Coproduct.desc (fun k ↦ (stage M k).obj) f =
      Coproduct.desc (fun k ↦ (stage M k).obj) f := by
  apply Coproduct.hom_ext
  intro k
  change Coproduct.ι _ k ≫ (sumShift M ≫ Coproduct.desc _ f) = _
  rw [← Category.assoc, sumShift, Coproduct.ι_desc, Category.assoc,
    sumInclusion, Coproduct.ι_desc, Coproduct.ι_desc]
  exact hf k

/-- A map coequalizing the shift kills the displayed generating relations. -/
theorem transitionRelations_le_ker (M N : DifferentialGradedModule.{u, v} A)
    (g : towerSum M ⟶ N) (hg : sumShift M ≫ g = g) (n : ℤ) :
    transitionRelations M n ≤ LinearMap.ker (g.hom n) := by
  rintro y ⟨x, rfl⟩
  change g.hom n (x - (sumShift M).hom n x) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr (congrArg (fun f ↦ f.hom n x) hg).symm

/-- Extend the compatible stage augmentations over the direct sum. -/
def sumπ (M : DifferentialGradedModule.{u, v} A) : towerSum M ⟶ M :=
  Coproduct.desc (fun k : ℕ ↦ (stage M k).obj) (fun k ↦ (stage M k).π)

/-- The actual augmentation `P(M) → M` is the quotient descent of the stage augmentations. -/
def omegaπ (M : DifferentialGradedModule.{u, v} A) : omegaObj M ⟶ M where
  hom n := (transitionRelations M n).liftQ ((sumπ M).hom n)
    (transitionRelations_le_ker M M (sumπ M)
      (sumShift_desc M M (fun k ↦ (stage M k).π) (step_π M)) n)
  comm_d := by
    intro n x
    refine Quotient.inductionOn x ?_
    intro y
    exact (sumπ M).comm_d n y
  comm_smul := by
    intro p i x a
    refine Quotient.inductionOn x ?_
    intro y
    exact (sumπ M).comm_smul p i y a

/-- The direct-sum map induced by all finite-stage comparisons. -/
def sumMap {M N : DifferentialGradedModule.{u, v} A} (f : M ⟶ N) :
    towerSum M ⟶ towerSum N :=
  Coproduct.desc (fun k : ℕ ↦ (stage M k).obj)
    (fun k ↦ (stageMap f k).hom ≫ sumInclusion N k)

/-- Finite-stage naturality makes the direct-sum comparison commute with the shift. -/
theorem sumShift_sumMap {M N : DifferentialGradedModule.{u, v} A} (f : M ⟶ N) :
    sumShift M ≫ sumMap f = sumMap f ≫ sumShift N := by
  apply Coproduct.hom_ext
  intro k
  simp only [sumShift, sumMap, sumInclusion, Coproduct.ι_desc_assoc,
    Coproduct.ι_desc, Category.assoc]
  rw [← Category.assoc, step_naturality, Category.assoc]

/-- The actual functorial map on the omega-stage quotients. -/
def omegaMap {M N : DifferentialGradedModule.{u, v} A} (f : M ⟶ N) :
    omegaObj M ⟶ omegaObj N where
  hom n := (transitionRelations M n).liftQ
    ((quotientLinear N n).comp ((sumMap f).hom n))
    (transitionRelations_le_ker M (omegaObj N) (sumMap f ≫ sumToOmega N) (by
      rw [← Category.assoc, sumShift_sumMap, Category.assoc, sumShift_sumToOmega]) n)
  comm_d := by
    intro n x
    refine Quotient.inductionOn x ?_
    intro y
    exact (sumMap f ≫ sumToOmega N).comm_d n y
  comm_smul := by
    intro p i x a
    refine Quotient.inductionOn x ?_
    intro y
    exact (sumMap f ≫ sumToOmega N).comm_smul p i y a

/-- Explicit quotient descent of any compatible family of DG maps out of the stages. -/
def omegaDesc (M N : DifferentialGradedModule.{u, v} A)
    (f : ∀ k, (stage M k).obj ⟶ N)
    (hf : ∀ k, step M k ≫ f (k + 1) = f k) : omegaObj M ⟶ N where
  hom n := (transitionRelations M n).liftQ
    ((Coproduct.desc (fun k : ℕ ↦ (stage M k).obj) f).hom n)
    (transitionRelations_le_ker M N _ (sumShift_desc M N f hf) n)
  comm_d := by
    intro n x
    refine Quotient.inductionOn x ?_
    intro y
    exact (Coproduct.desc (fun k ↦ (stage M k).obj) f).comm_d n y
  comm_smul := by
    intro p i x a
    refine Quotient.inductionOn x ?_
    intro y
    exact (Coproduct.desc (fun k ↦ (stage M k).obj) f).comm_smul p i y a

/-- Functorial comparison restricts to the specified finite-stage comparison. -/
theorem omegaι_omegaMap {M N : DifferentialGradedModule.{u, v} A}
    (f : M ⟶ N) (k : ℕ) :
    omegaι M k ≫ omegaMap f = (stageMap f k).hom ≫ omegaι N k := by
  have h := Coproduct.ι_desc (fun k ↦ (stage M k).obj)
    (fun k ↦ (stageMap f k).hom ≫ sumInclusion N k) k
  apply DifferentialGradedModule.hom_ext
  intro n x
  exact congrArg (quotientLinear N n) (congrArg (fun t ↦ t.hom n x) h)

/-- Descent restricts to its supplied family on every stage. -/
theorem omegaι_omegaDesc (M N : DifferentialGradedModule.{u, v} A)
    (f : ∀ k, (stage M k).obj ⟶ N)
    (hf : ∀ k, step M k ≫ f (k + 1) = f k) (k : ℕ) :
    omegaι M k ≫ omegaDesc M N f hf = f k := by
  apply DifferentialGradedModule.hom_ext
  intro n x
  exact congrArg (fun t ↦ t.hom n x) (Coproduct.ι_desc _ f k)

/-- The quotient descent is the unique map with the prescribed stage restrictions. -/
theorem omegaDesc_unique (M N : DifferentialGradedModule.{u, v} A)
    (f : ∀ k, (stage M k).obj ⟶ N)
    (hf : ∀ k, step M k ≫ f (k + 1) = f k)
    (g : omegaObj M ⟶ N) (hg : ∀ k, omegaι M k ≫ g = f k) :
    g = omegaDesc M N f hf := by
  apply omega_hom_ext
  intro k
  rw [hg, omegaι_omegaDesc]

/-- Stage augmentation is exactly the restriction of the omega augmentation. -/
theorem omegaι_π (M : DifferentialGradedModule.{u, v} A) (k : ℕ) :
    omegaι M k ≫ omegaπ M = (stage M k).π := by
  apply DifferentialGradedModule.hom_ext
  intro n x
  exact congrArg (fun t ↦ t.hom n x)
    (Coproduct.ι_desc (fun k ↦ (stage M k).obj) (fun k ↦ (stage M k).π) k)

/-- The actual replacement functor; its map is the quotient of the recursively specified maps. -/
def omegaFunctor (A : CochainDGAlgebra.{u, v} R) :
    DifferentialGradedModule.{u, v} A ⥤ DifferentialGradedModule.{u, v} A where
  obj := omegaObj
  map := omegaMap
  map_id := by
    intro M
    apply omega_hom_ext
    intro k
    rw [omegaι_omegaMap]
    have h := (stageFunctor A k).map_id M
    change (stageMap (𝟙 M) k).hom = 𝟙 _ at h
    rw [h, Category.id_comp, Category.comp_id]
  map_comp := by
    intro L M N f g
    apply omega_hom_ext
    intro k
    rw [omegaι_omegaMap, ← Category.assoc, omegaι_omegaMap,
      Category.assoc, omegaι_omegaMap, ← Category.assoc]
    have h := (stageFunctor A k).map_comp f g
    change (stageMap (f ≫ g) k).hom = (stageMap f k).hom ≫ (stageMap g k).hom at h
    rw [h]

/-- The actual augmentation transformation has the already specified degreewise quotient descents. -/
def omegaAugmentation (A : CochainDGAlgebra.{u, v} R) :
    omegaFunctor A ⟶ 𝟭 (DifferentialGradedModule.{u, v} A) where
  app := omegaπ
  naturality := by
    intro M N f
    change omegaMap f ≫ omegaπ N = omegaπ M ≫ f
    apply omega_hom_ext
    intro k
    rw [← Category.assoc, omegaι_omegaMap, Category.assoc, omegaι_π,
      ← Category.assoc, omegaι_π]
    exact (stageMap f k).naturality

/-- Every finite composite of transition maps is injective in every degree. -/
theorem stageTransition_injective (M : DifferentialGradedModule.{u, v} A)
    (n : ℤ) {k l : ℕ} (h : k ≤ l) :
    Function.Injective (((Functor.ofSequence (step M)).map (homOfLE h)).hom n) := by
  induction l, h using Nat.le_induction with
  | base =>
    rw [show (Functor.ofSequence (step M)).map (homOfLE (le_refl k)) = 𝟙 _ from
      (Functor.ofSequence (step M)).map_id k]
    exact Function.injective_id
  | succ l h ih =>
    have hm : (Functor.ofSequence (step M)).map (homOfLE (Nat.le_succ_of_le h)) =
        (Functor.ofSequence (step M)).map (homOfLE h) ≫ step M l := by
      rw [← Functor.ofSequence_map_homOfLE_succ (step M) l, ← Functor.map_comp]
      rfl
    rw [hm]
    exact (step_injective M l n).comp ih

/-- Stage injections into the quotient are injective. The comparison used in this proof is
an explicit linear descent into the native directed colimit, whose equality relation records
agreement at a finite stage. No inverse or representative is chosen. -/
theorem omegaι_injective (M : DifferentialGradedModule.{u, v} A) (k : ℕ) (n : ℤ) :
    Function.Injective ((omegaι M k).hom n) := by
  classical
  letI : DecidableEq ℕ := Classical.decEq ℕ
  let T := Functor.ofSequence (step M)
  let G := fun k ↦ ((stage M k).obj.X n : Type v)
  let f : ∀ i j : ℕ, i ≤ j → G i →ₗ[R] G j := fun i j h ↦ (T.map (homOfLE h)).hom n
  letI : DirectedSystem G (fun i j h ↦ f i j h) := {
    map_self := by
      intro i x
      exact congrArg (fun t ↦ t.hom n x) (T.map_id i)
    map_map := by
      intro l j i hij hjl x
      exact congrArg (fun t ↦ t.hom n x) (T.map_comp (homOfLE hij) (homOfLE hjl)).symm }
  let D := _root_.DirectLimit G f
  let g : (towerSum M).X n →ₗ[R] D :=
    DirectSum.toModule R ℕ D (fun i ↦ _root_.DirectLimit.Module.of R ℕ G f i)
  have hg (i : ℕ) (x : (stage M i).obj.X n) :
      g ((sumInclusion M i).hom n x) = _root_.DirectLimit.Module.of R ℕ G f i x := by
    exact DirectSum.toModule_lof R (M := G)
      (φ := fun i ↦ _root_.DirectLimit.Module.of R ℕ G f i) i x
  have hs : g.comp ((sumShift M).hom n) = g := by
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro x
    have hi := congrArg (fun t ↦ t.hom n x)
      (Coproduct.ι_desc (fun i ↦ (stage M i).obj)
        (fun i ↦ step M i ≫ sumInclusion M (i + 1)) i)
    change (sumShift M).hom n ((sumInclusion M i).hom n x) =
      (sumInclusion M (i + 1)).hom n ((step M i).hom n x) at hi
    change g ((sumShift M).hom n ((sumInclusion M i).hom n x)) =
      g ((sumInclusion M i).hom n x)
    rw [hi, hg, hg]
    have hf : f i (i + 1) (Nat.le_succ i) = (step M i).hom n :=
      congrArg (fun t ↦ t.hom n) (Functor.ofSequence_map_homOfLE_succ (step M) i)
    rw [← hf]
    exact _root_.DirectLimit.Module.of_f
  have hk : transitionRelations M n ≤ LinearMap.ker g := by
    rintro y ⟨x, rfl⟩
    change g (x - (sumShift M).hom n x) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (LinearMap.congr_fun hs x).symm
  let desc : colimitDegree M n →ₗ[R] D := (transitionRelations M n).liftQ g hk
  intro x y hxy
  have he : _root_.DirectLimit.Module.of R ℕ G f k x =
      _root_.DirectLimit.Module.of R ℕ G f k y := by
    have h := congrArg desc hxy
    change g ((sumInclusion M k).hom n x) = g ((sumInclusion M k).hom n y) at h
    rwa [hg, hg] at h
  obtain ⟨l, hkl, _, hl⟩ := Quotient.exact he
  exact stageTransition_injective M n hkl hl

/-- Every composite transition commutes with the quotient injections. -/
theorem stageTransition_omegaι (M : DifferentialGradedModule.{u, v} A)
    {k l : ℕ} (h : k ≤ l) :
    (Functor.ofSequence (step M)).map (homOfLE h) ≫ omegaι M l = omegaι M k := by
  let τ : Functor.ofSequence (step M) ⟶ (Functor.const ℕ).obj (omegaObj M) :=
    NatTrans.ofSequence (omegaι M) (by
      intro i
      change (Functor.ofSequence (step M)).map (homOfLE (Nat.le_succ i)) ≫
        omegaι M (i + 1) = omegaι M i ≫ 𝟙 _
      rw [Functor.ofSequence_map_homOfLE_succ, Category.comp_id]
      exact step_omegaι M i)
  have ht := τ.naturality (homOfLE h)
  change (Functor.ofSequence (step M)).map (homOfLE h) ≫ omegaι M l =
    omegaι M k ≫ 𝟙 _ at ht
  rwa [Category.comp_id] at ht

/-- A finite upper bound for all stage indices occurring in a raw direct-sum element. -/
def representativeBound (M : DifferentialGradedModule.{u, v} A) (n : ℤ)
    (x : (towerSum M).X n) : ℕ := by
  classical
  exact x.support.sup id

/-- Move the finitely many raw coordinates to one common stage using actual transition maps. -/
def rawRepresentative (M : DifferentialGradedModule.{u, v} A) (n : ℤ)
    (x : (towerSum M).X n) : (stage M (representativeBound M n x)).obj.X n := by
  classical
  let raw : DirectSum ℕ (fun k ↦ (stage M k).obj.X n) := x
  exact raw.support.sum (fun k ↦
    if h : k ≤ representativeBound M n x then
      ((Functor.ofSequence (step M)).map (homOfLE h)).hom n (raw k)
    else 0)

/-- Moving all coordinates to their finite common upper bound preserves their quotient sum. -/
theorem rawRepresentative_spec (M : DifferentialGradedModule.{u, v} A) (n : ℤ)
    (x : (towerSum M).X n) :
    (omegaι M (representativeBound M n x)).hom n (rawRepresentative M n x) =
      quotientLinear M n x := by
  classical
  let raw : DirectSum ℕ (fun k ↦ (stage M k).obj.X n) := x
  change (omegaι M (representativeBound M n x)).hom n
    (raw.support.sum (fun k ↦ if h : k ≤ representativeBound M n x then
      ((Functor.ofSequence (step M)).map (homOfLE h)).hom n (raw k) else 0)) = _
  rw [map_sum]
  calc
    _ = raw.support.sum (fun k ↦ (omegaι M k).hom n (raw k)) := by
      apply Finset.sum_congr rfl
      intro k hk
      have h : k ≤ representativeBound M n x := Finset.le_sup (f := id) hk
      rw [dif_pos h]
      exact congrArg (fun t ↦ t.hom n (raw k)) (stageTransition_omegaι M h)
    _ = quotientLinear M n x := by
      change raw.support.sum (fun k ↦ quotientLinear M n ((sumInclusion M k).hom n (raw k))) = _
      rw [← map_sum]
      apply congrArg (quotientLinear M n)
      have hi (k : ℕ) (z : (stage M k).obj.X n) :
          (sumInclusion M k).hom n z = DFinsupp.single k z := by
        simp only [sumInclusion, Coproduct.ι_hom, Coproduct.injectionLinearMap,
          DifferentialGradedModule.DirectSum.injectionWith]
        rw [Subsingleton.elim (Classical.decEq ℕ) (inferInstance : DecidableEq ℕ)]
        rfl
      simp_rw [hi]
      exact DFinsupp.sum_single (f := raw)

/-- A specified stage representative, using only the native representative of a genuine quotient
and the finite support bound. No representative is selected from an admitted existence theorem. -/
def omegaRepresentative (M : DifferentialGradedModule.{u, v} A) (n : ℤ)
    (x : (omegaObj M).X n) : Σ k : ℕ, (stage M k).obj.X n :=
  let raw : (towerSum M).X n := Quotient.out x
  ⟨representativeBound M n raw, rawRepresentative M n raw⟩

/-- The explicit stage representative projects to the original quotient element. -/
theorem omegaRepresentative_spec (M : DifferentialGradedModule.{u, v} A) (n : ℤ)
    (x : (omegaObj M).X n) :
    (omegaι M (omegaRepresentative M n x).1).hom n (omegaRepresentative M n x).2 = x := by
  change (omegaι M (representativeBound M n (Quotient.out x))).hom n
    (rawRepresentative M n (Quotient.out x)) = x
  rw [rawRepresentative_spec]
  exact Quotient.out_eq x

/-- A stage representative of a closed quotient element is closed: all transition maps are the
specified split injections, so no differential can vanish only at the limit. -/
theorem omegaRepresentative_closed (M : DifferentialGradedModule.{u, v} A) (n : ℤ)
    (x : (omegaObj M).X n) (hx : (omegaObj M).d n x = 0) :
    (stage M (omegaRepresentative M n x).1).obj.d n (omegaRepresentative M n x).2 = 0 := by
  apply omegaι_injective M (omegaRepresentative M n x).1 (n + 1)
  rw [map_zero, (omegaι M (omegaRepresentative M n x).1).comm_d,
    omegaRepresentative_spec]
  exact hx

end DifferentialGradedModule.PropertyP.PrivateConstruction
