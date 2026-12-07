module

public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import ReasLib.AlgebraicGeometry.FormalDeformation.Completion
public import ReasLib.AlgebraicGeometry.FormalDeformation.Filtration

/-!
# Formal objects along a general maximal-adic equivalent filtration

Objects of `hat F_I(R)` are sequential inverse systems in `F` lying over the
truncations `R ⧸ I n`. Morphisms are stagewise maps lying over identities.
-/

@[expose] public section

open CategoryTheory IsLocalRing Opposite

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{v} F]

namespace FormalObject

open CompleteLocalAlgCat

/-- A formal object of `p` along a filtration `I` of a fixed complete local algebra
`R` is a sequential inverse system in `F` lying over the truncations `R ⧸ I n`. -/
structure Along (p : F ⥤ ArtinianLocalAlgCat Λ k) (R : CompleteLocalAlgCat Λ k)
    (I : AdicIdealFiltration R) where
  /-- Inverse system of objects of `F` over the `I`-truncations of `R`. -/
  system : SequentialInverseSystem F
  /-- Stage `n` of the system lies over the `n`th `I`-truncation of `R`. -/
  over_obj : ∀ n : ℕ, p.obj (system.family n) = I.truncation n
  /-- The successor transition lies over the `I`-truncation projection. -/
  over_step : ∀ n : ℕ, p.IsHomLift (I.truncationMap n) (system.stepMap n)

namespace Along

variable {p : F ⥤ ArtinianLocalAlgCat Λ k} {R : CompleteLocalAlgCat Λ k}
  {I : AdicIdealFiltration R}

/-- Package a compatible inverse system over the `I`-truncations of `R`. -/
noncomputable def of (ξ : ℕ → F) (f : ∀ n, ξ (n + 1) ⟶ ξ n)
    (over_obj : ∀ n, p.obj (ξ n) = I.truncation n)
    (over_step : ∀ n, p.IsHomLift (I.truncationMap n) (f n)) :
    Along p R I where
  system := Functor.ofOpSequence f
  over_obj := over_obj
  over_step := by
    intro n
    dsimp only [SequentialInverseSystem.stepMap, SequentialInverseSystem.transitionMap]
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    exact over_step n

/-- Stagewise specification of a formal object along `I`. -/
theorem spec (ξ : Along p R I) (n : ℕ) :
    p.obj (ξ.system.family n) = I.truncation n ∧
      p.IsHomLift (I.truncationMap n) (ξ.system.stepMap n) :=
  ⟨ξ.over_obj n, ξ.over_step n⟩

/-- A morphism of formal objects along `I` is a natural family of morphisms of `F`
lying over identities of the `I`-truncations. -/
structure Hom (ξ η : Along p R I) where
  /-- Stagewise morphisms of the inverse systems. -/
  app : ∀ n : ℕ, ξ.system.family n ⟶ η.system.family n
  /-- Each stage of `app` lies over the identity of the corresponding truncation. -/
  over : ∀ n : ℕ, p.IsHomLift (𝟙 (I.truncation n)) (app n)
  /-- The stagewise maps intertwine successor transitions. -/
  naturality : ∀ n : ℕ,
    ξ.system.stepMap n ≫ app n = app (n + 1) ≫ η.system.stepMap n

/-- Identity morphism of a formal object along `I`. -/
def Hom.id (ξ : Along p R I) : Hom ξ ξ where
  app := fun n ↦ 𝟙 (ξ.system.family n)
  over := fun n ↦ IsHomLift.id (ξ.over_obj n)
  naturality := by intro n; simp

/-- Composition of morphisms of formal objects along `I`. -/
def Hom.comp {ξ η ζ : Along p R I} (a : Hom ξ η) (b : Hom η ζ) : Hom ξ ζ where
  app := fun n ↦ a.app n ≫ b.app n
  over := by
    intro n
    letI := a.over n
    letI := b.over n
    exact IsHomLift.comp_of_lift_id p (I.truncation n) (a.app n) (b.app n)
  naturality := by
    intro n
    change ξ.system.stepMap n ≫ (a.app n ≫ b.app n) =
      (a.app (n + 1) ≫ b.app (n + 1)) ≫ ζ.system.stepMap n
    rw [← Category.assoc, a.naturality n, Category.assoc, b.naturality n,
      ← Category.assoc]

/-- A morphism of formal objects along `I` lies over identities and commutes with
successor transitions. -/
theorem Hom.spec {ξ η : Along p R I} (a : Hom ξ η) (n : ℕ) :
    p.IsHomLift (𝟙 (I.truncation n)) (a.app n) ∧
      ξ.system.stepMap n ≫ a.app n = a.app (n + 1) ≫ η.system.stepMap n :=
  ⟨a.over n, a.naturality n⟩

/-- The identity morphism has identity stage maps. -/
theorem Hom.id_app (ξ : Along p R I) (n : ℕ) :
    (Hom.id ξ).app n = 𝟙 (ξ.system.family n) := rfl

/-- Composition of morphisms along `I` composes stage maps. -/
theorem Hom.comp_app {ξ η ζ : Along p R I} (a : Hom ξ η) (b : Hom η ζ) (n : ℕ) :
    (Hom.comp a b).app n = a.app n ≫ b.app n := rfl

/-- Morphisms along a filtration are determined by their stage maps. -/
theorem Hom.ext {ξ η : Along p R I} {a b : Hom ξ η}
    (h : ∀ n, a.app n = b.app n) : a = b := by
  cases a
  cases b
  congr
  exact funext h

/-- Category of formal objects of `p` along a filtration `I` of `R`. -/
def category : Category.{v} (Along p R I) where
  Hom := Along.Hom
  id := Along.Hom.id
  comp := Along.Hom.comp
  id_comp := by intros; apply Hom.ext; intro n; exact Category.id_comp _
  comp_id := by intros; apply Hom.ext; intro n; exact Category.comp_id _
  assoc := by intros; apply Hom.ext; intro n; exact Category.assoc _ _ _

variable [Functor.IsFibered.InGroupoids p.op]

/-- Hom-lifts of `p` reverse to hom-lifts of `p.op`. -/
@[reducible]
def isHomLift_op {S T : ArtinianLocalAlgCat Λ k} {a b : F} {f : S ⟶ T}
    {φ : a ⟶ b} (h : p.IsHomLift f φ) : p.op.IsHomLift (Quiver.Hom.op f) (Quiver.Hom.op φ) :=
  h.casesOn fun φ ↦ IsHomLift.map (p := p.op) (Quiver.Hom.op φ)

omit [Functor.IsFibered.InGroupoids p.op] in
/-- Hom-lifts of `p.op` give hom-lifts of `p` after taking opposites. -/
theorem isHomLift_unop {S T : (ArtinianLocalAlgCat Λ k)ᵒᵖ} {a b : Fᵒᵖ}
    {f : S ⟶ T} {φ : a ⟶ b} (h : p.op.IsHomLift f φ) :
    p.IsHomLift f.unop φ.unop :=
  h.casesOn fun φ ↦ IsHomLift.map (p := p) φ.unop

/-- Pushforward of an object of `F` along a morphism of `C_Λ`, obtained as a cartesian
lift for `p.op`. -/
noncomputable def pushforwardObj {a : F} {S T : ArtinianLocalAlgCat Λ k}
    (ha : p.obj a = S) (f : S ⟶ T) : F :=
  Opposite.unop (Functor.IsPreFibered.pullbackObj (p := p.op)
    (a := Opposite.op a) (ha := congrArg Opposite.op ha) (Quiver.Hom.op f))

/-- The cofibered pushforward morphism lying over `f`. -/
noncomputable def pushforwardMap {a : F} {S T : ArtinianLocalAlgCat Λ k}
    (ha : p.obj a = S) (f : S ⟶ T) : a ⟶ pushforwardObj ha f :=
  Quiver.Hom.unop (Functor.IsPreFibered.pullbackMap (p := p.op)
    (a := Opposite.op a) (ha := congrArg Opposite.op ha) (Quiver.Hom.op f))

/-- Composite of `k` successor transitions from stage `i + k` down to stage `i`. -/
def iterateStep (ξ : Along p R I) :
    ∀ (i k : ℕ), ξ.system.family (i + k) ⟶ ξ.system.family i
  | i, 0 => 𝟙 (ξ.system.family (i + 0))
  | i, k + 1 => ξ.system.stepMap (i + k) ≫ iterateStep ξ i k

omit [Functor.IsFibered.InGroupoids p.op] in
/-- Stagewise morphisms commute with every finite composite of transitions. -/
theorem iterateStep_naturality {ξ η : Along p R I} (a : Hom ξ η) (i k : ℕ) :
    iterateStep ξ i k ≫ a.app i = a.app (i + k) ≫ iterateStep η i k := by
  induction k with
  | zero => simp [iterateStep]
  | succ k ih =>
    simp only [iterateStep, Category.assoc, ih]
    rw [← Category.assoc, a.naturality, Category.assoc]
    rfl

/-- Transition from the least cofinal stage for `n + 1` down to that for `n`. -/
noncomputable def stageTransition (ξ : Along p R I) (n : ℕ) :
    ξ.system.family (I.stageIndex (n + 1)) ⟶ ξ.system.family (I.stageIndex n) :=
  eqToHom (congrArg ξ.system.family (Nat.add_sub_of_le (I.stageIndex_mono n)).symm) ≫
    iterateStep ξ (I.stageIndex n) (I.stageIndex (n + 1) - I.stageIndex n)

omit [Functor.IsFibered.InGroupoids p.op] in
/-- Stagewise morphisms commute with the selected cofinal transitions. -/
theorem stageTransition_naturality {ξ η : Along p R I} (a : Hom ξ η) (n : ℕ) :
    ξ.stageTransition n ≫ a.app (I.stageIndex n) =
      a.app (I.stageIndex (n + 1)) ≫ η.stageTransition n := by
  have transport {i j : ℕ} (h : i = j) :
      eqToHom (congrArg ξ.system.family h) ≫ a.app j =
        a.app i ≫ eqToHom (congrArg η.system.family h) := by
    cases h
    simp
  dsimp only [stageTransition]
  rw [Category.assoc, iterateStep_naturality, ← Category.assoc,
    transport (Nat.add_sub_of_le (I.stageIndex_mono n)).symm, Category.assoc]

/-- Finite composites of the filtration quotient projections. -/
noncomputable def iterateTruncation (I : AdicIdealFiltration R) :
    ∀ i k : ℕ, I.truncation (i + k) ⟶ I.truncation i
  | i, 0 => 𝟙 _
  | i, k + 1 => I.truncationMap (i + k) ≫ iterateTruncation I i k

omit [Functor.IsFibered.InGroupoids p.op] in
/-- Finite transition composites lift the corresponding quotient projections. -/
theorem iterateStep_isHomLift (ξ : Along p R I) (i k : ℕ) :
    p.IsHomLift (iterateTruncation I i k) (iterateStep ξ i k) := by
  induction k with
  | zero => exact IsHomLift.id (ξ.over_obj i)
  | succ k ih =>
    haveI := ih
    haveI := ξ.over_step (i + k)
    exact IsHomLift.comp p _ _ _ _

/-- Quotient projection between the two selected cofinal stages. -/
noncomputable def stageTruncation (I : AdicIdealFiltration R) (n : ℕ) :
    I.truncation (I.stageIndex (n + 1)) ⟶ I.truncation (I.stageIndex n) :=
  eqToHom (congrArg I.truncation (Nat.add_sub_of_le (I.stageIndex_mono n)).symm) ≫
    iterateTruncation I (I.stageIndex n) (I.stageIndex (n + 1) - I.stageIndex n)

omit [Functor.IsFibered.InGroupoids p.op] in
/-- The cofinal transition lifts its quotient projection. -/
theorem stageTransition_isHomLift (ξ : Along p R I) (n : ℕ) :
    p.IsHomLift (stageTruncation I n) (ξ.stageTransition n) := by
  haveI := iterateStep_isHomLift ξ (I.stageIndex n)
    (I.stageIndex (n + 1) - I.stageIndex n)
  dsimp only [stageTruncation, stageTransition]
  infer_instance

/-- Finite composites of quotient projections preserve representatives. -/
theorem iterateTruncation_mk (I : AdicIdealFiltration R) (i k : ℕ) (x : R.carrier) :
    (iterateTruncation I i k).hom (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (iterateTruncation I i k).hom (Ideal.Quotient.mk _ x) = _
    exact ih

/-- Transport between equal filtration stages preserves quotient representatives. -/
theorem truncation_eqToHom_mk (I : AdicIdealFiltration R) {i j : ℕ} (h : i = j)
    (x : R.carrier) :
    (eqToHom (congrArg I.truncation h)).hom (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ x := by
  cases h
  rfl

/-- The cofinal quotient projections commute with the maximal-adic comparisons. -/
theorem stageTruncation_comparison (I : AdicIdealFiltration R) (n : ℕ) :
    stageTruncation I n ≫ I.truncationComparison n =
      I.truncationComparison (n + 1) ≫ R.truncationMap n := by
  apply ArtinianLocalAlgCat.Hom.ext
  apply DFunLike.ext
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  change (I.truncationComparison n).hom
      ((iterateTruncation I _ _).hom
        ((eqToHom (congrArg I.truncation
          (Nat.add_sub_of_le (I.stageIndex_mono n)).symm)).hom
          (Ideal.Quotient.mk _ x))) = _
  rw [truncation_eqToHom_mk I (Nat.add_sub_of_le (I.stageIndex_mono n)).symm,
    iterateTruncation_mk]
  rfl

/-- The reindexed object `η_n` obtained by pushing `ξ_{m(n)}` along the comparison
`R ⧸ I_{m(n)} ⟶ R ⧸ m^{n+1}`. -/
noncomputable def reindexedObj (ξ : Along p R I) (n : ℕ) : F :=
  pushforwardObj (ξ.over_obj (I.stageIndex n)) (I.truncationComparison n)

/-- The unique lift of a cartesian morphism in `p.op`, viewed in `F`. -/
noncomputable def cartesianUnop {R S : (ArtinianLocalAlgCat Λ k)ᵒᵖ}
    {x y z : Fᵒᵖ} (f : R ⟶ S) (φ : y ⟶ x) (φ' : z ⟶ x)
    (hφ : p.op.IsCartesian f φ) (hφ' : p.op.IsHomLift f φ') :
    Opposite.unop y ⟶ Opposite.unop z :=
  Quiver.Hom.unop
    (@Functor.IsCartesian.map (ArtinianLocalAlgCat Λ k)ᵒᵖ Fᵒᵖ
      inferInstance inferInstance p.op R S y x f φ hφ z φ' hφ' :
      (Opposite.unop y ⟶ Opposite.unop z)ᵒᵖ)

/-- The unique strongly cartesian lift in `p.op`, viewed in `F`. -/
noncomputable def stronglyCartesianUnop {R S R' : (ArtinianLocalAlgCat Λ k)ᵒᵖ}
    {x y z : Fᵒᵖ} (f : R ⟶ S) (φ : y ⟶ x) (g : R' ⟶ R) (f' : R' ⟶ S)
    (hf' : f' = g ≫ f) (φ' : z ⟶ x)
    (hφ : p.op.IsStronglyCartesian f φ) (hφ' : p.op.IsHomLift f' φ') :
    Opposite.unop y ⟶ Opposite.unop z :=
  Quiver.Hom.unop
    (@Functor.IsStronglyCartesian.map (ArtinianLocalAlgCat Λ k)ᵒᵖ Fᵒᵖ
      inferInstance inferInstance p.op R S y x f φ hφ R' z g f' hf' φ' hφ' :
      (Opposite.unop y ⟶ Opposite.unop z)ᵒᵖ)

set_option backward.isDefEq.respectTransparency false in
/-- Successor map of the pushed inverse system, obtained from the strongly cartesian
lift of the comparison at stage `n + 1`. -/
noncomputable def reindexedStep (ξ : Along p R I) (n : ℕ) :
    reindexedObj ξ (n + 1) ⟶ reindexedObj ξ n :=
  let φ := Functor.IsPreFibered.pullbackMap (p := p.op)
    (a := Opposite.op (ξ.system.family (I.stageIndex (n + 1))))
    (ha := congrArg Opposite.op (ξ.over_obj (I.stageIndex (n + 1))))
    (Quiver.Hom.op (I.truncationComparison (n + 1)))
  let φ' := Functor.IsPreFibered.pullbackMap (p := p.op)
      (a := Opposite.op (ξ.system.family (I.stageIndex n)))
      (ha := congrArg Opposite.op (ξ.over_obj (I.stageIndex n)))
      (Quiver.Hom.op (I.truncationComparison n)) ≫
    Quiver.Hom.op (ξ.stageTransition n)
  let g := eqToHom (Functor.IsPreFibered.pullbackObj_proj (p := p.op)
      (a := Opposite.op (ξ.system.family (I.stageIndex n)))
      (ha := congrArg Opposite.op (ξ.over_obj (I.stageIndex n)))
      (Quiver.Hom.op (I.truncationComparison n))) ≫
    Quiver.Hom.op (R.truncationMap n)
  let f := Quiver.Hom.op (I.truncationComparison (n + 1))
  stronglyCartesianUnop (p := p) f φ g (g ≫ f) rfl φ' inferInstance
    (by
      haveI := isHomLift_op (stageTransition_isHomLift ξ n)
      have h : p.op.IsHomLift
          (Quiver.Hom.op (I.truncationComparison n) ≫
            Quiver.Hom.op (stageTruncation I n)) φ' := by
        dsimp only [φ']
        infer_instance
      haveI := h
      have h' := IsHomLift.lift_eqToHom_comp p.op
        (Quiver.Hom.op (I.truncationComparison n) ≫
          Quiver.Hom.op (stageTruncation I n)) φ'
        (Functor.IsPreFibered.pullbackObj_proj (p := p.op)
          (ha := congrArg Opposite.op (ξ.over_obj (I.stageIndex n)))
          (Quiver.Hom.op (I.truncationComparison n)))
      have hs : Quiver.Hom.op (I.truncationComparison n) ≫
          Quiver.Hom.op (stageTruncation I n) =
          Quiver.Hom.op (R.truncationMap n) ≫
            Quiver.Hom.op (I.truncationComparison (n + 1)) := by
        simpa only [op_comp] using
          congrArg Quiver.Hom.op (stageTruncation_comparison I n)
      rw [hs] at h'
      simpa only [g, f, Category.assoc] using h')

/-- The formal object of `p` obtained by pushing an `I`-indexed system along the
maximal-adic comparisons. -/
noncomputable def toFormalObject (ξ : Along p R I) : FormalObject p :=
  FormalObject.of R (ξ.reindexedObj) (ξ.reindexedStep)
    (fun n ↦ congrArg Opposite.unop
      (Functor.IsPreFibered.pullbackObj_proj (p := p.op)
        (ha := congrArg Opposite.op (ξ.over_obj (I.stageIndex n)))
        (Quiver.Hom.op (I.truncationComparison n)))) (fun n ↦ by
      have hproj := Functor.IsPreFibered.pullbackObj_proj (p := p.op)
        (ha := congrArg Opposite.op (ξ.over_obj (I.stageIndex n)))
        (Quiver.Hom.op (I.truncationComparison n))
      apply (IsHomLift.lift_comp_eqToHom_iff p (R.truncationMap n) _
        (congrArg Opposite.unop hproj).symm).mp
      have h : p.IsHomLift
          (eqToHom hproj ≫ Quiver.Hom.op (R.truncationMap n)).unop
          (ξ.reindexedStep n) := by
        dsimp only [reindexedStep, stronglyCartesianUnop]
        apply isHomLift_unop
        infer_instance
      simpa only [unop_comp, eqToHom_unop, Quiver.Hom.unop_op] using h)

/-- Induced stage map of pushed systems along a morphism of `I`-indexed systems. -/
noncomputable def reindexedApp {ξ η : Along p R I} (a : Hom ξ η) (n : ℕ) :
    reindexedObj ξ n ⟶ reindexedObj η n :=
  let φ := Functor.IsPreFibered.pullbackMap (p := p.op)
    (a := Opposite.op (ξ.system.family (I.stageIndex n)))
    (ha := congrArg Opposite.op (ξ.over_obj (I.stageIndex n)))
    (Quiver.Hom.op (I.truncationComparison n))
  let φ' := Functor.IsPreFibered.pullbackMap (p := p.op)
      (a := Opposite.op (η.system.family (I.stageIndex n)))
      (ha := congrArg Opposite.op (η.over_obj (I.stageIndex n)))
      (Quiver.Hom.op (I.truncationComparison n)) ≫
    Quiver.Hom.op (a.app (I.stageIndex n))
  cartesianUnop (Quiver.Hom.op (I.truncationComparison n)) φ φ' inferInstance
    (@IsHomLift.comp_lift_id_right (ArtinianLocalAlgCat Λ k)ᵒᵖ Fᵒᵖ inferInstance inferInstance
      p.op _ _ _ _ _ (Quiver.Hom.op (I.truncationComparison n))
      (Functor.IsPreFibered.pullbackMap (p := p.op)
        (a := Opposite.op (η.system.family (I.stageIndex n)))
        (ha := congrArg Opposite.op (η.over_obj (I.stageIndex n)))
        (Quiver.Hom.op (I.truncationComparison n)))
      inferInstance (Quiver.Hom.op (a.app (I.stageIndex n)))
      (isHomLift_op (a.over (I.stageIndex n))))

/-- Induced stage maps lie over the identity of the maximal-adic truncation. -/
theorem reindexedApp_isHomLift {ξ η : Along p R I} (a : Hom ξ η) (n : ℕ) :
    p.IsHomLift (𝟙 (R.truncation n)) (reindexedApp a n) := by
  dsimp only [reindexedApp, cartesianUnop]
  apply isHomLift_unop
  change p.op.IsHomLift (𝟙 (Opposite.op (R.truncation n))) _
  infer_instance

/-- Pushing stagewise identities gives identities. -/
theorem reindexedApp_id (ξ : Along p R I) (n : ℕ) :
    reindexedApp (Hom.id ξ) n = 𝟙 (reindexedObj ξ n) := by
  simp only [reindexedApp, cartesianUnop, Hom.id, op_id, Category.comp_id,
    Functor.IsCartesian.map_self, unop_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Pushing stagewise composites preserves composition. -/
theorem reindexedApp_comp {ξ η ζ : Along p R I} (a : Hom ξ η) (b : Hom η ζ)
    (n : ℕ) : reindexedApp (Hom.comp a b) n = reindexedApp a n ≫ reindexedApp b n := by
  apply Quiver.Hom.op_inj
  dsimp only [reindexedApp, cartesianUnop]
  simp only [Quiver.Hom.op_unop, op_comp]
  apply Functor.IsCartesian.ext p.op (Quiver.Hom.op (I.truncationComparison n))
    (Functor.IsPreFibered.pullbackMap (p := p.op)
      (ha := congrArg Opposite.op (ξ.over_obj (I.stageIndex n)))
      (Quiver.Hom.op (I.truncationComparison n)))
  simp only [Category.assoc, Functor.IsCartesian.fac, Functor.IsCartesian.fac_assoc,
    Hom.comp_app, op_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the reindexed stage maps. -/
theorem toFormalObjectMap_naturality {ξ η : Along p R I} (a : Hom ξ η) (n : ℕ) :
    ξ.toFormalObject.system.stepMap n ≫ reindexedApp a n =
      reindexedApp a (n + 1) ≫ η.toFormalObject.system.stepMap n := by
  have hξ : p.IsHomLift (R.truncationMap n) (ξ.toFormalObject.system.stepMap n) :=
    ξ.toFormalObject.over_step n
  have hη : p.IsHomLift (R.truncationMap n) (η.toFormalObject.system.stepMap n) :=
    η.toFormalObject.over_step n
  haveI : p.op.IsHomLift (Quiver.Hom.op (R.truncationMap n))
      (Quiver.Hom.op (ξ.toFormalObject.system.stepMap n)) := isHomLift_op hξ
  haveI : p.op.IsHomLift (Quiver.Hom.op (R.truncationMap n))
      (Quiver.Hom.op (η.toFormalObject.system.stepMap n)) := isHomLift_op hη
  haveI : p.op.IsHomLift (𝟙 (op (R.truncation n))) (Quiver.Hom.op (reindexedApp a n)) := by
    simpa only [op_id] using isHomLift_op (reindexedApp_isHomLift a n)
  haveI : p.op.IsHomLift (𝟙 (op (R.truncation (n + 1))))
      (Quiver.Hom.op (reindexedApp a (n + 1))) := by
    simpa only [op_id] using isHomLift_op (reindexedApp_isHomLift a (n + 1))
  apply Quiver.Hom.op_inj
  simp only [op_comp]
  apply Functor.IsStronglyCartesian.ext p.op
    (Quiver.Hom.op (I.truncationComparison (n + 1)))
    (Functor.IsPreFibered.pullbackMap (p := p.op)
      (ha := congrArg Opposite.op (ξ.over_obj (I.stageIndex (n + 1))))
      (Quiver.Hom.op (I.truncationComparison (n + 1))))
    (Quiver.Hom.op (R.truncationMap n))
  dsimp only [toFormalObject, FormalObject.of, FormalObject.system,
    SequentialInverseSystem.stepMap,
    SequentialInverseSystem.transitionMap]
  simp only [Functor.ofOpSequence_map_homOfLE_succ]
  dsimp only [reindexedStep, stronglyCartesianUnop, reindexedApp, cartesianUnop]
  simp only [Quiver.Hom.op_unop, Category.assoc,
    Functor.IsStronglyCartesian.fac, Functor.IsStronglyCartesian.fac_assoc,
    Functor.IsCartesian.fac, Functor.IsCartesian.fac_assoc]
  simp only [← op_comp, stageTransition_naturality]

/-- Underlying morphism of formal objects induced by a morphism along `I`. -/
noncomputable def toFormalObjectMap {ξ η : Along p R I} (a : Hom ξ η) :
    FormalObject.Hom ξ.toFormalObject η.toFormalObject :=
  FormalObject.Hom.of (𝟙 R) (fun n ↦ reindexedApp a n)
    (fun n ↦ 𝟙 (R.truncation n)) (fun n ↦ reindexedApp_isHomLift a n) (fun _ ↦ rfl)
      (toFormalObjectMap_naturality a)

/-- The comparison functor `hat F_I(R) ⥤ hat F(R)` sending an inverse system over
`R ⧸ I n` to the pushed inverse system over the maximal-adic truncations of `R`. -/
noncomputable def toFiber (p : F ⥤ ArtinianLocalAlgCat Λ k)
    [Functor.IsFibered.InGroupoids p.op] (R : CompleteLocalAlgCat Λ k)
    (I : AdicIdealFiltration R) :
    -- Local instance justification (defeq pin): the functor source must use the explicit category with the specified Along.Hom operations.
    letI := category (p := p) (R := R) (I := I)
    Along p R I ⥤ Functor.Fiber (Functor.completion p) R :=
  -- Local instance justification (defeq pin): construct the functor using exactly the category fixed by its source type.
  letI := category (p := p) (R := R) (I := I)
  { obj ξ := ⟨toFormalObject ξ, rfl⟩
    map a := ⟨toFormalObjectMap a, IsHomLift.of_fac (Functor.completion p) _ _ rfl rfl (by
      change (𝟙 R) = eqToHom (rfl : R = R) ≫ (𝟙 R) ≫ eqToHom (rfl : R = R)
      simp)⟩
    map_id := by
      intro ξ
      apply Subtype.ext
      apply FormalObject.Hom.ext
      · rfl
      · funext n
        exact reindexedApp_id ξ n
      · rfl
    map_comp := by
      intro ξ η ζ a b
      apply Subtype.ext
      apply FormalObject.Hom.ext
      · exact (Category.id_comp _).symm
      · funext n
        exact reindexedApp_comp a b n
      · funext n
        exact (Category.id_comp _).symm }

/-- The comparison functor sends an `I`-indexed system to the pushed formal object
over `R`. -/
theorem toFiber_obj (ξ : Along p R I) :
    -- Local instance justification (defeq pin): the object projection must use the source category stored in toFiber.
    letI := category (p := p) (R := R) (I := I)
    ((toFiber p R I).obj ξ).1 = toFormalObject ξ := rfl

/-- The comparison functor acts on morphisms by the induced maps of pushed systems. -/
theorem toFiber_map {ξ η : Along p R I} (a : Hom ξ η) :
    -- Local instance justification (defeq pin): the map projection must use the explicit Along.Hom category stored in toFiber.
    letI := category (p := p) (R := R) (I := I)
    Functor.Fiber.fiberInclusion.map ((toFiber p R I).map a) = toFormalObjectMap a := rfl

end Along

end FormalObject
