module

public import ReasLib.AlgebraicGeometry.FormalDeformation.RestrictedHom.Inverse
public import ReasLib.AlgebraicGeometry.FormalDeformation.Completion.Restriction
public import ReasLib.CategoryTheory.Cofibered.Pushforward

/-!
# Cofibered 2-Yoneda comparison for restricted coyoneda

Stagewise completion of a restricted coyoneda morphism followed by evaluation at
the identity agrees with evaluation on identity truncations. The cofibered Yoneda
section sends a formal object to its chosen pushforwards and agrees, up to
isomorphism, with completion of the nilpotency-pushforward functor.
-/

@[expose] public section

open CategoryTheory IsLocalRing Opposite ArtinianLocalAlgCat CompleteLocalAlgCat Functor
open scoped BasedFunctor

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{v} F]

namespace FormalObject

noncomputable section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 400000

variable {p : F ⥤ ArtinianLocalAlgCat Λ k} [IsFibered.InGroupoids p.op]

private theorem comparison_based_map_lift
    {C D B : Type*} [Category C] [Category D] [Category B]
    {q : C ⥤ B} {r : D ⥤ B}
    (φ : BasedCategory.ofFunctor q ⥤ᵇ BasedCategory.ofFunctor r)
    {x y : C} (f : x ⟶ y) : r.IsHomLift (q.map f) (φ.map f) := by
  apply IsHomLift.of_fac' r _ _ (congr_obj φ.w x) (congr_obj φ.w y)
  exact congr_hom φ.w f

private theorem comparison_stronglyCocartesian_of_lift
    {B C : Type*} [Category B] [Category C] (q : C ⥤ B)
    [IsFibered.InGroupoids q.op] {R S : B} {a b : C}
    (f : R ⟶ S) (φ : a ⟶ b) [q.IsHomLift f φ] : q.IsStronglyCocartesian f φ := by
  have op_lift {R S : B} {a b : C} (f : R ⟶ S) (φ : a ⟶ b)
      (h : q.IsHomLift f φ) : q.op.IsHomLift f.op φ.op := by
    cases h
    exact IsHomLift.map _ _
  have unop_lift {R S : Bᵒᵖ} {a b : Cᵒᵖ} (f : R ⟶ S) (φ : a ⟶ b)
      (h : q.op.IsHomLift f φ) : q.IsHomLift f.unop φ.unop := by
    cases h
    exact IsHomLift.map _ _
  subst_hom_lift q f φ
  refine { toIsHomLift := inferInstance, universal_property' := ?_ }
  intro b' g φ' hφ'
  letI := op_lift _ _ hφ'
  letI : q.op.IsStronglyCartesian (q.map φ).op φ.op :=
    IsFibered.InGroupoids.all_isStronglyCartesian (p := q.op) φ.op
  obtain ⟨χ, hχ, huniq⟩ := IsStronglyCartesian.universal_property q.op
    (q.map φ).op φ.op g.op (q.map φ ≫ g).op rfl φ'.op
  refine ⟨χ.unop, ⟨unop_lift _ _ hχ.1, ?_⟩, ?_⟩
  · exact congrArg Quiver.Hom.unop hχ.2
  · rintro τ ⟨hτ, hfac⟩
    apply Quiver.Hom.op_inj
    exact huniq τ.op ⟨op_lift _ _ hτ, congrArg Quiver.Hom.op hfac⟩

private theorem comparison_complete_hom_ext {R S : CompleteLocalAlgCat Λ k} {f g : R ⟶ S}
    (h : f.hom = g.hom) : f = g := by
  rcases f with ⟨f, hf, hfc⟩
  rcases g with ⟨g, hg, hgc⟩
  change f = g at h
  subst g
  rfl

omit [IsFibered.InGroupoids p.op] in
private theorem comparison_formal_hom_ext {ξ η : FormalObject p} {f g : ξ ⟶ η}
    (hb : f.base = g.base) (ha : ∀ n, f.app n = g.app n)
    (ht : ∀ n, f.baseTrunc n = g.baseTrunc n) : f = g := by
  rcases f with ⟨f, fa, ft, hf, hfs, hfn⟩
  rcases g with ⟨g, ga, gt, hg, hgs, hgn⟩
  change f = g at hb
  change ∀ n, fa n = ga n at ha
  change ∀ n, ft n = gt n at ht
  subst g
  have h := funext ha
  subst ga
  have h := funext ht
  subst gt
  rfl

private theorem comparison_truncation_id (R : CompleteLocalAlgCat Λ k) (n : ℕ) :
    truncationHom (𝟙 R) n = 𝟙 (R.truncation n) := by
  apply ArtinianLocalAlgCat.hom_ext
  apply Ideal.Quotient.algHom_ext
  apply AlgHom.ext
  intro r
  rfl

private theorem comparison_truncation_comp {R S T : CompleteLocalAlgCat Λ k}
    (f : R ⟶ S) (g : S ⟶ T) (n : ℕ) :
    truncationHom (f ≫ g) n = truncationHom f n ≫ truncationHom g n := by
  apply ArtinianLocalAlgCat.hom_ext
  apply Ideal.Quotient.algHom_ext
  apply AlgHom.ext
  intro r
  rfl

/-- Identity-truncation stages of a morphism `f : R ⟶ S`, as objects of
`underline R |_{C_Λ}`. -/
private def phiRestrictedStage {R : CompleteLocalAlgCat Λ k}
    (x : (coyoneda.obj (op R)).Elements) (n : ℕ) :
    (restrictedCoyoneda R).Elements :=
  ⟨x.1.truncation n, x.2 ≫ truncationToInclusion x.1 n⟩

/-- Successor map of identity-truncation stages of `f : R ⟶ S`. -/
private def phiRestrictedStageMap {R : CompleteLocalAlgCat Λ k}
    (x : (coyoneda.obj (op R)).Elements) (n : ℕ) :
    phiRestrictedStage x (n + 1) ⟶ phiRestrictedStage x n :=
  CategoryOfElements.homMk (phiRestrictedStage x (n + 1)) (phiRestrictedStage x n)
    (x.1.truncationMap n) (by
      change (x.2 ≫ truncationToInclusion x.1 (n + 1)) ≫
        inclusion.map (x.1.truncationMap n) = x.2 ≫ truncationToInclusion x.1 n
      rw [Category.assoc]
      congr 1)

/-- Truncation of a complete local map, as a morphism of identity-truncation stages. -/
private def phiRestrictedStageHom {R : CompleteLocalAlgCat Λ k}
    {x y : (coyoneda.obj (op R)).Elements} (g : x ⟶ y) (n : ℕ) :
    phiRestrictedStage x n ⟶ phiRestrictedStage y n :=
  CategoryOfElements.homMk (phiRestrictedStage x n) (phiRestrictedStage y n)
    (truncationHom g.val n) (by
      change (x.2 ≫ truncationToInclusion x.1 n) ≫
        inclusion.map (truncationHom g.val n) = y.2 ≫ truncationToInclusion y.1 n
      have h : truncationToInclusion x.1 n ≫ inclusion.map (truncationHom g.val n) =
          g.val ≫ truncationToInclusion y.1 n := by
        apply comparison_complete_hom_ext
        apply AlgHom.ext
        intro r
        rfl
      rw [Category.assoc, h, ← Category.assoc]
      exact congrArg (fun f ↦ f ≫ truncationToInclusion y.1 n) g.property)

/-- Formal object over `S` obtained by applying `φ` to the identity truncations of
`f : R ⟶ S`. -/
private def phiRestrictedObj {R : CompleteLocalAlgCat Λ k} (φ : RestrictedHom p R)
    (x : (coyoneda.obj (op R)).Elements) : FormalObject p :=
  FormalObject.of x.1 (fun n ↦ φ.obj (phiRestrictedStage x n))
    (fun n ↦ φ.map (phiRestrictedStageMap x n))
    (fun n ↦ congr_obj φ.w (phiRestrictedStage x n))
    (fun n ↦ comparison_based_map_lift φ (phiRestrictedStageMap x n))

/-- Stagewise action of `φ` on a morphism of `underline R`. -/
private def phiRestrictedHom {R : CompleteLocalAlgCat Λ k} (φ : RestrictedHom p R)
    {x y : (coyoneda.obj (op R)).Elements} (g : x ⟶ y) :
    phiRestrictedObj φ x ⟶ phiRestrictedObj φ y :=
  FormalObject.Hom.of (g.val)
    (fun n ↦ φ.map (phiRestrictedStageHom g n))
    (fun n ↦ truncationHom g.val n)
    (fun n ↦ comparison_based_map_lift φ (phiRestrictedStageHom g n))
    (fun n ↦ by
      apply RingHom.ext
      intro r
      rfl)
    (fun n ↦ by
      dsimp only [phiRestrictedObj, FormalObject.of, FormalObject.system,
        SequentialInverseSystem.stepMap, SequentialInverseSystem.transitionMap]
      simp only [Functor.ofOpSequence_map_homOfLE_succ]
      change φ.map (phiRestrictedStageMap x n) ≫ φ.map (phiRestrictedStageHom g n) =
        φ.map (phiRestrictedStageHom g (n + 1)) ≫ φ.map (phiRestrictedStageMap y n)
      rw [← φ.toFunctor.map_comp, ← φ.toFunctor.map_comp]
      congr 1
      apply Subtype.ext
      apply ArtinianLocalAlgCat.hom_ext
      apply Ideal.Quotient.algHom_ext
      apply AlgHom.ext
      intro r
      rfl)

/-- The specialized functor `Φ_R` sending `φ : underline R |_{C_Λ} ⟶ F` to the based
morphism `underline R ⟶ hat F` given by the unit of completion followed by stagewise
application of `φ`. -/
def phiRestricted (R : CompleteLocalAlgCat Λ k) :
    RestrictedHom p R ⥤
      (BasedCategory.ofFunctor (CategoryOfElements.π (coyoneda.obj (op R))) ⥤ᵇ
        BasedCategory.ofFunctor (completion p)) where
  obj φ :=
    { toFunctor :=
        { obj x := phiRestrictedObj φ x
          map g := phiRestrictedHom φ g
          map_id := by
            intro x
            apply comparison_formal_hom_ext
            · rfl
            · intro n
              change φ.map (phiRestrictedStageHom (𝟙 x) n) = 𝟙 _
              have h : phiRestrictedStageHom (𝟙 x) n = 𝟙 (phiRestrictedStage x n) :=
                Subtype.ext (comparison_truncation_id x.1 n)
              rw [h]
              exact φ.toFunctor.map_id _
            · exact comparison_truncation_id x.1
          map_comp := by
            intro x y z f g
            apply comparison_formal_hom_ext
            · rfl
            · intro n
              change φ.map (phiRestrictedStageHom (f ≫ g) n) =
                φ.map (phiRestrictedStageHom f n) ≫ φ.map (phiRestrictedStageHom g n)
              rw [← φ.toFunctor.map_comp]
              congr 1
              exact Subtype.ext (comparison_truncation_comp f.val g.val n)
            · exact comparison_truncation_comp f.val g.val }
      w := by
        refine CategoryTheory.Functor.ext (h_obj := fun _ ↦ rfl) ?_
        intro x y f
        rfl }
  map t :=
    { toNatTrans :=
        { app x :=
            FormalObject.Hom.of (𝟙 x.1)
              (fun n ↦ t.toNatTrans.app (phiRestrictedStage x n))
              (fun n ↦ 𝟙 (x.1.truncation n))
              (fun n ↦ t.isHomLift' (phiRestrictedStage x n))
              (fun n ↦ by apply RingHom.ext; intro r; rfl)
              (fun n ↦ by
                dsimp only [phiRestrictedObj, FormalObject.of, FormalObject.system,
                  SequentialInverseSystem.stepMap, SequentialInverseSystem.transitionMap,
                  SequentialInverseSystem.family, Functor.ofOpSequence_obj]
                simpa only [Functor.ofOpSequence_map_homOfLE_succ] using
                  t.toNatTrans.naturality (phiRestrictedStageMap x n))
          naturality := by
            intro x y g
            apply comparison_formal_hom_ext
            · exact Category.comp_id _ |>.trans (Category.id_comp _).symm
            · intro n
              exact t.toNatTrans.naturality (phiRestrictedStageHom g n)
            · intro n
              exact Category.comp_id _ |>.trans (Category.id_comp _).symm }
      isHomLift' := by
        intro x
        apply IsHomLift.of_fac (completion p) _ _ rfl rfl
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl }
  map_id := by
    intro φ
    apply BasedNatTrans.ext
    apply NatTrans.ext
    funext x
    apply comparison_formal_hom_ext
    · rfl
    · intro n; rfl
    · intro n; rfl
  map_comp := by
    intro φ ψ χ t u
    apply BasedNatTrans.ext
    apply NatTrans.ext
    funext x
    apply comparison_formal_hom_ext
    · exact (Category.id_comp _).symm
    · intro n; rfl
    · intro n; exact (Category.id_comp _).symm

/-- Cofibered 2-Yoneda evaluation of a based morphism `underline R ⟶ hat F` at `𝟙 R`. -/
def evaluationAtId (R : CompleteLocalAlgCat Λ k) :
    (BasedCategory.ofFunctor (CategoryOfElements.π (coyoneda.obj (op R))) ⥤ᵇ
      BasedCategory.ofFunctor (completion p)) ⥤
      Fiber (completion p) R where
  obj ψ := ⟨ψ.obj ⟨R, 𝟙 R⟩, congr_obj ψ.w ⟨R, 𝟙 R⟩⟩
  map t := ⟨t.toNatTrans.app ⟨R, 𝟙 R⟩, t.isHomLift' ⟨R, 𝟙 R⟩⟩
  map_id := by intro ψ; rfl
  map_comp := by intro ψ χ ω t u; rfl

/-- Comparison of identity-truncation presentations used by `fromRestrictedHom` and `Φ`. -/
private def fromRestrictedHom_phi_app {R : CompleteLocalAlgCat Λ k} (φ : RestrictedHom p R)
    (n : ℕ) :
    φ.obj (restrictedIdentity R n) ⟶ φ.obj (phiRestrictedStage ⟨R, 𝟙 R⟩ n) :=
  φ.map
    (CategoryOfElements.homMk (restrictedIdentity R n) (phiRestrictedStage ⟨R, 𝟙 R⟩ n)
      (𝟙 (R.truncation n)) (by
        apply comparison_complete_hom_ext
        apply AlgHom.ext
        intro r
        rfl))

/-- Inverse stage comparison of identity-truncation presentations. -/
private def fromRestrictedHom_phi_app_inv {R : CompleteLocalAlgCat Λ k} (φ : RestrictedHom p R)
    (n : ℕ) :
    φ.obj (phiRestrictedStage ⟨R, 𝟙 R⟩ n) ⟶ φ.obj (restrictedIdentity R n) :=
  φ.map
    (CategoryOfElements.homMk (phiRestrictedStage ⟨R, 𝟙 R⟩ n) (restrictedIdentity R n)
      (𝟙 (R.truncation n)) (by
        apply comparison_complete_hom_ext
        apply AlgHom.ext
        intro r
        rfl))

private theorem comparison_phi_app_naturality {R : CompleteLocalAlgCat Λ k}
    (φ : RestrictedHom p R) (n : ℕ) :
    (fromRestrictedHomObject p R φ).system.stepMap n ≫ fromRestrictedHom_phi_app φ n =
      fromRestrictedHom_phi_app φ (n + 1) ≫ (phiRestrictedObj φ ⟨R, 𝟙 R⟩).system.stepMap n := by
  let α (i : ℕ) : restrictedIdentity R i ⟶ phiRestrictedStage ⟨R, 𝟙 R⟩ i :=
    CategoryOfElements.homMk _ _ (𝟙 (R.truncation i)) (by
      apply comparison_complete_hom_ext
      apply AlgHom.ext
      intro r
      rfl)
  have h : (restrictedIdentityMap R n) ≫ α n = α (n + 1) ≫ (phiRestrictedStageMap ⟨R, 𝟙 R⟩ n) := by
    apply Subtype.ext
    change (R.truncationMap n : R.truncation (n + 1) ⟶ R.truncation n) ≫
        𝟙 (R.truncation n) = 𝟙 (R.truncation (n + 1)) ≫ R.truncationMap n
    exact (@Category.comp_id (ArtinianLocalAlgCat Λ k) _
      (R.truncation (n + 1)) (R.truncation n) (R.truncationMap n)).trans
        (@Category.id_comp (ArtinianLocalAlgCat Λ k) _
          (R.truncation (n + 1)) (R.truncation n) (R.truncationMap n)).symm
  simp only [fromRestrictedHomObject, phiRestrictedObj, FormalObject.of,
    FormalObject.system, SequentialInverseSystem.stepMap,
    SequentialInverseSystem.transitionMap, Functor.ofOpSequence_map_homOfLE_succ]
  change φ.map (restrictedIdentityMap R n) ≫ φ.map (α n) = φ.map (α (n + 1)) ≫ φ.map (phiRestrictedStageMap ⟨R, 𝟙 R⟩ n)
  rw [← φ.toFunctor.map_comp, ← φ.toFunctor.map_comp]
  exact congrArg φ.toFunctor.map h

private theorem comparison_phi_app_inv_naturality {R : CompleteLocalAlgCat Λ k}
    (φ : RestrictedHom p R) (n : ℕ) :
    (phiRestrictedObj φ ⟨R, 𝟙 R⟩).system.stepMap n ≫ fromRestrictedHom_phi_app_inv φ n =
      fromRestrictedHom_phi_app_inv φ (n + 1) ≫ (fromRestrictedHomObject p R φ).system.stepMap n := by
  let α (i : ℕ) : phiRestrictedStage ⟨R, 𝟙 R⟩ i ⟶ restrictedIdentity R i :=
    CategoryOfElements.homMk _ _ (𝟙 (R.truncation i)) (by
      apply comparison_complete_hom_ext
      apply AlgHom.ext
      intro r
      rfl)
  have h : (phiRestrictedStageMap ⟨R, 𝟙 R⟩ n) ≫ α n = α (n + 1) ≫ (restrictedIdentityMap R n) := by
    apply Subtype.ext
    change (R.truncationMap n : R.truncation (n + 1) ⟶ R.truncation n) ≫
        𝟙 (R.truncation n) = 𝟙 (R.truncation (n + 1)) ≫ R.truncationMap n
    exact (@Category.comp_id (ArtinianLocalAlgCat Λ k) _
      (R.truncation (n + 1)) (R.truncation n) (R.truncationMap n)).trans
        (@Category.id_comp (ArtinianLocalAlgCat Λ k) _
          (R.truncation (n + 1)) (R.truncation n) (R.truncationMap n)).symm
  simp only [fromRestrictedHomObject, phiRestrictedObj, FormalObject.of,
    FormalObject.system, SequentialInverseSystem.stepMap,
    SequentialInverseSystem.transitionMap, Functor.ofOpSequence_map_homOfLE_succ]
  change φ.map (phiRestrictedStageMap ⟨R, 𝟙 R⟩ n) ≫ φ.map (α n) = φ.map (α (n + 1)) ≫ φ.map (restrictedIdentityMap R n)
  rw [← φ.toFunctor.map_comp, ← φ.toFunctor.map_comp]
  exact congrArg φ.toFunctor.map h

/-- `fromRestrictedHom` is the composite of `Φ_R` with cofibered 2-Yoneda evaluation at
`𝟙 R`. -/
def fromRestrictedHom_comp_phi (R : CompleteLocalAlgCat Λ k) :
    fromRestrictedHom p R ≅ phiRestricted R ⋙ evaluationAtId R where
  hom :=
    { app φ :=
        ⟨FormalObject.Hom.of (𝟙 R)
           (fun n ↦ fromRestrictedHom_phi_app φ n)
           (fun n ↦ 𝟙 (R.truncation n))
           (fun n ↦ by
             change p.IsHomLift (𝟙 (R.truncation n)) (φ.map _)
             exact comparison_based_map_lift φ
               (CategoryOfElements.homMk (restrictedIdentity R n) (phiRestrictedStage ⟨R, 𝟙 R⟩ n)
                 (𝟙 (R.truncation n)) (by
                   apply comparison_complete_hom_ext
                   apply AlgHom.ext
                   intro r
                   rfl)))
           (fun n ↦ by apply RingHom.ext; intro r; rfl)
           (comparison_phi_app_naturality φ),
          by
            apply IsHomLift.of_fac (completion p) _ _ rfl rfl
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            rfl⟩
      naturality := by
        intro φ ψ t
        apply Subtype.ext
        apply comparison_formal_hom_ext
        · exact (Category.id_comp _).trans (Category.comp_id _).symm
        · intro n
          change t.toNatTrans.app _ ≫ ψ.map _ = φ.map _ ≫ t.toNatTrans.app _
          exact (t.toNatTrans.naturality _).symm
        · intro n
          exact (Category.id_comp _).trans (Category.comp_id _).symm }
  inv :=
    { app φ :=
        ⟨FormalObject.Hom.of (𝟙 R)
           (fun n ↦ fromRestrictedHom_phi_app_inv φ n)
           (fun n ↦ 𝟙 (R.truncation n))
           (fun n ↦ by
             change p.IsHomLift (𝟙 (R.truncation n)) (φ.map _)
             exact comparison_based_map_lift φ
               (CategoryOfElements.homMk (phiRestrictedStage ⟨R, 𝟙 R⟩ n) (restrictedIdentity R n)
                 (𝟙 (R.truncation n)) (by
                   apply comparison_complete_hom_ext
                   apply AlgHom.ext
                   intro r
                   rfl)))
           (fun n ↦ by apply RingHom.ext; intro r; rfl)
           (comparison_phi_app_inv_naturality φ),
          by
            apply IsHomLift.of_fac (completion p) _ _ rfl rfl
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            rfl⟩
      naturality := by
        intro φ ψ t
        apply Subtype.ext
        apply comparison_formal_hom_ext
        · exact (Category.id_comp _).trans (Category.comp_id _).symm
        · intro n
          change t.toNatTrans.app _ ≫ ψ.map _ = φ.map _ ≫ t.toNatTrans.app _
          exact (t.toNatTrans.naturality _).symm
        · intro n
          exact (Category.id_comp _).trans (Category.comp_id _).symm }
  hom_inv_id := by
    apply NatTrans.ext
    funext φ
    apply Subtype.ext
    apply comparison_formal_hom_ext
    · exact Category.id_comp _
    · intro n
      change φ.map _ ≫ φ.map _ = 𝟙 _
      rw [← φ.toFunctor.map_comp]
      trans φ.map (𝟙 (restrictedIdentity R n))
      · refine congrArg φ.toFunctor.map ?_
        exact Subtype.ext (Category.id_comp (𝟙 (R.truncation n)))
      · exact φ.toFunctor.map_id _
    · intro n; exact Category.id_comp _
  inv_hom_id := by
    apply NatTrans.ext
    funext φ
    apply Subtype.ext
    apply comparison_formal_hom_ext
    · exact Category.id_comp _
    · intro n
      change φ.map _ ≫ φ.map _ = 𝟙 _
      rw [← φ.toFunctor.map_comp]
      trans φ.map (𝟙 (phiRestrictedStage ⟨R, 𝟙 R⟩ n))
      · refine congrArg φ.toFunctor.map ?_
        exact Subtype.ext (Category.id_comp (𝟙 (R.truncation n)))
      · exact φ.toFunctor.map_id _
    · intro n; exact Category.id_comp _

/-- Chosen pushforward of a completion fibre along a complete local map, via the
cleavage of `completion p`. -/
def iotaPush {R : CompleteLocalAlgCat Λ k}
    (ξ : Fiber (completion p) R) {S : CompleteLocalAlgCat Λ k} (f : R ⟶ S) :
    StronglyCocartesianLift (completion p) (eqToHom ξ.2 ≫ f) :=
  StronglyCocartesianLift.ofCleavage (cleavageOp (completion p)) (eqToHom ξ.2 ≫ f)

/-- The based functor `ι ξ : underline R ⟶ hat F` sending `f` to the chosen pushforward
`f_* ξ`. -/
private def iotaObj {R : CompleteLocalAlgCat Λ k} (ξ : Fiber (completion p) R) :
    BasedCategory.ofFunctor (CategoryOfElements.π (coyoneda.obj (op R))) ⥤ᵇ
      BasedCategory.ofFunctor (completion p) where
  toFunctor :=
    { obj x := (iotaPush ξ x.2).target
      map {x y} g :=
        @IsStronglyCocartesian.map _ _ _ _ (completion p) _ _ _ _
          (eqToHom ξ.2 ≫ x.2) (iotaPush ξ x.2).hom (iotaPush ξ x.2).isStronglyCocartesian
          y.1 (iotaPush ξ y.2).target g.val (eqToHom ξ.2 ≫ y.2) (by
            have h : x.2 ≫ g.val = y.2 := g.property
            simpa only [Category.assoc] using
              congrArg (fun f ↦ eqToHom ξ.2 ≫ f) h.symm)
          (iotaPush ξ y.2).hom (iotaPush ξ y.2).isStronglyCocartesian.toIsHomLift
      map_id := by
        intro x
        exact IsStronglyCocartesian.map_self (completion p) _ _
      map_comp := by
        intro x y z f g
        symm
        apply IsStronglyCocartesian.map_comp_map }
  w := by
    refine CategoryTheory.Functor.ext
      (h_obj := fun x ↦ IsHomLift.codomain_eq (completion p)
        (eqToHom ξ.2 ≫ x.2) (iotaPush ξ x.2).hom) ?_
    intro x y g
    exact IsHomLift.fac' (completion p) g.val _

private theorem comparison_iotaMap₂_lift {R : CompleteLocalAlgCat Λ k}
    {ξ η : Fiber (completion p) R} (τ : ξ ⟶ η)
    (x : (coyoneda.obj (op R)).Elements) :
    (completion p).IsHomLift (eqToHom ξ.2 ≫ x.2) (τ.1 ≫ (iotaPush η x.2).hom) := by
  letI := τ.2
  letI : (completion p).IsHomLift x.2 (iotaPush η x.2).hom :=
    (IsHomLift.lift_eqToHom_comp_iff (completion p) x.2 _ η.2).mp
      (iotaPush η x.2).isStronglyCocartesian.toIsHomLift
  exact (IsHomLift.lift_eqToHom_comp_iff (completion p) x.2 _ ξ.2).mpr inferInstance

/-- A fibre morphism over `R` induces a based 2-morphism of the corresponding `ι`
values. -/
private def iotaMap₂ {R : CompleteLocalAlgCat Λ k} {ξ η : Fiber (completion p) R} (τ : ξ ⟶ η) :
    iotaObj ξ ⟶ iotaObj η where
  toNatTrans :=
    { app x :=
        @IsStronglyCocartesian.map _ _ _ _ (completion p) _ _ _ _
          (eqToHom ξ.2 ≫ x.2) (iotaPush ξ x.2).hom (iotaPush ξ x.2).isStronglyCocartesian
          x.1 (iotaPush η x.2).target (𝟙 x.1) (eqToHom ξ.2 ≫ x.2)
          (Category.comp_id _).symm
          (τ.1 ≫ (iotaPush η x.2).hom) (comparison_iotaMap₂_lift τ x)
      naturality := by
        intro x y g
        dsimp only [iotaObj]
        apply IsStronglyCocartesian.ext (completion p) (eqToHom ξ.2 ≫ x.2)
          (iotaPush ξ x.2).hom g.val
        simp only [iotaObj, Category.assoc, IsStronglyCocartesian.fac,
          IsStronglyCocartesian.fac_assoc] }
  isHomLift' := by
    intro x
    letI := (iotaPush ξ x.2).isStronglyCocartesian
    letI := comparison_iotaMap₂_lift τ x
    exact IsStronglyCocartesian.map_isHomLift (completion p)
      (eqToHom ξ.2 ≫ x.2) (iotaPush ξ x.2).hom _ _

/-- Cofibered 2-Yoneda inverse sending a formal object `ξ` over `R` to the based
morphism `f ↦ f_* ξ`. -/
def iota (R : CompleteLocalAlgCat Λ k) :
    Fiber (completion p) R ⥤
      (BasedCategory.ofFunctor (CategoryOfElements.π (coyoneda.obj (op R))) ⥤ᵇ
        BasedCategory.ofFunctor (completion p)) where
  obj ξ := iotaObj ξ
  map τ := iotaMap₂ τ
  map_id := by
    intro ξ
    apply BasedNatTrans.ext
    apply NatTrans.ext
    funext x
    change (iotaMap₂ (𝟙 ξ)).toNatTrans.app x = 𝟙 ((iotaObj ξ).obj x)
    letI : (completion p).IsHomLift (𝟙 x.1) ((iotaMap₂ (𝟙 ξ)).toNatTrans.app x) :=
      (iotaMap₂ (𝟙 ξ)).isHomLift' x
    letI : (completion p).IsHomLift (𝟙 x.1) (𝟙 ((iotaObj ξ).obj x)) :=
      IsHomLift.id (congr_obj (iotaObj ξ).w x)
    apply IsStronglyCocartesian.ext (completion p) (eqToHom ξ.2 ≫ x.2)
      (iotaPush ξ x.2).hom (𝟙 x.1)
    simp only [iotaMap₂, IsStronglyCocartesian.fac]
    change (𝟙 ξ.1) ≫ (iotaPush ξ x.2).hom = (iotaPush ξ x.2).hom ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  map_comp := by
    intro ξ η ζ τ υ
    apply BasedNatTrans.ext
    apply NatTrans.ext
    funext x
    change (iotaMap₂ (τ ≫ υ)).toNatTrans.app x =
      (iotaMap₂ τ).toNatTrans.app x ≫ (iotaMap₂ υ).toNatTrans.app x
    letI : (completion p).IsHomLift (𝟙 x.1) ((iotaMap₂ (τ ≫ υ)).toNatTrans.app x) :=
      (iotaMap₂ (τ ≫ υ)).isHomLift' x
    letI : (completion p).IsHomLift (𝟙 x.1) ((iotaMap₂ τ).toNatTrans.app x) :=
      (iotaMap₂ τ).isHomLift' x
    letI : (completion p).IsHomLift (𝟙 x.1) ((iotaMap₂ υ).toNatTrans.app x) :=
      (iotaMap₂ υ).isHomLift' x
    apply IsStronglyCocartesian.ext (completion p) (eqToHom ξ.2 ≫ x.2)
      (iotaPush ξ x.2).hom (𝟙 x.1)
    simp only [iotaMap₂, Category.assoc, IsStronglyCocartesian.fac,
      IsStronglyCocartesian.fac_assoc]
    change (τ.1 ≫ υ.1) ≫ (iotaPush ζ x.2).hom = τ.1 ≫ υ.1 ≫ (iotaPush ζ x.2).hom
    exact Category.assoc _ _ _

/-- The value of `ι ξ` at `f : R ⟶ S` is the chosen pushforward of `ξ` along `f`. -/
theorem iota_obj_app {R S : CompleteLocalAlgCat Λ k} (ξ : Fiber (completion p) R)
    (f : R ⟶ S) :
    ((iota R).obj ξ).obj ⟨S, f⟩ = (iotaPush ξ f).target := rfl

/-- Evaluation of `ι ξ` at `𝟙 R` recovers `ξ` up to isomorphism. -/
def iota_id {R : CompleteLocalAlgCat Λ k} (ξ : Fiber (completion p) R) :
    ((iota R).obj ξ).obj ⟨R, 𝟙 R⟩ ≅ ξ.1 where
  hom :=
    @IsStronglyCocartesian.map _ _ _ _ (completion p) _ _ _ _
      (eqToHom ξ.2 ≫ 𝟙 R) (iotaPush ξ (𝟙 R)).hom (iotaPush ξ (𝟙 R)).isStronglyCocartesian
      ξ.1.base ξ.1 (eqToHom ξ.2.symm) (𝟙 ξ.1.base)
      (by
        simp only [Category.comp_id, eqToHom_trans]
        rfl)
      (𝟙 ξ.1) (IsHomLift.id (rfl : (completion p).obj ξ.1 = ξ.1.base))
  inv := (iotaPush ξ (𝟙 R)).hom
  hom_inv_id := by
    letI := (iotaPush ξ (𝟙 R)).isStronglyCocartesian
    letI : (completion p).IsHomLift (𝟙 ξ.1.base) (𝟙 ξ.1) := IsHomLift.id rfl
    letI : IsIso (iotaPush ξ (𝟙 R)).hom :=
      IsStronglyCocartesian.isIso_of_base_isIso (completion p) (eqToHom ξ.2 ≫ 𝟙 R) _
    apply (cancel_epi (iotaPush ξ (𝟙 R)).hom).mp
    simp only [← Category.assoc, IsStronglyCocartesian.fac,
      Category.id_comp, Category.comp_id]
    exact (Category.comp_id _).symm
  inv_hom_id := by
    letI := (iotaPush ξ (𝟙 R)).isStronglyCocartesian
    letI : (completion p).IsHomLift (𝟙 ξ.1.base) (𝟙 ξ.1) := IsHomLift.id rfl
    exact IsStronglyCocartesian.fac (completion p) _ _ _ _

omit [IsFibered.InGroupoids p.op] in
private theorem comparison_restrict_hom_ext {ξ η : Restrict p} {f g : ξ ⟶ η}
    (hf : f.formal = g.formal) (hb : f.base = g.base) : f = g := by
  rcases f with ⟨f, fb, hf'⟩
  rcases g with ⟨g, gb, hg'⟩
  change f = g at hf
  change fb = gb at hb
  subst g
  subst gb
  rfl

/-- Restriction of a based morphism `underline R ⟶ hat F` along `C_Λ`, followed by the
counit `can`. -/
def psiRestricted (R : CompleteLocalAlgCat Λ k) :
    (BasedCategory.ofFunctor (CategoryOfElements.π (coyoneda.obj (op R))) ⥤ᵇ
      BasedCategory.ofFunctor (completion p)) ⥤
      RestrictedHom p R where
  obj ψ :=
    { toFunctor :=
        { obj x :=
            (can p).obj
              (Restrict.of x.1 ⟨ψ.obj ⟨inclusion.obj x.1, x.2⟩, congr_obj ψ.w ⟨inclusion.obj x.1, x.2⟩⟩)
          map {x y} f :=
            (can p).map
              { formal := ψ.map
                  (CategoryOfElements.homMk
                    (⟨inclusion.obj x.1, x.2⟩ : (coyoneda.obj (op R)).Elements)
                    (⟨inclusion.obj y.1, y.2⟩ : (coyoneda.obj (op R)).Elements)
                    (inclusion.map f.val) f.property)
                base := f.val
                over := by
                  let g := CategoryOfElements.homMk
                    (⟨inclusion.obj x.1, x.2⟩ : (coyoneda.obj (op R)).Elements)
                    (⟨inclusion.obj y.1, y.2⟩ : (coyoneda.obj (op R)).Elements)
                    (inclusion.map f.val) f.property
                  letI : (completion p).IsHomLift (inclusion.map f.val) (ψ.map g) :=
                    comparison_based_map_lift ψ g
                  exact IsHomLift.fac (completion p) (inclusion.map f.val) (ψ.map g) }
          map_id := by
            intro x
            change (can p).map _ = 𝟙 _
            rw [← (can p).map_id]
            congr 1
            apply comparison_restrict_hom_ext
            · change ψ.map _ = 𝟙 _
              trans ψ.map (𝟙 ⟨inclusion.obj x.1, x.2⟩)
              · congr 1
              · exact ψ.toFunctor.map_id _
            · rfl
          map_comp := by
            intro x y z f g
            change (can p).map _ = (can p).map _ ≫ (can p).map _
            rw [← (can p).map_comp]
            congr 1
            apply comparison_restrict_hom_ext
            · change ψ.map _ = ψ.map _ ≫ ψ.map _
              rw [← ψ.toFunctor.map_comp]
              congr 1
            · rfl }
      w := by
        refine CategoryTheory.Functor.ext
          (h_obj := fun x ↦ congr_obj (basedCan p).w _) ?_
        intro x y f
        exact congr_hom (basedCan p).w _ }
  map {ψ χ} t :=
    { toNatTrans :=
        { app x :=
            (can p).map
              (Restrict.ofHom
                ⟨t.toNatTrans.app ⟨inclusion.obj x.1, x.2⟩, t.isHomLift' ⟨inclusion.obj x.1, x.2⟩⟩)
          naturality := by
            intro x y f
            change (can p).map _ ≫ (can p).map _ = (can p).map _ ≫ (can p).map _
            rw [← (can p).map_comp, ← (can p).map_comp]
            congr 1
            apply comparison_restrict_hom_ext
            · exact t.toNatTrans.naturality _
            · exact (Category.comp_id _).trans (Category.id_comp _).symm }
      isHomLift' := by
        intro x
        exact comparison_based_map_lift (basedCan p)
          (Restrict.ofHom (A := x.1)
            (ξ := ⟨ψ.obj ⟨inclusion.obj x.1, x.2⟩,
              congr_obj ψ.w ⟨inclusion.obj x.1, x.2⟩⟩)
            (η := ⟨χ.obj ⟨inclusion.obj x.1, x.2⟩,
              congr_obj χ.w ⟨inclusion.obj x.1, x.2⟩⟩)
            ⟨t.toNatTrans.app ⟨inclusion.obj x.1, x.2⟩,
              t.isHomLift' ⟨inclusion.obj x.1, x.2⟩⟩) }
  map_id := by
    intro ψ
    apply BasedNatTrans.ext
    apply NatTrans.ext
    funext x
    change (can p).map _ = 𝟙 _
    rw [← (can p).map_id]
    congr 1
  map_comp := by
    intro ψ χ ω t u
    apply BasedNatTrans.ext
    apply NatTrans.ext
    funext x
    change (can p).map _ = (can p).map _ ≫ (can p).map _
    rw [← (can p).map_comp]
    congr 1

private theorem comparison_op_map_lift
    {A B : ArtinianLocalAlgCat Λ k} {a b c : F}
    (f : A ⟶ B) (φ : a ⟶ b) (ψ : a ⟶ c)
    (hφ : p.IsHomLift f φ) (hψ : p.IsHomLift f ψ) :
    p.op.IsHomLift (p.op.map φ.op) ψ.op := by
  cases hφ
  exact Along.isHomLift_op hψ

/-- Evaluation of a formal morphism at the nilpotency stage lifts its quotient factor. -/
private theorem comparison_can_stage_lift {ξ η : FormalObject p} (a : ξ ⟶ η)
    (A : ArtinianLocalAlgCat Λ k) (hη : η.base = inclusion.obj A) :
    p.IsHomLift (truncationFactor (a.base ≫ eqToHom hη))
      (a.app (nilpotencyIndex A) ≫ canPush (Restrict.of A ⟨η, hη⟩)) := by
  rcases η with ⟨S, s, ho, hs⟩
  change S = inclusion.obj A at hη
  subst S
  let η : FormalObject p := ⟨inclusion.obj A, s, ho, hs⟩
  let ηA := Restrict.of A (⟨η, rfl⟩ : Fiber (completion p) (inclusion.obj A))
  let m := nilpotencyIndex A
  letI : p.IsHomLift (truncationNilpotencyIso A).hom (canPush ηA) := by
    have h : p.op.IsHomLift (truncationNilpotencyIso A).hom.op
        (Functor.IsPreFibered.pullbackMap (p := p.op)
          (ha := congrArg Opposite.op (ho m))
          (truncationNilpotencyIso A).hom.op) := inferInstance
    have unop_lift {U V : (ArtinianLocalAlgCat Λ k)ᵒᵖ} {a b : Fᵒᵖ}
        {f : U ⟶ V} {φ : a ⟶ b} (h : p.op.IsHomLift f φ) :
        p.IsHomLift f.unop φ.unop := by
      cases h
      exact CategoryTheory.Functor.IsHomLift.map (p := p) _
    exact unop_lift h
  letI := a.over m
  have hq : a.baseTrunc m ≫ (truncationNilpotencyIso A).hom =
      truncationFactor a.base := by
    apply ArtinianLocalAlgCat.hom_ext
    apply Ideal.Quotient.algHom_ext
    apply AlgHom.ext
    intro r
    have ht := DFunLike.congr_fun (a.baseTrunc_spec m) r
    change truncationNilpotencyAlgEquiv A
        ((a.baseTrunc m).hom (Ideal.Quotient.mk _ r)) = a.base.hom r
    change (a.baseTrunc m).hom (Ideal.Quotient.mk _ r) =
      Ideal.Quotient.mk _ (a.base.hom r) at ht
    exact congrArg (truncationNilpotencyAlgEquiv A) ht
  change p.IsHomLift (truncationFactor a.base) (a.app m ≫ canPush ηA)
  exact hq ▸ (inferInstance : p.IsHomLift
    (a.baseTrunc m ≫ (truncationNilpotencyIso A).hom) (a.app m ≫ canPush ηA))

private theorem comparison_iota_test_lift {R : CompleteLocalAlgCat Λ k}
    (ξ : Fiber (completion p) R) (x : (restrictedCoyoneda R).Elements) :
    p.IsHomLift (truncationFactor x.2)
      ((iotaPush ξ x.2).hom.app (nilpotencyIndex x.1) ≫
        canPush (Restrict.of x.1
          ⟨(iotaPush ξ x.2).target, congr_obj (iotaObj ξ).w ⟨inclusion.obj x.1, x.2⟩⟩)) := by
  rcases ξ with ⟨⟨S, s, ho, hs⟩, hS⟩
  change S = R at hS
  subst S
  let ξF : Fiber (completion p) R := ⟨⟨R, s, ho, hs⟩, rfl⟩
  let l := iotaPush ξF x.2
  let hη := congr_obj (iotaObj ξF).w ⟨inclusion.obj x.1, x.2⟩
  have hb : l.hom.base ≫ eqToHom hη = x.2 := by
    letI := l.isStronglyCocartesian
    have ht := IsHomLift.fac (completion p) (eqToHom ξF.2 ≫ x.2) l.hom
    change (eqToHom ξF.2 ≫ x.2) =
      eqToHom (rfl : R = R) ≫ l.hom.base ≫ eqToHom hη at ht
    simpa only [eqToHom_refl, Category.id_comp] using ht.symm
  have ht := comparison_can_stage_lift l.hom x.1 hη
  rw [hb] at ht
  exact ht

/-- Component of `Ψ(ι ξ) ⟶ underline ξ` at a test object `⟨A, α⟩`. -/
private def homEquivInverse_iota_app {R : CompleteLocalAlgCat Λ k}
    (ξ : Fiber (completion p) R) (x : (restrictedCoyoneda R).Elements) :
    ((psiRestricted R).obj ((iota R).obj ξ)).obj x ⟶
      ((toRestrictedHom R).obj ξ).obj x :=
  let m := nilpotencyIndex x.1
  let l := iotaPush ξ x.2
  let ψ :=
    l.hom.app m ≫
      canPush (Restrict.of x.1 ⟨l.target, congr_obj (iotaObj ξ).w ⟨inclusion.obj x.1, x.2⟩⟩)
  Along.cartesianUnop (p := p) (p.op.map (Quiver.Hom.op ψ)) (Quiver.Hom.op ψ)
    (Quiver.Hom.op (toRestrictedHomPush ξ x))
    (IsFibered.InGroupoids.all_isCartesian (p := p.op) (Quiver.Hom.op ψ))
    (comparison_op_map_lift (truncationFactor x.2) ψ (toRestrictedHomPush ξ x)
      (comparison_iota_test_lift ξ x) (toRestrictedHomPush_isHomLift ξ x))

/-- Inverse component of `underline ξ ⟶ Ψ(ι ξ)` at a test object. -/
private def homEquivInverse_iota_app_inv {R : CompleteLocalAlgCat Λ k}
    (ξ : Fiber (completion p) R) (x : (restrictedCoyoneda R).Elements) :
    ((toRestrictedHom R).obj ξ).obj x ⟶
      ((psiRestricted R).obj ((iota R).obj ξ)).obj x :=
  let m := nilpotencyIndex x.1
  let l := iotaPush ξ x.2
  let ψ :=
    l.hom.app m ≫
      canPush (Restrict.of x.1 ⟨l.target, congr_obj (iotaObj ξ).w ⟨inclusion.obj x.1, x.2⟩⟩)
  Along.cartesianUnop (p := p)
    (p.op.map (Quiver.Hom.op (toRestrictedHomPush ξ x))) (Quiver.Hom.op (toRestrictedHomPush ξ x))
    (Quiver.Hom.op ψ)
    (IsFibered.InGroupoids.all_isCartesian (p := p.op) (Quiver.Hom.op (toRestrictedHomPush ξ x)))
    (comparison_op_map_lift (truncationFactor x.2) (toRestrictedHomPush ξ x) ψ
      (toRestrictedHomPush_isHomLift ξ x) (comparison_iota_test_lift ξ x))

private theorem comparison_cartesianUnop_lift
    {A B : (ArtinianLocalAlgCat Λ k)ᵒᵖ} {a b c : Fᵒᵖ}
    (f : A ⟶ B) (φ : b ⟶ a) (ψ : c ⟶ a)
    (hφ : p.op.IsCartesian f φ) (hψ : p.op.IsHomLift f ψ) :
    p.IsHomLift (𝟙 A.unop) (Along.cartesianUnop f φ ψ hφ hψ) := by
  letI := hφ
  letI := hψ
  have h : p.op.IsHomLift (𝟙 A) (IsCartesian.map p.op f φ ψ) := inferInstance
  have unop_lift {U V : (ArtinianLocalAlgCat Λ k)ᵒᵖ} {a b : Fᵒᵖ}
      {f : U ⟶ V} {φ : a ⟶ b} (h : p.op.IsHomLift f φ) :
      p.IsHomLift f.unop φ.unop := by
    cases h
    exact CategoryTheory.Functor.IsHomLift.map (p := p) _
  exact unop_lift h

private theorem comparison_cartesianUnop_fac
    {A B : (ArtinianLocalAlgCat Λ k)ᵒᵖ} {a b c : Fᵒᵖ}
    (f : A ⟶ B) (φ : b ⟶ a) (ψ : c ⟶ a)
    (hφ : p.op.IsCartesian f φ) (hψ : p.op.IsHomLift f ψ) :
    φ.unop ≫ Along.cartesianUnop f φ ψ hφ hψ = ψ.unop := by
  letI := hφ
  letI := hψ
  exact congrArg Quiver.Hom.unop (IsCartesian.fac p.op f φ ψ)

private theorem comparison_homEquivInverse_iota_app_lift {R : CompleteLocalAlgCat Λ k}
    (ξ : Fiber (completion p) R) (x : (restrictedCoyoneda R).Elements) :
    p.IsHomLift (𝟙 x.1) (homEquivInverse_iota_app ξ x) := by
  let ψ := (iotaPush ξ x.2).hom.app (nilpotencyIndex x.1) ≫
    canPush (Restrict.of x.1
      ⟨(iotaPush ξ x.2).target, congr_obj (iotaObj ξ).w ⟨inclusion.obj x.1, x.2⟩⟩)
  letI := comparison_iota_test_lift ξ x
  have hb := IsHomLift.codomain_eq p (truncationFactor x.2) ψ
  exact hb ▸ comparison_cartesianUnop_lift (p.op.map ψ.op) ψ.op
    (toRestrictedHomPush ξ x).op
    (IsFibered.InGroupoids.all_isCartesian (p := p.op) ψ.op)
    (comparison_op_map_lift (truncationFactor x.2) ψ (toRestrictedHomPush ξ x)
      (comparison_iota_test_lift ξ x) (toRestrictedHomPush_isHomLift ξ x))

private theorem comparison_homEquivInverse_iota_app_inv_lift {R : CompleteLocalAlgCat Λ k}
    (ξ : Fiber (completion p) R) (x : (restrictedCoyoneda R).Elements) :
    p.IsHomLift (𝟙 x.1) (homEquivInverse_iota_app_inv ξ x) := by
  let ψ := (iotaPush ξ x.2).hom.app (nilpotencyIndex x.1) ≫
    canPush (Restrict.of x.1
      ⟨(iotaPush ξ x.2).target, congr_obj (iotaObj ξ).w ⟨inclusion.obj x.1, x.2⟩⟩)
  letI := toRestrictedHomPush_isHomLift ξ x
  have hb := IsHomLift.codomain_eq p (truncationFactor x.2) (toRestrictedHomPush ξ x)
  exact hb ▸ comparison_cartesianUnop_lift (p.op.map (toRestrictedHomPush ξ x).op)
    (toRestrictedHomPush ξ x).op ψ.op
    (IsFibered.InGroupoids.all_isCartesian (p := p.op) (toRestrictedHomPush ξ x).op)
    (comparison_op_map_lift (truncationFactor x.2) (toRestrictedHomPush ξ x) ψ
      (toRestrictedHomPush_isHomLift ξ x) (comparison_iota_test_lift ξ x))

private theorem comparison_homEquivInverse_iota_app_fac {R : CompleteLocalAlgCat Λ k}
    (ξ : Fiber (completion p) R) (x : (restrictedCoyoneda R).Elements) :
    ((iotaPush ξ x.2).hom.app (nilpotencyIndex x.1) ≫
      canPush (Restrict.of x.1
        ⟨(iotaPush ξ x.2).target, congr_obj (iotaObj ξ).w ⟨inclusion.obj x.1, x.2⟩⟩)) ≫
      homEquivInverse_iota_app ξ x = toRestrictedHomPush ξ x := by
  dsimp only [homEquivInverse_iota_app]
  exact comparison_cartesianUnop_fac _ _ _ _ _

private theorem comparison_homEquivInverse_iota_app_inv_fac {R : CompleteLocalAlgCat Λ k}
    (ξ : Fiber (completion p) R) (x : (restrictedCoyoneda R).Elements) :
    toRestrictedHomPush ξ x ≫ homEquivInverse_iota_app_inv ξ x =
      (iotaPush ξ x.2).hom.app (nilpotencyIndex x.1) ≫
        canPush (Restrict.of x.1
          ⟨(iotaPush ξ x.2).target, congr_obj (iotaObj ξ).w ⟨inclusion.obj x.1, x.2⟩⟩) := by
  dsimp only [homEquivInverse_iota_app_inv]
  exact comparison_cartesianUnop_fac _ _ _ _ _

/-- `Ψ(ι ξ) ≅ underline ξ` as based morphisms over `C_Λ`. -/
def homEquivInverse_iota_iso {R : CompleteLocalAlgCat Λ k}
    (ξ : Fiber (completion p) R) :
    (psiRestricted R).obj ((iota R).obj ξ) ≅ (toRestrictedHom R).obj ξ where
  hom :=
    { toNatTrans :=
        { app x := homEquivInverse_iota_app ξ x
          naturality := sorry }
      isHomLift' := comparison_homEquivInverse_iota_app_lift ξ }
  inv :=
    { toNatTrans :=
        { app x := homEquivInverse_iota_app_inv ξ x
          naturality := sorry }
      isHomLift' := comparison_homEquivInverse_iota_app_inv_lift ξ }
  hom_inv_id := by
    apply BasedNatTrans.ext
    apply NatTrans.ext
    funext x
    change homEquivInverse_iota_app ξ x ≫ homEquivInverse_iota_app_inv ξ x = 𝟙 _
    let ψ := (iotaPush ξ x.2).hom.app (nilpotencyIndex x.1) ≫
      canPush (Restrict.of x.1
        ⟨(iotaPush ξ x.2).target, congr_obj (iotaObj ξ).w ⟨inclusion.obj x.1, x.2⟩⟩)
    letI := comparison_iota_test_lift ξ x
    letI := comparison_stronglyCocartesian_of_lift p (truncationFactor x.2) ψ
    letI := comparison_homEquivInverse_iota_app_lift ξ x
    letI := comparison_homEquivInverse_iota_app_inv_lift ξ x
    letI : p.IsHomLift (𝟙 x.1)
        (𝟙 (((psiRestricted R).obj ((iota R).obj ξ)).obj x)) :=
      IsHomLift.id (congr_obj ((psiRestricted R).obj ((iota R).obj ξ)).w x)
    apply IsStronglyCocartesian.ext p (truncationFactor x.2) ψ (𝟙 x.1)
    dsimp only [ψ]
    simp only [← Category.assoc, comparison_homEquivInverse_iota_app_fac,
      comparison_homEquivInverse_iota_app_inv_fac, Category.comp_id]
    exact (Category.comp_id _).symm
  inv_hom_id := by
    apply BasedNatTrans.ext
    apply NatTrans.ext
    funext x
    change homEquivInverse_iota_app_inv ξ x ≫ homEquivInverse_iota_app ξ x = 𝟙 _
    letI := toRestrictedHomPush_isHomLift ξ x
    letI := comparison_stronglyCocartesian_of_lift p
      (truncationFactor x.2) (toRestrictedHomPush ξ x)
    letI := comparison_homEquivInverse_iota_app_lift ξ x
    letI := comparison_homEquivInverse_iota_app_inv_lift ξ x
    letI : p.IsHomLift (𝟙 x.1) (𝟙 (((toRestrictedHom R).obj ξ).obj x)) :=
      IsHomLift.id (congr_obj ((toRestrictedHom R).obj ξ).w x)
    apply IsStronglyCocartesian.ext p (truncationFactor x.2)
      (toRestrictedHomPush ξ x) (𝟙 x.1)
    simp only [← Category.assoc, comparison_homEquivInverse_iota_app_inv_fac,
      comparison_homEquivInverse_iota_app_fac, Category.comp_id]
    exact (Category.comp_id _).symm

/-- Stage of `hat(underline ξ)` at a truncation of `f : R ⟶ S`. -/
private def iotaCompletionStage {R : CompleteLocalAlgCat Λ k} (ξ : Fiber (completion p) R)
    (x : (coyoneda.obj (op R)).Elements) (n : ℕ) :
    ξ.1.system.family n ⟶ ((toRestrictedHom R).obj ξ).obj (phiRestrictedStage x n) :=
  let m := nilpotencyIndex (x.1.truncation n)
  have h : m ≤ n := by
    apply Nat.find_min'
    change IsLocalRing.maximalIdeal
      (x.1.carrier ⧸ (CompleteLocalAlgCat.maximalIdeal x.1 ^ (n + 1))) ^ (n + 1) = ⊥
    rw [← IsLocalRing.map_maximalIdeal_of_surjective
      (Ideal.Quotient.mk (CompleteLocalAlgCat.maximalIdeal x.1 ^ (n + 1)))
      Ideal.Quotient.mk_surjective, ← Ideal.map_pow]
    exact (Ideal.map_eq_bot_iff_le_ker _).mpr (by rw [Ideal.mk_ker])
  ξ.1.system.transitionMap h ≫ toRestrictedHomPush ξ (phiRestrictedStage x n)

private theorem comparison_iotaCompletionStage_lift {R : CompleteLocalAlgCat Λ k}
    (ξ : Fiber (completion p) R) (x : (coyoneda.obj (op R)).Elements) (n : ℕ) :
    p.IsHomLift (truncationHom (eqToHom ξ.2 ≫ x.2) n) (iotaCompletionStage ξ x n) := by
  rcases ξ with ⟨⟨S, s, ho, hs⟩, hS⟩
  change S = R at hS
  subst S
  let ξ : FormalObject p := ⟨R, s, ho, hs⟩
  let ξF : Fiber (completion p) R := ⟨ξ, rfl⟩
  let m := nilpotencyIndex (x.1.truncation n)
  have h : m ≤ n := by
    apply Nat.find_min'
    change IsLocalRing.maximalIdeal
      (x.1.carrier ⧸ (CompleteLocalAlgCat.maximalIdeal x.1 ^ (n + 1))) ^ (n + 1) = ⊥
    rw [← IsLocalRing.map_maximalIdeal_of_surjective
      (Ideal.Quotient.mk (CompleteLocalAlgCat.maximalIdeal x.1 ^ (n + 1)))
      Ideal.Quotient.mk_surjective, ← Ideal.map_pow]
    exact (Ideal.map_eq_bot_iff_le_ker _).mpr (by rw [Ideal.mk_ker])
  change p.IsHomLift (truncationHom x.2 n)
    (s.transitionMap h ≫ toRestrictedHomPush ξF (phiRestrictedStage x n))
  let bmap := eqToHom (ho n).symm ≫ p.map (s.transitionMap h) ≫ eqToHom (ho m)
  letI : p.IsHomLift bmap (s.transitionMap h) :=
    IsHomLift.of_fac p bmap _ (ho n) (ho m) rfl
  letI := toRestrictedHomPush_isHomLift ξF (phiRestrictedStage x n)
  have hq : bmap ≫ truncationFactor (phiRestrictedStage x n).2 = truncationHom x.2 n := by
    apply ArtinianLocalAlgCat.hom_ext
    apply Ideal.Quotient.algHom_ext
    apply AlgHom.ext
    intro r
    have ht := DFunLike.congr_fun (stageTransition_quotient ξ h) r
    exact congrArg (truncationFactor (phiRestrictedStage x n).2).hom ht
  exact hq ▸ (inferInstance : p.IsHomLift
    (bmap ≫ truncationFactor (phiRestrictedStage x n).2)
    (s.transitionMap h ≫ toRestrictedHomPush ξF (phiRestrictedStage x n)))

/-- Successor compatibility of the stage maps defining the completion comparison.
This proof obligation is kept explicit until transition/pushforward compatibility
for varying nilpotency indices is available. -/
theorem comparison_iotaCompletionStage_naturality {R : CompleteLocalAlgCat Λ k}
    (ξ : Fiber (completion p) R) (x : (coyoneda.obj (op R)).Elements) :
    ∀ n : ℕ, ξ.1.system.stepMap n ≫ iotaCompletionStage ξ x n =
      iotaCompletionStage ξ x (n + 1) ≫
        (((phiRestricted R).obj ((toRestrictedHom R).obj ξ)).obj x).system.stepMap n := by
  sorry

/-- Formal morphism from `ξ` to the value of `hat(underline ξ)` at `f : R ⟶ S`. -/
private def iotaCompletionHom {R : CompleteLocalAlgCat Λ k} (ξ : Fiber (completion p) R)
    (x : (coyoneda.obj (op R)).Elements) :
    ξ.1 ⟶ ((phiRestricted R).obj ((toRestrictedHom R).obj ξ)).obj x :=
  FormalObject.Hom.of (eqToHom ξ.2 ≫ x.2)
    (fun k ↦ iotaCompletionStage ξ x k)
    (fun k ↦ truncationHom (eqToHom ξ.2 ≫ x.2) k)
    (comparison_iotaCompletionStage_lift ξ x)
    (fun k ↦ by apply RingHom.ext; intro r; rfl)
    (comparison_iotaCompletionStage_naturality ξ x)

private theorem comparison_iotaCompletionHom_lift {R : CompleteLocalAlgCat Λ k}
    (ξ : Fiber (completion p) R) (x : (coyoneda.obj (op R)).Elements) :
    (completion p).IsHomLift (eqToHom ξ.2 ≫ x.2) (iotaCompletionHom ξ x) := by
  apply IsHomLift.of_fac (completion p) _ _ rfl rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- Component of `ι ξ ⟶ hat(underline ξ)` at `f : R ⟶ S`. -/
private def iota_iso_completion_hom {R : CompleteLocalAlgCat Λ k} (ξ : Fiber (completion p) R)
    (x : (coyoneda.obj (op R)).Elements) :
    ((iota R).obj ξ).obj x ⟶ ((phiRestricted R).obj ((toRestrictedHom R).obj ξ)).obj x :=
  @IsStronglyCocartesian.map _ _ _ _ (completion p) _ _ _ _
    (eqToHom ξ.2 ≫ x.2) (iotaPush ξ x.2).hom (iotaPush ξ x.2).isStronglyCocartesian
    x.1 (((phiRestricted R).obj ((toRestrictedHom R).obj ξ)).obj x) (𝟙 x.1)
    (eqToHom ξ.2 ≫ x.2) (Category.comp_id _).symm (iotaCompletionHom ξ x)
    (by
      apply IsHomLift.of_fac (completion p) _ _ rfl rfl
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl)

/-- `ι ξ` is isomorphic to the completion of `underline ξ`. -/
def iota_iso_completion {R : CompleteLocalAlgCat Λ k} (ξ : Fiber (completion p) R) :
    (iota R).obj ξ ≅ (phiRestricted R).obj ((toRestrictedHom R).obj ξ) where
  hom :=
    { toNatTrans :=
        { app x := iota_iso_completion_hom ξ x
          naturality := sorry }
      isHomLift' := by
        intro x
        letI := (iotaPush ξ x.2).isStronglyCocartesian
        letI := comparison_iotaCompletionHom_lift ξ x
        exact IsStronglyCocartesian.map_isHomLift (completion p)
          (eqToHom ξ.2 ≫ x.2) (iotaPush ξ x.2).hom _ _ }
  inv :=
    { toNatTrans :=
        { app x :=
            @IsStronglyCocartesian.map _ _ _ _ (completion p) _ _ _ _
              (eqToHom ξ.2 ≫ x.2) (iotaCompletionHom ξ x) (by
                letI : (completion p).IsHomLift (eqToHom ξ.2 ≫ x.2)
                    (iotaCompletionHom ξ x) := by
                  apply IsHomLift.of_fac (completion p) _ _ rfl rfl
                  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
                  rfl
                exact comparison_stronglyCocartesian_of_lift (completion p) _ _)
              x.1 (iotaPush ξ x.2).target (𝟙 x.1) (eqToHom ξ.2 ≫ x.2)
              (Category.comp_id _).symm (iotaPush ξ x.2).hom
              (iotaPush ξ x.2).isStronglyCocartesian.toIsHomLift
          naturality := sorry }
      isHomLift' := by
        intro x
        letI := comparison_iotaCompletionHom_lift ξ x
        letI := comparison_stronglyCocartesian_of_lift (completion p)
          (eqToHom ξ.2 ≫ x.2) (iotaCompletionHom ξ x)
        letI := (iotaPush ξ x.2).isStronglyCocartesian
        exact IsStronglyCocartesian.map_isHomLift (completion p)
          (eqToHom ξ.2 ≫ x.2) (iotaCompletionHom ξ x) _ _ }
  hom_inv_id := by
    apply BasedNatTrans.ext
    apply NatTrans.ext
    funext x
    change iota_iso_completion_hom ξ x ≫ _ = 𝟙 (iotaPush ξ x.2).target
    dsimp only [iota_iso_completion_hom]
    letI : (completion p).IsHomLift (𝟙 x.1) (𝟙 (iotaPush ξ x.2).target) :=
      IsHomLift.id (congr_obj (iotaObj ξ).w x)
    letI := (iotaPush ξ x.2).isStronglyCocartesian
    letI := comparison_iotaCompletionHom_lift ξ x
    letI := comparison_stronglyCocartesian_of_lift (completion p)
      (eqToHom ξ.2 ≫ x.2) (iotaCompletionHom ξ x)
    apply IsStronglyCocartesian.ext (completion p) (eqToHom ξ.2 ≫ x.2)
      (iotaPush ξ x.2).hom (𝟙 x.1)
    simp only [iota_iso_completion_hom, Category.assoc,
      IsStronglyCocartesian.fac, IsStronglyCocartesian.fac_assoc, Category.comp_id]
  inv_hom_id := by
    apply BasedNatTrans.ext
    apply NatTrans.ext
    funext x
    change _ ≫ iota_iso_completion_hom ξ x = 𝟙 _
    dsimp only [iota_iso_completion_hom]
    letI : (completion p).IsHomLift (𝟙 x.1)
        (𝟙 (((phiRestricted R).obj ((toRestrictedHom R).obj ξ)).obj x)) :=
      IsHomLift.id rfl
    letI := (iotaPush ξ x.2).isStronglyCocartesian
    letI := comparison_iotaCompletionHom_lift ξ x
    letI := comparison_stronglyCocartesian_of_lift (completion p)
      (eqToHom ξ.2 ≫ x.2) (iotaCompletionHom ξ x)
    apply IsStronglyCocartesian.ext (completion p) (eqToHom ξ.2 ≫ x.2)
      (iotaCompletionHom ξ x) (𝟙 x.1)
    simp only [iota_iso_completion_hom, Category.assoc,
      IsStronglyCocartesian.fac, IsStronglyCocartesian.fac_assoc, Category.comp_id]

end

end FormalObject
