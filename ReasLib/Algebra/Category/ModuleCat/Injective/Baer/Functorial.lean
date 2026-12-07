module

public import ReasLib.Algebra.Category.ModuleCat.Injective.Baer.Step
public import Mathlib.Algebra.Category.ModuleCat.AB

@[expose] public section

/-!
# Functoriality of the One-Step Baer Construction

Reindexing the two categorical coproducts along a module morphism gives a map of the defining
spans and hence a map of pushouts.  This file packages those maps into the Baer step functor and
records its natural monomorphism and ideal-extension API.
-/

open CategoryTheory Limits

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe v u

namespace ModuleCat.Baer

variable (R : Type u) [Ring R]

namespace Index

/-- Postcomposition by `f` sends a Baer index over `M` to one over `N`. -/
abbrev map {M N : ModuleCat.{max u v} R} (f : M ⟶ N) : Index R M → Index R N :=
  fun j ↦ ⟨j.1, j.2 ≫ f⟩

/-- Reindexing by an identity morphism fixes every Baer index. -/
theorem map_id (M : ModuleCat.{max u v} R) (j : Index R M) :
    map R (𝟙 M) j = j := by
  rcases j with ⟨I, φ⟩
  simp [map]

/-- Reindexing along a composite is iterated reindexing. -/
theorem map_comp {M N P : ModuleCat.{max u v} R} (f : M ⟶ N) (g : N ⟶ P)
    (j : Index R M) :
    map R (f ≫ g) j = map R g (map R f j) := by
  rfl

end Index

/-- The reindexing map between the coproducts of ideal domains. -/
noncomputable def idealCoproductMap {M N : ModuleCat.{max u v} R} (f : M ⟶ N) :
    idealCoproduct R M ⟶ idealCoproduct R N :=
  Sigma.map' (Index.map R f) fun _ ↦ 𝟙 _

/-- The reindexing map between the coproducts of copies of `R`. -/
noncomputable def ringCoproductMap {M N : ModuleCat.{max u v} R} (f : M ⟶ N) :
    ringCoproduct R M ⟶ ringCoproduct R N :=
  Sigma.map' (Index.map R f) fun _ ↦ 𝟙 _

/-- Reindexing the ideal coproduct sends each coprojection to its reindexed coprojection. -/
@[reassoc (attr := simp)]
theorem idealι_coproductMap {M N : ModuleCat.{max u v} R} (f : M ⟶ N)
    (j : Index R M) :
    idealι R M j ≫ idealCoproductMap R f = idealι R N (Index.map R f j) := by
  simp [idealι, idealCoproductMap]

/-- Reindexing the ring coproduct sends each coprojection to its reindexed coprojection. -/
@[reassoc (attr := simp)]
theorem ringι_coproductMap {M N : ModuleCat.{max u v} R} (f : M ⟶ N)
    (j : Index R M) :
    ringι R M j ≫ ringCoproductMap R f = ringι R N (Index.map R f j) := by
  simp [ringι, ringCoproductMap]

/-- Reindexing the ideal coproduct preserves identity morphisms. -/
theorem idealCoproductMap_id (M : ModuleCat.{max u v} R) :
    idealCoproductMap R (𝟙 M) = 𝟙 (idealCoproduct R M) := by
  apply Sigma.hom_ext
  intro j
  simp only [idealι_coproductMap, Category.comp_id]
  rfl

/-- Reindexing the ideal coproduct preserves composition. -/
theorem idealCoproductMap_comp {M N P : ModuleCat.{max u v} R} (f : M ⟶ N)
    (g : N ⟶ P) :
    idealCoproductMap R (f ≫ g) = idealCoproductMap R f ≫ idealCoproductMap R g := by
  apply Sigma.hom_ext
  intro j
  simp only [idealι_coproductMap, idealι_coproductMap_assoc]
  rfl

/-- Reindexing the ring coproduct preserves identity morphisms. -/
theorem ringCoproductMap_id (M : ModuleCat.{max u v} R) :
    ringCoproductMap R (𝟙 M) = 𝟙 (ringCoproduct R M) := by
  apply Sigma.hom_ext
  intro j
  simp only [ringι_coproductMap, Index.map_id, Category.comp_id]

/-- Reindexing the ring coproduct preserves composition. -/
theorem ringCoproductMap_comp {M N P : ModuleCat.{max u v} R} (f : M ⟶ N)
    (g : N ⟶ P) :
    ringCoproductMap R (f ≫ g) = ringCoproductMap R f ≫ ringCoproductMap R g := by
  apply Sigma.hom_ext
  intro j
  simp only [ringι_coproductMap, ringι_coproductMap_assoc,
    Index.map_comp]

/-- The ideal-inclusion side of the Baer span is natural in the module. -/
theorem toRing_naturality {M N : ModuleCat.{max u v} R} (f : M ⟶ N) :
    CommSq (toRing R M) (idealCoproductMap R f)
      (ringCoproductMap R f) (toRing R N) := by
  constructor
  apply Sigma.hom_ext
  intro j
  simp [toRing, idealCoproductMap, ringCoproductMap, ringι, Index.map]

/-- The side of the Baer span assembled from ideal maps is natural in the module. -/
theorem toModule_naturality {M N : ModuleCat.{max u v} R} (f : M ⟶ N) :
    CommSq (toModule R M) (idealCoproductMap R f) f (toModule R N) := by
  constructor
  apply Sigma.hom_ext
  intro j
  simp [toModule, idealCoproductMap, Index.map]

/-- The morphism of Baer spans induced by a module morphism. -/
@[stacks 05NW "Baer span morphism"]
noncomputable def spanMap {M N : ModuleCat.{max u v} R} (f : M ⟶ N) :
    span (toRing R M) (toModule R M) ⟶ span (toRing R N) (toModule R N) :=
  spanHomMk (idealCoproductMap R f) (ringCoproductMap R f) f
    (toRing_naturality R f).w (toModule_naturality R f).w

/-- The induced morphism of Baer spans preserves identity morphisms. -/
theorem spanMap_id (M : ModuleCat.{max u v} R) :
    spanMap R (𝟙 M) = 𝟙 (span (toRing R M) (toModule R M)) := by
  apply NatTrans.ext
  funext j
  rcases j with (_ | _ | _) <;> simp [spanMap, idealCoproductMap_id, ringCoproductMap_id]

/-- The induced morphism of Baer spans preserves composition. -/
theorem spanMap_comp {M N P : ModuleCat.{max u v} R} (f : M ⟶ N) (g : N ⟶ P) :
    spanMap R (f ≫ g) = spanMap R f ≫ spanMap R g := by
  apply NatTrans.ext
  funext j
  rcases j with (_ | _ | _) <;> simp [spanMap, idealCoproductMap_comp, ringCoproductMap_comp]

/-- The defining Baer span, functorial in the target module. -/
@[stacks 05NW "Baer span functor"]
noncomputable def spanFunctor :
    ModuleCat.{max u v} R ⥤ WalkingSpan ⥤ ModuleCat.{max u v} R where
  obj M := span (toRing R M) (toModule R M)
  map := spanMap R
  map_id := spanMap_id R
  map_comp := spanMap_comp R

/-- The one-step Baer construction is the colimit of the functorial Baer span. -/
@[stacks 05NW "Baer step functor"]
noncomputable def stepFunctor : ModuleCat.{max u v} R ⥤ ModuleCat.{max u v} R :=
  spanFunctor R ⋙ colim

/-- The morphism between Baer steps induced by a module morphism. -/
noncomputable abbrev stepMap {M N : ModuleCat.{max u v} R} (f : M ⟶ N) :
    step R M ⟶ step R N :=
  (stepFunctor R).map f

/-- The induced map between Baer steps is compatible with the ring-coproduct maps. -/
@[reassoc (attr := simp)]
theorem fromRing_stepMap {M N : ModuleCat.{max u v} R} (f : M ⟶ N) :
    fromRing R M ≫ stepMap R f = ringCoproductMap R f ≫ fromRing R N := by
  exact colimit.ι_map (spanMap R f) WalkingSpan.left

/-- The canonical inclusions are compatible with the induced maps between Baer steps. -/
@[reassoc (attr := simp)]
theorem inclusion_naturality {M N : ModuleCat.{max u v} R} (f : M ⟶ N) :
    f ≫ inclusion R N = inclusion R M ≫ stepMap R f := by
  exact (colimit.ι_map (spanMap R f) WalkingSpan.right).symm

/-- Functor-level naturality of the canonical inclusions into a Baer step. -/
theorem inclusion_naturality_functor ⦃M N : ModuleCat.{max u v} R⦄ (f : M ⟶ N) :
    (𝟭 (ModuleCat.{max u v} R)).map f ≫ inclusion R N =
      inclusion R M ≫ (stepFunctor R).map f := by
  exact inclusion_naturality R f

/-- The canonical Baer inclusions form a natural transformation. -/
@[stacks 05NW "natural Baer inclusion"]
noncomputable def inclusionNatTrans : 𝟭 (ModuleCat.{max u v} R) ⟶ stepFunctor R where
  app := inclusion R
  naturality := inclusion_naturality_functor R

/-- The coproduct of ideal inclusions is a monomorphism. -/
theorem mono_toRing (M : ModuleCat.{max u v} R) : Mono (toRing R M) := by
  let p : ∀ j : Index R M, idealFamily R M j ⟶ ringFamily R M j :=
    fun j ↦ (ModuleCat.uliftFunctor.{v, u, u} R).map (ModuleCat.ofHom j.1.subtype)
  haveI : ∀ j, Mono (p j) := fun j ↦ by
    apply (ModuleCat.mono_iff_injective _).mpr
    intro x y h
    apply ULift.ext
    apply Subtype.ext
    exact congrArg ULift.down h
  haveI : HasExactColimitsOfShape (Discrete (Index R M))
      (ModuleCat.{max u v} R) :=
    HasExactColimitsOfShape.domain_of_functor _
      (forget₂ (ModuleCat.{max u v} R) AddCommGrpCat)
  let τ : Discrete.functor (idealFamily R M) ⟶ Discrete.functor (ringFamily R M) :=
    Discrete.natTrans (fun j ↦ p j.as)
  haveI : ∀ j, Mono (τ.app j) := fun j ↦ (inferInstance : Mono (p j.as))
  haveI : Mono τ := NatTrans.mono_of_mono_app _
  have h : toRing R M = Limits.Sigma.map p := by
    apply Sigma.hom_ext
    intro j
    simp [toRing, p]
  rw [h]
  exact Functor.map_mono (colim (J := Discrete (Index R M))) τ

attribute [instance] mono_toRing

/-- The canonical map into a Baer step is a monomorphism. -/
@[stacks 05NW "monomorphic Baer inclusion"]
theorem mono_inclusion (M : ModuleCat.{max u v} R) : Mono (inclusion R M) := by
  exact Abelian.mono_pushout_of_mono_f _ _

attribute [instance] mono_inclusion

/-- The natural Baer inclusion is a monomorphism in the endofunctor category. -/
@[stacks 05NW "monomorphic Baer inclusion", instance]
theorem mono_inclusionNatTrans : Mono (inclusionNatTrans R) := by
  haveI : ∀ M, Mono ((inclusionNatTrans R).app M) := fun M ↦ mono_inclusion R M
  exact NatTrans.mono_of_mono_app _

/-- Elementwise form of the monomorphism property of the canonical Baer inclusion. -/
theorem inclusion_injective (M : ModuleCat.{max u v} R) :
    Function.Injective (inclusion R M).hom := by
  exact (ModuleCat.mono_iff_injective (inclusion R M)).mp inferInstance

/-- The extension from `R` associated to an indexed map from an ideal into `M`. -/
@[stacks 05NW "ideal-map extension"]
noncomputable def liftedIdealLift (M : ModuleCat.{max u v} R) (I : Ideal R)
    (φ : idealObject R I ⟶ M) : ringObject R ⟶ step R M :=
  ringι R M ⟨I, φ⟩ ≫ fromRing R M

/-- `liftedIdealLift` extends the given lifted ideal map across the lifted ideal inclusion. -/
@[stacks 05NW "ideal extension square"]
theorem liftedIdealLift_commSq (M : ModuleCat.{max u v} R) (I : Ideal R)
    (φ : idealObject R I ⟶ M) :
    CommSq ((ModuleCat.uliftFunctor.{v, u, u} R).map (ModuleCat.ofHom I.subtype)) φ
      (liftedIdealLift R M I φ) (inclusion R M) := by
  constructor
  dsimp [liftedIdealLift]
  have h := congrArg (fun k ↦ idealι R M ⟨I, φ⟩ ≫ k)
    (pushout.condition (f := toRing R M) (g := toModule R M))
  simpa only [toRing, toModule, idealι, fromRing, inclusion, uliftFunctor_map, hom_ofHom,
    Limits.Sigma.ι_desc_assoc, Limits.Sigma.ι_desc, Category.assoc] using h

/-- Lifted ideal extensions are compatible with morphisms between the target modules. -/
@[reassoc (attr := simp)]
theorem liftedIdealLift_naturality {M N : ModuleCat.{max u v} R} (f : M ⟶ N)
    (I : Ideal R) (φ : idealObject R I ⟶ M) :
    liftedIdealLift R M I φ ≫ stepMap R f =
      liftedIdealLift R N I (φ ≫ f) := by
  simp [liftedIdealLift, Index.map]

/-- The lifted ideal object is canonically isomorphic to the original ideal module when no
universe enlargement is needed. -/
def idealObjectIso (I : Ideal R) :
    idealObject.{0, u} R I ≅ ModuleCat.of R I :=
  ULift.moduleEquiv.toModuleIso

/-- The lifted regular module is canonically isomorphic to the original regular module when no
universe enlargement is needed. -/
def ringObjectIso : ringObject.{0, u} R ≅ ModuleCat.of R R :=
  ULift.moduleEquiv.toModuleIso

/-- The extension from `R` associated to an ordinary map from an ideal into a same-universe
module. -/
@[stacks 05NW "ordinary ideal lift"]
noncomputable def idealLift (M : ModuleCat.{u} R) (I : Ideal R)
    (φ : ModuleCat.of R I ⟶ M) : ModuleCat.of R R ⟶ step.{0, u} R M :=
  (ringObjectIso R).inv ≫
    liftedIdealLift.{0, u} R M I ((idealObjectIso R I).hom ≫ φ)

/-- `idealLift` extends an ordinary ideal map across the ideal inclusion. -/
@[stacks 05NW "ordinary ideal extension square"]
theorem idealLift_commSq (M : ModuleCat.{u} R) (I : Ideal R)
    (φ : ModuleCat.of R I ⟶ M) :
    CommSq (ModuleCat.ofHom I.subtype) φ
      (idealLift R M I φ) (inclusion.{0, u} R M) := by
  have h := (liftedIdealLift_commSq R M I ((idealObjectIso R I).hom ≫ φ)).w
  have hι : ModuleCat.ofHom I.subtype ≫ (ringObjectIso R).inv =
      (idealObjectIso R I).inv ≫
        (ModuleCat.uliftFunctor.{0, u, u} R).map (ModuleCat.ofHom I.subtype) := by
    rfl
  constructor
  dsimp [idealLift]
  rw [← Category.assoc, hι, Category.assoc, h]
  simp

/-- Ordinary ideal extensions are natural in the target module. -/
@[reassoc (attr := simp)]
theorem idealLift_naturality {M N : ModuleCat.{u} R} (f : M ⟶ N)
    (I : Ideal R) (φ : ModuleCat.of R I ⟶ M) :
    idealLift R M I φ ≫ stepMap.{0, u} R f = idealLift R N I (φ ≫ f) := by
  simp [idealLift, Category.assoc]

end ModuleCat.Baer
