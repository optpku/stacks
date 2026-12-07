module

public import Mathlib.CategoryTheory.Category.ULift
public import ReasLib.AlgebraicGeometry.FormalDeformation.Completion.RestrictionInclusion
public import ReasLib.AlgebraicGeometry.FormalDeformation.Completion
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal
public import ReasLib.AlgebraicGeometry.FormalDeformation.TypesCompletion
public import ReasLib.AlgebraicGeometry.FormalDeformation.Completion.Restriction
public import ReasLib.CategoryTheory.Cofibered.Pushforward

@[expose] public section

set_option backward.privateInPublic true

open CategoryTheory ArtinianLocalAlgCat CompleteLocalAlgCat Functor IsLocalRing
open scoped BasedFunctor

noncomputable section

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace FormalObject

/-- The maximal-adic quotient map is local and respects the residue-field identification. -/
theorem truncationToInclusion_laws (R : CompleteLocalAlgCat Λ k) (n : ℕ) :
    IsLocalHom (Ideal.Quotient.mkₐ Λ (maximalIdeal R.carrier ^ (n + 1))) ∧
    (∀ h, CompleteLocalAlgCat.residueCompat (A := R) (B := inclusion.obj (R.truncation n))
      (Ideal.Quotient.mkₐ Λ (maximalIdeal R.carrier ^ (n + 1))) h =
        CompleteLocalAlgCat.residueIsoHom R) := by
  constructor
  · letI := IsLocalHom.of_surjective
      (Ideal.Quotient.mk (maximalIdeal R.carrier ^ (n + 1))) Ideal.Quotient.mk_surjective
    exact ⟨fun x hx ↦ IsLocalHom.map_nonunit
      (f := Ideal.Quotient.mk (maximalIdeal R.carrier ^ (n + 1))) x hx⟩
  · intro h
    apply AlgHom.ext
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

/-- The canonical projection from a complete local algebra to the included `n`th
maximal-adic truncation. -/
def truncationToInclusion (R : CompleteLocalAlgCat Λ k) (n : ℕ) :
    R ⟶ inclusion.obj (R.truncation n) :=
  CompleteLocalAlgCat.Hom.of (Ideal.Quotient.mkₐ Λ (maximalIdeal R.carrier ^ (n + 1)))
    (truncationToInclusion_laws R n).1
    ((truncationToInclusion_laws R n).2 (truncationToInclusion_laws R n).1)

/-- The underlying algebra map of `truncationToInclusion` is the quotient map. -/
theorem truncationToInclusion_hom (R : CompleteLocalAlgCat Λ k) (n : ℕ) :
    (truncationToInclusion R n).hom =
      Ideal.Quotient.mkₐ Λ (maximalIdeal R.carrier ^ (n + 1)) := rfl

end FormalObject

namespace CategoryTheory.BasedCategory.RestrictInclusion

variable
  {X : BasedCategory.{max u v, max (u + 1) v} (CompleteLocalAlgCat Λ k)}

/-- Hom-universe lift of `RestrictInclusion X`, matching the object/hom constraint of
`FormalObject`. -/
abbrev total (X : BasedCategory.{max u v, max (u + 1) v} (CompleteLocalAlgCat Λ k)) :
    Type (max (u + 1) v) :=
  ULiftHom.{max (u + 1) v} (RestrictInclusion X)

/-- `total X` is the Hom-universe lift of `RestrictInclusion X`. -/
theorem total_eq :
    total X = ULiftHom.{max (u + 1) v} (RestrictInclusion X) := rfl

/-- Projection of the Hom-universe lift to `C_Λ`. -/
def projectionTotal (X : BasedCategory.{max u v, max (u + 1) v} (CompleteLocalAlgCat Λ k)) :
    total X ⥤ ArtinianLocalAlgCat Λ k :=
  (ULiftHom.down : total X ⥤ RestrictInclusion X) ⋙ projection X

/-- The lifted projection is the ordinary projection after forgetting the Hom lift. -/
theorem projectionTotal_eq :
    projectionTotal X =
      (ULiftHom.down : total X ⥤ RestrictInclusion X) ⋙ projection X := rfl

/-- The lifted restricted projection is cofibered in groupoids. -/
instance projectionTotal_op_isFiberedInGroupoids
    (X : BasedCategory.{max u v, max (u + 1) v} (CompleteLocalAlgCat Λ k))
    [IsFibered.InGroupoids X.p.op] :
    IsFibered.InGroupoids (projectionTotal X).op := by
  let Y := BasedCategory.ofFunctor (projectionTotal X).op
  let Z := BasedCategory.ofFunctor (projection X).op
  let F : Y ⥤ᵇ Z :=
    { toFunctor := (ULiftHom.down : total X ⥤ RestrictInclusion X).op, w := rfl }
  let H : Z ⥤ᵇ Y :=
    { toFunctor := (ULiftHom.up : RestrictInclusion X ⥤ total X).op, w := rfl }
  letI : F.IsEquivalence :=
    ⟨⟨{ inverse := H, unitIso := eqToIso rfl, counitIso := eqToIso rfl }⟩⟩
  exact (BasedFunctor.IsEquivalence.inGroupoids_iff F).mpr
    (show IsFibered.InGroupoids (projection X).op from
      projection_op_isFiberedInGroupoids X)

variable {S : Type v} [Category.{v} S]
variable {proj : S ⥤ ArtinianLocalAlgCat Λ k} [IsFibered.InGroupoids proj.op]

/-- Convert a restriction of the completion to a `FormalObject.Restrict`. -/
def toFormalRestrict
    (ξ : RestrictInclusion (BasedCategory.ofFunctor (completion proj))) :
    FormalObject.Restrict proj where
  formal := ξ.obj
  base := ξ.base
  over := ξ.over

/-- Convert a `FormalObject.Restrict` to a restriction of the completion. -/
def ofFormalRestrict (ξ : FormalObject.Restrict proj) :
    RestrictInclusion (BasedCategory.ofFunctor (completion proj)) :=
  RestrictInclusion.of ξ.formal ξ.base ξ.over

/-- `toFormalRestrict` preserves the stored formal object. -/
theorem toFormalRestrict_formal
    (ξ : RestrictInclusion (BasedCategory.ofFunctor (completion proj))) :
    (toFormalRestrict ξ).formal = ξ.obj := rfl

/-- `ofFormalRestrict` preserves the stored formal object. -/
theorem ofFormalRestrict_obj (ξ : FormalObject.Restrict proj) :
    (ofFormalRestrict ξ).obj = ξ.formal := rfl

private def toFormalRestrictMap
    {ξ η : RestrictInclusion (BasedCategory.ofFunctor (completion proj))} (a : ξ ⟶ η) :
    toFormalRestrict ξ ⟶ toFormalRestrict η :=
  FormalObject.Restrict.Hom.of a.obj a.base a.over
/-- The comparison with the formal restriction preserves identities and composition. -/
theorem toFormalRestrictFunctor_laws :
    (∀ ξ : RestrictInclusion (BasedCategory.ofFunctor (completion proj)),
      toFormalRestrictMap (𝟙 ξ) = 𝟙 (toFormalRestrict ξ)) ∧
    (∀ (ξ η ζ : RestrictInclusion (BasedCategory.ofFunctor (completion proj)))
      (a : ξ ⟶ η) (b : η ⟶ ζ),
      toFormalRestrictMap (a ≫ b) = toFormalRestrictMap a ≫ toFormalRestrictMap b) := by
  exact ⟨fun _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
/-- The comparison functor to the evaluation carrier. -/
def toFormalRestrictFunctor :
    RestrictInclusion (BasedCategory.ofFunctor (completion proj)) ⥤ FormalObject.Restrict proj where
  obj := toFormalRestrict
  map := toFormalRestrictMap
  map_id := toFormalRestrictFunctor_laws.1
  map_comp := toFormalRestrictFunctor_laws.2 _ _ _
private def ofFormalRestrictMap {ξ η : FormalObject.Restrict proj} (a : ξ ⟶ η) :
    ofFormalRestrict ξ ⟶ ofFormalRestrict η := Hom.of a.formal a.base a.over
/-- The reverse comparison with the formal restriction preserves identities and composition. -/
theorem ofFormalRestrictFunctor_laws :
    (∀ ξ : FormalObject.Restrict proj,
      ofFormalRestrictMap (𝟙 ξ) = 𝟙 (ofFormalRestrict ξ)) ∧
    (∀ (ξ η ζ : FormalObject.Restrict proj) (a : ξ ⟶ η) (b : η ⟶ ζ),
      ofFormalRestrictMap (a ≫ b) = ofFormalRestrictMap a ≫ ofFormalRestrictMap b) := by
  exact ⟨fun _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
/-- The reverse comparison functor from the evaluation carrier. -/
def ofFormalRestrictFunctor :
    FormalObject.Restrict proj ⥤ RestrictInclusion (BasedCategory.ofFunctor (completion proj)) where
  obj := ofFormalRestrict
  map := ofFormalRestrictMap
  map_id := ofFormalRestrictFunctor_laws.1
  map_comp := ofFormalRestrictFunctor_laws.2 _ _ _

end CategoryTheory.BasedCategory.RestrictInclusion

namespace CategoryTheory.CofiberedCategoryOver.Groupoids

open BasedCategory StronglyCocartesianLift

variable
  (G : CofiberedCategoryOver.Groupoids.{u + 1, u, max (u + 1) v, max u v}
    (CompleteLocalAlgCat Λ k))

private def restrictedHomOfLift
    {X : BasedCategory.{max u v, max (u + 1) v} (CompleteLocalAlgCat Λ k)}
    {ξ η : RestrictInclusion X} (f : ξ.obj ⟶ η.obj) (b : ξ.base ⟶ η.base)
    (h : X.p.IsHomLift (inclusion.map b) f) : ξ ⟶ η :=
  RestrictInclusion.Hom.of f b (@IsHomLift.fac _ _ _ _ X.p _ _ _ _ _ _ h)

private def completionUnitLift (ξ : G.total) (n : ℕ) :
    G.p.StronglyCocartesianLift (FormalObject.truncationToInclusion (G.p.obj ξ) n) :=
  ofCleavage (cleavageOp G.p) (FormalObject.truncationToInclusion (G.p.obj ξ) n)

/-- Chosen pushforward of `ξ` to the included `n`th truncation of its complete local base,
packaged as a restricted object. -/
def completionUnitStage (ξ : G.total) (n : ℕ) :
    BasedCategory.RestrictInclusion G.toBasedCategory :=
  let l := completionUnitLift G ξ n
  BasedCategory.RestrictInclusion.of l.target ((G.p.obj ξ).truncation n) l.targetObj

/-- The Artinian base of a unit stage is the corresponding truncation. -/
theorem completionUnitStage_base (ξ : G.total) (n : ℕ) :
    (completionUnitStage G ξ n).base = (G.p.obj ξ).truncation n := rfl

private theorem completionUnitBaseHom_ext
    {R S : CompleteLocalAlgCat Λ k} {f g : R ⟶ S} (h : f.hom = g.hom) : f = g := by
  rcases f with ⟨f, hf, ef⟩
  rcases g with ⟨g, hg, eg⟩
  change f = g at h
  cases h
  rfl

private def completionUnitStepRaw (ξ : G.total) (n : ℕ)
    (h : FormalObject.truncationToInclusion (G.p.obj ξ) n =
      FormalObject.truncationToInclusion (G.p.obj ξ) (n + 1) ≫
        inclusion.map ((G.p.obj ξ).truncationMap n)) :
    (completionUnitStage G ξ (n + 1)).obj ⟶ (completionUnitStage G ξ n).obj :=
  let lsucc := completionUnitLift G ξ (n + 1)
  let l := completionUnitLift G ξ n
  @IsStronglyCocartesian.map _ _ _ _ G.p _ _ _ _
    (FormalObject.truncationToInclusion (G.p.obj ξ) (n + 1)) lsucc.hom
    lsucc.isStronglyCocartesian _ _
    (inclusion.map ((G.p.obj ξ).truncationMap n))
    (FormalObject.truncationToInclusion (G.p.obj ξ) n) h l.hom l.isHomLift

/-- Successive truncation pushforwards induce an arrow over the truncation transition. -/
theorem completionUnitStep_laws (ξ : G.total) (n : ℕ) :
    (FormalObject.truncationToInclusion (G.p.obj ξ) n =
      FormalObject.truncationToInclusion (G.p.obj ξ) (n + 1) ≫
        inclusion.map ((G.p.obj ξ).truncationMap n)) ∧
    (∀ (h : FormalObject.truncationToInclusion (G.p.obj ξ) n =
      FormalObject.truncationToInclusion (G.p.obj ξ) (n + 1) ≫
        inclusion.map ((G.p.obj ξ).truncationMap n)),
      G.p.IsHomLift (inclusion.map ((G.p.obj ξ).truncationMap n))
        (completionUnitStepRaw G ξ n h)) := by
  constructor
  · apply completionUnitBaseHom_ext
    apply AlgHom.ext
    intro x
    rfl
  · intro h
    letI := (completionUnitLift G ξ (n + 1)).isStronglyCocartesian
    letI := (completionUnitLift G ξ n).isHomLift
    exact IsStronglyCocartesian.map_isHomLift G.p
      (FormalObject.truncationToInclusion (G.p.obj ξ) (n + 1))
      (completionUnitLift G ξ (n + 1)).hom h (completionUnitLift G ξ n).hom
/-- The induced successor map between chosen truncation pushforwards. -/
def completionUnitStep (ξ : G.total) (n : ℕ) :
    completionUnitStage G ξ (n + 1) ⟶ completionUnitStage G ξ n :=
  restrictedHomOfLift (X := G.toBasedCategory)
    (ξ := completionUnitStage G ξ (n + 1)) (η := completionUnitStage G ξ n)
    (completionUnitStepRaw G ξ n (completionUnitStep_laws G ξ n).1)
    ((G.p.obj ξ).truncationMap n)
    ((completionUnitStep_laws G ξ n).2 (completionUnitStep_laws G ξ n).1)

private def completionUnitMapStageRaw {ξ η : G.total} (a : ξ ⟶ η) (n : ℕ)
    (h : G.p.map a ≫ FormalObject.truncationToInclusion (G.p.obj η) n =
      FormalObject.truncationToInclusion (G.p.obj ξ) n ≫
        inclusion.map (truncationHom (G.p.map a) n))
    (hl : G.p.IsHomLift (G.p.map a ≫ FormalObject.truncationToInclusion (G.p.obj η) n)
      (a ≫ (completionUnitLift G η n).hom)) :
    (completionUnitStage G ξ n).obj ⟶ (completionUnitStage G η n).obj :=
  let lξ := completionUnitLift G ξ n
  let lη := completionUnitLift G η n
  @IsStronglyCocartesian.map _ _ _ _ G.p _ _ _ _
    (FormalObject.truncationToInclusion (G.p.obj ξ) n) lξ.hom lξ.isStronglyCocartesian _ _
    (inclusion.map (truncationHom (G.p.map a) n))
    (G.p.map a ≫ FormalObject.truncationToInclusion (G.p.obj η) n) h (a ≫ lη.hom) hl

/-- An arrow induces compatible arrows between its truncation pushforwards. -/
theorem completionUnitMapStage_laws {ξ η : G.total} (a : ξ ⟶ η) (n : ℕ) :
    (G.p.map a ≫ FormalObject.truncationToInclusion (G.p.obj η) n =
      FormalObject.truncationToInclusion (G.p.obj ξ) n ≫
        inclusion.map (truncationHom (G.p.map a) n)) ∧
    (G.p.IsHomLift (G.p.map a ≫ FormalObject.truncationToInclusion (G.p.obj η) n)
      (a ≫ (completionUnitLift G η n).hom)) ∧
    (∀ (h : G.p.map a ≫ FormalObject.truncationToInclusion (G.p.obj η) n =
      FormalObject.truncationToInclusion (G.p.obj ξ) n ≫
        inclusion.map (truncationHom (G.p.map a) n))
      (hl : G.p.IsHomLift (G.p.map a ≫ FormalObject.truncationToInclusion (G.p.obj η) n)
        (a ≫ (completionUnitLift G η n).hom)),
      G.p.IsHomLift (inclusion.map (truncationHom (G.p.map a) n))
        (completionUnitMapStageRaw G (ξ := ξ) (η := η) a n h hl)) := by
  have hl : G.p.IsHomLift
      (G.p.map a ≫ FormalObject.truncationToInclusion (G.p.obj η) n)
      (a ≫ (completionUnitLift G η n).hom) := by
    letI := (completionUnitLift G η n).isHomLift
    exact IsHomLift.comp G.p _ _ _ _
  refine ⟨?_, hl, ?_⟩
  · apply completionUnitBaseHom_ext
    apply AlgHom.ext
    intro x
    rfl
  · intro h hl
    letI := (completionUnitLift G ξ n).isStronglyCocartesian
    letI := hl
    exact IsStronglyCocartesian.map_isHomLift G.p
      (FormalObject.truncationToInclusion (G.p.obj ξ) n)
      (completionUnitLift G ξ n).hom h (a ≫ (completionUnitLift G η n).hom)
/-- The stage map induced by an arrow in the cofibered category. -/
def completionUnitMapStage {ξ η : G.total} (a : ξ ⟶ η) (n : ℕ) :
    completionUnitStage G ξ n ⟶ completionUnitStage G η n :=
  restrictedHomOfLift (X := G.toBasedCategory)
    (ξ := completionUnitStage G ξ n) (η := completionUnitStage G η n)
    (completionUnitMapStageRaw G (ξ := ξ) (η := η) a n (completionUnitMapStage_laws G a n).1
      (completionUnitMapStage_laws G a n).2.1)
    (truncationHom (G.p.map a) n)
    ((completionUnitMapStage_laws G a n).2.2 (completionUnitMapStage_laws G a n).1
      (completionUnitMapStage_laws G a n).2.1)

/-- The successor arrows of a truncation-pushforward tower lift the truncation transitions. -/
theorem completionUnit_obj_laws (ξ : G.total) : ∀ n,
    (RestrictInclusion.projectionTotal G.toBasedCategory).IsHomLift
      ((G.p.obj ξ).truncationMap n)
      ((ULiftHom.up : RestrictInclusion G.toBasedCategory ⥤
        RestrictInclusion.total G.toBasedCategory).map (completionUnitStep G ξ n)) := by
  intro n
  exact IsHomLift.map (RestrictInclusion.projectionTotal G.toBasedCategory)
    ((ULiftHom.up : RestrictInclusion G.toBasedCategory ⥤
      RestrictInclusion.total G.toBasedCategory).map (completionUnitStep G ξ n))
private def completionUnitObj (ξ : G.total) :
    FormalObject (RestrictInclusion.projectionTotal G.toBasedCategory) :=
  FormalObject.of (G.p.obj ξ) (fun n ↦ ULiftHom.objUp (completionUnitStage G ξ n))
    (fun n ↦ (ULiftHom.up : RestrictInclusion G.toBasedCategory ⥤
      RestrictInclusion.total G.toBasedCategory).map (completionUnitStep G ξ n))
    (fun n ↦ rfl) (completionUnit_obj_laws G ξ)

set_option backward.isDefEq.respectTransparency false in
private theorem completionUnitStage_hom_ext {ξ : G.total} {n : ℕ}
    {ζ : RestrictInclusion G.toBasedCategory}
    {a b : completionUnitStage G ξ n ⟶ ζ} (hb : a.base = b.base)
    (hh : (completionUnitLift G ξ n).hom ≫ a.obj =
      (completionUnitLift G ξ n).hom ≫ b.obj) : a = b := by
  apply RestrictInclusion.Hom.ext ?_ hb
  letI : G.p.IsHomLift (inclusion.map a.base) a.obj :=
    IsHomLift.of_fac G.p _ _ (completionUnitStage G ξ n).over ζ.over a.over
  letI : G.p.IsHomLift (inclusion.map a.base) b.obj := by
    rw [hb]
    exact IsHomLift.of_fac G.p _ _ (completionUnitStage G ξ n).over ζ.over b.over
  exact IsStronglyCocartesian.ext G.p
    (FormalObject.truncationToInclusion (G.p.obj ξ) n) (completionUnitLift G ξ n).hom
    (inclusion.map a.base) (ψ := a.obj) (ψ' := b.obj) hh

set_option backward.isDefEq.respectTransparency false in
private theorem completionUnitStep_fac (ξ : G.total) (n : ℕ) :
    (completionUnitLift G ξ (n + 1)).hom ≫ (completionUnitStep G ξ n).obj =
      (completionUnitLift G ξ n).hom := by
  letI := (completionUnitLift G ξ n).isHomLift
  exact IsStronglyCocartesian.fac G.p _ _ (completionUnitStep_laws G ξ n).1 _

set_option backward.isDefEq.respectTransparency false in
private theorem completionUnitMapStage_fac {ξ η : G.total} (a : ξ ⟶ η) (n : ℕ) :
    (completionUnitLift G ξ n).hom ≫ (completionUnitMapStage G a n).obj =
      a ≫ (completionUnitLift G η n).hom := by
  letI := (completionUnitMapStage_laws G a n).2.1
  exact IsStronglyCocartesian.fac G.p _ _ (completionUnitMapStage_laws G a n).1 _

private theorem completionUnitObj_stepMap (ξ : G.total) (n : ℕ) :
    (completionUnitObj G ξ).system.stepMap n =
      (ULiftHom.up : RestrictInclusion G.toBasedCategory ⥤
        RestrictInclusion.total G.toBasedCategory).map (completionUnitStep G ξ n) :=
  Functor.ofOpSequence_map_homOfLE_succ _ n

set_option backward.isDefEq.respectTransparency false in
/-- The arrows between truncation-pushforward towers lift the quotient maps and commute with transitions. -/
theorem completionUnit_map_laws {ξ η : G.total} (a : ξ ⟶ η) :
    (∀ n, (RestrictInclusion.projectionTotal G.toBasedCategory).IsHomLift
      (truncationHom (G.p.map a) n)
      ((ULiftHom.up : RestrictInclusion G.toBasedCategory ⥤
        RestrictInclusion.total G.toBasedCategory).map (completionUnitMapStage G a n))) ∧
    (∀ n, (ArtinianLocalAlgCat.Hom.toRingHom (truncationHom (G.p.map a) n)).comp
      (Ideal.Quotient.mk (CompleteLocalAlgCat.maximalIdeal (G.p.obj ξ) ^ (n + 1))) =
      (Ideal.Quotient.mk (CompleteLocalAlgCat.maximalIdeal (G.p.obj η) ^ (n + 1))).comp
        (CompleteLocalAlgCat.Hom.toRingHom (G.p.map a))) ∧
    (∀ n, (completionUnitObj G ξ).system.stepMap n ≫
      (ULiftHom.up : RestrictInclusion G.toBasedCategory ⥤
        RestrictInclusion.total G.toBasedCategory).map (completionUnitMapStage G a n) =
      (ULiftHom.up : RestrictInclusion G.toBasedCategory ⥤
        RestrictInclusion.total G.toBasedCategory).map (completionUnitMapStage G a (n + 1)) ≫
          (completionUnitObj G η).system.stepMap n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact IsHomLift.map (RestrictInclusion.projectionTotal G.toBasedCategory)
      ((ULiftHom.up : RestrictInclusion G.toBasedCategory ⥤
        RestrictInclusion.total G.toBasedCategory).map (completionUnitMapStage G a n))
  · intro n
    apply RingHom.ext
    intro x
    rfl
  · intro n
    rw [completionUnitObj_stepMap, completionUnitObj_stepMap]
    change ULift.up (completionUnitStep G ξ n ≫ completionUnitMapStage G a n) =
      ULift.up (completionUnitMapStage G a (n + 1) ≫ completionUnitStep G η n)
    congr 1
    apply completionUnitStage_hom_ext G
    · apply ArtinianLocalAlgCat.Hom.ext
      apply AlgHom.ext
      intro x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl
    · change (completionUnitLift G ξ (n + 1)).hom ≫
          ((completionUnitStep G ξ n).obj ≫ (completionUnitMapStage G a n).obj) =
        (completionUnitLift G ξ (n + 1)).hom ≫
          ((completionUnitMapStage G a (n + 1)).obj ≫ (completionUnitStep G η n).obj)
      simp only [← Category.assoc, completionUnitStep_fac, completionUnitMapStage_fac]
      simp only [Category.assoc, completionUnitStep_fac]
private def completionUnitMap {ξ η : G.total} (a : ξ ⟶ η) :
    completionUnitObj G ξ ⟶ completionUnitObj G η :=
  FormalObject.Hom.of (G.p.map a)
    (fun n ↦ (ULiftHom.up : RestrictInclusion G.toBasedCategory ⥤
      RestrictInclusion.total G.toBasedCategory).map (completionUnitMapStage G a n))
    (fun n ↦ truncationHom (G.p.map a) n)
    (completionUnit_map_laws G a).1 (completionUnit_map_laws G a).2.1
    (completionUnit_map_laws G a).2.2

set_option backward.isDefEq.respectTransparency false in
/-- The truncation-pushforward construction preserves identities and composition. -/
theorem completionUnit_functor_laws :
    (∀ ξ, completionUnitMap G (𝟙 ξ) = 𝟙 (completionUnitObj G ξ)) ∧
    (∀ (ξ η ζ : G.total) (a : ξ ⟶ η) (b : η ⟶ ζ),
      completionUnitMap G (a ≫ b) = completionUnitMap G a ≫ completionUnitMap G b) := by
  constructor
  · intro ξ
    apply FormalObject.Hom.ext
    · exact G.p.map_id ξ
    · funext n
      change ULift.up (completionUnitMapStage G (𝟙 ξ) n) = ULift.up (𝟙 _)
      congr 1
      apply completionUnitStage_hom_ext G
      · change truncationHom (G.p.map (𝟙 ξ)) n = 𝟙 _
        rw [G.p.map_id]
        apply ArtinianLocalAlgCat.Hom.ext
        apply AlgHom.ext
        intro x
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl
      · change (completionUnitLift G ξ n).hom ≫
            (completionUnitMapStage G (𝟙 ξ) n).obj =
          (completionUnitLift G ξ n).hom ≫ 𝟙 _
        rw [completionUnitMapStage_fac, Category.id_comp, Category.comp_id]
    · funext n
      change truncationHom (G.p.map (𝟙 ξ)) n = 𝟙 _
      rw [G.p.map_id]
      apply ArtinianLocalAlgCat.Hom.ext
      apply AlgHom.ext
      intro x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl
  · intro ξ η ζ a b
    apply FormalObject.Hom.ext
    · exact G.p.map_comp a b
    · funext n
      change ULift.up (completionUnitMapStage G (a ≫ b) n) =
        ULift.up (completionUnitMapStage G a n ≫ completionUnitMapStage G b n)
      congr 1
      apply completionUnitStage_hom_ext G
      · change truncationHom (G.p.map (a ≫ b)) n =
          truncationHom (G.p.map a) n ≫ truncationHom (G.p.map b) n
        rw [G.p.map_comp]
        apply ArtinianLocalAlgCat.Hom.ext
        apply AlgHom.ext
        intro x
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl
      · change (completionUnitLift G ξ n).hom ≫
            (completionUnitMapStage G (a ≫ b) n).obj =
          (completionUnitLift G ξ n).hom ≫
            ((completionUnitMapStage G a n).obj ≫ (completionUnitMapStage G b n).obj)
        rw [completionUnitMapStage_fac, ← Category.assoc, completionUnitMapStage_fac]
        exact (Category.assoc _ _ _).trans
          ((congrArg (fun f ↦ a ≫ f) (completionUnitMapStage_fac G b n).symm).trans
            (Category.assoc _ _ _).symm)
    · funext n
      change truncationHom (G.p.map (a ≫ b)) n =
        truncationHom (G.p.map a) n ≫ truncationHom (G.p.map b) n
      rw [G.p.map_comp]
      apply ArtinianLocalAlgCat.Hom.ext
      apply AlgHom.ext
      intro x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl
private def completionUnitFunctor :
    G.total ⥤ FormalObject (RestrictInclusion.projectionTotal G.toBasedCategory) where
  obj := completionUnitObj G
  map := completionUnitMap G
  map_id := (completionUnit_functor_laws G).1
  map_comp := (completionUnit_functor_laws G).2 _ _ _
/-- The truncation-pushforward functor commutes with projection to the complete local base. -/
theorem completionUnit_based_law :
    completionUnitFunctor G ⋙ completion (RestrictInclusion.projectionTotal G.toBasedCategory) =
      G.p := by
  rfl
/-- The unit sends an object to its tower of chosen truncation pushforwards. -/
def completionUnit : G.toBasedCategory ⥤ᵇ
    BasedCategory.ofFunctor (completion (RestrictInclusion.projectionTotal G.toBasedCategory)) where
  toFunctor := completionUnitFunctor G
  w := completionUnit_based_law G
/-- The unit preserves the complete local base. -/
theorem completionUnit_obj_base (ξ : G.total) :
    ((completionUnit G).obj ξ).base = G.p.obj ξ := rfl
/-- The unit has the chosen pushforward over each truncation as its stage. -/
theorem completionUnit_obj_family (ξ : G.total) (n : ℕ) :
    let ζ := ULiftHom.objDown ((completionUnit G).obj ξ).system.family n
    ζ.base = (G.p.obj ξ).truncation n ∧
      G.p.obj ζ.obj = toComplete ((G.p.obj ξ).truncation n) :=
  ⟨rfl, (completionUnitStage G ξ n).over⟩
/-- The unit commutes with the complete local projection. -/
theorem completionUnit_w :
    (completionUnit G).toFunctor ⋙
      completion (RestrictInclusion.projectionTotal G.toBasedCategory) = G.p :=
  (completionUnit G).w

variable (F : CofiberedCategoryOver.Groupoids.{u + 1, u, v, v} (ArtinianLocalAlgCat Λ k))

/-- The completion bundled as a category cofibered in groupoids. -/
def completionGroupoids :
    CofiberedCategoryOver.Groupoids.{u + 1, u, max (u + 1) v, max u v}
      (CompleteLocalAlgCat Λ k) := ofFunctor (completion F.p)

/-- Evaluation of the restricted completion commutes with projection to the Artinian base. -/
theorem completionCounit_w :
    (RestrictInclusion.toFormalRestrictFunctor ⋙ FormalObject.can F.p) ⋙ F.p =
      (restrictInclusion (completionGroupoids F)).p := by
  rw [Functor.assoc, show FormalObject.can F.p ⋙ F.p =
    FormalObject.Restrict.projection F.p from FormalObject.basedCan_w F.p]
  rfl
/-- The counit is the comparison with the evaluation carrier followed by evaluation. -/
def completionCounit :
    (restrictInclusion (completionGroupoids F)).toBasedCategory ⥤ᵇ F.toBasedCategory where
  toFunctor := RestrictInclusion.toFormalRestrictFunctor ⋙ FormalObject.can F.p
  w := completionCounit_w F
/-- The counit's underlying functor is the comparison followed by canonical evaluation. -/
theorem completionCounit_eq_basedCan :
    (completionCounit F).toFunctor =
      RestrictInclusion.toFormalRestrictFunctor ⋙ FormalObject.can F.p := rfl
set_option backward.isDefEq.respectTransparency false in
/-- Canonical evaluation of the restricted completion is a based equivalence. -/
instance completionCounit_isEquivalence : BasedFunctor.IsEquivalence (completionCounit F) := by
  let T : BasedCategory.ofFunctor
      (RestrictInclusion.projection (BasedCategory.ofFunctor (completion F.p))) ⥤ᵇ
      BasedCategory.ofFunctor (FormalObject.Restrict.projection F.p) :=
    { toFunctor := RestrictInclusion.toFormalRestrictFunctor, w := rfl }
  let U : BasedCategory.ofFunctor (FormalObject.Restrict.projection F.p) ⥤ᵇ
      BasedCategory.ofFunctor
        (RestrictInclusion.projection (BasedCategory.ofFunctor (completion F.p))) :=
    { toFunctor := RestrictInclusion.ofFormalRestrictFunctor, w := rfl }
  have hTU : BasedFunctor.comp T U = BasedFunctor.id _ := by
    have h : T.toFunctor ⋙ U.toFunctor = Functor.id _ := by
      refine Functor.ext (h_obj := ?_) ?_
      · intro ξ
        rcases ξ with ⟨ξ, A, h⟩
        rfl
      · intro ξ η a
        rcases ξ with ⟨ξ, A, hξ⟩
        rcases η with ⟨η, B, hη⟩
        rcases a with ⟨a, b, ha⟩
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl
    have extBased {C : Type _} [Category C] {X Y : BasedCategory C}
        {A B : X ⥤ᵇ Y} (e : A.toFunctor = B.toFunctor) : A = B := by
      cases A
      cases B
      cases e
      rfl
    exact extBased h
  have hUT : BasedFunctor.comp U T = BasedFunctor.id _ := by
    have h : U.toFunctor ⋙ T.toFunctor = Functor.id _ := by
      refine Functor.ext (h_obj := ?_) ?_
      · intro ξ
        rcases ξ with ⟨ξ, A, h⟩
        rfl
      · intro ξ η a
        rcases ξ with ⟨ξ, A, hξ⟩
        rcases η with ⟨η, B, hη⟩
        rcases a with ⟨a, b, ha⟩
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl
    have extBased {C : Type _} [Category C] {X Y : BasedCategory C}
        {A B : X ⥤ᵇ Y} (e : A.toFunctor = B.toFunctor) : A = B := by
      cases A
      cases B
      cases e
      rfl
    exact extBased h
  letI : T.IsEquivalence :=
    BasedFunctor.IsEquivalence.mk' U (eqToIso hTU.symm) (eqToIso hUT)
  exact BasedFunctor.IsEquivalence.comp (F := T) (G := FormalObject.basedCan F.p)
    inferInstance inferInstance
end CategoryTheory.CofiberedCategoryOver.Groupoids
end
