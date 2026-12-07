module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Noetherian.RimSchlessinger
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Presheaf
public import ReasLib.AlgebraicGeometry.GroupoidsOver.RimSchlessinger
public import ReasLib.CategoryTheory.Discrete.Equivalence

/-!
# Rim-Schlessinger under restriction and the discrete Grothendieck construction

Only the actual restriction of a given global presheaf is compared here. No
extension of an arbitrary presheaf on the Noetherian site is asserted, and no
sheaf or limit-preservation assumption is needed for this comparison.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite Functor
open scoped CategoricalPullback

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Over

namespace PresheafGroupoidsComparison

variable {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type (u + 1))

/-- Forgetting from sets to groupoids retains the discrete projection. -/
instance projection_isDiscreteFibration :
    Functor.IsDiscreteFibration (GroupoidsOver.ofPresheaf F).p :=
  inferInstanceAs (Functor.IsDiscreteFibration (CategoryOfElements.π F).leftOp)

/-- Evaluation of a Grothendieck fibre; its inverse is the tautological
category-of-elements object, rather than a choice of a representative. -/
def fiberValueEquiv (U : Over S) :
    (GroupoidsOver.ofPresheaf F).p.Fiber U ≃ F.obj (op U) :=
  FiberedCategoryOver.Sets.ofPresheaf.fiberEquiv F U

/-- Evaluation commutes with any arrow over the displayed base arrow. -/
theorem fiberValueEquiv_map {U V : Over S} (f : V ⟶ U)
    (x : (GroupoidsOver.ofPresheaf F).p.Fiber U)
    (y : (GroupoidsOver.ofPresheaf F).p.Fiber V) (φ : y.1 ⟶ x.1)
    (hφ : (GroupoidsOver.ofPresheaf F).p.IsHomLift f φ) :
    fiberValueEquiv F V y = F.map f.op (fiberValueEquiv F U x) := by
  rcases x with ⟨a, hx⟩
  rcases y with ⟨b, hy⟩
  subst U
  subst V
  have hf := @IsHomLift.eq_of_isHomLift _ _ _ _
    (GroupoidsOver.ofPresheaf F).p _ _ f φ hφ
  change f = φ.unop.val.unop at hf
  subst f
  change F.map (𝟙 _) b.unop.2 = F.map φ.unop.val (F.map (𝟙 _) a.unop.2)
  simpa only [F.map_id_apply] using φ.unop.property.symm

/-- Selected reindexing evaluates to the original presheaf restriction. -/
theorem fiberValueEquiv_reindex {U V : Over S} (f : V ⟶ U)
    (x : (GroupoidsOver.ofPresheaf F).p.Fiber U) :
    fiberValueEquiv F V ((Chosen.reindex (GroupoidsOver.ofPresheaf F).p f).obj x) =
      F.map f.op (fiberValueEquiv F U x) :=
  fiberValueEquiv_map F f x _ (Chosen.cartesianHom _ f x)
    (Chosen.cartesianHom.isHomLift _ f x)

/-- The fibre category is explicitly the discrete category on the presheaf
value. Both object functions come from `fiberValueEquiv`. -/
def fiberDiscreteEquivalence (U : Over S) :
    (GroupoidsOver.ofPresheaf F).p.Fiber U ≌ Discrete (F.obj (op U)) where
  functor :=
    { obj := fun x => Discrete.mk (fiberValueEquiv F U x)
      map := fun f => eqToHom (congrArg (fun x => Discrete.mk (fiberValueEquiv F U x))
        (obj_ext_of_isDiscrete f)) }
  inverse :=
    { obj := fun x => (fiberValueEquiv F U).symm x.as
      map := fun f => eqToHom (congrArg (fiberValueEquiv F U).symm (Discrete.eq_of_hom f)) }
  unitIso := NatIso.ofComponents
    (fun x => eqToIso ((fiberValueEquiv F U).symm_apply_apply x).symm)
    (fun _ => Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents
    (fun x => eqToIso (congrArg Discrete.mk ((fiberValueEquiv F U).apply_symm_apply x.as)))
    (fun _ => Subsingleton.elim _ _)

section Pullback

variable {X X' Y : Over S} (toX' : X ⟶ X') (toY : X ⟶ Y)

/-- Fibre-product objects are determined by their two projections, since the
structural isomorphism lies in a discrete fibre. -/
theorem pullback_ext
    {a b : (Chosen.reindex (GroupoidsOver.ofPresheaf F).p toY) ⊡
      (Chosen.reindex (GroupoidsOver.ofPresheaf F).p toX')}
    (hf : a.fst = b.fst) (hs : a.snd = b.snd) : a = b := by
  cases a
  cases b
  dsimp at hf hs
  subst hf
  subst hs
  congr 1
  apply Iso.ext
  exact Subsingleton.elim _ _

/-- The two-fibre product of these discrete fibres is itself discrete. -/
theorem pullback_isDiscrete :
    IsDiscrete ((Chosen.reindex (GroupoidsOver.ofPresheaf F).p toY) ⊡
      (Chosen.reindex (GroupoidsOver.ofPresheaf F).p toX')) where
  subsingleton _ _ := ⟨fun _ _ => CategoricalPullback.hom_ext
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  eq_of_hom f := pullback_ext F toX' toY
    (obj_ext_of_isDiscrete f.fst) (obj_ext_of_isDiscrete f.snd)

/-- A compatible pair of fibre objects gives the corresponding pair of values. -/
def pullbackToValue
    (a : (Chosen.reindex (GroupoidsOver.ofPresheaf F).p toY) ⊡
      (Chosen.reindex (GroupoidsOver.ofPresheaf F).p toX')) :
    Types.PullbackObj (F.map toY.op) (F.map toX'.op) :=
  ⟨⟨fiberValueEquiv F Y a.fst, fiberValueEquiv F X' a.snd⟩, by
    rw [← fiberValueEquiv_reindex F toY a.fst,
      ← fiberValueEquiv_reindex F toX' a.snd]
    exact congrArg (fiberValueEquiv F X) (obj_ext_of_isDiscrete a.iso.hom)⟩

/-- A compatible pair of values gives the tautological pair of fibre objects.
Its structural isomorphism is equality in a discrete fibre. -/
def valueToPullback
    (a : Types.PullbackObj (F.map toY.op) (F.map toX'.op)) :
    (Chosen.reindex (GroupoidsOver.ofPresheaf F).p toY) ⊡
      (Chosen.reindex (GroupoidsOver.ofPresheaf F).p toX') where
  fst := (fiberValueEquiv F Y).symm a.1.1
  snd := (fiberValueEquiv F X').symm a.1.2
  iso := eqToIso ((fiberValueEquiv F X).injective (by
    rw [fiberValueEquiv_reindex, fiberValueEquiv_reindex]
    simpa only [Equiv.apply_symm_apply] using a.2))

/-- The object-level identification of the two-fibre product with the set
pullback; both functions are explicit and retain the two projections. -/
def pullbackValueEquiv :
    ((Chosen.reindex (GroupoidsOver.ofPresheaf F).p toY) ⊡
      (Chosen.reindex (GroupoidsOver.ofPresheaf F).p toX')) ≃
      Types.PullbackObj (F.map toY.op) (F.map toX'.op) where
  toFun := pullbackToValue F toX' toY
  invFun := valueToPullback F toX' toY
  left_inv a := pullback_ext F toX' toY
    ((fiberValueEquiv F Y).symm_apply_apply a.fst)
    ((fiberValueEquiv F X').symm_apply_apply a.snd)
  right_inv a := by
    apply Subtype.ext
    exact Prod.ext ((fiberValueEquiv F Y).apply_symm_apply a.1.1)
      ((fiberValueEquiv F X').apply_symm_apply a.1.2)

end Pullback

section Comparison

variable {X X' Y Y' : Over S}
  {toX' : X ⟶ X'} {toY : X ⟶ Y} {fromX' : X' ⟶ Y'} {fromY : Y ⟶ Y'}
  (h : IsPushout toX' toY fromX' fromY)

/-- The first projection of the groupoid comparison evaluates to restriction
along `fromY`, exactly as in the set comparison. -/
theorem comparison_fst (x : (GroupoidsOver.ofPresheaf F).p.Fiber Y') :
    (pullbackValueEquiv F toX' toY
      ((restrictionComparison (GroupoidsOver.ofPresheaf F).p h.w).obj x)).1.1 =
      F.map fromY.op (fiberValueEquiv F Y' x) := by
  change fiberValueEquiv F Y _ = _
  rw [restrictionComparison_obj_fst]
  exact fiberValueEquiv_reindex F fromY x

/-- The second projection evaluates to restriction along `fromX'`. -/
theorem comparison_snd (x : (GroupoidsOver.ofPresheaf F).p.Fiber Y') :
    (pullbackValueEquiv F toX' toY
      ((restrictionComparison (GroupoidsOver.ofPresheaf F).p h.w).obj x)).1.2 =
      F.map fromX'.op (fiberValueEquiv F Y' x) := by
  change fiberValueEquiv F X' _ = _
  rw [restrictionComparison_obj_snd]
  exact fiberValueEquiv_reindex F fromX' x

variable [IsSpecLocalArtinian X.left] [IsSpecLocalArtinian X'.left]
  [IsSpecLocalArtinian Y.left] [IsSpecLocalArtinian Y'.left]
  [Scheme.Hom.FiniteType X.hom] [Scheme.Hom.FiniteType X'.hom]
  [Scheme.Hom.FiniteType Y.hom] [Scheme.Hom.FiniteType Y'.hom]
  [IsClosedImmersion toX'.left]

/-- Under the explicit fibre and pullback identifications, the groupoid
comparison is the existing set comparison for the restricted presheaf. -/
theorem comparison_eq (x : (GroupoidsOver.ofPresheaf F).p.Fiber Y') :
    pullbackValueEquiv F toX' toY
        ((restrictionComparison (GroupoidsOver.ofPresheaf F).p h.w).obj x) =
      Scheme.Over.comparison ((StandardTopology.restrictPresheaf S).obj F) h
        (fiberValueEquiv F Y' x) := by
  apply Subtype.ext
  exact Prod.ext (comparison_fst F h x) (comparison_snd F h x)

/-- Equivalence of the groupoid comparison is bijectivity of the set
comparison. No inverse is selected from an unproved equivalence assertion. -/
theorem isEquivalence_comparison_iff :
    (restrictionComparison (GroupoidsOver.ofPresheaf F).p h.w).IsEquivalence ↔
      Function.Bijective
        (Scheme.Over.comparison ((StandardTopology.restrictPresheaf S).obj F) h) := by
  letI := pullback_isDiscrete F toX' toY
  rw [Functor.isEquivalence_iff_bijective_of_isDiscrete]
  have heq : (pullbackValueEquiv F toX' toY) ∘
      (restrictionComparison (GroupoidsOver.ofPresheaf F).p h.w).obj =
      (Scheme.Over.comparison ((StandardTopology.restrictPresheaf S).obj F) h) ∘
        (fiberValueEquiv F Y') := funext (comparison_eq F h)
  constructor
  · intro hb
    have hb' := (pullbackValueEquiv F toX' toY).bijective.comp hb
    rw [heq] at hb'
    exact (Function.Bijective.of_comp_iff _ (fiberValueEquiv F Y').bijective).mp hb'
  · intro hb
    have hb' := hb.comp (fiberValueEquiv F Y').bijective
    rw [← heq] at hb'
    exact ((pullbackValueEquiv F toX' toY).bijective.of_comp_iff' _).mp hb'

end Comparison

end PresheafGroupoidsComparison

/-- On the actual restriction of a global presheaf, set-valued (RS) is
equivalent to (RS) for its discrete Grothendieck construction. The Artinian,
finite-type, closed-immersion and pushout tests are unchanged. -/
theorem hasRimSchlessinger_restrict_ofPresheaf_iff {S : Scheme.{u}}
    [IsLocallyNoetherian S] (F : (Over S)ᵒᵖ ⥤ Type (u + 1)) :
    HasRimSchlessinger ((StandardTopology.restrictPresheaf S).obj F) ↔
      GroupoidsOver.HasRimSchlessinger (GroupoidsOver.ofPresheaf F) := by
  constructor
  · intro hF
    constructor
    intro X X' Y Y' _ _ _ _ _ _ _ _ toX' toY fromX' fromY _ h
    exact (PresheafGroupoidsComparison.isEquivalence_comparison_iff F h).mpr
      (hF.bijective_comparison h)
  · intro hF
    constructor
    intro X X' Y Y' _ _ _ _ _ _ _ _ toX' toY fromX' fromY _ h
    exact (PresheafGroupoidsComparison.isEquivalence_comparison_iff F h).mp
      (hF.isEquivalence_comparison h)

end AlgebraicGeometry.Scheme.Over
