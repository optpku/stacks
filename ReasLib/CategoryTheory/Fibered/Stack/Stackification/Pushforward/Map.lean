module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Postcomposition
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Pushforward.Hom
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Pushforward.Pullback
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift
import Mathlib.Tactic.CrossRefAttribute

/-!
# Transporting morphisms between pushforward comparisons

An explicit quasi-inverse of the pushforward Hom functor transports cartesian morphisms between
two source fibred categories to cartesian morphisms between the corresponding targets.  The
construction is universe-polymorphic and independent of any bundled stack presentation.
-/

@[expose] public section

universe uC uD vC vD uX vX uX' vX' uY vY uY' vY'

namespace CategoryTheory

open Limits

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]

namespace CartesianBasedFunctor.PushforwardHom

variable {u : C ⥤ D} [HasPullbacks C] [HasEqualizers C]
variable [PreservesLimitsOfShape WalkingCospan u]
variable [PreservesLimitsOfShape WalkingParallelPair u]
variable {X : FiberedCategoryOver.{uC, vC, uX, vX} C}
variable {hX : FiberedCategoryOver.Pushforward.ProjectionChoice u X}
variable {Y : FiberedCategoryOver.{uD, vD, uY, vY} D}
variable {i : CartesianBasedFunctor (FiberedCategoryOver.pushforward u X hX).p Y.p}
variable {X' : FiberedCategoryOver.{uC, vC, uX', vX'} C}
variable {hX' : FiberedCategoryOver.Pushforward.ProjectionChoice u X'}
variable {Y' : FiberedCategoryOver.{uD, vD, uY', vY'} D}

/-- Lemma 8.12.12 (2) (tag 04WS), neutral data owner: transport cartesian morphisms through an
explicit quasi-inverse of the heterogeneous pushforward Hom functor. -/
@[stacks 04WS "heterogeneous inverse-image action on Hom categories"]
noncomputable def mapFunctor
    (i' : CartesianBasedFunctor (FiberedCategoryOver.pushforward u X' hX').p Y'.p)
    (q : Functor.QuasiInverse (PushforwardHom.functor i Y')) :
    CartesianBasedFunctor X.p X'.p ⥤ CartesianBasedFunctor Y.p Y'.p :=
  (q.liftFunctor (CartesianBasedFunctor X.p X'.p)).obj
    (CartesianBasedFunctor.postcomp X.p (pullbackComparison i'))

namespace mapFunctor

/-- The transported object is obtained by postcomposing with the second pullback comparison and
then applying the explicitly supplied inverse functor. -/
@[simp, stacks 04WS "heterogeneous Hom transport object computation"]
theorem obj
    (i' : CartesianBasedFunctor (FiberedCategoryOver.pushforward u X' hX').p Y'.p)
    (q : Functor.QuasiInverse (PushforwardHom.functor i Y'))
    (F : CartesianBasedFunctor X.p X'.p) :
    (mapFunctor i' q).obj F =
      q.inverse.obj (F.comp (pullbackComparison i')) := rfl

/-- The transported morphism is right whiskered by the second pullback comparison before the
explicit inverse functor acts on it. -/
@[simp, stacks 04WS "heterogeneous Hom transport map computation"]
theorem map
    (i' : CartesianBasedFunctor (FiberedCategoryOver.pushforward u X' hX').p Y'.p)
    (q : Functor.QuasiInverse (PushforwardHom.functor i Y'))
    {F G : CartesianBasedFunctor X.p X'.p} (η : F ⟶ G) :
    (mapFunctor i' q).map η =
      q.inverse.map
        ((CartesianBasedFunctor.postcomp X.p
          (pullbackComparison i')).map η) := rfl

/-- Applying the forward pushforward Hom functor after transport recovers postcomposition with
the second pullback comparison. -/
@[stacks 04WS "comparison for heterogeneous inverse-image Hom transport"]
noncomputable def comparisonIso
    (i' : CartesianBasedFunctor (FiberedCategoryOver.pushforward u X' hX').p Y'.p)
    (q : Functor.QuasiInverse (PushforwardHom.functor i Y')) :
    mapFunctor i' q ⋙ PushforwardHom.functor i Y' ≅
      CartesianBasedFunctor.postcomp X.p (pullbackComparison i') :=
  Functor.QuasiInverse.liftFunctor.comparisonIso q
    (CartesianBasedFunctor.postcomp X.p (pullbackComparison i'))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The forward component of the neutral pushforward-Hom comparison is the selected counit at the
postcomposed cartesian functor. -/
@[simp, stacks 04WS "heterogeneous Hom transport comparison forward component"]
theorem comparisonIso.hom.app
    (i' : CartesianBasedFunctor (FiberedCategoryOver.pushforward u X' hX').p Y'.p)
    (q : Functor.QuasiInverse (PushforwardHom.functor i Y'))
    (F : CartesianBasedFunctor X.p X'.p) :
    (comparisonIso i' q).hom.app F =
      q.counitIso.hom.app
        ((CartesianBasedFunctor.postcomp X.p (pullbackComparison i')).obj F) := by
  change (𝟙 _ ≫ q.counitIso.hom.app
    ((CartesianBasedFunctor.postcomp X.p (pullbackComparison i')).obj F) ≫ 𝟙 _) = _
  exact (Category.id_comp _).trans (Category.comp_id _)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse component of the neutral pushforward-Hom comparison is the inverse selected
counit at the postcomposed cartesian functor. -/
@[simp, stacks 04WS "heterogeneous Hom transport comparison inverse component"]
theorem comparisonIso.inv.app
    (i' : CartesianBasedFunctor (FiberedCategoryOver.pushforward u X' hX').p Y'.p)
    (q : Functor.QuasiInverse (PushforwardHom.functor i Y'))
    (F : CartesianBasedFunctor X.p X'.p) :
    (comparisonIso i' q).inv.app F =
      q.counitIso.inv.app
        ((CartesianBasedFunctor.postcomp X.p (pullbackComparison i')).obj F) := by
  change ((𝟙 _ ≫ q.counitIso.inv.app
    ((CartesianBasedFunctor.postcomp X.p (pullbackComparison i')).obj F)) ≫ 𝟙 _) = _
  exact (Category.comp_id _).trans (Category.id_comp _)

/-- Two explicit quasi-inverses of the same pushforward Hom functor induce naturally isomorphic
transport functors. -/
@[stacks 04WS "choice independence of heterogeneous inverse-image Hom transport"]
noncomputable def choiceIso
    (i' : CartesianBasedFunctor (FiberedCategoryOver.pushforward u X' hX').p Y'.p)
    (q q' : Functor.QuasiInverse (PushforwardHom.functor i Y')) :
    mapFunctor i' q ≅ mapFunctor i' q' :=
  Functor.QuasiInverse.liftFunctor.choiceIso q q'
    (CartesianBasedFunctor.postcomp X.p (pullbackComparison i'))

/-- The forward component of neutral choice independence is the canonical comparison of the two
selected inverse functors at the postcomposed cartesian functor. -/
@[simp, stacks 04WS "heterogeneous Hom transport choice forward component"]
theorem choiceIso.hom.app
    (i' : CartesianBasedFunctor (FiberedCategoryOver.pushforward u X' hX').p Y'.p)
    (q q' : Functor.QuasiInverse (PushforwardHom.functor i Y'))
    (F : CartesianBasedFunctor X.p X'.p) :
    (choiceIso i' q q').hom.app F =
      (q.inverseIso q').hom.app
        ((CartesianBasedFunctor.postcomp X.p (pullbackComparison i')).obj F) := rfl

/-- The inverse component of neutral choice independence is the inverse canonical comparison of
the two selected inverse functors at the postcomposed cartesian functor. -/
@[simp, stacks 04WS "heterogeneous Hom transport choice inverse component"]
theorem choiceIso.inv.app
    (i' : CartesianBasedFunctor (FiberedCategoryOver.pushforward u X' hX').p Y'.p)
    (q q' : Functor.QuasiInverse (PushforwardHom.functor i Y'))
    (F : CartesianBasedFunctor X.p X'.p) :
    (choiceIso i' q q').inv.app F =
      (q.inverseIso q').inv.app
        ((CartesianBasedFunctor.postcomp X.p (pullbackComparison i')).obj F) := rfl

/-- Choice independence preserves the canonical comparison with the forward pushforward Hom
functor. -/
@[stacks 04WS "heterogeneous Hom transport choice coherence"]
theorem choiceIso.comparison
    (i' : CartesianBasedFunctor (FiberedCategoryOver.pushforward u X' hX').p Y'.p)
    (q q' : Functor.QuasiInverse (PushforwardHom.functor i Y')) :
    Functor.isoWhiskerRight (choiceIso i' q q') (PushforwardHom.functor i Y') ≪≫
        comparisonIso i' q' =
      comparisonIso i' q := by
  exact Functor.QuasiInverse.liftFunctor.choiceIso.comparison q q'
    (CartesianBasedFunctor.postcomp X.p (pullbackComparison i'))

/-- The choice comparison from a heterogeneous Hom transport to itself is the identity. -/
@[simp, stacks 04WS "heterogeneous Hom transport choice reflexivity"]
theorem choiceIso.refl
    (i' : CartesianBasedFunctor (FiberedCategoryOver.pushforward u X' hX').p Y'.p)
    (q : Functor.QuasiInverse (PushforwardHom.functor i Y')) :
    choiceIso i' q q = Iso.refl (mapFunctor i' q) := by
  exact Functor.QuasiInverse.liftFunctor.choiceIso.refl q
    (CartesianBasedFunctor.postcomp X.p (pullbackComparison i'))

/-- Reversing a heterogeneous Hom-transport choice comparison exchanges its quasi-inverses. -/
@[simp, stacks 04WS "heterogeneous Hom transport choice symmetry"]
theorem choiceIso.symm
    (i' : CartesianBasedFunctor (FiberedCategoryOver.pushforward u X' hX').p Y'.p)
    (q q' : Functor.QuasiInverse (PushforwardHom.functor i Y')) :
    (choiceIso i' q q').symm = choiceIso i' q' q := by
  exact Functor.QuasiInverse.liftFunctor.choiceIso.symm q q'
    (CartesianBasedFunctor.postcomp X.p (pullbackComparison i'))

/-- Choice comparisons for heterogeneous Hom transport compose transitively. -/
@[stacks 04WS "heterogeneous Hom transport choice transitivity"]
theorem choiceIso.trans
    (i' : CartesianBasedFunctor (FiberedCategoryOver.pushforward u X' hX').p Y'.p)
    (q q' q'' : Functor.QuasiInverse (PushforwardHom.functor i Y')) :
    choiceIso i' q q' ≪≫ choiceIso i' q' q'' = choiceIso i' q q'' := by
  exact Functor.QuasiInverse.liftFunctor.choiceIso.trans q q' q''
    (CartesianBasedFunctor.postcomp X.p (pullbackComparison i'))

/-- Any transport functor with the expected comparison after applying the pushforward Hom
functor is canonically isomorphic to the explicit quasi-inverse lift. -/
@[stacks 04WS "uniqueness of heterogeneous inverse-image Hom transport"]
noncomputable def isoOfComparison
    (i' : CartesianBasedFunctor (FiberedCategoryOver.pushforward u X' hX').p Y'.p)
    (q : Functor.QuasiInverse (PushforwardHom.functor i Y'))
    (L : CartesianBasedFunctor X.p X'.p ⥤ CartesianBasedFunctor Y.p Y'.p)
    (α : L ⋙ PushforwardHom.functor i Y' ≅
      CartesianBasedFunctor.postcomp X.p (pullbackComparison i')) :
    L ≅ mapFunctor i' q :=
  Functor.QuasiInverse.liftFunctor.isoOfComparison q L
    (CartesianBasedFunctor.postcomp X.p (pullbackComparison i')) α

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical uniqueness isomorphism recovers the supplied comparison after applying the
pushforward Hom functor. -/
@[stacks 04WS "heterogeneous Hom transport uniqueness coherence"]
theorem isoOfComparison.comparison
    (i' : CartesianBasedFunctor (FiberedCategoryOver.pushforward u X' hX').p Y'.p)
    (q : Functor.QuasiInverse (PushforwardHom.functor i Y'))
    (L : CartesianBasedFunctor X.p X'.p ⥤ CartesianBasedFunctor Y.p Y'.p)
    (α : L ⋙ PushforwardHom.functor i Y' ≅
      CartesianBasedFunctor.postcomp X.p (pullbackComparison i')) :
    Functor.isoWhiskerRight (isoOfComparison i' q L α)
          (PushforwardHom.functor i Y') ≪≫
        comparisonIso i' q =
      α := by
  apply Iso.ext
  apply NatTrans.ext
  funext F
  change (PushforwardHom.functor i Y').map ((isoOfComparison i' q L α).hom.app F) ≫
      (comparisonIso i' q).hom.app F = α.hom.app F
  have h : (isoOfComparison i' q L α).hom.app F =
      q.adjointifyUnit.unitIso.hom.app (L.obj F) ≫ q.inverse.map (α.hom.app F) := by
    exact Iso.isoCompInverse_hom_app (H := q.adjointifyUnit) α F
  rw [h, comparisonIso.hom.app, Functor.map_comp, Category.assoc]
  have hε := q.counitIso.hom.naturality (α.hom.app F)
  dsimp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at hε
  have ht : (PushforwardHom.functor i Y').map
      (q.adjointifyUnit.unitIso.hom.app (L.obj F)) ≫
      q.counitIso.hom.app ((PushforwardHom.functor i Y').obj (L.obj F)) =
        𝟙 ((PushforwardHom.functor i Y').obj (L.obj F)) :=
    q.adjointifyUnit.functor_unitIso_comp (L.obj F)
  rw [hε, ← Category.assoc, ht]
  exact Category.id_comp _

/-- Compatibility with the supplied comparison characterizes the canonical uniqueness
isomorphism for heterogeneous Hom transport. -/
@[stacks 04WS "heterogeneous Hom transport uniqueness characterization"]
theorem isoOfComparison.eq_iff
    (i' : CartesianBasedFunctor (FiberedCategoryOver.pushforward u X' hX').p Y'.p)
    (q : Functor.QuasiInverse (PushforwardHom.functor i Y'))
    (L : CartesianBasedFunctor X.p X'.p ⥤ CartesianBasedFunctor Y.p Y'.p)
    (α : L ⋙ PushforwardHom.functor i Y' ≅
      CartesianBasedFunctor.postcomp X.p (pullbackComparison i'))
    (β : L ≅ mapFunctor i' q) :
    β = isoOfComparison i' q L α ↔
      Functor.isoWhiskerRight β (PushforwardHom.functor i Y') ≪≫
          comparisonIso i' q =
        α := by
  constructor
  · rintro rfl
    exact isoOfComparison.comparison i' q L α
  · intro h
    apply Iso.ext
    apply NatTrans.ext
    funext F
    apply q.adjointifyUnit.fullyFaithfulFunctor.map_injective
    apply (cancel_mono ((comparisonIso i' q).hom.app F)).1
    exact (NatTrans.congr_app (congrArg Iso.hom h) F).trans
      (NatTrans.congr_app (congrArg Iso.hom (isoOfComparison.comparison i' q L α)) F).symm

/-- The uniqueness construction applied to the canonical comparison is the identity. -/
@[simp, stacks 04WS "heterogeneous Hom transport uniqueness reflexivity"]
theorem isoOfComparison.self
    (i' : CartesianBasedFunctor (FiberedCategoryOver.pushforward u X' hX').p Y'.p)
    (q : Functor.QuasiInverse (PushforwardHom.functor i Y')) :
    isoOfComparison i' q (mapFunctor i' q) (comparisonIso i' q) =
      Iso.refl (mapFunctor i' q) := by
  symm
  apply (isoOfComparison.eq_iff i' q _ _ (Iso.refl _)).2
  apply Iso.ext
  apply NatTrans.ext
  funext F
  change (PushforwardHom.functor i Y').map (𝟙 _) ≫
      (comparisonIso i' q).hom.app F = (comparisonIso i' q).hom.app F
  rw [Functor.map_id, Category.id_comp]

/-- Transport through a pushforward Hom quasi-inverse is an equivalence whenever the second
pullback comparison is an equivalence over the base. -/
@[stacks 04WS "heterogeneous inverse-image Hom equivalence"]
instance isEquivalence
    (i' : CartesianBasedFunctor (FiberedCategoryOver.pushforward u X' hX').p Y'.p)
    (q : Functor.QuasiInverse (PushforwardHom.functor i Y'))
    [hComparison : (pullbackComparison i').toBasedFunctor.IsEquivalence] :
    (mapFunctor i' q).IsEquivalence := by
  change (CartesianBasedFunctor.postcomp X.p (pullbackComparison i') ⋙ q.inverse).IsEquivalence
  letI : q.inverse.IsEquivalence :=
    inferInstanceAs q.adjointifyUnit.inverse.IsEquivalence
  infer_instance

end mapFunctor

/- Axiom audit: both noncanonical inputs, the projection choices and the Hom quasi-inverse, are
explicit.  The functor, comparison, and choice isomorphism reuse the generic quasi-inverse lift. -/

end CartesianBasedFunctor.PushforwardHom

end CategoryTheory
