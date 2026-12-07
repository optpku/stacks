module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Postcomposition
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Precomposition
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift
import Mathlib.Tactic.CrossRefAttribute

/-!
# Explicit lifts along precomposition

This file isolates the category-theoretic construction underlying explicit lifts along
precomposition.  The source, intermediate, and target total categories have independent
universes; no stack-specific structure is needed.
-/

@[expose] public section

universe uC vC uS₀ vS₀ uS₁ vS₁ uT₀ vT₀ uT₁ vT₁

namespace CategoryTheory
namespace CartesianBasedFunctor.PrecompLift

variable {C : Type uC} [Category.{vC} C]
variable {S₀ : Type uS₀} {S₁ : Type uS₁}
variable {T₀ : Type uT₀} {T₁ : Type uT₁}
variable [Category.{vS₀} S₀] [Category.{vS₁} S₁]
variable [Category.{vT₀} T₀] [Category.{vT₁} T₁]
variable {p₀ : S₀ ⥤ C} {p₁ : S₁ ⥤ C}
variable {r₀ : T₀ ⥤ C} {r₁ : T₁ ⥤ C}

/-- The explicit lift of postcomposition through a chosen quasi-inverse to precomposition.
This is the reusable category-theoretic core of the construction in `04W9`. -/
@[stacks 04W9 "explicit lift along precomposition"]
noncomputable def mapFunctor
    {i : CartesianBasedFunctor p₀ p₁}
    (i' : CartesianBasedFunctor r₀ r₁)
    (q : Functor.QuasiInverse (CartesianBasedFunctor.precomp r₁ i)) :
    CartesianBasedFunctor p₀ r₀ ⥤ CartesianBasedFunctor p₁ r₁ :=
  (q.liftFunctor (CartesianBasedFunctor p₀ r₀)).obj
    (CartesianBasedFunctor.postcomp p₀ i')

namespace mapFunctor

/-- On objects, the explicit lift applies the chosen inverse after postcomposition. -/
@[simp, stacks 04W9 "object formula for explicit precomposition lift"]
theorem obj
    {i : CartesianBasedFunctor p₀ p₁}
    (i' : CartesianBasedFunctor r₀ r₁)
    (q : Functor.QuasiInverse (CartesianBasedFunctor.precomp r₁ i))
    (F : CartesianBasedFunctor p₀ r₀) :
    (mapFunctor i' q).obj F = q.inverse.obj (F.comp i') := rfl

/-- On morphisms, the explicit lift applies the chosen inverse to postcomposition. -/
@[simp, stacks 04W9 "morphism formula for explicit precomposition lift"]
theorem map
    {i : CartesianBasedFunctor p₀ p₁}
    (i' : CartesianBasedFunctor r₀ r₁)
    (q : Functor.QuasiInverse (CartesianBasedFunctor.precomp r₁ i))
    {F G : CartesianBasedFunctor p₀ r₀} (η : F ⟶ G) :
    (mapFunctor i' q).map η =
      q.inverse.map ((CartesianBasedFunctor.postcomp p₀ i').map η) := rfl

/-- The canonical comparison between the lifted functor followed by precomposition and
postcomposition by the prescribed target functor. -/
@[stacks 04W9 "comparison for the explicit precomposition lift"]
noncomputable def comparisonIso
    {i : CartesianBasedFunctor p₀ p₁}
    (i' : CartesianBasedFunctor r₀ r₁)
    (q : Functor.QuasiInverse (CartesianBasedFunctor.precomp r₁ i)) :
    mapFunctor i' q ⋙ CartesianBasedFunctor.precomp r₁ i ≅
      CartesianBasedFunctor.postcomp p₀ i' :=
  Functor.QuasiInverse.liftFunctor.comparisonIso q
    (CartesianBasedFunctor.postcomp p₀ i')

namespace comparisonIso.hom

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The forward component of the precomposition-lift comparison is the supplied
quasi-inverse counit at the postcomposed functor. -/
@[simp, stacks 04W9 "forward component of explicit precomposition comparison"]
theorem app
    {i : CartesianBasedFunctor p₀ p₁}
    (i' : CartesianBasedFunctor r₀ r₁)
    (q : Functor.QuasiInverse (CartesianBasedFunctor.precomp r₁ i))
    (F : CartesianBasedFunctor p₀ r₀) :
    (comparisonIso i' q).hom.app F =
      q.counitIso.hom.app ((CartesianBasedFunctor.postcomp p₀ i').obj F) := by
  change ((q.adjointifyUnit.congrRight
    (E := CartesianBasedFunctor p₀ r₀)).counitIso.hom.app
      (CartesianBasedFunctor.postcomp p₀ i')).app F = _
  rw [Equivalence.congrRight_counitIso_hom_app]
  change 𝟙 _ ≫ _ ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]
  rfl

end comparisonIso.hom

namespace comparisonIso.inv

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse component of the precomposition-lift comparison is the inverse
quasi-inverse counit at the postcomposed functor. -/
@[simp, stacks 04W9 "inverse component of explicit precomposition comparison"]
theorem app
    {i : CartesianBasedFunctor p₀ p₁}
    (i' : CartesianBasedFunctor r₀ r₁)
    (q : Functor.QuasiInverse (CartesianBasedFunctor.precomp r₁ i))
    (F : CartesianBasedFunctor p₀ r₀) :
    (comparisonIso i' q).inv.app F =
      q.counitIso.inv.app ((CartesianBasedFunctor.postcomp p₀ i').obj F) := by
  change ((q.adjointifyUnit.congrRight
    (E := CartesianBasedFunctor p₀ r₀)).counitIso.inv.app
      (CartesianBasedFunctor.postcomp p₀ i')).app F = _
  rw [Equivalence.congrRight_counitIso_inv_app]
  change 𝟙 _ ≫ _ ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]
  rfl

end comparisonIso.inv

/-- Explicit lifts formed from two choices of quasi-inverse are canonically isomorphic. -/
@[stacks 04W9 "choice independence of the explicit precomposition lift"]
noncomputable def choiceIso
    {i : CartesianBasedFunctor p₀ p₁}
    (i' : CartesianBasedFunctor r₀ r₁)
    (q q' : Functor.QuasiInverse (CartesianBasedFunctor.precomp r₁ i)) :
    mapFunctor i' q ≅ mapFunctor i' q' :=
  Functor.QuasiInverse.liftFunctor.choiceIso q q'
    (CartesianBasedFunctor.postcomp p₀ i')

/-- Choice independence respects the canonical comparison after precomposition. -/
@[stacks 04W9 "comparison coherence for explicit precomposition choice"]
theorem choiceIso.comparison
    {i : CartesianBasedFunctor p₀ p₁}
    (i' : CartesianBasedFunctor r₀ r₁)
    (q q' : Functor.QuasiInverse (CartesianBasedFunctor.precomp r₁ i)) :
    Functor.isoWhiskerRight (choiceIso i' q q')
          (CartesianBasedFunctor.precomp r₁ i) ≪≫
        comparisonIso i' q' =
      comparisonIso i' q := by
  exact Functor.QuasiInverse.liftFunctor.choiceIso.comparison q q'
    (CartesianBasedFunctor.postcomp p₀ i')

/-- The choice comparison from an explicit precomposition lift to itself is the identity. -/
@[simp, stacks 04W9 "identity law for explicit precomposition choice"]
theorem choiceIso.refl
    {i : CartesianBasedFunctor p₀ p₁}
    (i' : CartesianBasedFunctor r₀ r₁)
    (q : Functor.QuasiInverse (CartesianBasedFunctor.precomp r₁ i)) :
    choiceIso i' q q = Iso.refl (mapFunctor i' q) := by
  exact Functor.QuasiInverse.liftFunctor.choiceIso.refl q
    (CartesianBasedFunctor.postcomp p₀ i')

/-- Reversing a precomposition-lift choice comparison exchanges the two quasi-inverses. -/
@[simp, stacks 04W9 "symmetry law for explicit precomposition choice"]
theorem choiceIso.symm
    {i : CartesianBasedFunctor p₀ p₁}
    (i' : CartesianBasedFunctor r₀ r₁)
    (q q' : Functor.QuasiInverse (CartesianBasedFunctor.precomp r₁ i)) :
    (choiceIso i' q q').symm = choiceIso i' q' q := by
  exact Functor.QuasiInverse.liftFunctor.choiceIso.symm q q'
    (CartesianBasedFunctor.postcomp p₀ i')

/-- Choice comparisons between explicit precomposition lifts compose transitively. -/
@[stacks 04W9 "transitivity law for explicit precomposition choice"]
theorem choiceIso.trans
    {i : CartesianBasedFunctor p₀ p₁}
    (i' : CartesianBasedFunctor r₀ r₁)
    (q q' q'' : Functor.QuasiInverse (CartesianBasedFunctor.precomp r₁ i)) :
    choiceIso i' q q' ≪≫ choiceIso i' q' q'' = choiceIso i' q q'' := by
  exact Functor.QuasiInverse.liftFunctor.choiceIso.trans q q' q''
    (CartesianBasedFunctor.postcomp p₀ i')

/-- A functor equipped with a comparison through precomposition is canonically isomorphic
to the explicit lift formed from a chosen quasi-inverse. -/
@[stacks 04W9 "uniqueness of the explicit precomposition lift"]
noncomputable def isoOfComparison
    {i : CartesianBasedFunctor p₀ p₁}
    (i' : CartesianBasedFunctor r₀ r₁)
    (q : Functor.QuasiInverse (CartesianBasedFunctor.precomp r₁ i))
    (L : CartesianBasedFunctor p₀ r₀ ⥤ CartesianBasedFunctor p₁ r₁)
    (α : L ⋙ CartesianBasedFunctor.precomp r₁ i ≅
      CartesianBasedFunctor.postcomp p₀ i') :
    L ≅ mapFunctor i' q :=
  Functor.QuasiInverse.liftFunctor.isoOfComparison q L
    (CartesianBasedFunctor.postcomp p₀ i') α

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical uniqueness isomorphism recovers its supplied comparison after
precomposition. -/
@[stacks 04W9 "comparison recovery for explicit precomposition uniqueness"]
theorem isoOfComparison.comparison
    {i : CartesianBasedFunctor p₀ p₁}
    (i' : CartesianBasedFunctor r₀ r₁)
    (q : Functor.QuasiInverse (CartesianBasedFunctor.precomp r₁ i))
    (L : CartesianBasedFunctor p₀ r₀ ⥤ CartesianBasedFunctor p₁ r₁)
    (α : L ⋙ CartesianBasedFunctor.precomp r₁ i ≅
      CartesianBasedFunctor.postcomp p₀ i') :
    Functor.isoWhiskerRight (isoOfComparison i' q L α)
          (CartesianBasedFunctor.precomp r₁ i) ≪≫
        comparisonIso i' q =
      α := by
  apply Iso.ext
  apply NatTrans.ext
  funext F
  rw [Iso.trans_hom, NatTrans.comp_app, comparisonIso.hom.app]
  change (CartesianBasedFunctor.precomp r₁ i).map
      ((Functor.QuasiInverse.liftFunctor.isoOfComparison q L
        (CartesianBasedFunctor.postcomp p₀ i') α).hom.app F) ≫
      q.counitIso.hom.app ((CartesianBasedFunctor.postcomp p₀ i').obj F) =
    α.hom.app F
  rw [Functor.QuasiInverse.liftFunctor.isoOfComparison.hom.app]
  rw [Functor.map_comp, Category.assoc]
  have hε := q.counitIso.hom.naturality (α.hom.app F)
  dsimp only [Functor.comp_map, Functor.id_map, Functor.comp_obj] at hε
  rw [hε, ← Category.assoc]
  have hη := q.adjointifyUnit.functor_unitIso_comp (L.obj F)
  change (CartesianBasedFunctor.precomp r₁ i).map
      (q.adjointifyUnit.unitIso.hom.app (L.obj F)) ≫
      q.counitIso.hom.app ((CartesianBasedFunctor.precomp r₁ i).obj (L.obj F)) =
    𝟙 _ at hη
  exact (congrArg (fun f => f ≫ α.hom.app F) hη).trans (Category.id_comp _)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility with the supplied comparison characterizes the canonical uniqueness
isomorphism. -/
@[stacks 04W9 "uniqueness criterion for explicit precomposition lift"]
theorem isoOfComparison.eq_iff
    {i : CartesianBasedFunctor p₀ p₁}
    (i' : CartesianBasedFunctor r₀ r₁)
    (q : Functor.QuasiInverse (CartesianBasedFunctor.precomp r₁ i))
    (L : CartesianBasedFunctor p₀ r₀ ⥤ CartesianBasedFunctor p₁ r₁)
    (α : L ⋙ CartesianBasedFunctor.precomp r₁ i ≅
      CartesianBasedFunctor.postcomp p₀ i')
    (β : L ≅ mapFunctor i' q) :
    β = isoOfComparison i' q L α ↔
      Functor.isoWhiskerRight β (CartesianBasedFunctor.precomp r₁ i) ≪≫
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
    apply (cancel_mono (q.counitIso.hom.app
      ((CartesianBasedFunctor.postcomp p₀ i').obj F))).1
    change (CartesianBasedFunctor.precomp r₁ i).map (β.hom.app F) ≫
        q.counitIso.hom.app ((CartesianBasedFunctor.postcomp p₀ i').obj F) =
      (CartesianBasedFunctor.precomp r₁ i).map
          ((isoOfComparison i' q L α).hom.app F) ≫
        q.counitIso.hom.app ((CartesianBasedFunctor.postcomp p₀ i').obj F)
    have hF := (NatTrans.congr_app (congrArg Iso.hom h) F).trans
      (NatTrans.congr_app (congrArg Iso.hom
        (isoOfComparison.comparison i' q L α)) F).symm
    simpa only [Iso.trans_hom, NatTrans.comp_app, comparisonIso.hom.app,
      Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
      Functor.comp_obj, Functor.id_obj] using hF

/-- Applying the uniqueness construction to the canonical comparison gives the identity. -/
@[simp, stacks 04W9 "identity case of explicit precomposition lift uniqueness"]
theorem isoOfComparison.self
    {i : CartesianBasedFunctor p₀ p₁}
    (i' : CartesianBasedFunctor r₀ r₁)
    (q : Functor.QuasiInverse (CartesianBasedFunctor.precomp r₁ i)) :
    isoOfComparison i' q (mapFunctor i' q) (comparisonIso i' q) =
      Iso.refl (mapFunctor i' q) := by
  apply ((isoOfComparison.eq_iff i' q (mapFunctor i' q)
    (comparisonIso i' q) (Iso.refl (mapFunctor i' q))).2 ?_).symm
  simp only [Functor.isoWhiskerRight_refl, Iso.refl_trans]

end mapFunctor

/- Axiom audit: all three isomorphisms and the lifted functor are explicit data assembled from
the generic quasi-inverse lift API. The local computation and coherence theorems are proved without adding proof debt. -/

end CartesianBasedFunctor.PrecompLift
end CategoryTheory
