module

public import ReasLib.CategoryTheory.Groupoid.InFunctors
public import ReasLib.AlgebraicGeometry.FormalDeformation.TypesCompletion.Morphism

/-!
# Completion of a groupoid in functors

The completion of a groupoid in functors on `ArtinianLocalAlgCat` is the groupoid in
functors on `CompleteLocalAlgCat` obtained by completing the object and arrow functors
and the structure maps, transporting composition along the canonical pullback
comparison for set-valued completion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.GroupoidInFunctors

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem completion_pullback_app_fst
    {F G H : ArtinianLocalAlgCat Λ k ⥤ Type w}
    (f : F ⟶ H) (g : G ⟶ H) (S : CompleteLocalAlgCat Λ k) :
    (Functor.typesCompletionPullbackIsoApp f g S).hom ≫
        (pullback.fst (Functor.typesCompletionMap f) (Functor.typesCompletionMap g)).app S =
      (Functor.typesCompletionMap (pullback.fst f g)).app S := by
  simp only [Functor.typesCompletionPullbackIsoApp, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  erw [PreservesPullback.iso_inv_fst
    ((evaluation (CompleteLocalAlgCat Λ k) (Type w)).obj S)
      (Functor.typesCompletionMap f) (Functor.typesCompletionMap g),
    PreservesPullback.iso_hom_fst (lim : (ℕᵒᵖ ⥤ Type w) ⥤ Type w)]
  change limMap _ ≫ limMap _ = limMap _
  erw [← lim.map_comp]
  erw [PreservesPullback.iso_hom_fst]
  rfl

private theorem completion_pullback_hom_fst
    {F G H : ArtinianLocalAlgCat Λ k ⥤ Type w} (f : F ⟶ H) (g : G ⟶ H) :
    (Functor.typesCompletionPullbackIso f g).hom ≫
        pullback.fst (Functor.typesCompletionMap f) (Functor.typesCompletionMap g) =
      Functor.typesCompletionMap (pullback.fst f g) := by
  apply NatTrans.ext
  funext S
  simpa only [NatTrans.comp_app, Functor.typesCompletionPullbackIso_hom] using
    completion_pullback_app_fst f g S

@[reassoc]
private theorem completion_pullback_inv_fst
    {F G H : ArtinianLocalAlgCat Λ k ⥤ Type w} (f : F ⟶ H) (g : G ⟶ H) :
    (Functor.typesCompletionPullbackIso f g).inv ≫
        Functor.typesCompletionMap (pullback.fst f g) =
      pullback.fst (Functor.typesCompletionMap f) (Functor.typesCompletionMap g) := by
  rw [← completion_pullback_hom_fst, Iso.inv_hom_id_assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem completion_pullback_app_snd
    {F G H : ArtinianLocalAlgCat Λ k ⥤ Type w}
    (f : F ⟶ H) (g : G ⟶ H) (S : CompleteLocalAlgCat Λ k) :
    (Functor.typesCompletionPullbackIsoApp f g S).hom ≫
        (pullback.snd (Functor.typesCompletionMap f) (Functor.typesCompletionMap g)).app S =
      (Functor.typesCompletionMap (pullback.snd f g)).app S := by
  simp only [Functor.typesCompletionPullbackIsoApp, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  erw [PreservesPullback.iso_inv_snd
    ((evaluation (CompleteLocalAlgCat Λ k) (Type w)).obj S)
      (Functor.typesCompletionMap f) (Functor.typesCompletionMap g),
    PreservesPullback.iso_hom_snd (lim : (ℕᵒᵖ ⥤ Type w) ⥤ Type w)]
  change limMap _ ≫ limMap _ = limMap _
  erw [← lim.map_comp]
  erw [PreservesPullback.iso_hom_snd]
  rfl

private theorem completion_pullback_hom_snd
    {F G H : ArtinianLocalAlgCat Λ k ⥤ Type w} (f : F ⟶ H) (g : G ⟶ H) :
    (Functor.typesCompletionPullbackIso f g).hom ≫
        pullback.snd (Functor.typesCompletionMap f) (Functor.typesCompletionMap g) =
      Functor.typesCompletionMap (pullback.snd f g) := by
  apply NatTrans.ext
  funext S
  simpa only [NatTrans.comp_app, Functor.typesCompletionPullbackIso_hom] using
    completion_pullback_app_snd f g S

@[reassoc]
private theorem completion_pullback_inv_snd
    {F G H : ArtinianLocalAlgCat Λ k ⥤ Type w} (f : F ⟶ H) (g : G ⟶ H) :
    (Functor.typesCompletionPullbackIso f g).inv ≫
        Functor.typesCompletionMap (pullback.snd f g) =
      pullback.snd (Functor.typesCompletionMap f) (Functor.typesCompletionMap g) := by
  rw [← completion_pullback_hom_snd, Iso.inv_hom_id_assoc]

/-- Identify a transported lift by its two completed projections. -/
private theorem completion_lift_eq
    {F G H : ArtinianLocalAlgCat Λ k ⥤ Type w} (f : F ⟶ H) (g : G ⟶ H)
    {W : CompleteLocalAlgCat Λ k ⥤ Type w}
    (a : W ⟶ Functor.typesCompletion F) (b : W ⟶ Functor.typesCompletion G)
    (h : a ≫ Functor.typesCompletionMap f = b ≫ Functor.typesCompletionMap g)
    (p : W ⟶ Functor.typesCompletion (pullback f g))
    (hp : p ≫ Functor.typesCompletionMap (pullback.fst f g) = a)
    (hq : p ≫ Functor.typesCompletionMap (pullback.snd f g) = b) :
    pullback.lift a b h ≫ (Functor.typesCompletionPullbackIso f g).inv = p := by
  apply (cancel_mono (Functor.typesCompletionPullbackIso f g).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply pullback.hom_ext
  · simpa only [Category.assoc, pullback.lift_fst, completion_pullback_hom_fst] using hp.symm
  · simpa only [Category.assoc, pullback.lift_snd, completion_pullback_hom_snd] using hq.symm

/-- Composition of generalized completed arrows agrees with completing a composite. -/
private theorem completion_comp_map
    (G : GroupoidInFunctors.{u + 1, u, w} (ArtinianLocalAlgCat Λ k))
    {X : ArtinianLocalAlgCat Λ k ⥤ Type w} (a b : X ⟶ G.R)
    (h : a ≫ G.s = b ≫ G.t)
    {W : CompleteLocalAlgCat Λ k ⥤ Type w} (q : W ⟶ Functor.typesCompletion X)
    (later earlier : W ⟶ Functor.typesCompletion G.R)
    (h' : later ≫ Functor.typesCompletionMap G.s = earlier ≫ Functor.typesCompletionMap G.t)
    (ha : q ≫ Functor.typesCompletionMap a = later)
    (hb : q ≫ Functor.typesCompletionMap b = earlier) :
    pullback.lift later earlier h' ≫
        ((Functor.typesCompletionPullbackIso G.s G.t).inv ≫ Functor.typesCompletionMap G.c) =
      q ≫ Functor.typesCompletionMap (pullback.lift a b h ≫ G.c) := by
  have hp : pullback.lift later earlier h' ≫
      (Functor.typesCompletionPullbackIso G.s G.t).inv =
      q ≫ Functor.typesCompletionMap (pullback.lift a b h) := by
    apply completion_lift_eq
    · rw [Category.assoc, ← Functor.typesCompletionMap_comp, pullback.lift_fst]
      exact ha
    · rw [Category.assoc, ← Functor.typesCompletionMap_comp, pullback.lift_snd]
      exact hb
  rw [← Category.assoc, hp, Category.assoc, ← Functor.typesCompletionMap_comp]

/-- The source of a completed composite is the source of its earlier arrow. -/
private theorem completion_comp_source
    (G : GroupoidInFunctors.{u + 1, u, w} (ArtinianLocalAlgCat Λ k)) :
    ((Functor.typesCompletionPullbackIso G.s G.t).inv ≫ Functor.typesCompletionMap G.c) ≫
        Functor.typesCompletionMap G.s =
      pullback.snd (Functor.typesCompletionMap G.s) (Functor.typesCompletionMap G.t) ≫
        Functor.typesCompletionMap G.s := by
  rw [Category.assoc, ← Functor.typesCompletionMap_comp, G.comp_source,
    Functor.typesCompletionMap_comp, ← Category.assoc, completion_pullback_inv_snd]

/-- The target of a completed composite is the target of its later arrow. -/
private theorem completion_comp_target
    (G : GroupoidInFunctors.{u + 1, u, w} (ArtinianLocalAlgCat Λ k)) :
    ((Functor.typesCompletionPullbackIso G.s G.t).inv ≫ Functor.typesCompletionMap G.c) ≫
        Functor.typesCompletionMap G.t =
      pullback.fst (Functor.typesCompletionMap G.s) (Functor.typesCompletionMap G.t) ≫
        Functor.typesCompletionMap G.t := by
  rw [Category.assoc, ← Functor.typesCompletionMap_comp, G.comp_target,
    Functor.typesCompletionMap_comp, ← Category.assoc, completion_pullback_inv_fst]

/-- Completed identity arrows have the specified source. -/
private theorem completion_identity_source
    (G : GroupoidInFunctors.{u + 1, u, w} (ArtinianLocalAlgCat Λ k)) :
    Functor.typesCompletionMap G.e ≫ Functor.typesCompletionMap G.s =
      𝟙 (Functor.typesCompletion G.U) := by
  rw [← Functor.typesCompletionMap_comp, G.identity_source,
    Functor.typesCompletionMap_id]

/-- Completed identity arrows have the specified target. -/
private theorem completion_identity_target
    (G : GroupoidInFunctors.{u + 1, u, w} (ArtinianLocalAlgCat Λ k)) :
    Functor.typesCompletionMap G.e ≫ Functor.typesCompletionMap G.t =
      𝟙 (Functor.typesCompletion G.U) := by
  rw [← Functor.typesCompletionMap_comp, G.identity_target,
    Functor.typesCompletionMap_id]

/-- Completed inversion exchanges source with target. -/
private theorem completion_inverse_source
    (G : GroupoidInFunctors.{u + 1, u, w} (ArtinianLocalAlgCat Λ k)) :
    Functor.typesCompletionMap G.i ≫ Functor.typesCompletionMap G.s =
      Functor.typesCompletionMap G.t := by
  rw [← Functor.typesCompletionMap_comp, G.inverse_source]

/-- Completed inversion exchanges target with source. -/
private theorem completion_inverse_target
    (G : GroupoidInFunctors.{u + 1, u, w} (ArtinianLocalAlgCat Λ k)) :
    Functor.typesCompletionMap G.i ≫ Functor.typesCompletionMap G.t =
      Functor.typesCompletionMap G.s := by
  rw [← Functor.typesCompletionMap_comp, G.inverse_target]

/-- The transported completed composition is associative on generalized arrows. -/
private theorem completion_associativity
    (G : GroupoidInFunctors.{u + 1, u, w} (ArtinianLocalAlgCat Λ k)) :
    let source := Functor.typesCompletionMap G.s
    let target := Functor.typesCompletionMap G.t
    let compose := (Functor.typesCompletionPullbackIso G.s G.t).inv ≫
      Functor.typesCompletionMap G.c
    ∀ {W : CompleteLocalAlgCat Λ k ⥤ Type w}
      (later middle earlier : W ⟶ Functor.typesCompletion G.R)
      (h_later_middle : later ≫ source = middle ≫ target)
      (h_middle_earlier : middle ≫ source = earlier ≫ target)
      (h_composite_earlier : (pullback.lift later middle h_later_middle ≫ compose) ≫
        source = earlier ≫ target)
      (h_later_composite : later ≫ source =
        (pullback.lift middle earlier h_middle_earlier ≫ compose) ≫ target),
      pullback.lift (pullback.lift later middle h_later_middle ≫ compose) earlier
          h_composite_earlier ≫ compose =
        pullback.lift later (pullback.lift middle earlier h_middle_earlier ≫ compose)
          h_later_composite ≫ compose := by
  intro source target compose W later middle earlier h_lm h_me h_ce h_lc
  let f := pullback.snd G.s G.t ≫ G.s
  let P := pullback f G.t
  let a : P ⟶ G.R := pullback.fst f G.t ≫ pullback.fst G.s G.t
  let b : P ⟶ G.R := pullback.fst f G.t ≫ pullback.snd G.s G.t
  let d : P ⟶ G.R := pullback.snd f G.t
  have hab : a ≫ G.s = b ≫ G.t := by
    dsimp [a, b]
    rw [Category.assoc, pullback.condition, ← Category.assoc]
  have hbd : b ≫ G.s = d ≫ G.t := by
    simpa only [b, d, f, Category.assoc] using (pullback.condition (f := f) (g := G.t))
  have habd : (pullback.lift a b hab ≫ G.c) ≫ G.s = d ≫ G.t := by
    simpa only [Category.assoc, G.comp_source, pullback.lift_snd_assoc] using hbd
  have habd' : a ≫ G.s = (pullback.lift b d hbd ≫ G.c) ≫ G.t := by
    simpa only [Category.assoc, G.comp_target, pullback.lift_fst_assoc] using hab
  let p := pullback.lift (f := Functor.typesCompletionMap G.s)
    (g := Functor.typesCompletionMap G.t) later middle h_lm ≫
      (Functor.typesCompletionPullbackIso G.s G.t).inv
  have hp : p ≫ Functor.typesCompletionMap f = earlier ≫ Functor.typesCompletionMap G.t := by
    simpa only [p, f, Functor.typesCompletionMap_comp, Category.assoc,
      completion_pullback_inv_snd_assoc, pullback.lift_snd_assoc, source, target] using h_me
  let q : W ⟶ Functor.typesCompletion P :=
    pullback.lift p earlier hp ≫ (Functor.typesCompletionPullbackIso f G.t).inv
  have qfst : q ≫ Functor.typesCompletionMap (pullback.fst f G.t) = p := by
    simp only [q, Category.assoc, completion_pullback_inv_fst, pullback.lift_fst]
  have qd : q ≫ Functor.typesCompletionMap d = earlier := by
    simp only [q, d, Category.assoc, completion_pullback_inv_snd, pullback.lift_snd]
  have qa : q ≫ Functor.typesCompletionMap a = later := by
    simp only [a, Functor.typesCompletionMap_comp, ← Category.assoc, qfst]
    simp only [p, Category.assoc, completion_pullback_inv_fst, pullback.lift_fst]
  have qb : q ≫ Functor.typesCompletionMap b = middle := by
    simp only [b, Functor.typesCompletionMap_comp, ← Category.assoc, qfst]
    simp only [p, Category.assoc, completion_pullback_inv_snd, pullback.lift_snd]
  have hl := completion_comp_map G a b hab q later middle h_lm qa qb
  have hr := completion_comp_map G b d hbd q middle earlier h_me qb qd
  change pullback.lift _ _ h_ce ≫
      ((Functor.typesCompletionPullbackIso G.s G.t).inv ≫ Functor.typesCompletionMap G.c) =
    pullback.lift _ _ h_lc ≫
      ((Functor.typesCompletionPullbackIso G.s G.t).inv ≫ Functor.typesCompletionMap G.c)
  rw [completion_comp_map G _ d habd q _ earlier h_ce hl.symm qd,
    completion_comp_map G a _ habd' q later _ h_lc qa hr.symm,
    G.associativity a b d hab hbd habd habd']

/-- A completed arrow composed with the identity at its source is unchanged. -/
private theorem completion_right_identity
    (G : GroupoidInFunctors.{u + 1, u, w} (ArtinianLocalAlgCat Λ k)) :
    let source := Functor.typesCompletionMap G.s
    let target := Functor.typesCompletionMap G.t
    let identity := Functor.typesCompletionMap G.e
    let compose := (Functor.typesCompletionPullbackIso G.s G.t).inv ≫
      Functor.typesCompletionMap G.c
    ∀ {W : CompleteLocalAlgCat Λ k ⥤ Type w} (arrow : W ⟶ Functor.typesCompletion G.R)
      (h : arrow ≫ source = ((arrow ≫ source) ≫ identity) ≫ target),
      pullback.lift arrow ((arrow ≫ source) ≫ identity) h ≫ compose = arrow := by
  intro source target identity compose W arrow h
  have h₀ : (𝟙 G.R) ≫ G.s = (G.s ≫ G.e) ≫ G.t := by
    simp [Category.assoc, G.identity_target]
  have hp : pullback.lift arrow ((arrow ≫ source) ≫ identity) h ≫
      (Functor.typesCompletionPullbackIso G.s G.t).inv =
      arrow ≫ Functor.typesCompletionMap (pullback.lift (𝟙 G.R) (G.s ≫ G.e) h₀) := by
    apply completion_lift_eq
    · simp [Category.assoc, ← Functor.typesCompletionMap_comp,
        pullback.lift_fst, Functor.typesCompletionMap_id]
    · simp [Category.assoc, ← Functor.typesCompletionMap_comp,
        pullback.lift_snd, source, identity]
  change (pullback.lift arrow ((arrow ≫ source) ≫ identity) h ≫
    (Functor.typesCompletionPullbackIso G.s G.t).inv ≫ Functor.typesCompletionMap G.c) = _
  rw [← Category.assoc, hp, Category.assoc, ← Functor.typesCompletionMap_comp]
  have hG := G.right_identity (𝟙 G.R) (by simpa using h₀)
  simp only [Category.id_comp] at hG
  rw [hG]
  simp [Functor.typesCompletionMap_id]

/-- The identity at a completed arrow's target composed with that arrow is unchanged. -/
private theorem completion_left_identity
    (G : GroupoidInFunctors.{u + 1, u, w} (ArtinianLocalAlgCat Λ k)) :
    let source := Functor.typesCompletionMap G.s
    let target := Functor.typesCompletionMap G.t
    let identity := Functor.typesCompletionMap G.e
    let compose := (Functor.typesCompletionPullbackIso G.s G.t).inv ≫
      Functor.typesCompletionMap G.c
    ∀ {W : CompleteLocalAlgCat Λ k ⥤ Type w} (arrow : W ⟶ Functor.typesCompletion G.R)
      (h : ((arrow ≫ target) ≫ identity) ≫ source = arrow ≫ target),
      pullback.lift ((arrow ≫ target) ≫ identity) arrow h ≫ compose = arrow := by
  intro source target identity compose W arrow h
  have h₀ : (G.t ≫ G.e) ≫ G.s = (𝟙 G.R) ≫ G.t := by
    simp [Category.assoc, G.identity_source]
  have hp : pullback.lift ((arrow ≫ target) ≫ identity) arrow h ≫
      (Functor.typesCompletionPullbackIso G.s G.t).inv =
      arrow ≫ Functor.typesCompletionMap (pullback.lift (G.t ≫ G.e) (𝟙 G.R) h₀) := by
    apply completion_lift_eq
    · simp [Category.assoc, ← Functor.typesCompletionMap_comp,
        pullback.lift_fst, target, identity]
    · simp [Category.assoc, ← Functor.typesCompletionMap_comp,
        pullback.lift_snd, Functor.typesCompletionMap_id]
  change (pullback.lift ((arrow ≫ target) ≫ identity) arrow h ≫
    (Functor.typesCompletionPullbackIso G.s G.t).inv ≫ Functor.typesCompletionMap G.c) = _
  rw [← Category.assoc, hp, Category.assoc, ← Functor.typesCompletionMap_comp]
  have hG := G.left_identity (𝟙 G.R) (by simpa using h₀)
  simp only [Category.id_comp] at hG
  rw [hG]
  simp [Functor.typesCompletionMap_id]

/-- A completed arrow composed after its inverse gives the identity at its target. -/
private theorem completion_inverse_comp
    (G : GroupoidInFunctors.{u + 1, u, w} (ArtinianLocalAlgCat Λ k)) :
    let source := Functor.typesCompletionMap G.s
    let target := Functor.typesCompletionMap G.t
    let identity := Functor.typesCompletionMap G.e
    let inverse := Functor.typesCompletionMap G.i
    let compose := (Functor.typesCompletionPullbackIso G.s G.t).inv ≫
      Functor.typesCompletionMap G.c
    ∀ {W : CompleteLocalAlgCat Λ k ⥤ Type w} (arrow : W ⟶ Functor.typesCompletion G.R)
      (h : arrow ≫ source = (arrow ≫ inverse) ≫ target),
      pullback.lift arrow (arrow ≫ inverse) h ≫ compose = (arrow ≫ target) ≫ identity := by
  intro source target identity inverse compose W arrow h
  have h₀ : (𝟙 G.R) ≫ G.s = (G.i) ≫ G.t := by
    simp [Category.assoc, G.inverse_target]
  have hp : pullback.lift arrow (arrow ≫ inverse) h ≫
      (Functor.typesCompletionPullbackIso G.s G.t).inv =
      arrow ≫ Functor.typesCompletionMap (pullback.lift (𝟙 G.R) (G.i) h₀) := by
    apply completion_lift_eq
    · simp [Category.assoc, ← Functor.typesCompletionMap_comp,
        pullback.lift_fst, Functor.typesCompletionMap_id]
    · simp [Category.assoc, ← Functor.typesCompletionMap_comp,
        pullback.lift_snd, inverse]
  change (pullback.lift arrow (arrow ≫ inverse) h ≫
    (Functor.typesCompletionPullbackIso G.s G.t).inv ≫ Functor.typesCompletionMap G.c) = _
  rw [← Category.assoc, hp, Category.assoc, ← Functor.typesCompletionMap_comp]
  have hG := G.inverse_comp (𝟙 G.R) (by simpa using h₀)
  simp only [Category.id_comp] at hG
  rw [hG]
  simp [Functor.typesCompletionMap_comp, Category.assoc, target, identity]

/-- The inverse of a completed arrow composed after it gives the identity at its source. -/
private theorem completion_comp_inverse
    (G : GroupoidInFunctors.{u + 1, u, w} (ArtinianLocalAlgCat Λ k)) :
    let source := Functor.typesCompletionMap G.s
    let target := Functor.typesCompletionMap G.t
    let identity := Functor.typesCompletionMap G.e
    let inverse := Functor.typesCompletionMap G.i
    let compose := (Functor.typesCompletionPullbackIso G.s G.t).inv ≫
      Functor.typesCompletionMap G.c
    ∀ {W : CompleteLocalAlgCat Λ k ⥤ Type w} (arrow : W ⟶ Functor.typesCompletion G.R)
      (h : (arrow ≫ inverse) ≫ source = arrow ≫ target),
      pullback.lift (arrow ≫ inverse) arrow h ≫ compose = (arrow ≫ source) ≫ identity := by
  intro source target identity inverse compose W arrow h
  have h₀ : (G.i) ≫ G.s = (𝟙 G.R) ≫ G.t := by
    simp [Category.assoc, G.inverse_source]
  have hp : pullback.lift (arrow ≫ inverse) arrow h ≫
      (Functor.typesCompletionPullbackIso G.s G.t).inv =
      arrow ≫ Functor.typesCompletionMap (pullback.lift (G.i) (𝟙 G.R) h₀) := by
    apply completion_lift_eq
    · simp [Category.assoc, ← Functor.typesCompletionMap_comp,
        pullback.lift_fst, inverse]
    · simp [Category.assoc, ← Functor.typesCompletionMap_comp,
        pullback.lift_snd, Functor.typesCompletionMap_id]
  change (pullback.lift (arrow ≫ inverse) arrow h ≫
    (Functor.typesCompletionPullbackIso G.s G.t).inv ≫ Functor.typesCompletionMap G.c) = _
  rw [← Category.assoc, hp, Category.assoc, ← Functor.typesCompletionMap_comp]
  have hG := G.comp_inverse (𝟙 G.R) (by simpa using h₀)
  simp only [Category.id_comp] at hG
  rw [hG]
  simp [Functor.typesCompletionMap_comp, Category.assoc, source, identity]

/-- The completion of a groupoid in functors on `ArtinianLocalAlgCat Λ k`, obtained by
completing the object and arrow functors and the structure maps, and transporting
composition along `Functor.typesCompletionPullbackIso`. -/
def completion (G : GroupoidInFunctors.{u + 1, u, w} (ArtinianLocalAlgCat Λ k)) :
    GroupoidInFunctors.{u + 1, u, w} (CompleteLocalAlgCat Λ k) where
  U := Functor.typesCompletion G.U
  R := Functor.typesCompletion G.R
  s := Functor.typesCompletionMap G.s
  t := Functor.typesCompletionMap G.t
  c := (Functor.typesCompletionPullbackIso G.s G.t).inv ≫ Functor.typesCompletionMap G.c
  e := Functor.typesCompletionMap G.e
  i := Functor.typesCompletionMap G.i
  comp_source := private completion_comp_source G
  comp_target := private completion_comp_target G
  identity_source := private completion_identity_source G
  identity_target := private completion_identity_target G
  inverse_source := private completion_inverse_source G
  inverse_target := private completion_inverse_target G
  associativity := private completion_associativity G
  right_identity := private completion_right_identity G
  left_identity := private completion_left_identity G
  inverse_comp := private completion_inverse_comp G
  comp_inverse := private completion_comp_inverse G

/-- Completion of a groupoid in functors completes the object functor. -/
theorem completion_U (G : GroupoidInFunctors.{u + 1, u, w} (ArtinianLocalAlgCat Λ k)) :
    (completion G).U = Functor.typesCompletion G.U := rfl

/-- Completion of a groupoid in functors completes the arrow functor. -/
theorem completion_R (G : GroupoidInFunctors.{u + 1, u, w} (ArtinianLocalAlgCat Λ k)) :
    (completion G).R = Functor.typesCompletion G.R := rfl

/-- Completion of a groupoid in functors completes the source map. -/
theorem completion_s (G : GroupoidInFunctors.{u + 1, u, w} (ArtinianLocalAlgCat Λ k)) :
    (completion G).s = Functor.typesCompletionMap G.s := rfl

/-- Completion of a groupoid in functors completes the target map. -/
theorem completion_t (G : GroupoidInFunctors.{u + 1, u, w} (ArtinianLocalAlgCat Λ k)) :
    (completion G).t = Functor.typesCompletionMap G.t := rfl

/-- Completion of composition is the completed composition, transported by the inverse of
`Functor.typesCompletionPullbackIso`. -/
theorem completion_c (G : GroupoidInFunctors.{u + 1, u, w} (ArtinianLocalAlgCat Λ k)) :
    (completion G).c =
      (Functor.typesCompletionPullbackIso G.s G.t).inv ≫ Functor.typesCompletionMap G.c := rfl

/-- Completion of a groupoid in functors completes the identity-arrow map. -/
theorem completion_e (G : GroupoidInFunctors.{u + 1, u, w} (ArtinianLocalAlgCat Λ k)) :
    (completion G).e = Functor.typesCompletionMap G.e := rfl

/-- Completion of a groupoid in functors completes the inverse-arrow map. -/
theorem completion_i (G : GroupoidInFunctors.{u + 1, u, w} (ArtinianLocalAlgCat Λ k)) :
    (completion G).i = Functor.typesCompletionMap G.i := rfl

/-- The completed groupoid in functors is the source quintuple `(U, R, s, t, c)` together
with the identity and inverse maps, with object and arrow functors completed by
`Functor.typesCompletion` and structure maps completed by `Functor.typesCompletionMap`,
and with composition transported by the inverse of `Functor.typesCompletionPullbackIso`. -/
theorem completion_spec (G : GroupoidInFunctors.{u + 1, u, w} (ArtinianLocalAlgCat Λ k)) :
    (completion G).U = Functor.typesCompletion G.U ∧
      (completion G).R = Functor.typesCompletion G.R ∧
      (completion G).s = Functor.typesCompletionMap G.s ∧
      (completion G).t = Functor.typesCompletionMap G.t ∧
      (completion G).c =
        (Functor.typesCompletionPullbackIso G.s G.t).inv ≫
          Functor.typesCompletionMap G.c ∧
      (completion G).e = Functor.typesCompletionMap G.e ∧
      (completion G).i = Functor.typesCompletionMap G.i := by
  exact ⟨completion_U G, completion_R G, completion_s G, completion_t G,
    completion_c G, completion_e G, completion_i G⟩

end CategoryTheory.GroupoidInFunctors
