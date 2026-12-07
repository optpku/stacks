module

public import ReasLib.AlgebraicGeometry.GroupoidScheme
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Pullback

/-!
# Restriction of a groupoid scheme

This module constructs the restriction of a groupoid scheme along a morphism to its object
scheme, together with its canonical morphism to the original groupoid scheme.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- The canonical map from the arrows of a restricted groupoid to the original arrows. -/
def pullbackArrow {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.U) : (G.toPreRelation.pullback g).left ⟶ G.R :=
  Limits.pullback.fst G.toPreRelation.hom (prod.map g g)

/-- The arrow projection from a restriction commutes with source maps. -/
theorem pullbackArrow_s {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.U) :
    pullbackArrow G g ≫ G.s = (G.toPreRelation.pullback g).s ≫ g := by
  change Limits.pullback.fst (prod.lift G.t G.s) (prod.map g g) ≫ G.s =
    (Limits.pullback.snd (prod.lift G.t G.s) (prod.map g g) ≫ prod.snd) ≫ g
  simpa only [Category.assoc, prod.map_snd, prod.lift_snd] using
    congrArg (fun f ↦ f ≫ prod.snd)
      (Limits.pullback.condition (f := prod.lift G.t G.s) (g := prod.map g g))

/-- The arrow projection from a restriction commutes with target maps. -/
theorem pullbackArrow_t {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.U) :
    pullbackArrow G g ≫ G.t = (G.toPreRelation.pullback g).t ≫ g := by
  change Limits.pullback.fst (prod.lift G.t G.s) (prod.map g g) ≫ G.t =
    (Limits.pullback.snd (prod.lift G.t G.s) (prod.map g g) ≫ prod.fst) ≫ g
  simpa only [Category.assoc, prod.map_fst, prod.lift_fst] using
    congrArg (fun f ↦ f ≫ prod.fst)
      (Limits.pullback.condition (f := prod.lift G.t G.s) (g := prod.map g g))

/-- The original identity arrow and the diagonal of `U'` define a point of the restricted
arrow pullback. -/
theorem pullbackIdentity_condition {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) :
    (g ≫ G.e) ≫ G.toPreRelation.hom = diag U' ≫ prod.map g g := by
  change (g ≫ G.e) ≫ prod.lift G.t G.s = diag U' ≫ prod.map g g
  apply prod.hom_ext
  · simp only [Category.assoc, prod.lift_fst, prod.map_fst, diag,
      prod.lift_fst_assoc, Category.comp_id]
    simp [G.identity_target]
  · simp only [Category.assoc, prod.lift_snd, prod.map_snd, diag,
      prod.lift_snd_assoc, Category.comp_id]
    simp [G.identity_source]

/-- The identity-arrow map of the restricted groupoid. -/
def pullbackIdentity {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.U) : U' ⟶ (G.toPreRelation.pullback g).left :=
  Limits.pullback.lift (g ≫ G.e) (diag U') (pullbackIdentity_condition G g)

/-- The restricted identity arrow has each endpoint equal to its object. -/
theorem pullbackIdentity_spec {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) :
    pullbackIdentity G g ≫ (G.toPreRelation.pullback g).s = 𝟙 U' ∧
      pullbackIdentity G g ≫ (G.toPreRelation.pullback g).t = 𝟙 U' := by
  constructor
  · change Limits.pullback.lift (g ≫ G.e) (diag U') _ ≫
      (Limits.pullback.snd (prod.lift G.t G.s) (prod.map g g) ≫ prod.snd) = 𝟙 U'
    rw [Limits.pullback.lift_snd_assoc]
    simpa only [diag, prod.lift_snd, Category.comp_id]
  · change Limits.pullback.lift (g ≫ G.e) (diag U') _ ≫
      (Limits.pullback.snd (prod.lift G.t G.s) (prod.map g g) ≫ prod.fst) = 𝟙 U'
    rw [Limits.pullback.lift_snd_assoc]
    simpa only [diag, prod.lift_fst, Category.comp_id]

/-- Applying the original inverse and exchanging the two endpoints defines an arrow of the
restricted groupoid. -/
theorem pullbackInverse_condition {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) :
    (pullbackArrow G g ≫ G.i) ≫ G.toPreRelation.hom =
      prod.lift (G.toPreRelation.pullback g).s (G.toPreRelation.pullback g).t ≫
        prod.map g g := by
  change (pullbackArrow G g ≫ G.i) ≫ prod.lift G.t G.s =
    prod.lift
        (Limits.pullback.snd (prod.lift G.t G.s) (prod.map g g) ≫ prod.snd)
        (Limits.pullback.snd (prod.lift G.t G.s) (prod.map g g) ≫ prod.fst) ≫
      prod.map g g
  apply prod.hom_ext
  · calc
      ((pullbackArrow G g ≫ G.i) ≫ prod.lift G.t G.s) ≫ prod.fst =
          (pullbackArrow G g ≫ G.i) ≫ G.t := by
        simp only [Category.assoc, prod.lift_fst]
      _ = pullbackArrow G g ≫ G.s := by
        rw [Category.assoc, G.inverse_target]
      _ = (G.toPreRelation.pullback g).s ≫ g := pullbackArrow_s G g
      _ = (prod.lift
          (Limits.pullback.snd (prod.lift G.t G.s) (prod.map g g) ≫ prod.snd)
          (Limits.pullback.snd (prod.lift G.t G.s) (prod.map g g) ≫ prod.fst) ≫
            prod.map g g) ≫ prod.fst := by
        change (Limits.pullback.snd (prod.lift G.t G.s) (prod.map g g) ≫ prod.snd) ≫ g = _
        simp only [Category.assoc, prod.map_fst, prod.lift_fst_assoc, prod.lift_fst]
  · calc
      ((pullbackArrow G g ≫ G.i) ≫ prod.lift G.t G.s) ≫ prod.snd =
          (pullbackArrow G g ≫ G.i) ≫ G.s := by
        simp only [Category.assoc, prod.lift_snd]
      _ = pullbackArrow G g ≫ G.t := by
        rw [Category.assoc, G.inverse_source]
      _ = (G.toPreRelation.pullback g).t ≫ g := pullbackArrow_t G g
      _ = (prod.lift
          (Limits.pullback.snd (prod.lift G.t G.s) (prod.map g g) ≫ prod.snd)
          (Limits.pullback.snd (prod.lift G.t G.s) (prod.map g g) ≫ prod.fst) ≫
            prod.map g g) ≫ prod.snd := by
        change (Limits.pullback.snd (prod.lift G.t G.s) (prod.map g g) ≫ prod.fst) ≫ g = _
        simp only [Category.assoc, prod.map_snd, prod.lift_snd_assoc, prod.lift_snd]

/-- The inverse-arrow map of the restricted groupoid. -/
def pullbackInverse {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.U) :
    (G.toPreRelation.pullback g).left ⟶ (G.toPreRelation.pullback g).left :=
  Limits.pullback.lift (pullbackArrow G g ≫ G.i)
    (prod.lift (G.toPreRelation.pullback g).s (G.toPreRelation.pullback g).t)
    (pullbackInverse_condition G g)

/-- Restricted inversion exchanges source and target. -/
theorem pullbackInverse_spec {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) :
    pullbackInverse G g ≫ (G.toPreRelation.pullback g).s =
        (G.toPreRelation.pullback g).t ∧
      pullbackInverse G g ≫ (G.toPreRelation.pullback g).t =
        (G.toPreRelation.pullback g).s := by
  constructor
  · change Limits.pullback.lift _ _ _ ≫
      (Limits.pullback.snd (prod.lift G.t G.s) (prod.map g g) ≫ prod.snd) = _
    rw [Limits.pullback.lift_snd_assoc]
    simp [prod.lift_snd]
  · change Limits.pullback.lift _ _ _ ≫
      (Limits.pullback.snd (prod.lift G.t G.s) (prod.map g g) ≫ prod.fst) = _
    rw [Limits.pullback.lift_snd_assoc]
    simp [prod.lift_fst]

/-- The images in `G` of two composable restricted arrows remain composable. -/
theorem pullbackCompositionToArrows_condition {S : Scheme.{u}}
    (G : GroupoidScheme S) {U' : Over S} (g : U' ⟶ G.U) :
    (Limits.pullback.fst (G.toPreRelation.pullback g).s
          (G.toPreRelation.pullback g).t ≫ pullbackArrow G g) ≫ G.s =
      (Limits.pullback.snd (G.toPreRelation.pullback g).s
          (G.toPreRelation.pullback g).t ≫ pullbackArrow G g) ≫ G.t := by
  simp only [Category.assoc, pullbackArrow_s, pullbackArrow_t]
  simpa only [Category.assoc] using
    congrArg (fun k ↦ k ≫ g)
      (Limits.pullback.condition (f := (G.toPreRelation.pullback g).s)
        (g := (G.toPreRelation.pullback g).t))

/-- Compose a pair of restricted arrows in the original groupoid. -/
def pullbackCompositionToArrows {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) :
    Limits.pullback (G.toPreRelation.pullback g).s
        (G.toPreRelation.pullback g).t ⟶ G.R :=
  Limits.pullback.lift
      (Limits.pullback.fst (G.toPreRelation.pullback g).s
        (G.toPreRelation.pullback g).t ≫ pullbackArrow G g)
      (Limits.pullback.snd (G.toPreRelation.pullback g).s
        (G.toPreRelation.pullback g).t ≫ pullbackArrow G g)
      (pullbackCompositionToArrows_condition G g) ≫ G.c

/-- The original composite and its two endpoints define a point of the restricted arrow
pullback. -/
theorem pullbackComposition_condition {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) :
    pullbackCompositionToArrows G g ≫ G.toPreRelation.hom =
      prod.lift
          (Limits.pullback.fst (G.toPreRelation.pullback g).s
            (G.toPreRelation.pullback g).t ≫ (G.toPreRelation.pullback g).t)
          (Limits.pullback.snd (G.toPreRelation.pullback g).s
            (G.toPreRelation.pullback g).t ≫ (G.toPreRelation.pullback g).s) ≫
        prod.map g g := by
  change pullbackCompositionToArrows G g ≫ prod.lift G.t G.s =
    prod.lift
        (Limits.pullback.fst (G.toPreRelation.pullback g).s
          (G.toPreRelation.pullback g).t ≫ (G.toPreRelation.pullback g).t)
        (Limits.pullback.snd (G.toPreRelation.pullback g).s
          (G.toPreRelation.pullback g).t ≫ (G.toPreRelation.pullback g).s) ≫
      prod.map g g
  apply prod.hom_ext
  · simp only [Category.assoc, prod.lift_fst, prod.map_fst, prod.lift_fst_assoc]
    calc
      _ = (Limits.pullback.fst (G.toPreRelation.pullback g).s
          (G.toPreRelation.pullback g).t ≫ pullbackArrow G g) ≫ G.t := by
        simp [pullbackCompositionToArrows, Category.assoc, G.comp_target,
          Limits.pullback.lift_fst_assoc]
      _ = _ := by simp [Category.assoc, pullbackArrow_t]
  · simp only [Category.assoc, prod.lift_snd, prod.map_snd, prod.lift_snd_assoc]
    calc
      _ = (Limits.pullback.snd (G.toPreRelation.pullback g).s
          (G.toPreRelation.pullback g).t ≫ pullbackArrow G g) ≫ G.s := by
        simp [pullbackCompositionToArrows, Category.assoc, G.comp_source,
          Limits.pullback.lift_snd_assoc]
      _ = _ := by simp [Category.assoc, pullbackArrow_s]

/-- The canonical composition law on the restricted arrow scheme. -/
def pullbackComposition {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) :
    Limits.pullback (G.toPreRelation.pullback g).s
        (G.toPreRelation.pullback g).t ⟶ (G.toPreRelation.pullback g).left :=
  Limits.pullback.lift (pullbackCompositionToArrows G g)
    (prod.lift
      (Limits.pullback.fst (G.toPreRelation.pullback g).s
        (G.toPreRelation.pullback g).t ≫ (G.toPreRelation.pullback g).t)
      (Limits.pullback.snd (G.toPreRelation.pullback g).s
        (G.toPreRelation.pullback g).t ≫ (G.toPreRelation.pullback g).s))
    (pullbackComposition_condition G g)

/-- Restricted composition has the source of its second arrow and target of its first arrow. -/
theorem pullbackComposition_spec {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) :
    pullbackComposition G g ≫ (G.toPreRelation.pullback g).s =
        Limits.pullback.snd (G.toPreRelation.pullback g).s
          (G.toPreRelation.pullback g).t ≫ (G.toPreRelation.pullback g).s ∧
      pullbackComposition G g ≫ (G.toPreRelation.pullback g).t =
        Limits.pullback.fst (G.toPreRelation.pullback g).s
          (G.toPreRelation.pullback g).t ≫ (G.toPreRelation.pullback g).t := by
  constructor
  · change Limits.pullback.lift _ _ _ ≫
      (Limits.pullback.snd (prod.lift G.t G.s) (prod.map g g) ≫ prod.snd) = _
    simp [pullbackComposition, Category.assoc, Limits.pullback.lift_snd_assoc,
      prod.lift_snd]
  · change Limits.pullback.lift _ _ _ ≫
      (Limits.pullback.snd (prod.lift G.t G.s) (prod.map g g) ≫ prod.fst) = _
    simp [pullbackComposition, Category.assoc, Limits.pullback.lift_snd_assoc,
      prod.lift_fst]

/-- Restricted arrows are determined by their original arrow and their two endpoints. -/
theorem pullbackArrow_hom_ext {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) {T : Over S}
    {a b : T ⟶ (G.toPreRelation.pullback g).left}
    (hR : a ≫ pullbackArrow G g = b ≫ pullbackArrow G g)
    (hs : a ≫ (G.toPreRelation.pullback g).s = b ≫ (G.toPreRelation.pullback g).s)
    (ht : a ≫ (G.toPreRelation.pullback g).t = b ≫ (G.toPreRelation.pullback g).t) :
    a = b := by
  apply Limits.pullback.hom_ext hR
  apply prod.hom_ext
  · exact ht
  · exact hs

/-- The original arrow underlying a restricted identity is the original identity. -/
theorem pullbackIdentity_arrow {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) :
    pullbackIdentity G g ≫ pullbackArrow G g = g ≫ G.e := by
  exact Limits.pullback.lift_fst _ _ _

/-- Restricted inversion projects to inversion in the original groupoid. -/
theorem pullbackInverse_arrow {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) :
    pullbackInverse G g ≫ pullbackArrow G g = pullbackArrow G g ≫ G.i := by
  exact Limits.pullback.lift_fst _ _ _

/-- Restricted composition projects to the explicitly constructed original composite. -/
theorem pullbackComposition_arrow {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) :
    pullbackComposition G g ≫ pullbackArrow G g = pullbackCompositionToArrows G g := by
  exact Limits.pullback.lift_fst _ _ _

/-- On points, restricted composition projects to composition of the original arrows. -/
theorem pullbackComposition_lift_arrow {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) {T : Over S}
    (a b : T ⟶ (G.toPreRelation.pullback g).left)
    (h : a ≫ (G.toPreRelation.pullback g).s = b ≫ (G.toPreRelation.pullback g).t)
    (h' : (a ≫ pullbackArrow G g) ≫ G.s = (b ≫ pullbackArrow G g) ≫ G.t) :
    (Limits.pullback.lift a b h ≫ pullbackComposition G g) ≫ pullbackArrow G g =
      Limits.pullback.lift (a ≫ pullbackArrow G g) (b ≫ pullbackArrow G g) h' ≫ G.c := by
  rw [Category.assoc, pullbackComposition_arrow]
  unfold pullbackCompositionToArrows
  rw [← Category.assoc]
  congr 1
  apply Limits.pullback.hom_ext <;>
    simp [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_snd,
      Limits.pullback.lift_fst_assoc, Limits.pullback.lift_snd_assoc]

/-- Restriction of a groupoid scheme along a morphism to its object scheme. -/
def pullback {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.U) : GroupoidScheme S where
  U := U'
  R := (G.toPreRelation.pullback g).left
  s := (G.toPreRelation.pullback g).s
  t := (G.toPreRelation.pullback g).t
  c := pullbackComposition G g
  e := pullbackIdentity G g
  i := pullbackInverse G g
  comp_source := (pullbackComposition_spec G g).1
  comp_target := (pullbackComposition_spec G g).2
  identity_source := (pullbackIdentity_spec G g).1
  identity_target := (pullbackIdentity_spec G g).2
  inverse_source := (pullbackInverse_spec G g).1
  inverse_target := (pullbackInverse_spec G g).2
  associativity := by
    intro T a b d h_ab h_bd h_ab_d h_a_bd
    have compatible {x y : T ⟶ (G.toPreRelation.pullback g).left}
        (h : x ≫ (G.toPreRelation.pullback g).s = y ≫ (G.toPreRelation.pullback g).t) :
        (x ≫ pullbackArrow G g) ≫ G.s = (y ≫ pullbackArrow G g) ≫ G.t := by
      simpa only [Category.assoc, pullbackArrow_s, pullbackArrow_t] using
        congrArg (fun f ↦ f ≫ g) h
    have hab := compatible h_ab
    have hbd := compatible h_bd
    have hab_eq := pullbackComposition_lift_arrow G g a b h_ab hab
    have hbd_eq := pullbackComposition_lift_arrow G g b d h_bd hbd
    apply pullbackArrow_hom_ext G g
    · have hL := compatible h_ab_d
      have hR := compatible h_a_bd
      rw [pullbackComposition_lift_arrow G g _ _ h_ab_d hL,
        pullbackComposition_lift_arrow G g _ _ h_a_bd hR]
      have hL' : (Limits.pullback.lift (a ≫ pullbackArrow G g) (b ≫ pullbackArrow G g) hab ≫
          G.c) ≫ G.s = (d ≫ pullbackArrow G g) ≫ G.t := by
        rw [← hab_eq]
        exact hL
      have hR' : (a ≫ pullbackArrow G g) ≫ G.s =
          (Limits.pullback.lift (b ≫ pullbackArrow G g) (d ≫ pullbackArrow G g) hbd ≫
            G.c) ≫ G.t := by
        rw [← hbd_eq]
        exact hR
      simpa only [hab_eq, hbd_eq] using
        G.associativity (a ≫ pullbackArrow G g) (b ≫ pullbackArrow G g)
          (d ≫ pullbackArrow G g) hab hbd hL' hR'
    · simp [Category.assoc, (pullbackComposition_spec G g).1,
        Limits.pullback.lift_snd_assoc]
    · simp [Category.assoc, (pullbackComposition_spec G g).2,
        Limits.pullback.lift_fst_assoc]
  right_identity := by
    intro T a h
    apply pullbackArrow_hom_ext G g
    · have h' : (a ≫ pullbackArrow G g) ≫ G.s =
          (((a ≫ (G.toPreRelation.pullback g).s) ≫ pullbackIdentity G g) ≫
            pullbackArrow G g) ≫ G.t := by
        simp [Category.assoc, pullbackIdentity_arrow, G.identity_target, pullbackArrow_s]
      rw [pullbackComposition_lift_arrow G g _ _ h h']
      simpa only [Category.assoc, pullbackIdentity_arrow, pullbackArrow_s] using
        G.right_identity (a ≫ pullbackArrow G g)
          (by simp [Category.assoc, G.identity_target])
    · simp [Category.assoc, (pullbackComposition_spec G g).1,
        (pullbackIdentity_spec G g).1, Limits.pullback.lift_snd_assoc]
    · simp [Category.assoc, (pullbackComposition_spec G g).2,
        Limits.pullback.lift_fst_assoc]
  left_identity := by
    intro T a h
    apply pullbackArrow_hom_ext G g
    · have h' : ((((a ≫ (G.toPreRelation.pullback g).t) ≫ pullbackIdentity G g) ≫
            pullbackArrow G g)) ≫ G.s = (a ≫ pullbackArrow G g) ≫ G.t := by
        simp [Category.assoc, pullbackIdentity_arrow, G.identity_source, pullbackArrow_t]
      rw [pullbackComposition_lift_arrow G g _ _ h h']
      simpa only [Category.assoc, pullbackIdentity_arrow, pullbackArrow_t] using
        G.left_identity (a ≫ pullbackArrow G g)
          (by simp [Category.assoc, G.identity_source])
    · simp [Category.assoc, (pullbackComposition_spec G g).1,
        Limits.pullback.lift_snd_assoc]
    · simp [Category.assoc, (pullbackComposition_spec G g).2,
        (pullbackIdentity_spec G g).2, Limits.pullback.lift_fst_assoc]
  inverse_comp := by
    intro T a h
    apply pullbackArrow_hom_ext G g
    · have h' : (a ≫ pullbackArrow G g) ≫ G.s =
          ((a ≫ pullbackInverse G g) ≫ pullbackArrow G g) ≫ G.t := by
        simp [Category.assoc, pullbackInverse_arrow, G.inverse_target]
      rw [pullbackComposition_lift_arrow G g _ _ h h']
      simpa only [Category.assoc, pullbackInverse_arrow, pullbackIdentity_arrow,
        pullbackArrow_t] using G.inverse_comp (a ≫ pullbackArrow G g)
          (by simp [Category.assoc, G.inverse_target])
    · simp only [Category.assoc, (pullbackComposition_spec G g).1,
        (pullbackInverse_spec G g).1, (pullbackIdentity_spec G g).1,
        Limits.pullback.lift_snd_assoc, Category.comp_id]
    · simp only [Category.assoc, (pullbackComposition_spec G g).2,
        (pullbackIdentity_spec G g).2, Limits.pullback.lift_fst_assoc, Category.comp_id]
  comp_inverse := by
    intro T a h
    apply pullbackArrow_hom_ext G g
    · have h' : ((a ≫ pullbackInverse G g) ≫ pullbackArrow G g) ≫ G.s =
          (a ≫ pullbackArrow G g) ≫ G.t := by
        simp [Category.assoc, pullbackInverse_arrow, G.inverse_source]
      rw [pullbackComposition_lift_arrow G g _ _ h h']
      simpa only [Category.assoc, pullbackInverse_arrow, pullbackIdentity_arrow,
        pullbackArrow_s] using G.comp_inverse (a ≫ pullbackArrow G g)
          (by simp [Category.assoc, G.inverse_source])
    · simp only [Category.assoc, (pullbackComposition_spec G g).1,
        (pullbackIdentity_spec G g).1, Limits.pullback.lift_snd_assoc, Category.comp_id]
    · simp only [Category.assoc, (pullbackComposition_spec G g).2,
        (pullbackInverse_spec G g).2, (pullbackIdentity_spec G g).2,
        Limits.pullback.lift_fst_assoc, Category.comp_id]

/-- The object scheme of the restriction is `U'`. -/
theorem pullback_U {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.U) : (pullback G g).U = U' := rfl

/-- The arrow scheme of the restriction is the pullback of the underlying pre-relation. -/
theorem pullback_R {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.U) :
    (pullback G g).R = (G.toPreRelation.pullback g).left := rfl

/-- Forgetting a restricted groupoid scheme to its underlying pre-relation agrees with
pulling back the underlying pre-relation. -/
theorem pullback_toPreRelation {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.U) :
    (G.pullback g).toPreRelation = G.toPreRelation.pullback g := by
  change Scheme.PreRelation.ofHom
      (Limits.prod.lift (G.toPreRelation.pullback g).t (G.toPreRelation.pullback g).s) =
    Scheme.PreRelation.ofHom (G.toPreRelation.pullback g).hom
  rw [Scheme.PreRelation.hom_eq_prod_lift]

/-- The composition of the restriction is the canonical pullback composition. -/
theorem pullback_c {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.U) : (pullback G g).c = pullbackComposition G g := rfl

/-- The canonical morphism from the restricted groupoid scheme to the original groupoid. -/
def pullbackHom {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.U) : Hom (pullback G g) G where
  obj := g
  arrow := pullbackArrow G g
  map_s := (pullbackArrow_s G g).symm
  map_t := (pullbackArrow_t G g).symm
  map_c := by
    change pullbackComposition G g ≫ pullbackArrow G g = pullbackCompositionToArrows G g
    exact pullbackComposition_arrow G g

/-- The canonical restriction morphism uses `g` on objects and the pullback projection on
arrows. -/
theorem pullbackHom_spec {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.U) :
    (pullbackHom G g).obj = g ∧ (pullbackHom G g).arrow = pullbackArrow G g := by
  exact ⟨rfl, rfl⟩

end AlgebraicGeometry.GroupoidScheme
