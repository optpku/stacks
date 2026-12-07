module

public import ReasLib.CategoryTheory.Sites.SheafGroupoid.Quotient
public import ReasLib.CategoryTheory.Fibered.Pushforward.InGroupoids
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Existence
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Stackification
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Basic
public import Mathlib.CategoryTheory.Localization.Construction
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Quotient stacks and inverse image

The unit of continuous sheaf inverse image sends a section over `T` to a
section over `u(T)`. Restriction along `T' ⟶ u(T)` defines a functor from
the prelocalized pushforward to the inverse-image section prestack. Localization
and stackification give the comparison of quotient stacks.
-/

@[expose] public section

noncomputable section

universe uC vC uD vD a w uS vS

namespace CategoryTheory.SheafGroupoid

open Limits Opposite Pseudofunctor.CoGrothendieck

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable (u : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable [u.IsContinuous J K] [HasWeakSheafify K (Type a)]
variable [∀ P : Cᵒᵖ ⥤ Type a, u.op.HasLeftKanExtension P]
variable [PreservesFiniteLimits (u.sheafPullback (Type a) J K)]
variable [HasPullbacks (Sheaf J (Type a))] [HasPullbacks (Sheaf K (Type a))]
variable {B : Sheaf J (Type a)}

/-- The inverse-image internal groupoid along a continuous left-exact sheaf
pullback. Its operations are the transported internal operations. -/
abbrev inverseImage (G : SheafGroupoid J B) :
    SheafGroupoid K ((u.sheafPullback (Type a) J K).obj B) :=
  G.map (u.sheafPullback (Type a) J K)

/-- A section transported by the sheaf-adjunction unit and then restricted
along a morphism into the image of its original domain. -/
def inverseImageSection (F : Sheaf J (Type a)) {T : C} {T' : D}
    (φ : T' ⟶ u.obj T) (x : F.obj.obj (op T)) :
    ((u.sheafPullback (Type a) J K).obj F).obj.obj (op T') :=
  ((u.sheafPullback (Type a) J K).obj F).obj.map φ.op
    ((u.sheafPushforwardContinuousObjObjIso (Type a)
      ((u.sheafPullback (Type a) J K).obj F) T).hom
      (((u.sheafAdjunctionContinuous (Type a) J K).unit.app F).hom.app (op T) x))

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section LocalSections

omit [PreservesFiniteLimits (u.sheafPullback (Type a) J K)]
  [HasPullbacks (Sheaf J (Type a))] [HasPullbacks (Sheaf K (Type a))]

/-- Restricting a transported section just precomposes its representing map. -/
@[simp]
theorem inverseImageSection_restrict (F : Sheaf J (Type a)) {T : C} {V W : D}
    (φ : V ⟶ u.obj T) (f : W ⟶ V) (x : F.obj.obj (op T)) :
    ((u.sheafPullback (Type a) J K).obj F).obj.map f.op
        (inverseImageSection u J K F φ x) =
      inverseImageSection u J K F (f ≫ φ) x := by
  simp [inverseImageSection, Functor.map_comp]

/-- A change of source representative leaves the transported section unchanged. -/
@[simp]
theorem inverseImageSection_map (F : Sheaf J (Type a)) {T₁ T₂ : C} {V : D}
    (φ : V ⟶ u.obj T₁) (f : T₁ ⟶ T₂) (x : F.obj.obj (op T₂)) :
    inverseImageSection u J K F φ (F.obj.map f.op x) =
      inverseImageSection u J K F (φ ≫ u.map f) x := by
  have h := NatTrans.naturality_apply
    (((u.sheafAdjunctionContinuous (Type a) J K).unit.app F).hom) f.op x
  change (((u.sheafAdjunctionContinuous (Type a) J K).unit.app F).hom.app (op T₁))
      (F.obj.map f.op x) =
    ((u.sheafPullback (Type a) J K).obj F).obj.map (u.map f).op
      ((((u.sheafAdjunctionContinuous (Type a) J K).unit.app F).hom.app (op T₂)) x) at h
  change ((u.sheafPullback (Type a) J K).obj F).obj.map φ.op
      ((((u.sheafAdjunctionContinuous (Type a) J K).unit.app F).hom.app (op T₁))
        (F.obj.map f.op x)) =
    ((u.sheafPullback (Type a) J K).obj F).obj.map (φ ≫ u.map f).op
      ((((u.sheafAdjunctionContinuous (Type a) J K).unit.app F).hom.app (op T₂)) x)
  rw [h]
  simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]

/-- Transport of sections is natural in the sheaf. -/
@[simp]
theorem inverseImageSection_naturality {F H : Sheaf J (Type a)} (α : F ⟶ H)
    {T : C} {V : D} (φ : V ⟶ u.obj T) (x : F.obj.obj (op T)) :
    ((u.sheafPullback (Type a) J K).map α).hom.app (op V)
        (inverseImageSection u J K F φ x) =
      inverseImageSection u J K H φ (α.hom.app (op T) x) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg ((sheafToPresheaf J (Type a)).map)
      ((u.sheafAdjunctionContinuous (Type a) J K).unit.naturality α)) (op T)) x
  symm at h
  change ((u.sheafPullback (Type a) J K).map α).hom.app (op (u.obj T))
      ((((u.sheafAdjunctionContinuous (Type a) J K).unit.app F).hom.app (op T)) x) =
    (((u.sheafAdjunctionContinuous (Type a) J K).unit.app H).hom.app (op T))
      (α.hom.app (op T) x) at h
  change ((u.sheafPullback (Type a) J K).map α).hom.app (op V)
      (((u.sheafPullback (Type a) J K).obj F).obj.map φ.op
        ((((u.sheafAdjunctionContinuous (Type a) J K).unit.app F).hom.app (op T)) x)) =
    ((u.sheafPullback (Type a) J K).obj H).obj.map φ.op
      ((((u.sheafAdjunctionContinuous (Type a) J K).unit.app H).hom.app (op T))
        (α.hom.app (op T) x))
  rw [NatTrans.naturality_apply ((u.sheafPullback (Type a) J K).map α).hom, h]

/-- A common source refinement proves equality of transported representatives. -/
theorem inverseImageSection_eq_of_refinement (F : Sheaf J (Type a))
    {T₁ T₂ T : C} {V : D} (φ₁ : V ⟶ u.obj T₁) (φ₂ : V ⟶ u.obj T₂)
    (φ : V ⟶ u.obj T) (f₁ : T ⟶ T₁) (f₂ : T ⟶ T₂)
    (h₁ : φ ≫ u.map f₁ = φ₁) (h₂ : φ ≫ u.map f₂ = φ₂)
    (x₁ : F.obj.obj (op T₁)) (x₂ : F.obj.obj (op T₂))
    (hx : F.obj.map f₁.op x₁ = F.obj.map f₂.op x₂) :
    inverseImageSection u J K F φ₁ x₁ = inverseImageSection u J K F φ₂ x₂ := by
  rw [← h₁, ← h₂, ← inverseImageSection_map, ← inverseImageSection_map, hx]

/-- The abstract adjunction unit agrees with Kan extension followed by sheafification.
This fixes the representative formula without choosing any local representatives. -/
theorem inverseImageSection_toSheafify (F : Sheaf J (Type a)) {T : C} {V : D}
    (φ : V ⟶ u.obj T) (x : F.obj.obj (op T)) :
    ((Functor.sheafPullbackConstruction.sheafPullbackIso u (Type a) J K).hom.app F).hom.app
        (op V) (inverseImageSection u J K F φ x) =
      (toSheafify K (u.op.leftKanExtension F.obj)).app (op V)
        ((u.op.leftKanExtension F.obj).map φ.op
          ((u.op.leftKanExtensionUnit F.obj).app (op T) x)) := by
  have hu :
      ((Functor.sheafPullbackConstruction.sheafAdjunctionContinuous u (Type a) J K).unit.app
        F).hom = u.op.leftKanExtensionUnit F.obj ≫
          Functor.whiskerLeft u.op (toSheafify K (u.op.leftKanExtension F.obj)) := by
    change (sheafToPresheaf J (Type a)).map
      ((Functor.sheafPullbackConstruction.sheafAdjunctionContinuous u (Type a) J K).unit.app
        F) = _
    simp only [Functor.sheafPullbackConstruction.sheafAdjunctionContinuous,
      Adjunction.map_restrictFullyFaithful_unit_app, Adjunction.comp_unit_app,
      Functor.lanAdjunction_unit]
    change (_ ≫ 𝟙 _ ≫ 𝟙 _) = _
    simp only [Category.comp_id]
    rfl
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg ((sheafToPresheaf J (Type a)).map) (Adjunction.unit_leftAdjointUniq_hom_app
      (u.sheafAdjunctionContinuous (Type a) J K)
      (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous u (Type a) J K) F))
      (op T)) x
  change ((Functor.sheafPullbackConstruction.sheafPullbackIso u (Type a) J K).hom.app F).hom.app
      (op (u.obj T))
      ((((u.sheafAdjunctionContinuous (Type a) J K).unit.app F).hom.app (op T)) x) =
    (((Functor.sheafPullbackConstruction.sheafAdjunctionContinuous u (Type a) J K).unit.app
      F).hom.app (op T)) x at h
  rw [hu] at h
  change ((Functor.sheafPullbackConstruction.sheafPullbackIso u (Type a) J K).hom.app F).hom.app
      (op (u.obj T))
      ((u.sheafPushforwardContinuousObjObjIso (Type a)
        ((u.sheafPullback (Type a) J K).obj F) T).hom
        (((u.sheafAdjunctionContinuous (Type a) J K).unit.app F).hom.app (op T) x)) =
    (toSheafify K (u.op.leftKanExtension F.obj)).app (op (u.obj T))
      ((u.op.leftKanExtensionUnit F.obj).app (op T) x) at h
  unfold inverseImageSection
  rw [NatTrans.naturality_apply
    ((Functor.sheafPullbackConstruction.sheafPullbackIso u (Type a) J K).hom.app F).hom,
    h]
  exact (NatTrans.naturality_apply (toSheafify K (u.op.leftKanExtension F.obj)) φ.op
    ((u.op.leftKanExtensionUnit F.obj).app (op T) x)).symm

/-- The sieve of restrictions admitting a source-site representative. -/
def inverseImageSectionSieve (F : Sheaf J (Type a)) {V : D}
    (x : ((u.sheafPullback (Type a) J K).obj F).obj.obj (op V)) : Sieve V where
  arrows W f := ∃ (T : C) (φ : W ⟶ u.obj T) (y : F.obj.obj (op T)),
    inverseImageSection u J K F φ y =
      ((u.sheafPullback (Type a) J K).obj F).obj.map f.op x
  downward_closed := by
    rintro W W' f ⟨T, φ, y, hy⟩ g
    refine ⟨T, g ≫ φ, y, ?_⟩
    rw [← inverseImageSection_restrict, hy]
    simp [Functor.map_comp]

/-- Every inverse-image section is locally represented by a source-site section.
The pointwise Kan-extension hypothesis only concerns the sheaf in question;
`WEqualsLocallyBijective` holds for the standard universe of type-valued sheaves. -/
theorem inverseImageSectionSieve_mem (F : Sheaf J (Type a))
    [u.op.HasPointwiseLeftKanExtension F.obj] [K.WEqualsLocallyBijective (Type a)]
    {V : D} (x : ((u.sheafPullback (Type a) J K).obj F).obj.obj (op V)) :
    inverseImageSectionSieve u J K F x ∈ K V := by
  let e := (Functor.sheafPullbackConstruction.sheafPullbackIso u (Type a) J K).app F
  refine K.superset_covering ?_
    (Presheaf.imageSieve_mem K (toSheafify K (u.op.leftKanExtension F.obj))
      (e.hom.hom.app (op V) x))
  rintro W f ⟨z, hz⟩
  obtain ⟨i, y, hy⟩ := Types.jointly_surjective_of_isColimit
    (u.op.isPointwiseLeftKanExtensionLeftKanExtensionUnit F.obj (op W)) z
  refine ⟨i.left.unop, i.hom.unop, y, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso (e.hom.hom.app (op W))).injective
  calc
    e.hom.hom.app (op W) (inverseImageSection u J K F i.hom.unop y) =
        (toSheafify K (u.op.leftKanExtension F.obj)).app (op W)
          ((u.op.leftKanExtension F.obj).map i.hom
            ((u.op.leftKanExtensionUnit F.obj).app i.left y)) :=
      inverseImageSection_toSheafify u J K F i.hom.unop y
    _ = _ := ?_
  change (toSheafify K (u.op.leftKanExtension F.obj)).app (op W)
    (((Functor.LeftExtension.mk _ (u.op.leftKanExtensionUnit F.obj)).coconeAt (op W)).ι.app
      i y) = _
  rw [hy, hz]
  exact (NatTrans.naturality_apply e.hom.hom f.op x).symm

/-- The representing sieve is stable under arbitrary restriction. -/
@[simp]
theorem inverseImageSectionSieve_pullback (F : Sheaf J (Type a)) {V W : D}
    (x : ((u.sheafPullback (Type a) J K).obj F).obj.obj (op V)) (f : W ⟶ V) :
    (inverseImageSectionSieve u J K F x).pullback f =
      inverseImageSectionSieve u J K F
        (((u.sheafPullback (Type a) J K).obj F).obj.map f.op x) := by
  ext W' g
  simp [inverseImageSectionSieve, Functor.map_comp]

/-- The sieve on which two source representatives become equal on a common
source refinement. The refinement includes both triangles over the target site. -/
def inverseImageSectionRefinementSieve (F : Sheaf J (Type a))
    {T₁ T₂ : C} {V : D} (φ₁ : V ⟶ u.obj T₁) (φ₂ : V ⟶ u.obj T₂)
    (x₁ : F.obj.obj (op T₁)) (x₂ : F.obj.obj (op T₂)) : Sieve V where
  arrows W f := ∃ (T : C) (φ : W ⟶ u.obj T) (a : T ⟶ T₁) (b : T ⟶ T₂),
    φ ≫ u.map a = f ≫ φ₁ ∧ φ ≫ u.map b = f ≫ φ₂ ∧
      F.obj.map a.op x₁ = F.obj.map b.op x₂
  downward_closed := by
    rintro W W' f ⟨T, φ, a, b, ha, hb, hx⟩ g
    exact ⟨T, g ≫ φ, a, b, by simp [Category.assoc, ha],
      by simp [Category.assoc, hb], hx⟩

/-- Equality after inverse image is witnessed locally by a common source
refinement. Representable flatness is precisely what makes a single common
refinement suffice instead of a zigzag in the Kan colimit. -/
theorem inverseImageSection_eq_iff_locally (F : Sheaf J (Type a))
    [u.op.HasPointwiseLeftKanExtension F.obj] [K.WEqualsLocallyBijective (Type a)]
    [RepresentablyFlat u] {T₁ T₂ : C} {V : D}
    (φ₁ : V ⟶ u.obj T₁) (φ₂ : V ⟶ u.obj T₂)
    (x₁ : F.obj.obj (op T₁)) (x₂ : F.obj.obj (op T₂)) :
    inverseImageSection u J K F φ₁ x₁ = inverseImageSection u J K F φ₂ x₂ ↔
      inverseImageSectionRefinementSieve u J F φ₁ φ₂ x₁ x₂ ∈ K V := by
  constructor
  · intro h
    let P := u.op.leftKanExtension F.obj
    let z₁ := P.map φ₁.op ((u.op.leftKanExtensionUnit F.obj).app (op T₁) x₁)
    let z₂ := P.map φ₂.op ((u.op.leftKanExtensionUnit F.obj).app (op T₂) x₂)
    have hz : (toSheafify K P).app (op V) z₁ = (toSheafify K P).app (op V) z₂ := by
      rw [← inverseImageSection_toSheafify, ← inverseImageSection_toSheafify, h]
    refine K.superset_covering ?_ (Presheaf.equalizerSieve_mem K (toSheafify K P) z₁ z₂ hz)
    intro W f hf
    have hf' : P.map (f ≫ φ₁).op
          ((u.op.leftKanExtensionUnit F.obj).app (op T₁) x₁) =
        P.map (f ≫ φ₂).op
          ((u.op.leftKanExtensionUnit F.obj).app (op T₂) x₂) := by
      simpa [P, z₁, z₂, Functor.map_comp, ConcreteCategory.comp_apply] using hf
    obtain ⟨i, a, b, hab⟩ := (Types.FilteredColimit.isColimit_eq_iff _
      (u.op.isPointwiseLeftKanExtensionLeftKanExtensionUnit F.obj (op W))
      (i := CostructuredArrow.mk (f ≫ φ₁).op)
      (j := CostructuredArrow.mk (f ≫ φ₂).op)).1 hf'
    exact ⟨i.left.unop, i.hom.unop, a.left.unop, b.left.unop,
      congrArg Quiver.Hom.unop (CostructuredArrow.w a),
      congrArg Quiver.Hom.unop (CostructuredArrow.w b), hab⟩
  · intro h
    apply (((isSheaf_iff_isSheaf_of_type K _).1
      ((u.sheafPullback (Type a) J K).obj F).property).isSeparated _ h).ext
    rintro W f ⟨T, φ, a, b, ha, hb, hx⟩
    rw [inverseImageSection_restrict, inverseImageSection_restrict]
    exact inverseImageSection_eq_of_refinement u J K F _ _ φ a b ha hb x₁ x₂ hx

omit [∀ P : Cᵒᵖ ⥤ Type a, u.op.HasLeftKanExtension P] in
/-- Common-refinement witnesses restrict by precomposition on the target site. -/
@[simp]
theorem inverseImageSectionRefinementSieve_pullback (F : Sheaf J (Type a))
    {T₁ T₂ : C} {V W : D} (φ₁ : V ⟶ u.obj T₁) (φ₂ : V ⟶ u.obj T₂)
    (x₁ : F.obj.obj (op T₁)) (x₂ : F.obj.obj (op T₂)) (f : W ⟶ V) :
    (inverseImageSectionRefinementSieve u J F φ₁ φ₂ x₁ x₂).pullback f =
      inverseImageSectionRefinementSieve u J F (f ≫ φ₁) (f ≫ φ₂) x₁ x₂ := by
  ext W' g
  simp [inverseImageSectionRefinementSieve, Category.assoc]

end LocalSections

/-- Transport an actual arrow between source sections by the same unit formula. -/
def inverseImagePointHom (G : SheafGroupoid J B) {T : C} {V : D}
    (φ : V ⟶ u.obj T) {x y : G.U.left.obj.obj (op T)} (r : G.PointHom x y) :
    (inverseImage u J K G).PointHom
      (inverseImageSection u J K G.U.left φ x)
      (inverseImageSection u J K G.U.left φ y) where
  arrow := inverseImageSection u J K G.R.left φ r.arrow
  source := by
    change ((u.sheafPullback (Type a) J K).map G.s.left).hom.app _ _ = _
    rw [inverseImageSection_naturality, r.source]
  target := by
    change ((u.sheafPullback (Type a) J K).map G.t.left).hom.app _ _ = _
    rw [inverseImageSection_naturality, r.target]

/-- The arrow formula commutes with restriction, including both transported endpoints. -/
@[simp]
theorem inverseImagePointHom_restrict_arrow (G : SheafGroupoid J B)
    {T : C} {V W : D} (φ : V ⟶ u.obj T) (f : W ⟶ V)
    {x y : G.U.left.obj.obj (op T)} (r : G.PointHom x y) :
    ((inverseImagePointHom u J K G φ r).restrict f).arrow =
      (inverseImagePointHom u J K G (f ≫ φ) r).arrow :=
  inverseImageSection_restrict u J K G.R.left φ f r.arrow

/-- Each member of the representing cover of an inverse-image arrow lifts to an
actual source arrow. Its two endpoints represent the restricted given endpoints;
no objects or arrows are selected from an admitted existence statement. -/
theorem inverseImagePointHom_local_lift (G : SheafGroupoid J B) {V W : D}
    {x y : (inverseImage u J K G).U.left.obj.obj (op V)}
    (r : (inverseImage u J K G).PointHom x y) (f : W ⟶ V)
    (hf : inverseImageSectionSieve u J K G.R.left r.arrow f) :
    ∃ (T : C) (φ : W ⟶ u.obj T) (x₀ y₀ : G.U.left.obj.obj (op T))
      (r₀ : G.PointHom x₀ y₀),
      inverseImageSection u J K G.U.left φ x₀ =
        (inverseImage u J K G).U.left.obj.map f.op x ∧
      inverseImageSection u J K G.U.left φ y₀ =
        (inverseImage u J K G).U.left.obj.map f.op y ∧
      (inverseImagePointHom u J K G φ r₀).arrow =
        (inverseImage u J K G).R.left.obj.map f.op r.arrow := by
  obtain ⟨T, φ, a, ha⟩ := hf
  refine ⟨T, φ, G.s.left.hom.app _ a, G.t.left.hom.app _ a,
    ⟨a, rfl, rfl⟩, ?_, ?_, ha⟩
  · rw [← inverseImageSection_naturality]
    change (inverseImage u J K G).s.left.hom.app _
      (inverseImageSection u J K G.R.left φ a) = _
    rw [ha]
    exact (NatTrans.naturality_apply (inverseImage u J K G).s.left.hom f.op r.arrow).trans
      (congrArg ((inverseImage u J K G).U.left.obj.map f.op) r.source)
  · rw [← inverseImageSection_naturality]
    change (inverseImage u J K G).t.left.hom.app _
      (inverseImageSection u J K G.R.left φ a) = _
    rw [ha]
    exact (NatTrans.naturality_apply (inverseImage u J K G).t.left.hom f.op r.arrow).trans
      (congrArg ((inverseImage u J K G).U.left.obj.map f.op) r.target)

/-- The local arrow lifts above form a covering sieve. -/
theorem inverseImagePointHom_local_lift_cover (G : SheafGroupoid J B)
    [u.op.HasPointwiseLeftKanExtension G.R.left.obj]
    [K.WEqualsLocallyBijective (Type a)] {V : D}
    {x y : (inverseImage u J K G).U.left.obj.obj (op V)}
    (r : (inverseImage u J K G).PointHom x y) :
    inverseImageSectionSieve u J K G.R.left r.arrow ∈ K V :=
  inverseImageSectionSieve_mem u J K G.R.left r.arrow

/-- The object formula for the prelocalized comparison sends `(T', φ, x)` to
the inverse-image section obtained by the unit followed by restriction along `φ`. -/
def pushforwardSourceToInverseImageObj (G : SheafGroupoid J B)
    (Y : Functor.pushforwardSource u G.prestack.p) :
    ∫ᶜ (((inverseImage u J K G).points ⋙ Grpd.forgetToCat).toPseudofunctor') where
  base := Y.fst.left
  fiber := inverseImageSection u J K G.U.left Y.fst.hom
    (G.U.left.obj.map Y.iso.hom.op Y.snd.fiber)

/-- The explicit prelocalized object represented by a source section. Its
structural isomorphism is an identity, so this introduces no choice of objects. -/
def pushforwardSourceSection (G : SheafGroupoid J B) {V : D} (T : C)
    (φ : V ⟶ u.obj T) (x : G.U.left.obj.obj (op T)) :
    Functor.pushforwardSource u G.prestack.p where
  fst := { left := V, right := T, hom := φ }
  snd := { base := T, fiber := x }
  iso := Iso.refl _

/-- An actual source arrow gives an arrow between the explicit representative
objects over the identity of the target-site base. -/
def pushforwardSourceSectionHom (G : SheafGroupoid J B) {V : D} (T : C)
    (φ : V ⟶ u.obj T) {x y : G.U.left.obj.obj (op T)} (r : G.PointHom x y) :
    pushforwardSourceSection u J G T φ x ⟶ pushforwardSourceSection u J G T φ y where
  fst := 𝟙 _
  snd :=
    { base := 𝟙 T
      fiber :=
        { arrow := r.arrow
          source := r.source
          target := by
            change G.t.left.hom.app (op T) r.arrow = G.U.left.obj.map (𝟙 T).op y
            simpa using r.target } }
  w := by change (𝟙 T) ≫ 𝟙 T = 𝟙 T ≫ 𝟙 T; rfl

/-- The explicit representative object maps to its transported section. -/
@[simp]
theorem pushforwardSourceSection_image (G : SheafGroupoid J B) {V : D} (T : C)
    (φ : V ⟶ u.obj T) (x : G.U.left.obj.obj (op T)) :
    (pushforwardSourceToInverseImageObj u J K G
      (pushforwardSourceSection u J G T φ x)).fiber =
        inverseImageSection u J K G.U.left φ x := by
  change inverseImageSection u J K G.U.left φ (G.U.left.obj.map (𝟙 T).op x) = _
  simp

/-- Every branch of the representing cover is the image of an explicit
prelocalized object with exactly that branch as its base. -/
theorem pushforwardSourceToInverseImageObj_local_lift (G : SheafGroupoid J B)
    {V W : D} (x : (inverseImage u J K G).U.left.obj.obj (op V))
    (f : W ⟶ V) (hf : inverseImageSectionSieve u J K G.U.left x f) :
    ∃ (T : C) (φ : W ⟶ u.obj T) (x₀ : G.U.left.obj.obj (op T)),
      (pushforwardSourceToInverseImageObj u J K G
        (pushforwardSourceSection u J G T φ x₀)).fiber =
          (inverseImage u J K G).U.left.obj.map f.op x := by
  obtain ⟨T, φ, x₀, hx₀⟩ := hf
  exact ⟨T, φ, x₀, (pushforwardSourceSection_image u J K G T φ x₀).trans hx₀⟩

/-- The unit-and-restriction formula for arrow sections has the endpoints of
the corresponding co-Grothendieck morphism. -/
theorem pushforwardSourceToInverseImageMap_endpoints (G : SheafGroupoid J B)
    {Y Z : Functor.pushforwardSource u G.prestack.p} (f : Y ⟶ Z) :
    (inverseImage u J K G).s.left.hom.app (op Y.fst.left)
        (inverseImageSection u J K G.R.left Y.fst.hom
          (G.R.left.obj.map Y.iso.hom.op f.snd.fiber.arrow)) =
      (pushforwardSourceToInverseImageObj u J K G Y).fiber ∧
    (inverseImage u J K G).t.left.hom.app (op Y.fst.left)
        (inverseImageSection u J K G.R.left Y.fst.hom
          (G.R.left.obj.map Y.iso.hom.op f.snd.fiber.arrow)) =
      (inverseImage u J K G).U.left.obj.map f.fst.left.op
        (pushforwardSourceToInverseImageObj u J K G Z).fiber := by
  constructor
  · change ((u.sheafPullback (Type a) J K).map G.s.left).hom.app _ _ = _
    rw [inverseImageSection_naturality]
    exact congrArg (inverseImageSection u J K G.U.left Y.fst.hom)
      ((NatTrans.naturality_apply G.s.left.hom Y.iso.hom.op f.snd.fiber.arrow).trans
        (congrArg (G.U.left.obj.map Y.iso.hom.op) f.snd.fiber.source))
  · change ((u.sheafPullback (Type a) J K).map G.t.left).hom.app _ _ = _
    rw [inverseImageSection_naturality]
    have ht : G.t.left.hom.app (op Y.fst.right)
        (G.R.left.obj.map Y.iso.hom.op f.snd.fiber.arrow) =
      G.U.left.obj.map Y.iso.hom.op
        (G.U.left.obj.map f.snd.base.op Z.snd.fiber) :=
      (NatTrans.naturality_apply G.t.left.hom Y.iso.hom.op f.snd.fiber.arrow).trans
        (congrArg (G.U.left.obj.map Y.iso.hom.op) f.snd.fiber.target)
    refine (congrArg (inverseImageSection u J K G.U.left Y.fst.hom) ht).trans ?_
    have hw : f.fst.right ≫ Z.iso.hom = Y.iso.hom ≫ f.snd.base := f.w
    have hsec : G.U.left.obj.map Y.iso.hom.op
        (G.U.left.obj.map f.snd.base.op Z.snd.fiber) =
      G.U.left.obj.map f.fst.right.op
        (G.U.left.obj.map Z.iso.hom.op Z.snd.fiber) := by
      calc
        _ = G.U.left.obj.map (Y.iso.hom ≫ f.snd.base).op Z.snd.fiber :=
          (ConcreteCategory.congr_hom
            (G.U.left.obj.map_comp f.snd.base.op Y.iso.hom.op) Z.snd.fiber).symm
        _ = G.U.left.obj.map (f.fst.right ≫ Z.iso.hom).op Z.snd.fiber :=
          congrArg (fun a => G.U.left.obj.map a.op Z.snd.fiber) hw.symm
        _ = _ := ConcreteCategory.congr_hom
          (G.U.left.obj.map_comp Z.iso.hom.op f.fst.right.op) Z.snd.fiber
    refine (congrArg (inverseImageSection u J K G.U.left Y.fst.hom) hsec).trans ?_
    refine (inverseImageSection_map u J K G.U.left Y.fst.hom f.fst.right _).trans ?_
    have hc : Y.fst.hom ≫ u.map f.fst.right = f.fst.left ≫ Z.fst.hom := f.fst.w.symm
    exact (congrArg (fun φ => inverseImageSection u J K G.U.left φ
        (G.U.left.obj.map Z.iso.hom.op Z.snd.fiber)) hc).trans
      (inverseImageSection_restrict u J K G.U.left Z.fst.hom f.fst.left _).symm

/-- The arrow formula for the prelocalized comparison is the image of the
arrow section under the unit followed by restriction to the source domain. -/
def pushforwardSourceToInverseImageMap (G : SheafGroupoid J B)
    {Y Z : Functor.pushforwardSource u G.prestack.p} (f : Y ⟶ Z) :
    pushforwardSourceToInverseImageObj u J K G Y ⟶
      pushforwardSourceToInverseImageObj u J K G Z where
  base := f.fst.left
  fiber :=
    { arrow := inverseImageSection u J K G.R.left Y.fst.hom
        (G.R.left.obj.map Y.iso.hom.op f.snd.fiber.arrow)
      source := (pushforwardSourceToInverseImageMap_endpoints u J K G f).1
      target := (pushforwardSourceToInverseImageMap_endpoints u J K G f).2 }

/-- The unit-and-restriction object and arrow formulas preserve identities
and composition in the prelocalized pushforward category. -/
theorem pushforwardSourceToInverseImageFunctor_laws (G : SheafGroupoid J B) :
    (∀ Y : Functor.pushforwardSource u G.prestack.p,
      pushforwardSourceToInverseImageMap u J K G (𝟙 Y) =
        𝟙 (pushforwardSourceToInverseImageObj u J K G Y)) ∧
    (∀ (Y Z W : Functor.pushforwardSource u G.prestack.p) (f : Y ⟶ Z) (g : Z ⟶ W),
      pushforwardSourceToInverseImageMap u J K G (f ≫ g) =
        pushforwardSourceToInverseImageMap u J K G f ≫
          pushforwardSourceToInverseImageMap u J K G g) := by
  sorry

/-- The prelocalized comparison from the pushforward section category to
the section category of the inverse-image internal groupoid. -/
def pushforwardSourceToInverseImageFunctor (G : SheafGroupoid J B) :
    Functor.pushforwardSource u G.prestack.p ⥤
      ∫ᶜ (((inverseImage u J K G).points ⋙ Grpd.forgetToCat).toPseudofunctor') where
  obj := pushforwardSourceToInverseImageObj u J K G
  map := pushforwardSourceToInverseImageMap u J K G
  map_id := (pushforwardSourceToInverseImageFunctor_laws u J K G).1
  map_comp := (pushforwardSourceToInverseImageFunctor_laws u J K G).2 _ _ _

/-- The prelocalized comparison has the specified object formula. -/
@[simp]
theorem pushforwardSourceToInverseImageFunctor_obj_fiber (G : SheafGroupoid J B)
    (Y : Functor.pushforwardSource u G.prestack.p) :
    ((pushforwardSourceToInverseImageFunctor u J K G).obj Y).fiber =
      inverseImageSection u J K G.U.left Y.fst.hom
        (G.U.left.obj.map Y.iso.hom.op Y.snd.fiber) := rfl

/-- The prelocalized comparison has the specified arrow formula. -/
@[simp]
theorem pushforwardSourceToInverseImageFunctor_map_arrow (G : SheafGroupoid J B)
    {Y Z : Functor.pushforwardSource u G.prestack.p} (f : Y ⟶ Z) :
    ((pushforwardSourceToInverseImageFunctor u J K G).map f).fiber.arrow =
      inverseImageSection u J K G.R.left Y.fst.hom
        (G.R.left.obj.map Y.iso.hom.op f.snd.fiber.arrow) := rfl

/-- Restriction of the comparison's arrow section is computed by precomposing
its representing target-site morphism. -/
theorem pushforwardSourceToInverseImageFunctor_map_arrow_restrict (G : SheafGroupoid J B)
    {Y Z : Functor.pushforwardSource u G.prestack.p} (f : Y ⟶ Z)
    {W : D} (g : W ⟶ Y.fst.left) :
    (inverseImage u J K G).R.left.obj.map g.op
        ((pushforwardSourceToInverseImageFunctor u J K G).map f).fiber.arrow =
      inverseImageSection u J K G.R.left (g ≫ Y.fst.hom)
        (G.R.left.obj.map Y.iso.hom.op f.snd.fiber.arrow) :=
  inverseImageSection_restrict u J K G.R.left _ _ _

/-- On explicit source arrows the comparison uses exactly the transported
arrow section from `inverseImagePointHom`. -/
@[simp]
theorem pushforwardSourceSectionHom_image_arrow (G : SheafGroupoid J B)
    {V : D} (T : C) (φ : V ⟶ u.obj T)
    {x y : G.U.left.obj.obj (op T)} (r : G.PointHom x y) :
    ((pushforwardSourceToInverseImageFunctor u J K G).map
      (pushforwardSourceSectionHom u J G T φ r)).fiber.arrow =
        (inverseImagePointHom u J K G φ r).arrow := by
  change inverseImageSection u J K G.R.left φ
    (G.R.left.obj.map (𝟙 T).op r.arrow) = _
  simp [inverseImagePointHom]

/-- Local lifts of inverse-image objects form a covering sieve. -/
theorem pushforwardSourceToInverseImageObj_local_lift_cover (G : SheafGroupoid J B)
    [u.op.HasPointwiseLeftKanExtension G.U.left.obj]
    [K.WEqualsLocallyBijective (Type a)] {V : D}
    (x : (inverseImage u J K G).U.left.obj.obj (op V)) :
    inverseImageSectionSieve u J K G.U.left x ∈ K V :=
  inverseImageSectionSieve_mem u J K G.U.left x

/-- On every member of the arrow-representing cover the given arrow is the
comparison image of an explicit prelocalized arrow. Both object images are
identified with the restricted endpoints in the same statement. -/
theorem pushforwardSourceToInverseImageFunctor_local_arrow_lift (G : SheafGroupoid J B)
    {V W : D} {x y : (inverseImage u J K G).U.left.obj.obj (op V)}
    (r : (inverseImage u J K G).PointHom x y) (f : W ⟶ V)
    (hf : inverseImageSectionSieve u J K G.R.left r.arrow f) :
    ∃ (T : C) (φ : W ⟶ u.obj T) (x₀ y₀ : G.U.left.obj.obj (op T))
      (r₀ : G.PointHom x₀ y₀),
      ((pushforwardSourceToInverseImageFunctor u J K G).obj
        (pushforwardSourceSection u J G T φ x₀)).fiber =
          (inverseImage u J K G).U.left.obj.map f.op x ∧
      ((pushforwardSourceToInverseImageFunctor u J K G).obj
        (pushforwardSourceSection u J G T φ y₀)).fiber =
          (inverseImage u J K G).U.left.obj.map f.op y ∧
      ((pushforwardSourceToInverseImageFunctor u J K G).map
        (pushforwardSourceSectionHom u J G T φ r₀)).fiber.arrow =
          (inverseImage u J K G).R.left.obj.map f.op r.arrow := by
  obtain ⟨T, φ, x₀, y₀, r₀, hx, hy, hr⟩ :=
    inverseImagePointHom_local_lift u J K G r f hf
  refine ⟨T, φ, x₀, y₀, r₀, ?_, ?_, ?_⟩
  · exact (pushforwardSourceSection_image u J K G T φ x₀).trans hx
  · exact (pushforwardSourceSection_image u J K G T φ y₀).trans hy
  · exact (pushforwardSourceSectionHom_image_arrow u J K G T φ r₀).trans hr

/-- The prelocalized comparison sends every pushforward fraction to an
isomorphism in the inverse-image section category. -/
theorem pushforwardSourceToInverseImageFunctor_inverts (G : SheafGroupoid J B) :
    (u.pushforwardFractions G.prestack.p).IsInvertedBy
      (pushforwardSourceToInverseImageFunctor u J K G) := by
  sorry

variable [HasPullbacks C] [HasEqualizers C]
variable [PreservesLimitsOfShape WalkingCospan u]
variable [PreservesLimitsOfShape WalkingParallelPair u]

omit [∀ P : Cᵒᵖ ⥤ Type a, u.op.HasLeftKanExtension P] in
/-- The groupoid-fibred projection choice for the localized pushforward of
the section prestack. -/
theorem prestackPushforwardChoice (G : SheafGroupoid J B) :
    FiberedCategoryOver.Groupoids.Pushforward.ProjectionChoice u G.prestack :=
  FiberedCategoryOver.Groupoids.Pushforward.ProjectionChoice.canonical u G.prestack

/-- The localized pushforward of the section prestack along the site functor. -/
def inverseImagePrestack (G : SheafGroupoid J B) : FiberedCategoryOver.Groupoids D :=
  FiberedCategoryOver.Groupoids.pushforward u G.prestack
    (prestackPushforwardChoice u J G)

/-- The localization lift of the unit-and-restriction comparison commutes
strictly with the projections to the larger site. -/
theorem pushforwardToInverseImagePrestack_over (G : SheafGroupoid J B) :
    Localization.Construction.lift (pushforwardSourceToInverseImageFunctor u J K G)
        (pushforwardSourceToInverseImageFunctor_inverts u J K G) ⋙
      (inverseImage u J K G).prestack.p = (inverseImagePrestack u J G).p := by
  sorry

/-- The localized unit-and-restriction comparison, regarded as a functor over
the larger site. -/
def pushforwardToInverseImagePrestackBased (G : SheafGroupoid J B) :
    BasedCategory.ofFunctor (inverseImagePrestack u J G).p ⥤ᵇ
      BasedCategory.ofFunctor (inverseImage u J K G).prestack.p :=
  BasedFunctor.ofFunctor
    (Localization.Construction.lift (pushforwardSourceToInverseImageFunctor u J K G)
      (pushforwardSourceToInverseImageFunctor_inverts u J K G))
    (pushforwardToInverseImagePrestack_over u J K G)

/-- The localized comparison preserves strongly cartesian morphisms. -/
theorem pushforwardToInverseImagePrestack_cartesian (G : SheafGroupoid J B) :
    (pushforwardToInverseImagePrestackBased u J K G).PreservesStronglyCartesian := by
  sorry

/-- The cartesian comparison from the localized section pushforward to the
section prestack of the inverse-image groupoid. -/
def pushforwardToInverseImagePrestack (G : SheafGroupoid J B) :
    CartesianBasedFunctor (inverseImagePrestack u J G).p
      (inverseImage u J K G).prestack.p :=
  CartesianBasedFunctor.ofBasedFunctor
    (pushforwardToInverseImagePrestackBased u J K G)
    (pushforwardToInverseImagePrestack_cartesian u J K G)

/-- The cartesian comparison from the localized section pushforward to the
quotient stack of the inverse-image internal groupoid. -/
def pushforwardToInverseImageQuotient (G : SheafGroupoid J B) :
    CartesianBasedFunctor (inverseImagePrestack u J G).p
      (inverseImage u J K G).quotientStack.p :=
  (pushforwardToInverseImagePrestack u J K G).comp
    (inverseImage u J K G).quotientStackPresentation.comparison

variable [Small.{w} D]

/-- The selected inverse image of the quotient stack along the site functor. -/
def quotientInverseImage (G : SheafGroupoid J B) :
    StackOver.InverseImage K u G.quotientStack.toStackOver :=
  StackOver.InverseImage.canonical u

/-- The stackification comparison from the localized section pushforward
to the inverse image of the original quotient stack. -/
def inverseImagePushforwardComparison (G : SheafGroupoid J B) :
    CartesianBasedFunctor (inverseImagePrestack u J G).p
      (quotientInverseImage u J K G).target.p :=
  StackOver.InverseImage.Cartesian.pushforwardComparison
    (quotientInverseImage u J K G)
    (Functor.Pushforward.ProjectionChoice.canonical u G.prestack.p)
    G.quotientStackPresentation.comparison
    (Functor.Pushforward.sourceMap.inverts.spec u G.quotientStackPresentation.comparison)

omit [HasWeakSheafify K (Type a)]
    [∀ P : Cᵒᵖ ⥤ Type a, u.op.HasLeftKanExtension P]
    [PreservesFiniteLimits (u.sheafPullback (Type a) J K)]
    [HasPullbacks (Sheaf K (Type a))] in
/-- The pushforward comparison is a stackification on the larger site. -/
theorem inverseImagePushforwardComparison_isStackification (G : SheafGroupoid J B) :
    CartesianBasedFunctor.IsStackification K
      (inverseImagePushforwardComparison u J K G) :=
  StackOver.InverseImage.Cartesian.pushforwardComparison.isStackification
    (quotientInverseImage u J K G) G.quotientStack_isStackification
    (Functor.Pushforward.ProjectionChoice.canonical u G.prestack.p)
    (Functor.Pushforward.sourceMap.inverts.spec u G.quotientStackPresentation.comparison)

/-- The stackification lift of the explicit localized comparison. -/
def quotientStackInverseImageLift (G : SheafGroupoid J B) :
    CartesianBasedFunctor.IsStackification.LiftChoice
      (i := inverseImagePushforwardComparison u J K G)
      (pushforwardToInverseImageQuotient u J K G) :=
  CartesianBasedFunctor.IsStackification.liftChoice
    (inverseImagePushforwardComparison_isStackification u J K G)
    (pushforwardToInverseImageQuotient u J K G)

/-- The comparison from the inverse image of the quotient stack to the quotient
stack of the inverse-image groupoid, obtained by localization and stackification. -/
def quotientStackInverseImageHom (G : SheafGroupoid J B) :
    CartesianBasedFunctor (quotientInverseImage u J K G).target.p
      (inverseImage u J K G).quotientStack.p :=
  (quotientStackInverseImageLift u J K G).lift

/-- Precomposing the stack comparison with the inverse-image stackification
comparison recovers the localized unit-and-restriction comparison up to isomorphism. -/
def quotientStackInverseImageHom_comp (G : SheafGroupoid J B) :
    (CartesianBasedFunctor.precomp (inverseImage u J K G).quotientStack.p
      (inverseImagePushforwardComparison u J K G)).obj
        (quotientStackInverseImageHom u J K G) ≅
      pushforwardToInverseImageQuotient u J K G :=
  (quotientStackInverseImageLift u J K G).comparison

/-- The quotient-stack inverse-image comparison admits a quasi-inverse over
the larger site. -/
theorem quotientStackInverseImage_equivalence (G : SheafGroupoid J B) :
    Nonempty (BasedFunctor.QuasiInverse
      (quotientStackInverseImageHom u J K G).toBasedFunctor) := by
  sorry

/-- The specified transport to the quotient of the inverse-image groupoid is itself a local
equivalence.  The source and target here are the actual localized pushforward and quotient
comparison used by `pushforwardToInverseImageQuotient`; no replacement comparison is involved.

The proof transports the local-equivalence certificate across the explicitly supplied comparison
isomorphism.  The latter is the canonical comparison from the stackification of the localized
pushforward, while `quotientStackInverseImage_equivalence` supplies only proposition-valued
equivalence data for its target. -/
theorem pushforwardToInverseImageQuotient_isLocalEquivalence (G : SheafGroupoid J B) :
    CartesianBasedFunctor.IsLocalEquivalence K
      (pushforwardToInverseImageQuotient u J K G) := by
  let H := quotientStackInverseImageHom u J K G
  have hH : H.toBasedFunctor.IsEquivalence :=
    (BasedFunctor.isEquivalence_iff_nonempty_quasiInverse H.toBasedFunctor).2
      (quotientStackInverseImage_equivalence u J K G)
  letI : H.toBasedFunctor.IsEquivalence := hH
  have hHlocal : CartesianBasedFunctor.IsLocalEquivalence K H :=
    CartesianBasedFunctor.IsLocalEquivalence.of_isEquivalence K H
  have hI :=
    (inverseImagePushforwardComparison_isStackification u J K G).isLocalEquivalence
  have hcomp : CartesianBasedFunctor.IsLocalEquivalence K
      ((inverseImagePushforwardComparison u J K G).comp H) :=
    hI.comp hHlocal
  have hcomp' : CartesianBasedFunctor.IsLocalEquivalence K
      ((CartesianBasedFunctor.precomp (inverseImage u J K G).quotientStack.p
        (inverseImagePushforwardComparison u J K G)).obj H) := by
    simpa only [CartesianBasedFunctor.precomp.obj] using hcomp
  exact CartesianBasedFunctor.IsLocalEquivalence.of_iso
    (quotientStackInverseImageHom_comp u J K G) hcomp'

/-- Fixed endpoints of the transported arrow Hom-presheaf have the local lifting and local
injectivity properties required for the local-bijection criterion.  This is the concrete
`HomPresheaf.Chosen.map` of `pushforwardToInverseImageQuotient`, rather than the map of the
auxiliary inverse-image pushforward comparison. -/
theorem pushforwardToInverseImageQuotient_homPresheafMap_isLocallyBijective
    (G : SheafGroupoid J B) {U : D}
    (x y : (inverseImagePrestack u J G).p.Fiber U) :
    Presheaf.IsLocallyInjective (K.over U)
        (CartesianBasedFunctor.HomPresheaf.Chosen.map
          (pushforwardToInverseImageQuotient u J K G) x y) ∧
      Presheaf.IsLocallySurjective (K.over U)
        (CartesianBasedFunctor.HomPresheaf.Chosen.map
          (pushforwardToInverseImageQuotient u J K G) x y) :=
  (pushforwardToInverseImageQuotient_isLocalEquivalence u J K G).1 x y

/-- The fixed-endpoint fraction representative equality statement for the specified transport. -/
theorem pushforwardToInverseImageQuotient_homPresheafMap_isLocallyInjective
    (G : SheafGroupoid J B) {U : D}
    (x y : (inverseImagePrestack u J G).p.Fiber U) :
    Presheaf.IsLocallyInjective (K.over U)
      (CartesianBasedFunctor.HomPresheaf.Chosen.map
        (pushforwardToInverseImageQuotient u J K G) x y) :=
  (pushforwardToInverseImageQuotient_homPresheafMap_isLocallyBijective u J K G x y).1

/-- The fixed-endpoint arrow local-lifting statement for the specified transport. -/
theorem pushforwardToInverseImageQuotient_homPresheafMap_isLocallySurjective
    (G : SheafGroupoid J B) {U : D}
    (x y : (inverseImagePrestack u J G).p.Fiber U) :
    Presheaf.IsLocallySurjective (K.over U)
      (CartesianBasedFunctor.HomPresheaf.Chosen.map
        (pushforwardToInverseImageQuotient u J K G) x y) :=
  (pushforwardToInverseImageQuotient_homPresheafMap_isLocallyBijective u J K G x y).2

/-- The target objects of the specified transport have a covering essential-image sieve. -/
theorem pushforwardToInverseImageQuotient_locallyEssentiallySurjective
    (G : SheafGroupoid J B) :
    CartesianBasedFunctor.LocallyEssentiallySurjective K
      (pushforwardToInverseImageQuotient u J K G) :=
  (pushforwardToInverseImageQuotient_isLocalEquivalence u J K G).2

/-- The covering sieve used for local essential surjectivity of the specified transport. -/
theorem pushforwardToInverseImageQuotient_essentialImage_sieve_mem
    (G : SheafGroupoid J B) {U : D}
    (y : (inverseImage u J K G).quotientStack.p.Fiber U) :
    CartesianBasedFunctor.EssentialImage.sieve
        (pushforwardToInverseImageQuotient u J K G) y ∈ K U :=
  (pushforwardToInverseImageQuotient_locallyEssentiallySurjective u J K G) y

/-- The required stackification certificate for the specified transport functor. -/
theorem pushforwardToInverseImageQuotient_isStackification (G : SheafGroupoid J B) :
    CartesianBasedFunctor.IsStackification K
      (pushforwardToInverseImageQuotient u J K G) :=
  { isLocalEquivalence :=
      pushforwardToInverseImageQuotient_isLocalEquivalence u J K G
    isStack := inferInstance }

/-- The comparison lift into an explicitly specified stackification target.  The target
stackification `I` may have any source universe and is required only to have the same source
`inverseImagePrestack`; the lift is supplied by the actual stackification certificate for
`pushforwardToInverseImageQuotient`. -/
def pushforwardToInverseImageQuotientComparison
    {S : Type uS} [Category.{vS} S] {p : S ⥤ D} [p.IsFibered]
    (G : SheafGroupoid J B)
    (I : CartesianBasedFunctor (inverseImagePrestack u J G).p p)
    (hI : CartesianBasedFunctor.IsStackification K I) :
    CartesianBasedFunctor (inverseImage u J K G).quotientStack.p p := by
  letI : IsStack.OnSite K p := hI.isStack
  exact (CartesianBasedFunctor.IsStackification.liftChoice
    (pushforwardToInverseImageQuotient_isStackification u J K G) I).lift

/-- Precomposition of the specified comparison lift with the transport stackification recovers
the supplied stackification `I` by its explicit based natural isomorphism. -/
def pushforwardToInverseImageQuotientComparison_comp
    {S : Type uS} [Category.{vS} S] {p : S ⥤ D} [p.IsFibered]
    (G : SheafGroupoid J B)
    (I : CartesianBasedFunctor (inverseImagePrestack u J G).p p)
    (hI : CartesianBasedFunctor.IsStackification K I) :
    (CartesianBasedFunctor.precomp p (pushforwardToInverseImageQuotient u J K G)).obj
        (pushforwardToInverseImageQuotientComparison u J K G I hI) ≅ I := by
  letI : IsStack.OnSite K p := hI.isStack
  exact (CartesianBasedFunctor.IsStackification.liftChoice
    (pushforwardToInverseImageQuotient_isStackification u J K G) I).comparison

/-- The object component of the specified comparison lift on a fibre. -/
def pushforwardToInverseImageQuotientComparison_app
    {S : Type uS} [Category.{vS} S] {p : S ⥤ D} [p.IsFibered]
    (G : SheafGroupoid J B)
    (I : CartesianBasedFunctor (inverseImagePrestack u J G).p p)
    (hI : CartesianBasedFunctor.IsStackification K I)
    (U : D) (x : (inverseImagePrestack u J G).p.Fiber U) :
    (((CartesianBasedFunctor.precomp p (pushforwardToInverseImageQuotient u J K G)).obj
      (pushforwardToInverseImageQuotientComparison u J K G I hI)).fiberFunctor U).obj x ≅
      (I.fiberFunctor U).obj x := by
  letI : IsStack.OnSite K p := hI.isStack
  exact BasedNatIso.fiber
    (CartesianBasedFunctor.toBasedIso
      (pushforwardToInverseImageQuotientComparison_comp u J K G I hI)) U |>.app x

/-- Naturality of the object components of the specified comparison lift. -/
theorem pushforwardToInverseImageQuotientComparison_app_naturality
    {S : Type uS} [Category.{vS} S] {p : S ⥤ D} [p.IsFibered]
    (G : SheafGroupoid J B)
    (I : CartesianBasedFunctor (inverseImagePrestack u J G).p p)
    (hI : CartesianBasedFunctor.IsStackification K I)
    (U : D) {x y : (inverseImagePrestack u J G).p.Fiber U} (f : x ⟶ y) :
    (((CartesianBasedFunctor.precomp p (pushforwardToInverseImageQuotient u J K G)).obj
      (pushforwardToInverseImageQuotientComparison u J K G I hI)).fiberFunctor U).map f ≫
        (pushforwardToInverseImageQuotientComparison_app u J K G I hI U y).hom =
      (pushforwardToInverseImageQuotientComparison_app u J K G I hI U x).hom ≫
        (I.fiberFunctor U).map f := by
  letI : IsStack.OnSite K p := hI.isStack
  exact BasedNatTrans.fiber.naturality
    (CartesianBasedFunctor.toBasedIso
      (pushforwardToInverseImageQuotientComparison_comp u J K G I hI)).hom U f

/-- The comparison to the target of any supplied stackification presentation. -/
def pushforwardToInverseImageQuotientToStackification (G : SheafGroupoid J B)
    (I : Functor.IsFibered.Stackification.Presentation K (inverseImagePrestack u J G).p) :
    CartesianBasedFunctor (inverseImage u J K G).quotientStack.p I.target.p :=
  pushforwardToInverseImageQuotientComparison u J K G I.comparison I.isStackification

/-- The supplied presentation is recovered after precomposition with transport. -/
def pushforwardToInverseImageQuotientToStackification_comp (G : SheafGroupoid J B)
    (I : Functor.IsFibered.Stackification.Presentation K (inverseImagePrestack u J G).p) :
    (CartesianBasedFunctor.precomp I.target.p
      (pushforwardToInverseImageQuotient u J K G)).obj
        (pushforwardToInverseImageQuotientToStackification u J K G I) ≅ I.comparison :=
  pushforwardToInverseImageQuotientComparison_comp u J K G I.comparison I.isStackification

/-- Fibre object formula for the comparison to a supplied stackification presentation. -/
abbrev pushforwardToInverseImageQuotientToStackification_app (G : SheafGroupoid J B)
    (I : Functor.IsFibered.Stackification.Presentation K (inverseImagePrestack u J G).p)
    (U : D) (x : (inverseImagePrestack u J G).p.Fiber U) :=
  pushforwardToInverseImageQuotientComparison_app u J K G I.comparison I.isStackification U x

/-- Naturality formula for the comparison to a supplied stackification presentation. -/
theorem pushforwardToInverseImageQuotientToStackification_app_naturality
    (G : SheafGroupoid J B)
    (I : Functor.IsFibered.Stackification.Presentation K (inverseImagePrestack u J G).p)
    (U : D) {x y : (inverseImagePrestack u J G).p.Fiber U} (f : x ⟶ y) :
    (((CartesianBasedFunctor.precomp I.target.p
      (pushforwardToInverseImageQuotient u J K G)).obj
      (pushforwardToInverseImageQuotientToStackification u J K G I)).fiberFunctor U).map f ≫
        (pushforwardToInverseImageQuotientToStackification_app u J K G I U y).hom =
      (pushforwardToInverseImageQuotientToStackification_app u J K G I U x).hom ≫
        (I.comparison.fiberFunctor U).map f :=
  pushforwardToInverseImageQuotientComparison_app_naturality u J K G
    I.comparison I.isStackification U f

end CategoryTheory.SheafGroupoid
