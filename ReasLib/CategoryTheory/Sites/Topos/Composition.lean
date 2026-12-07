module

public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Sites.Pullback

/-!
# Composition for morphisms of sites

This leaf contains the natural-isomorphism and composition API for cocontinuous
sheaf pushforwards, and the continuous inverse-image comparison
`Functor.sheafPullbackCompIsoOfSiteIso` with its adjunction-unit formulas.
The basic pullback and topos-morphism construction remains
in `Topos.Cocontinuous`, so clients that do not need comparison isomorphisms
retain a narrower import. Equality-to-isomorphism wrappers for bundled topos
morphisms are deliberately not owned here: they would turn deferred equality
proofs into concrete inverse data.

Strictly commutative squares of continuous site functors use the short
`Functor.ContinuousSquare` namespace, whose pushforward comparison and
factorwise pullback mate are independent of a particular geometric setting.
-/

@[expose] public section

open CategoryTheory Opposite

universe t u1 u2 u3 u4 v1 v2 v3 v4

namespace CategoryTheory.Adjunction
variable {C : Type*} [Category C] {D : Type*} [Category D]
variable {L L' : C ⥤ D} {R R' : D ⥤ C}
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The specified right-adjoint uniqueness comparison preserves transposition. -/
theorem homEquiv_rightAdjointUniq (a : L ⊣ R) (b : L ⊣ R')
    {X : C} {Y : D} (f : L.obj X ⟶ Y) :
    a.homEquiv X Y f ≫ (a.rightAdjointUniq b).hom.app Y = b.homEquiv X Y f := by
  rw [Adjunction.homEquiv_unit, Category.assoc,
    (a.rightAdjointUniq b).hom.naturality, ← Category.assoc,
    Adjunction.unit_rightAdjointUniq_hom_app, ← Adjunction.homEquiv_unit]
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Transposition formula for the uniqueness comparison after changing the left adjoint. -/
theorem homEquiv_rightAdjointUniq_ofNatIsoLeft (a : L ⊣ R) (b : L' ⊣ R')
    (e : L ≅ L') {X : C} {Y : D} (f : L.obj X ⟶ Y) :
    a.homEquiv X Y f ≫ ((a.ofNatIsoLeft e).rightAdjointUniq b).hom.app Y =
      b.homEquiv X Y (e.inv.app X ≫ f) := by
  simpa [homEquiv_ofNatIsoLeft_apply] using
    homEquiv_rightAdjointUniq (a.ofNatIsoLeft e) b (e.inv.app X ≫ f)
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Morphisms out of a right adjoint are detected by all transposed morphisms. -/
theorem homEquiv_hom_ext (a : L ⊣ R) {Y : D} {Z : C} {g h : R.obj Y ⟶ Z}
    (w : ∀ (X : C) (f : L.obj X ⟶ Y),
      a.homEquiv X Y f ≫ g = a.homEquiv X Y f ≫ h) : g = h := by
  simpa using w (R.obj Y) ((a.homEquiv _ _).symm (𝟙 _))
end CategoryTheory.Adjunction

namespace CategoryTheory.Functor

variable {C : Type u1} [Category.{v1} C]
variable {D : Type u2} [Category.{v2} D]
variable {E : Type u3} [Category.{v3} E]

/-- Composition of sheaf inverse images, for a specified comparison of site functors.
The comparison is the mate of the canonical continuous-pushforward comparison;
no inverse image or isomorphism is chosen from an existence theorem. -/
noncomputable def sheafPullbackCompIsoOfSiteIso
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (L : GrothendieckTopology E) (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ E)
    (e : F ⋙ G ≅ H) (A : Type*) [Category* A]
    [F.IsContinuous J K] [G.IsContinuous K L] [H.IsContinuous J L]
    [HasWeakSheafify K A] [HasWeakSheafify L A]
    [∀ P : Cᵒᵖ ⥤ A, F.op.HasLeftKanExtension P]
    [∀ P : Dᵒᵖ ⥤ A, G.op.HasLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, H.op.HasLeftKanExtension P] :
    F.sheafPullback A J K ⋙ G.sheafPullback A K L ≅ H.sheafPullback A J L :=
  ((conjugateIsoEquiv
    ((F.sheafAdjunctionContinuous A J K).comp (G.sheafAdjunctionContinuous A K L))
    (H.sheafAdjunctionContinuous A J L)).symm
      (sheafPushforwardContinuousComp' e A J K L)).symm


/-- The composite inverse-image comparison respects the adjunction units.
This equation fixes its mate, including the direction of the site comparison. -/
theorem sheafPullbackCompIsoOfSiteIso_unit
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (L : GrothendieckTopology E) (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ E)
    (e : F ⋙ G ≅ H) (A : Type*) [Category* A]
    [F.IsContinuous J K] [G.IsContinuous K L] [H.IsContinuous J L]
    [HasWeakSheafify K A] [HasWeakSheafify L A]
    [∀ P : Cᵒᵖ ⥤ A, F.op.HasLeftKanExtension P]
    [∀ P : Dᵒᵖ ⥤ A, G.op.HasLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, H.op.HasLeftKanExtension P]
    (Q : Sheaf J A) :
    ((F.sheafAdjunctionContinuous A J K).comp
        (G.sheafAdjunctionContinuous A K L)).unit.app Q ≫
      (sheafPushforwardContinuousComp' e A J K L).hom.app
        ((G.sheafPullback A K L).obj ((F.sheafPullback A J K).obj Q)) =
    (H.sheafAdjunctionContinuous A J L).unit.app Q ≫
      (H.sheafPushforwardContinuous A J L).map
        ((sheafPullbackCompIsoOfSiteIso J K L F G H e A).inv.app Q) := by
  exact unit_conjugateEquiv_symm
    ((F.sheafAdjunctionContinuous A J K).comp (G.sheafAdjunctionContinuous A K L))
    (H.sheafAdjunctionContinuous A J L)
    (sheafPushforwardContinuousComp' e A J K L).hom Q


/-- The same unit compatibility, in the direction of the composite comparison. -/
theorem sheafPullbackCompIsoOfSiteIso_unit_hom
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (L : GrothendieckTopology E) (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ E)
    (e : F ⋙ G ≅ H) (A : Type*) [Category* A]
    [F.IsContinuous J K] [G.IsContinuous K L] [H.IsContinuous J L]
    [HasWeakSheafify K A] [HasWeakSheafify L A]
    [∀ P : Cᵒᵖ ⥤ A, F.op.HasLeftKanExtension P]
    [∀ P : Dᵒᵖ ⥤ A, G.op.HasLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, H.op.HasLeftKanExtension P]
    (Q : Sheaf J A) :
    (H.sheafAdjunctionContinuous A J L).unit.app Q ≫
      (sheafPushforwardContinuousComp' e A J K L).inv.app
        ((H.sheafPullback A J L).obj Q) =
    ((F.sheafAdjunctionContinuous A J K).comp
        (G.sheafAdjunctionContinuous A K L)).unit.app Q ≫
      (G.sheafPushforwardContinuous A K L ⋙ F.sheafPushforwardContinuous A J K).map
        ((sheafPullbackCompIsoOfSiteIso J K L F G H e A).hom.app Q) := by
  exact unit_conjugateEquiv_symm
    (H.sheafAdjunctionContinuous A J L)
    ((F.sheafAdjunctionContinuous A J K).comp (G.sheafAdjunctionContinuous A K L))
    (sheafPushforwardContinuousComp' e A J K L).inv Q

variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  (L : GrothendieckTopology E)
variable (u : C ⥤ D) (v : D ⥤ E)
variable [Functor.IsCocontinuous u J K] [Functor.IsCocontinuous v K L]

section Pushforward

variable {A : Type t} [Category A]

/-- Cocontinuous sheaf pushforward along the identity functor is naturally isomorphic to
the identity on sheaves. -/
noncomputable def sheafPushforwardCocontinuousId (A : Type t) [Category A]
    (J : GrothendieckTopology C)
    [∀ P : Cᵒᵖ ⥤ A, (𝟭 C).op.HasPointwiseRightKanExtension P] :
    (𝟭 C).sheafPushforwardCocontinuous A J J ≅ 𝟭 (Sheaf J A) :=
  Functor.fullyFaithfulCancelRight (sheafToPresheaf J A)
    (((𝟭 C).sheafPushforwardCocontinuousCompSheafToPresheafIso A J J).trans
      ((NatIso.hcomp (Iso.refl (sheafToPresheaf J A))
          ((((𝟭 C).op.ranAdjunction A).ofNatIsoLeft
              (eqToIso Functor.whiskeringLeft_obj_id)).rightAdjointUniq
            (Adjunction.id : 𝟭 (Cᵒᵖ ⥤ A) ⊣ 𝟭 (Cᵒᵖ ⥤ A)))).trans
        (Functor.rightUnitor (sheafToPresheaf J A))))

variable [forall F : Cᵒᵖ ⥤ A, u.op.HasPointwiseRightKanExtension F]
variable [forall F : Dᵒᵖ ⥤ A, v.op.HasPointwiseRightKanExtension F]

/-- A natural isomorphism of cocontinuous functors induces an isomorphism of their sheaf
pushforward functors. -/
noncomputable def sheafPushforwardCocontinuousIso
    {u' : C ⥤ D} (e : u ≅ u')
    [u'.IsCocontinuous J K]
    [forall F : Cᵒᵖ ⥤ A, u'.op.HasPointwiseRightKanExtension F] :
    u.sheafPushforwardCocontinuous A J K ≅
      u'.sheafPushforwardCocontinuous A J K :=
  let ranIso :
      (u.op.ran : (Cᵒᵖ ⥤ A) ⥤ Dᵒᵖ ⥤ A) ≅
        (u'.op.ran : (Cᵒᵖ ⥤ A) ⥤ Dᵒᵖ ⥤ A) :=
    ((u.op.ranAdjunction A).ofNatIsoLeft
        ((whiskeringLeft _ _ _).mapIso (NatIso.op e.symm))).rightAdjointUniq
      (u'.op.ranAdjunction A)
  let uPush := u.sheafPushforwardCocontinuous A J K
  let u'Push := u'.sheafPushforwardCocontinuous A J K
  let presheafIso :
      uPush ⋙ sheafToPresheaf K A ≅
        u'Push ⋙ sheafToPresheaf K A :=
    calc
      uPush ⋙ sheafToPresheaf K A ≅ sheafToPresheaf J A ⋙ u.op.ran :=
        u.sheafPushforwardCocontinuousCompSheafToPresheafIso A J K
      _ ≅ sheafToPresheaf J A ⋙ u'.op.ran :=
        isoWhiskerLeft _ ranIso
      _ ≅ u'Push ⋙ sheafToPresheaf K A :=
        (u'.sheafPushforwardCocontinuousCompSheafToPresheafIso A J K).symm
  Functor.fullyFaithfulCancelRight (sheafToPresheaf K A) presheafIso

/-- The cocontinuous sheaf pushforward of a composite is canonically isomorphic to the composite
of the pushforwards. The composite cocontinuity instance is local, following Mathlib's analogous
continuous-pushforward API rather than adding a global composition instance. -/
noncomputable def sheafPushforwardCocontinuousComp
    [forall F : Cᵒᵖ ⥤ A, (u ⋙ v).op.HasPointwiseRightKanExtension F] :
    -- Local instance justification (instance diamond): the result is indexed by the displayed
    -- composite functor, so it must use this canonical composite cocontinuity witness rather
    -- than an unrelated ambient witness for the same functor.
    letI : Functor.IsCocontinuous (u ⋙ v) J L := isCocontinuous_comp u v J K
    u.sheafPushforwardCocontinuous A J K ⋙
      v.sheafPushforwardCocontinuous A K L ≅
        (u ⋙ v).sheafPushforwardCocontinuous A J L :=
  -- Local instance justification (instance diamond): keep construction of the comparison on
  -- the same composite cocontinuity witness that indexes its result type.
  letI : Functor.IsCocontinuous (u ⋙ v) J L := isCocontinuous_comp u v J K
  let uPush := u.sheafPushforwardCocontinuous A J K
  let vPush := v.sheafPushforwardCocontinuous A K L
  let uvPush := (u ⋙ v).sheafPushforwardCocontinuous A J L
  let ranCompIso :
      (u.op.ran : (Cᵒᵖ ⥤ A) ⥤ Dᵒᵖ ⥤ A) ⋙ (v.op.ran : (Dᵒᵖ ⥤ A) ⥤ Eᵒᵖ ⥤ A) ≅
        ((u ⋙ v).op.ran : (Cᵒᵖ ⥤ A) ⥤ Eᵒᵖ ⥤ A) :=
    (((v.op.ranAdjunction A).comp (u.op.ranAdjunction A)).ofNatIsoLeft
      (whiskeringLeftObjCompIso u.op v.op).symm).rightAdjointUniq
      ((u ⋙ v).op.ranAdjunction A)
  let presheafIso :
      (uPush ⋙ vPush) ⋙ sheafToPresheaf L A ≅
        uvPush ⋙ sheafToPresheaf L A :=
    calc
      (uPush ⋙ vPush) ⋙ sheafToPresheaf L A ≅
          uPush ⋙ (vPush ⋙ sheafToPresheaf L A) :=
        Functor.associator _ _ _
      _ ≅ uPush ⋙ (sheafToPresheaf K A ⋙ v.op.ran) :=
        isoWhiskerLeft _ (v.sheafPushforwardCocontinuousCompSheafToPresheafIso A K L)
      _ ≅ (uPush ⋙ sheafToPresheaf K A) ⋙ v.op.ran :=
        (Functor.associator _ _ _).symm
      _ ≅ (sheafToPresheaf J A ⋙ u.op.ran) ⋙ v.op.ran :=
        isoWhiskerRight (u.sheafPushforwardCocontinuousCompSheafToPresheafIso A J K) _
      _ ≅ sheafToPresheaf J A ⋙ (u.op.ran ⋙ v.op.ran) :=
        Functor.associator _ _ _
      _ ≅ sheafToPresheaf J A ⋙ (u ⋙ v).op.ran :=
        isoWhiskerLeft _ ranCompIso
      _ ≅ uvPush ⋙ sheafToPresheaf L A :=
        (u ⋙ v).sheafPushforwardCocontinuousCompSheafToPresheafIso A J L |>.symm
  Functor.fullyFaithfulCancelRight (sheafToPresheaf L A) presheafIso

/-- If a composite is identified with a cocontinuous functor `uv`, the composite pushforward
identifies with the pushforward of `uv`. -/
noncomputable def sheafPushforwardCocontinuousComp'
    {uv : C ⥤ E} (euv : u ⋙ v ≅ uv)
    [uv.IsCocontinuous J L]
    [forall F : Cᵒᵖ ⥤ A, uv.op.HasPointwiseRightKanExtension F] :
    u.sheafPushforwardCocontinuous A J K ⋙
      v.sheafPushforwardCocontinuous A K L ≅
        uv.sheafPushforwardCocontinuous A J L :=
  -- Local instance justification (instance diamond): the intermediate composite comparison
  -- must use the canonical composite witness, independently of the witness attached to `uv`.
  letI : Functor.IsCocontinuous (u ⋙ v) J L := isCocontinuous_comp u v J K
  -- Local instance justification (instance diamond): transport the right-Kan data specifically
  -- across `euv`; an ambient instance for the definitionally equal composite need not be the
  -- transported datum used by this comparison.
  letI : forall F : Cᵒᵖ ⥤ A, (u ⋙ v).op.HasPointwiseRightKanExtension F :=
    fun F => HasPointwiseRightKanExtension.of_iso (NatIso.op euv) (Iso.refl F)
  sheafPushforwardCocontinuousComp J K L u v ≪≫
    sheafPushforwardCocontinuousIso J L (u ⋙ v) euv

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the specified identity comparison gives its defining Ran comparison. -/
theorem sheafPushforwardCocontinuousId_hom [∀ P : Cᵒᵖ ⥤ A, (𝟭 C).op.HasPointwiseRightKanExtension P] (P : Sheaf J A) :
    ((sheafPushforwardCocontinuousId A J).hom.app P).hom =
      (((((𝟭 C).op.ranAdjunction A).ofNatIsoLeft
        (eqToIso whiskeringLeft_obj_id)).rightAdjointUniq Adjunction.id).hom.app P.obj) := by
  rw [sheafPushforwardCocontinuousId, fullyFaithfulCancelRight_hom_app]
  change (sheafToPresheaf J A).map ((sheafToPresheaf J A).preimage _) = _
  rw [Functor.map_preimage]
  dsimp [Functor.sheafPushforwardCocontinuous]
  simp
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Forgetting transport along a site-functor isomorphism gives the specified Ran comparison. -/
theorem sheafPushforwardCocontinuousIso_hom {u' : C ⥤ D} (e : u ≅ u') [u'.IsCocontinuous J K]
    [∀ P : Cᵒᵖ ⥤ A, u'.op.HasPointwiseRightKanExtension P] (P : Sheaf J A) :
    ((sheafPushforwardCocontinuousIso J K u e).hom.app P).hom =
      (((u.op.ranAdjunction A).ofNatIsoLeft
        ((whiskeringLeft _ _ _).mapIso (NatIso.op e.symm))).rightAdjointUniq
          (u'.op.ranAdjunction A)).hom.app P.obj := by
  rw [sheafPushforwardCocontinuousIso, fullyFaithfulCancelRight_hom_app]
  change (sheafToPresheaf K A).map ((sheafToPresheaf K A).preimage _) = _
  rw [Functor.map_preimage]
  dsimp [Functor.sheafPushforwardCocontinuous]
  simp
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the composition comparison gives the comparison of the composite Ran adjunction. -/
theorem sheafPushforwardCocontinuousComp_hom [∀ P : Cᵒᵖ ⥤ A, (u ⋙ v).op.HasPointwiseRightKanExtension P] (P : Sheaf J A) :
    ((sheafPushforwardCocontinuousComp J K L u v).hom.app P).hom =
      ((((v.op.ranAdjunction A).comp (u.op.ranAdjunction A)).ofNatIsoLeft
        (whiskeringLeftObjCompIso u.op v.op).symm).rightAdjointUniq
          ((u ⋙ v).op.ranAdjunction A)).hom.app P.obj := by
  rw [sheafPushforwardCocontinuousComp, fullyFaithfulCancelRight_hom_app]
  change (sheafToPresheaf L A).map ((sheafToPresheaf L A).preimage _) = _
  rw [Functor.map_preimage]
  dsimp [Functor.sheafPushforwardCocontinuous]
  simp
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The specified identity comparison takes the Ran transpose back to the original morphism. -/
theorem sheafPushforwardCocontinuousId_homEquiv
    [∀ P : Cᵒᵖ ⥤ A, (𝟭 C).op.HasPointwiseRightKanExtension P]
    (P : Sheaf J A) (Q : Cᵒᵖ ⥤ A) (f : (𝟭 C).op ⋙ Q ⟶ P.obj) :
    ((𝟭 C).op.ranAdjunction A).homEquiv Q P.obj f ≫
      ((sheafPushforwardCocontinuousId A J).hom.app P).hom = f := by
  rw [sheafPushforwardCocontinuousId_hom]
  have h := Adjunction.homEquiv_rightAdjointUniq_ofNatIsoLeft
    ((𝟭 C).op.ranAdjunction A) Adjunction.id (eqToIso whiskeringLeft_obj_id) f
  change _ = (𝟙 Q) ≫ (𝟙 Q) ≫ f at h
  simpa only [Category.id_comp] using h
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Transport of the presenting functor commutes with Ran transposition. -/
theorem sheafPushforwardCocontinuousIso_homEquiv
    {u' : C ⥤ D} (e : u ≅ u') [u'.IsCocontinuous J K]
    [∀ P : Cᵒᵖ ⥤ A, u'.op.HasPointwiseRightKanExtension P]
    (P : Sheaf J A) (Q : Dᵒᵖ ⥤ A) (f : u.op ⋙ Q ⟶ P.obj) :
    (u.op.ranAdjunction A).homEquiv Q P.obj f ≫
      ((sheafPushforwardCocontinuousIso J K u e).hom.app P).hom =
    (u'.op.ranAdjunction A).homEquiv Q P.obj
      (((whiskeringLeft _ _ A).mapIso (NatIso.op e.symm)).inv.app Q ≫ f) := by
  rw [sheafPushforwardCocontinuousIso_hom]
  exact Adjunction.homEquiv_rightAdjointUniq_ofNatIsoLeft
    (u.op.ranAdjunction A) (u'.op.ranAdjunction A)
    ((whiskeringLeft _ _ A).mapIso (NatIso.op e.symm)) f
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Two successive Ran transposes agree with the composite transpose under the specified comparison. -/
theorem sheafPushforwardCocontinuousComp_homEquiv
    [∀ P : Cᵒᵖ ⥤ A, (u ⋙ v).op.HasPointwiseRightKanExtension P]
    (P : Sheaf J A) (Q : Eᵒᵖ ⥤ A) (f : (u ⋙ v).op ⋙ Q ⟶ P.obj) :
    (v.op.ranAdjunction A).homEquiv Q _ ((u.op.ranAdjunction A).homEquiv _ P.obj f) ≫
      ((sheafPushforwardCocontinuousComp J K L u v).hom.app P).hom =
    ((u ⋙ v).op.ranAdjunction A).homEquiv Q P.obj f := by
  rw [sheafPushforwardCocontinuousComp_hom]
  have h := Adjunction.homEquiv_rightAdjointUniq_ofNatIsoLeft
    ((v.op.ranAdjunction A).comp (u.op.ranAdjunction A))
    ((u ⋙ v).op.ranAdjunction A) (whiskeringLeftObjCompIso u.op v.op).symm f
  rw [Adjunction.comp_homEquiv] at h
  change (v.op.ranAdjunction A).homEquiv Q _
    ((u.op.ranAdjunction A).homEquiv _ P.obj f) ≫ _ =
      ((u ⋙ v).op.ranAdjunction A).homEquiv Q P.obj (𝟙 _ ≫ f) at h
  simpa only [Category.id_comp] using h
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The internal transported Kan-existence witness gives the same formula as any ambient witness.
Existence is a proposition, so this equality uses proof irrelevance without choosing a new extension. -/
theorem sheafPushforwardCocontinuousComp'_eq
    {uv : C ⥤ E} (euv : u ⋙ v ≅ uv) [uv.IsCocontinuous J L]
    [∀ P : Cᵒᵖ ⥤ A, uv.op.HasPointwiseRightKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, (u ⋙ v).op.HasPointwiseRightKanExtension P] :
    letI : (u ⋙ v).IsCocontinuous J L := isCocontinuous_comp u v J K
    sheafPushforwardCocontinuousComp' (A := A) J K L u v euv =
      sheafPushforwardCocontinuousComp J K L u v ≪≫
        sheafPushforwardCocontinuousIso J L (u ⋙ v) euv := by
  rfl
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The Hom formula for the presented composite, using exactly the Kan instance transported internally.
No pointwise Kan-existence hypothesis for the intermediate composite is required. -/
theorem sheafPushforwardCocontinuousComp'_homEquiv
    {uv : C ⥤ E} (euv : u ⋙ v ≅ uv) [uv.IsCocontinuous J L]
    [∀ P : Cᵒᵖ ⥤ A, uv.op.HasPointwiseRightKanExtension P]
    (P : Sheaf J A) (Q : Eᵒᵖ ⥤ A) (f : (u ⋙ v).op ⋙ Q ⟶ P.obj) :
    (v.op.ranAdjunction A).homEquiv Q _ ((u.op.ranAdjunction A).homEquiv _ P.obj f) ≫
      ((sheafPushforwardCocontinuousComp' J K L u v euv).hom.app P).hom =
    (uv.op.ranAdjunction A).homEquiv Q P.obj
      (((whiskeringLeft _ _ A).mapIso (NatIso.op euv.symm)).inv.app Q ≫ f) := by
  letI : (u ⋙ v).IsCocontinuous J L := isCocontinuous_comp u v J K
  letI : ∀ P : Cᵒᵖ ⥤ A, (u ⋙ v).op.HasPointwiseRightKanExtension P :=
    fun P => HasPointwiseRightKanExtension.of_iso (NatIso.op euv) (Iso.refl P)
  rw [sheafPushforwardCocontinuousComp'_eq]
  change _ ≫ (((sheafPushforwardCocontinuousComp J K L u v).hom.app P).hom ≫
    ((sheafPushforwardCocontinuousIso J L (u ⋙ v) euv).hom.app P).hom) = _
  rw [← Category.assoc, sheafPushforwardCocontinuousComp_homEquiv,
    sheafPushforwardCocontinuousIso_homEquiv]
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Transport along the identity presentation is the identity comparison. -/
theorem sheafPushforwardCocontinuousIso_refl :
    sheafPushforwardCocontinuousIso (A := A) J K u (Iso.refl u) = Iso.refl _ := by
  apply Iso.ext
  apply NatTrans.ext
  funext P
  apply (sheafToPresheaf K A).map_injective
  change ((sheafPushforwardCocontinuousIso J K u (Iso.refl u)).hom.app P).hom = 𝟙 _
  apply Adjunction.homEquiv_hom_ext (u.op.ranAdjunction A) (Y := P.obj)
  intro Q f
  have h := sheafPushforwardCocontinuousIso_homEquiv J K u (Iso.refl u) P Q f
  simpa [Functor.sheafPushforwardCocontinuous] using h
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Successive changes of presentation compose as the specified comparison. -/
theorem sheafPushforwardCocontinuousIso_trans
    {u' u'' : C ⥤ D} (e : u ≅ u') (e' : u' ≅ u'')
    [u'.IsCocontinuous J K] [u''.IsCocontinuous J K]
    [∀ P : Cᵒᵖ ⥤ A, u'.op.HasPointwiseRightKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, u''.op.HasPointwiseRightKanExtension P] :
    sheafPushforwardCocontinuousIso (A := A) J K u (e ≪≫ e') =
      sheafPushforwardCocontinuousIso J K u e ≪≫
        sheafPushforwardCocontinuousIso J K u' e' := by
  apply Iso.ext
  apply NatTrans.ext
  funext P
  apply (sheafToPresheaf K A).map_injective
  change ((sheafPushforwardCocontinuousIso J K u (e ≪≫ e')).hom.app P).hom =
    ((sheafPushforwardCocontinuousIso J K u e).hom.app P).hom ≫
      ((sheafPushforwardCocontinuousIso J K u' e').hom.app P).hom
  apply Adjunction.homEquiv_hom_ext (u.op.ranAdjunction A) (Y := P.obj)
  intro Q f
  rw [sheafPushforwardCocontinuousIso_homEquiv J K u (e ≪≫ e') P Q f,
    ← Category.assoc, sheafPushforwardCocontinuousIso_homEquiv J K u e P Q f,
    sheafPushforwardCocontinuousIso_homEquiv J K u' e' P Q _]
  congr 1
  ext X
  simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The left identity comparison satisfies the unit law for cocontinuous pushforward. -/
theorem sheafPushforwardCocontinuousComp'_id_left
    [∀ P : Cᵒᵖ ⥤ A, (𝟭 C).op.HasPointwiseRightKanExtension P] :
    sheafPushforwardCocontinuousComp' (A := A) J J K (𝟭 C) u (Functor.leftUnitor u) =
      isoWhiskerRight (sheafPushforwardCocontinuousId A J) (u.sheafPushforwardCocontinuous A J K) ≪≫
        Functor.leftUnitor _ := by
  apply Iso.ext
  apply NatTrans.ext
  funext P
  apply (sheafToPresheaf K A).map_injective
  change ((sheafPushforwardCocontinuousComp' J J K (𝟭 C) u (Functor.leftUnitor u)).hom.app P).hom =
    u.op.ran.map ((sheafPushforwardCocontinuousId A J).hom.app P).hom ≫ 𝟙 _
  apply Adjunction.homEquiv_hom_ext ((u.op.ranAdjunction A).comp ((𝟭 C).op.ranAdjunction A)) (Y := P.obj)
  intro Q f
  simp only [Adjunction.comp_homEquiv, Functor.comp_obj, Equiv.trans_apply]
  rw [sheafPushforwardCocontinuousComp'_homEquiv, Category.comp_id,
    ← Adjunction.homEquiv_naturality_right, sheafPushforwardCocontinuousId_homEquiv]
  congr 1
  ext X
  simp
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The right identity comparison satisfies the unit law for cocontinuous pushforward. -/
theorem sheafPushforwardCocontinuousComp'_id_right
    [∀ P : Dᵒᵖ ⥤ A, (𝟭 D).op.HasPointwiseRightKanExtension P] :
    sheafPushforwardCocontinuousComp' (A := A) J K K u (𝟭 D) (Functor.rightUnitor u) =
      isoWhiskerLeft (u.sheafPushforwardCocontinuous A J K) (sheafPushforwardCocontinuousId A K) ≪≫
        Functor.rightUnitor _ := by
  apply Iso.ext
  apply NatTrans.ext
  funext P
  apply (sheafToPresheaf K A).map_injective
  change ((sheafPushforwardCocontinuousComp' J K K u (𝟭 D) (Functor.rightUnitor u)).hom.app P).hom =
    ((sheafPushforwardCocontinuousId A K).hom.app ((u.sheafPushforwardCocontinuous A J K).obj P)).hom ≫ 𝟙 _
  apply Adjunction.homEquiv_hom_ext (((𝟭 D).op.ranAdjunction A).comp (u.op.ranAdjunction A)) (Y := P.obj)
  intro Q f
  simp only [Adjunction.comp_homEquiv, Functor.comp_obj, Equiv.trans_apply]
  erw [sheafPushforwardCocontinuousComp'_homEquiv J K K u (𝟭 D) (Functor.rightUnitor u) P Q f,
    Category.comp_id, sheafPushforwardCocontinuousId_homEquiv K
      ((u.sheafPushforwardCocontinuous A J K).obj P) Q
      ((u.op.ranAdjunction A).homEquiv _ P.obj f)]
  congr 1
  ext X
  simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical composite comparison satisfies the right unit law after transporting its
target along the right unitor. -/
theorem sheafPushforwardCocontinuousComp_id_right
    [∀ P : Dᵒᵖ ⥤ A, (𝟭 D).op.HasPointwiseRightKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, (u ⋙ (𝟭 D)).op.HasPointwiseRightKanExtension P] :
    letI : Functor.IsCocontinuous (u ⋙ (𝟭 D)) J K := isCocontinuous_comp u (𝟭 D) J K
    sheafPushforwardCocontinuousComp (A := A) J K K u (𝟭 D) ≪≫
        sheafPushforwardCocontinuousIso J K (u ⋙ (𝟭 D)) (Functor.rightUnitor u) =
      isoWhiskerLeft (u.sheafPushforwardCocontinuous A J K)
        (sheafPushforwardCocontinuousId A K) ≪≫ Functor.rightUnitor _ := by
  rw [← sheafPushforwardCocontinuousComp'_eq J K K u (𝟭 D) (Functor.rightUnitor u)]
  exact sheafPushforwardCocontinuousComp'_id_right J K u

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical composite comparison satisfies the left unit law after transporting its target
along the left unitor. -/
theorem sheafPushforwardCocontinuousComp_id_left
    [∀ P : Cᵒᵖ ⥤ A, (𝟭 C).op.HasPointwiseRightKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, ((𝟭 C) ⋙ u).op.HasPointwiseRightKanExtension P] :
    letI : Functor.IsCocontinuous ((𝟭 C) ⋙ u) J K := isCocontinuous_comp (𝟭 C) u J J
    sheafPushforwardCocontinuousComp (A := A) J J K (𝟭 C) u ≪≫
        sheafPushforwardCocontinuousIso J K ((𝟭 C) ⋙ u) (Functor.leftUnitor u) =
      isoWhiskerRight (sheafPushforwardCocontinuousId A J)
        (u.sheafPushforwardCocontinuous A J K) ≪≫ Functor.leftUnitor _ := by
  rw [← sheafPushforwardCocontinuousComp'_eq J J K (𝟭 C) u (Functor.leftUnitor u)]
  exact sheafPushforwardCocontinuousComp'_id_left J K u

variable {B : Type u4} [Category.{v4} B]
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The two comparisons for three cocontinuous pushforwards agree, including the presenting associator. -/
theorem sheafPushforwardCocontinuousComp'_assoc
    (M : GrothendieckTopology B) (w : E ⥤ B) [w.IsCocontinuous L M]
    [∀ P : Eᵒᵖ ⥤ A, w.op.HasPointwiseRightKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, (u ⋙ v).op.HasPointwiseRightKanExtension P]
    [∀ P : Dᵒᵖ ⥤ A, (v ⋙ w).op.HasPointwiseRightKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, (u ⋙ (v ⋙ w)).op.HasPointwiseRightKanExtension P] :
    letI : (u ⋙ v).IsCocontinuous J L := isCocontinuous_comp u v J K
    letI : (v ⋙ w).IsCocontinuous K M := isCocontinuous_comp v w K L
    letI : (u ⋙ (v ⋙ w)).IsCocontinuous J M := isCocontinuous_comp u (v ⋙ w) J K
    isoWhiskerRight (sheafPushforwardCocontinuousComp (A := A) J K L u v)
        (w.sheafPushforwardCocontinuous A L M) ≪≫
      sheafPushforwardCocontinuousComp' J L M (u ⋙ v) w (Functor.associator u v w) =
    Functor.associator _ _ _ ≪≫
      isoWhiskerLeft (u.sheafPushforwardCocontinuous A J K)
        (sheafPushforwardCocontinuousComp K L M v w) ≪≫
      sheafPushforwardCocontinuousComp J K M u (v ⋙ w) := by
  letI : (u ⋙ v).IsCocontinuous J L := isCocontinuous_comp u v J K
  letI : (v ⋙ w).IsCocontinuous K M := isCocontinuous_comp v w K L
  letI : (u ⋙ (v ⋙ w)).IsCocontinuous J M := isCocontinuous_comp u (v ⋙ w) J K
  apply Iso.ext
  apply NatTrans.ext
  funext P
  apply (sheafToPresheaf M A).map_injective
  change w.op.ran.map ((sheafPushforwardCocontinuousComp J K L u v).hom.app P).hom ≫
    ((sheafPushforwardCocontinuousComp' J L M (u ⋙ v) w (Functor.associator u v w)).hom.app P).hom =
      𝟙 _ ≫ ((sheafPushforwardCocontinuousComp K L M v w).hom.app
        ((u.sheafPushforwardCocontinuous A J K).obj P)).hom ≫
          ((sheafPushforwardCocontinuousComp J K M u (v ⋙ w)).hom.app P).hom
  apply Adjunction.homEquiv_hom_ext
    ((w.op.ranAdjunction A).comp ((v.op.ranAdjunction A).comp (u.op.ranAdjunction A))) (Y := P.obj)
  intro Q f
  simp only [Adjunction.comp_homEquiv, Functor.comp_obj, Equiv.trans_apply, Category.id_comp]
  erw [← Category.assoc, ← Adjunction.homEquiv_naturality_right,
    sheafPushforwardCocontinuousComp_homEquiv J K L u v P (w.op ⋙ Q) f,
    sheafPushforwardCocontinuousComp'_homEquiv J L M (u ⋙ v) w
      (Functor.associator u v w) P Q f,
    ← Category.assoc, sheafPushforwardCocontinuousComp_homEquiv K L M v w
      ((u.sheafPushforwardCocontinuous A J K).obj P) Q
      ((u.op.ranAdjunction A).homEquiv _ P.obj f),
    sheafPushforwardCocontinuousComp_homEquiv J K M u (v ⋙ w) P Q f]
  congr 1
  ext X
  simp


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Changing the presentation of a composite commutes with its pushforward comparison. -/
theorem sheafPushforwardCocontinuousComp'_trans
    {uv uv' : C ⥤ E} (euv : u ⋙ v ≅ uv) (e : uv ≅ uv')
    [uv.IsCocontinuous J L] [uv'.IsCocontinuous J L]
    [∀ P : Cᵒᵖ ⥤ A, uv.op.HasPointwiseRightKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, uv'.op.HasPointwiseRightKanExtension P] :
    sheafPushforwardCocontinuousComp' (A := A) J K L u v (euv ≪≫ e) =
      sheafPushforwardCocontinuousComp' J K L u v euv ≪≫
        sheafPushforwardCocontinuousIso J L uv e := by
  letI : (u ⋙ v).IsCocontinuous J L := isCocontinuous_comp u v J K
  letI : ∀ P : Cᵒᵖ ⥤ A, (u ⋙ v).op.HasPointwiseRightKanExtension P :=
    fun P => HasPointwiseRightKanExtension.of_iso (NatIso.op euv) (Iso.refl P)
  erw [sheafPushforwardCocontinuousComp'_eq J K L u v (euv ≪≫ e),
    sheafPushforwardCocontinuousComp'_eq J K L u v euv,
    sheafPushforwardCocontinuousIso_trans J L (u ⋙ v) euv e]
  exact (Iso.trans_assoc _ _ _).symm
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Changing the first site functor commutes with the specified presented composition comparison. -/
theorem sheafPushforwardCocontinuousComp'_whiskerRight
    {u' : C ⥤ D} {uv : C ⥤ E} (e : u ≅ u') (euv : u' ⋙ v ≅ uv)
    [u'.IsCocontinuous J K] [uv.IsCocontinuous J L]
    [∀ P : Cᵒᵖ ⥤ A, u'.op.HasPointwiseRightKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, uv.op.HasPointwiseRightKanExtension P] :
    isoWhiskerRight (sheafPushforwardCocontinuousIso (A := A) J K u e)
        (v.sheafPushforwardCocontinuous A K L) ≪≫
      sheafPushforwardCocontinuousComp' J K L u' v euv =
    sheafPushforwardCocontinuousComp' J K L u v (isoWhiskerRight e v ≪≫ euv) := by
  apply Iso.ext
  apply NatTrans.ext
  funext P
  apply (sheafToPresheaf L A).map_injective
  change v.op.ran.map ((sheafPushforwardCocontinuousIso J K u e).hom.app P).hom ≫
    ((sheafPushforwardCocontinuousComp' J K L u' v euv).hom.app P).hom =
      ((sheafPushforwardCocontinuousComp' J K L u v (isoWhiskerRight e v ≪≫ euv)).hom.app P).hom
  apply Adjunction.homEquiv_hom_ext
    ((v.op.ranAdjunction A).comp (u.op.ranAdjunction A)) (Y := P.obj)
  intro Q f
  simp only [Adjunction.comp_homEquiv, Functor.comp_obj, Equiv.trans_apply]
  erw [← Category.assoc, ← Adjunction.homEquiv_naturality_right,
    sheafPushforwardCocontinuousIso_homEquiv J K u e P (v.op ⋙ Q) f,
    sheafPushforwardCocontinuousComp'_homEquiv J K L u' v euv P Q _,
    sheafPushforwardCocontinuousComp'_homEquiv J K L u v (isoWhiskerRight e v ≪≫ euv) P Q f]
  congr 1
  ext X
  simp
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Changing the second site functor commutes with the specified presented composition comparison. -/
theorem sheafPushforwardCocontinuousComp'_whiskerLeft
    {v' : D ⥤ E} {uv : C ⥤ E} (e : v ≅ v') (euv : u ⋙ v' ≅ uv)
    [v'.IsCocontinuous K L] [uv.IsCocontinuous J L]
    [∀ P : Dᵒᵖ ⥤ A, v'.op.HasPointwiseRightKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, uv.op.HasPointwiseRightKanExtension P] :
    isoWhiskerLeft (u.sheafPushforwardCocontinuous A J K)
        (sheafPushforwardCocontinuousIso K L v e) ≪≫
      sheafPushforwardCocontinuousComp' J K L u v' euv =
    sheafPushforwardCocontinuousComp' J K L u v (isoWhiskerLeft u e ≪≫ euv) := by
  apply Iso.ext
  apply NatTrans.ext
  funext P
  apply (sheafToPresheaf L A).map_injective
  change ((sheafPushforwardCocontinuousIso K L v e).hom.app
    ((u.sheafPushforwardCocontinuous A J K).obj P)).hom ≫
    ((sheafPushforwardCocontinuousComp' J K L u v' euv).hom.app P).hom =
      ((sheafPushforwardCocontinuousComp' J K L u v (isoWhiskerLeft u e ≪≫ euv)).hom.app P).hom
  apply Adjunction.homEquiv_hom_ext
    ((v.op.ranAdjunction A).comp (u.op.ranAdjunction A)) (Y := P.obj)
  intro Q f
  simp only [Adjunction.comp_homEquiv, Functor.comp_obj, Equiv.trans_apply]
  erw [← Category.assoc, sheafPushforwardCocontinuousIso_homEquiv K L v e
    ((u.sheafPushforwardCocontinuous A J K).obj P) Q ((u.op.ranAdjunction A).homEquiv _ P.obj f),
    ← Adjunction.homEquiv_naturality_left,
    sheafPushforwardCocontinuousComp'_homEquiv J K L u v' euv P Q _,
    sheafPushforwardCocontinuousComp'_homEquiv J K L u v (isoWhiskerLeft u e ≪≫ euv) P Q f]
  congr 1
  ext X
  simp


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Associativity for arbitrary presented composites whose site-functor comparisons commute.
All intermediate Kan witnesses are transported from the displayed presentations. -/
theorem sheafPushforwardCocontinuousComp'_assoc_presented
    (M : GrothendieckTopology B) (w : E ⥤ B) [w.IsCocontinuous L M]
    [∀ P : Eᵒᵖ ⥤ A, w.op.HasPointwiseRightKanExtension P]
    {uv : C ⥤ E} {vw : D ⥤ B} {uvw : C ⥤ B}
    [uv.IsCocontinuous J L] [vw.IsCocontinuous K M] [uvw.IsCocontinuous J M]
    [∀ P : Cᵒᵖ ⥤ A, uv.op.HasPointwiseRightKanExtension P]
    [∀ P : Dᵒᵖ ⥤ A, vw.op.HasPointwiseRightKanExtension P]
    [∀ P : Cᵒᵖ ⥤ A, uvw.op.HasPointwiseRightKanExtension P]
    (euv : u ⋙ v ≅ uv) (evw : v ⋙ w ≅ vw)
    (eleft : uv ⋙ w ≅ uvw) (eright : u ⋙ vw ≅ uvw)
    (h : isoWhiskerRight euv w ≪≫ eleft =
      Functor.associator u v w ≪≫ isoWhiskerLeft u evw ≪≫ eright) :
    isoWhiskerRight (sheafPushforwardCocontinuousComp' (A := A) J K L u v euv)
        (w.sheafPushforwardCocontinuous A L M) ≪≫
      sheafPushforwardCocontinuousComp' J L M uv w eleft =
    Functor.associator _ _ _ ≪≫
      isoWhiskerLeft (u.sheafPushforwardCocontinuous A J K)
        (sheafPushforwardCocontinuousComp' K L M v w evw) ≪≫
      sheafPushforwardCocontinuousComp' J K M u vw eright := by
  letI : (u ⋙ v).IsCocontinuous J L := isCocontinuous_comp u v J K
  letI : (v ⋙ w).IsCocontinuous K M := isCocontinuous_comp v w K L
  letI : (u ⋙ (v ⋙ w)).IsCocontinuous J M := isCocontinuous_comp u (v ⋙ w) J K
  letI : ∀ P : Cᵒᵖ ⥤ A, (u ⋙ v).op.HasPointwiseRightKanExtension P :=
    fun P => HasPointwiseRightKanExtension.of_iso (NatIso.op euv) (Iso.refl P)
  letI : ∀ P : Dᵒᵖ ⥤ A, (v ⋙ w).op.HasPointwiseRightKanExtension P :=
    fun P => HasPointwiseRightKanExtension.of_iso (NatIso.op evw) (Iso.refl P)
  letI : ∀ P : Cᵒᵖ ⥤ A, (u ⋙ (v ⋙ w)).op.HasPointwiseRightKanExtension P :=
    fun P => HasPointwiseRightKanExtension.of_iso
      (NatIso.op (isoWhiskerLeft u evw ≪≫ eright)) (Iso.refl P)
  have hw := sheafPushforwardCocontinuousComp'_whiskerLeft (A := A)
    J K M u (v ⋙ w) evw eright
  rw [sheafPushforwardCocontinuousComp'_eq J K M u (v ⋙ w)
    (isoWhiskerLeft u evw ≪≫ eright)] at hw
  rw [sheafPushforwardCocontinuousComp'_eq J K L u v euv,
    isoWhiskerRight_trans, Iso.trans_assoc,
    sheafPushforwardCocontinuousComp'_whiskerRight J L M (u ⋙ v) w euv eleft, h,
    sheafPushforwardCocontinuousComp'_trans J L M (u ⋙ v) w
      (Functor.associator u v w) (isoWhiskerLeft u evw ≪≫ eright),
    ← Iso.trans_assoc, sheafPushforwardCocontinuousComp'_assoc J K L u v M w,
    sheafPushforwardCocontinuousComp'_eq K L M v w evw, isoWhiskerLeft_trans]
  simp only [Iso.trans_assoc]
  rw [← hw]

end Pushforward

section SheafificationMate
variable [HasWeakSheafify J (Type t)]
variable [∀ P : Cᵒᵖ ⥤ Type t, u.op.HasPointwiseRightKanExtension P]
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The cocontinuous sheaf adjunction transposes by sheafification followed by the Ran adjunction. -/
theorem sheafPullbackCocontinuousAdjunction_homEquiv_hom
    (P : Sheaf K (Type t)) (Q : Sheaf J (Type t))
    (f : (u.sheafPullbackCocontinuous (Type t) J K).obj P ⟶ Q) :
    ((u.sheafPullbackCocontinuousAdjunction J K).homEquiv P Q f).hom =
      (u.op.ranAdjunction (Type t)).homEquiv P.obj Q.obj
        ((sheafificationAdjunction J (Type t)).homEquiv (u.op ⋙ P.obj) Q f) := by
  erw [sheafPullbackCocontinuousAdjunction,
    Adjunction.restrictFullyFaithful_homEquiv_apply]
  change (sheafToPresheaf K (Type t)).map
    ((fullyFaithfulSheafToPresheaf K (Type t)).preimage _) = _
  erw [Functor.FullyFaithful.map_preimage]
  dsimp
  simp only [Functor.map_id, Category.id_comp]
  change (u.op.ranAdjunction (Type t)).unit.app P.obj ≫
    u.op.ran.map (toSheafify J (u.op ⋙ P.obj)) ≫ u.op.ran.map f.hom =
      (u.op.ranAdjunction (Type t)).unit.app P.obj ≫
        u.op.ran.map (toSheafify J (u.op ⋙ P.obj) ≫ f.hom)
  simp only [Functor.map_comp]

variable (g : C ⥤ C) [g.IsCocontinuous J J]
variable [∀ P : Cᵒᵖ ⥤ Type t, g.op.HasPointwiseRightKanExtension P]
variable [∀ P : Cᵒᵖ ⥤ Type t, (𝟭 C).op.HasPointwiseRightKanExtension P]
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The specified Ran identity comparison is the mate of the sheafification identity comparison.
The right side is the inverse sheafification comparison followed by the given morphism. -/
theorem sheafPushforwardCocontinuousId_sheafification_homEquiv
    (e : g ≅ 𝟭 C) (P Q : Sheaf J (Type t))
    (f : (g.sheafPullbackCocontinuous (Type t) J J).obj P ⟶ Q) :
    (g.sheafPullbackCocontinuousAdjunction J J).homEquiv P Q f ≫
      (sheafPushforwardCocontinuousIso J J g e ≪≫
        sheafPushforwardCocontinuousId (Type t) J).hom.app Q =
    (sheafificationIso P).hom ≫ (presheafToSheaf J (Type t)).map
      (((whiskeringLeft _ _ (Type t)).mapIso (NatIso.op e)).hom.app P.obj) ≫ f := by
  apply (sheafToPresheaf J (Type t)).map_injective
  change ((g.sheafPullbackCocontinuousAdjunction J J).homEquiv P Q f).hom ≫
    (((sheafPushforwardCocontinuousIso J J g e).hom.app Q).hom ≫
      ((sheafPushforwardCocontinuousId (Type t) J).hom.app Q).hom) = _
  erw [sheafPullbackCocontinuousAdjunction_homEquiv_hom]
  erw [← Category.assoc, sheafPushforwardCocontinuousIso_homEquiv J J g e Q P.obj _,
    sheafPushforwardCocontinuousId_homEquiv J Q P.obj _]
  change _ ≫ ((sheafificationAdjunction J (Type t)).homEquiv _ Q f) =
    (sheafificationIso P).hom.hom ≫
      ((presheafToSheaf J (Type t)).map _).hom ≫ f.hom
  erw [Adjunction.homEquiv_unit]
  simp only [sheafificationIso_hom_hom, isoSheafify_hom]
  change (((whiskeringLeft _ _ (Type t)).mapIso (NatIso.op e)).hom.app P.obj) ≫
    toSheafify J (g.op ⋙ P.obj) ≫ f.hom =
      toSheafify J P.obj ≫ sheafifyMap J
        (((whiskeringLeft _ _ (Type t)).mapIso (NatIso.op e)).hom.app P.obj) ≫ f.hom
  exact toSheafify_naturality_assoc J _ f.hom
end SheafificationMate


section Pullback

variable {A : Type t} [Category A]
variable [Functor.IsContinuous u J K] [Functor.IsContinuous v K L]
variable [forall F : Cᵒᵖ ⥤ A, u.op.HasLeftKanExtension F]
variable [forall F : Dᵒᵖ ⥤ A, v.op.HasLeftKanExtension F]
variable [HasWeakSheafify K A] [HasWeakSheafify L A]

/-- The sheaf pullback attached to a composite of continuous functors is canonically the composite
of the corresponding sheaf pullbacks. Compatibility alias for
`sheafPullbackCompIsoOfSiteIso`, with its unit specifications. -/
noncomputable abbrev sheafPullbackComp'
    {uv : C ⥤ E} (euv : u ⋙ v ≅ uv)
    [Functor.IsContinuous uv J L]
    [forall F : Cᵒᵖ ⥤ A, uv.op.HasLeftKanExtension F] :
    u.sheafPullback A J K ⋙ v.sheafPullback A K L ≅
      uv.sheafPullback A J L :=
  CategoryTheory.Functor.sheafPullbackCompIsoOfSiteIso J K L u v uv euv A

end Pullback

namespace ContinuousSquare

variable {C' : Type u1} [Category.{v1} C']
variable {C : Type u2} [Category.{v2} C]
variable {D' : Type u3} [Category.{v3} D']
variable {D : Type u4} [Category.{v4} D]

variable {J' : GrothendieckTopology C'} {J : GrothendieckTopology C}
variable {K' : GrothendieckTopology D'} {K : GrothendieckTopology D}

variable {u' : D' ⥤ C'} {u : D ⥤ C} {v' : C' ⥤ C} {v : D' ⥤ D}

variable [Functor.IsContinuous u K J] [Functor.IsContinuous u' K' J']
variable [Functor.IsContinuous v K' K] [Functor.IsContinuous v' J' J]

/-- A strictly commutative square of continuous site functors induces the canonical comparison
between the two composites of sheaf pushforwards. -/
@[stacks 0FN7 "continuous-square pushforward comparison"]
noncomputable def pushforwardIso (A : Type t) [Category A]
    (hcomm : v ⋙ u = u' ⋙ v') :
    v'.sheafPushforwardContinuous A J' J ⋙
        u'.sheafPushforwardContinuous A K' J' ≅
      u.sheafPushforwardContinuous A K J ⋙
        v.sheafPushforwardContinuous A K' K :=
  -- Local instance justification (defeq pin): pin continuity of `v ⋙ u` to `Functor.isContinuous_comp v u K' K J` so transport along `hcomm.symm` in `sheafPushforwardContinuousComp'` matches the composite comparison on the right.
  letI : Functor.IsContinuous (v ⋙ u) K' J :=
    Functor.isContinuous_comp v u K' K J
  (Functor.sheafPushforwardContinuousComp'
    (eqToIso hcomm.symm) A K' J' J) ≪≫
      (Functor.sheafPushforwardContinuousComp v u A K' K J).symm

section Pullback

/-- The factorwise left-adjoint mate of `pushforwardIso`, expressed as a comparison between
the corresponding composites of sheaf pullbacks. -/
@[stacks 0FN7 "continuous-square pullback comparison"]
noncomputable def pullbackIso (A : Type t) [Category A]
    [∀ P : Dᵒᵖ ⥤ A, u.op.HasLeftKanExtension P]
    [∀ P : D'ᵒᵖ ⥤ A, u'.op.HasLeftKanExtension P]
    [∀ P : D'ᵒᵖ ⥤ A, v.op.HasLeftKanExtension P]
    [∀ P : C'ᵒᵖ ⥤ A, v'.op.HasLeftKanExtension P]
    [HasWeakSheafify J A] [HasWeakSheafify J' A] [HasWeakSheafify K A]
    (hcomm : v ⋙ u = u' ⋙ v') :
    u'.sheafPullback A K' J' ⋙ v'.sheafPullback A J' J ≅
      v.sheafPullback A K' K ⋙ u.sheafPullback A K J :=
  Adjunction.leftAdjointUniq
    ((Adjunction.comp
        (u'.sheafAdjunctionContinuous A K' J')
        (v'.sheafAdjunctionContinuous A J' J)).ofNatIsoRight
      (pushforwardIso (u := u) (u' := u') (v := v) (v' := v') A hcomm))
    (Adjunction.comp
      (v.sheafAdjunctionContinuous A K' K)
      (u.sheafAdjunctionContinuous A K J))

end Pullback

end ContinuousSquare

end CategoryTheory.Functor
