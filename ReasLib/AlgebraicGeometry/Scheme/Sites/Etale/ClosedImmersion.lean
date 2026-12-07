module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ClosedImmersion.Complement
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AbelianSupport
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Extension

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

@[expose] public section

universe u v w

namespace AlgebraicGeometry.Scheme.Etale

/-- The stalk of the small-étale pushforward of a sheaf of sets along a closed
immersion at a geometric point outside the closed image is equivalent to
the singleton type `PUnit`. -/
theorem stalk_pushforward_closedImmersion_outside
    {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (G : Sheaf Z.smallEtaleTopology (Type u))
    (xbar : Scheme.GeometricPoint X)
    (h_mem : xbar.image ∉ Set.range i.base) :
    Nonempty
      (stalk xbar
          (((Scheme.smallEtalePullback i).sheafPushforwardContinuous
              (Type u) X.smallEtaleTopology Z.smallEtaleTopology).obj G).1 ≃
        PUnit) := sorry

/-- A geometric lift through a closed immersion identifies the stalk of the
small-étale pushforward of a sheaf of sets with its stalk at the lifted
geometric point. -/
theorem stalk_pushforward_closedImmersion_inside
    {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (G : Sheaf Z.smallEtaleTopology (Type u))
    (xbar : Scheme.GeometricPoint X)
    (h_mem : xbar.image ∈ Set.range i.base)
    (s : Spec (.of xbar.K) ⟶ Z)
    (hs : s ≫ i = xbar.hom) :
    Nonempty
      (stalk xbar
          (((Scheme.smallEtalePullback i).sheafPushforwardContinuous
              (Type u) X.smallEtaleTopology Z.smallEtaleTopology).obj G).1 ≃
        stalk (@Scheme.GeometricPoint.of Z xbar.K inferInstance xbar.isAlgClosed s) G.1) := sorry

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- A morphism between base-changed étale objects lifts after replacing its source
by an étale object with the same closed fibre (Stacks, 04FV). -/
instance smallEtalePullback_closedImmersion_isLocallyFull :
    (Scheme.smallEtalePullback i).IsLocallyFull Z.smallEtaleTopology := by
  constructor
  intro U V h
  let F := Scheme.smallEtalePullback i
  obtain ⟨W, a, b, e, ha, hb⟩ :=
    AlgebraicGeometry.Etale.exists_extension_of_closedImmersion i U V h
  let S := (F.imageSieve h).functorPushforward F
  have hsa : S (F.map a) := by
    refine ⟨W, a, 𝟙 _, ⟨b, ?_⟩, by simp⟩
    rw [← ha, hb]
    simp [F]
  have hsid : S (𝟙 (F.obj U)) := by
    have he : e.inv ≫ F.map a = 𝟙 _ := by
      rw [← ha]
      exact e.inv_hom_id
    exact he ▸ S.downward_closed hsa e.inv
  have htop : S = ⊤ := (Sieve.id_mem_iff_eq_top).mp hsid
  change S ∈ Z.smallEtaleTopology _
  rw [htop]
  exact Z.smallEtaleTopology.top_mem _

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Every point of an étale object over the closed subscheme lies in the image
of an étale object lifted from the ambient scheme. The affine lifts are used only
inside this proof; no lift is selected as data. -/
theorem smallEtalePullback_closedImmersion_point (V : Z.Etale) (v : V.left) :
    ∃ (U : X.Etale) (a : (Scheme.smallEtalePullback i).obj U ⟶ V),
      v ∈ Set.range a.left := by
  obtain ⟨O, hO, hvO, _⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X) (x := i (V.hom v))
      (U := ⊤) (Set.mem_univ _)
  letI : IsAffine O := hO
  let ZO := i ⁻¹ᵁ O
  letI : IsAffine ZO := hO.preimage i
  let VO := V.hom ⁻¹ᵁ ZO
  let vO : VO := ⟨v, hvO⟩
  obtain ⟨B, hB, hvB, _⟩ :=
    exists_isAffineOpen_mem_and_subset (X := VO.toScheme) (x := vO)
      (U := ⊤) (Set.mem_univ _)
  letI : IsAffine B := hB
  let j := i ∣_ O
  let g := B.ι ≫ V.hom ∣_ ZO
  haveI : IsClosedImmersion j := inferInstance
  haveI : Etale g := inferInstance
  obtain ⟨T, hT, t, ht, ⟨e⟩⟩ :=
    AlgebraicGeometry.Etale.exists_affine_extension_of_closedImmersion j g
  letI := hT
  letI := ht
  let c : B.toScheme ⟶ T := e.hom.left ≫ pullback.snd j t
  have H : IsPullback g c j t := by
    apply (IsPullback.of_hasPullback j t).of_iso'
      ((Over.forget ZO.toScheme).mapIso e) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · simpa using e.hom.w
    · simp [c]
    · simp
    · simp
  let U : X.Etale := Scheme.Etale.mk (t ≫ O.ι)
  let d : B.toScheme ⟶ Z := g ≫ ZO.ι
  have H' : IsPullback c d (t ≫ O.ι) i := by
    exact H.flip.paste_vert (isPullback_morphismRestrict i O)
  let q : B.toScheme ⟶ V.left := B.ι ≫ VO.ι
  have hq : q ≫ V.hom = d := by
    simpa only [q, d, g, VO, Category.assoc] using
      congrArg (B.ι ≫ ·) (morphismRestrict_ι V.hom ZO).symm
  let a : (Scheme.smallEtalePullback i).obj U ⟶ V :=
    MorphismProperty.Over.homMk (H'.isoPullback.inv ≫ q) (by
      rw [Category.assoc, hq]
      exact H'.isoPullback_inv_snd)
  refine ⟨U, a, ⟨H'.isoPullback.hom ⟨vO, hvB⟩, ?_⟩⟩
  change (H'.isoPullback.hom ≫ H'.isoPullback.inv ≫ q) ⟨vO, hvB⟩ = v
  simp [q, vO]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Base change along a closed immersion is cover-dense on small étale sites. -/
instance smallEtalePullback_closedImmersion_isCoverDense :
    (Scheme.smallEtalePullback i).IsCoverDense Z.smallEtaleTopology where
  is_cover V := by
    let F := Scheme.smallEtalePullback i
    let I := Σ U : X.Etale, (F.obj U ⟶ V)
    let f : ∀ k : I, F.obj k.1 ⟶ V := fun k => k.2
    have hcov : Sieve.ofArrows _ f ∈ Z.smallEtaleTopology V := by
      rw [Scheme.ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
      intro v
      obtain ⟨U, a, hv⟩ := smallEtalePullback_closedImmersion_point i V v
      exact Set.mem_iUnion.mpr ⟨⟨U, a⟩, hv⟩
    apply Z.smallEtaleTopology.superset_covering _ hcov
    apply Sieve.giGenerate.gc.le_iff_le.mpr
    rintro _ _ ⟨k⟩
    exact Presieve.in_coverByImage F (f k)

/-- Direct image along a closed immersion has an actual inverse on morphisms.
It glues the given maps on all base-changed étale objects, using the proved
local fullness and cover-density above. -/
noncomputable def smallEtalePushforward_closedImmersion_fullyFaithful
    (A : Type v) [Category.{w} A] :
    ((Scheme.smallEtalePullback i).sheafPushforwardContinuous
      A X.smallEtaleTopology Z.smallEtaleTopology).FullyFaithful where
  preimage α := ⟨Functor.IsCoverDense.sheafHom α.hom⟩
  map_preimage α := Sheaf.hom_ext (Functor.IsCoverDense.sheafHom_restrict_eq α.hom)
  preimage_map α := Sheaf.hom_ext (Functor.IsCoverDense.sheafHom_eq _ α.hom)

/-- On every arrow from a base-changed étale object, the glued preimage is the
given component map. These equations determine it uniquely by cover-density. -/
theorem smallEtalePushforward_closedImmersion_preimage_restrict
    (A : Type v) [Category.{w} A]
    {F G : Sheaf Z.smallEtaleTopology A}
    (α : ((Scheme.smallEtalePullback i).sheafPushforwardContinuous
        A X.smallEtaleTopology Z.smallEtaleTopology).obj F ⟶
      ((Scheme.smallEtalePullback i).sheafPushforwardContinuous
        A X.smallEtaleTopology Z.smallEtaleTopology).obj G)
    (V : Z.Etale) (U : X.Etale) (q : (Scheme.smallEtalePullback i).obj U ⟶ V) :
    ((smallEtalePushforward_closedImmersion_fullyFaithful i A).preimage α).hom.app
        (op V) ≫ G.1.map q.op =
      F.1.map q.op ≫ α.hom.app (op U) := by
  have he := congr_app (Functor.IsCoverDense.sheafHom_restrict_eq α.hom) (op U)
  change ((smallEtalePushforward_closedImmersion_fullyFaithful i A).preimage α).hom.app
      (op ((Scheme.smallEtalePullback i).obj U)) = α.hom.app (op U) at he
  calc
    _ = F.1.map q.op ≫
        ((smallEtalePushforward_closedImmersion_fullyFaithful i A).preimage α).hom.app
          (op ((Scheme.smallEtalePullback i).obj U)) :=
      (((smallEtalePushforward_closedImmersion_fullyFaithful i A).preimage α).hom.naturality
        q.op).symm
    _ = _ := congrArg (F.1.map q.op ≫ ·) he

/-- A sheaf of sets on the small étale site restricts to the terminal sheaf on the open
complement of a closed immersion. -/
def restrictsToTerminalOnComplement
    [HasWeakSheafify (closedImmersionComplement i).toScheme.smallEtaleTopology (Type u)]
    [∀ P : X.Etaleᵒᵖ ⥤ Type u,
      (Scheme.smallEtalePullback (closedImmersionComplement i).ι).op.HasLeftKanExtension P]
    (F : Sheaf X.smallEtaleTopology (Type u)) : Prop :=
  Nonempty
    (((Scheme.smallEtalePullback (closedImmersionComplement i).ι).sheafPullback
          (Type u) X.smallEtaleTopology
          (closedImmersionComplement i).toScheme.smallEtaleTopology).obj F ≅
      ⊤_ (Sheaf (closedImmersionComplement i).toScheme.smallEtaleTopology (Type u)))

/-- Restriction to the complement of a closed immersion is isomorphic to the terminal
sheaf if and only if the restricted sheaf is terminal. -/
theorem restrictsToTerminalOnComplement_iff
    [HasWeakSheafify (closedImmersionComplement i).toScheme.smallEtaleTopology (Type u)]
    [∀ P : X.Etaleᵒᵖ ⥤ Type u,
      (Scheme.smallEtalePullback (closedImmersionComplement i).ι).op.HasLeftKanExtension P]
    (F : Sheaf X.smallEtaleTopology (Type u)) :
    restrictsToTerminalOnComplement i F ↔
      Nonempty
        (IsTerminal
          (((Scheme.smallEtalePullback (closedImmersionComplement i).ι).sheafPullback
              (Type u) X.smallEtaleTopology
              (closedImmersionComplement i).toScheme.smallEtaleTopology).obj F)) := sorry

/-- Small-étale direct image of sheaves of sets along a closed immersion is full. -/
@[stacks 04CA, instance]
theorem smallEtalePushforward_closedImmersion_type_full :
    (Scheme.smallEtaleDirectImage.{u, u} i).Full :=
  (smallEtalePushforward_closedImmersion_fullyFaithful i (Type u)).full

/-- Small-étale direct image of sheaves of sets along a closed immersion is faithful. -/
@[stacks 04CA, instance]
theorem smallEtalePushforward_closedImmersion_type_faithful :
    (Scheme.smallEtaleDirectImage.{u, u} i).Faithful :=
  (smallEtalePushforward_closedImmersion_fullyFaithful i (Type u)).faithful

/-- The essential image of small-étale set-valued direct image along a closed immersion
consists of sheaves whose restriction to the complement is isomorphic to the terminal sheaf. -/
@[stacks 04CA]
theorem mem_essImage_smallEtalePushforward_closedImmersion_type_iff
    [HasWeakSheafify (closedImmersionComplement i).toScheme.smallEtaleTopology (Type u)]
    [∀ P : X.Etaleᵒᵖ ⥤ Type u,
      (Scheme.smallEtalePullback (closedImmersionComplement i).ι).op.HasLeftKanExtension P]
    (F : Sheaf X.smallEtaleTopology (Type u)) :
    (Scheme.smallEtaleDirectImage.{u, u} i).essImage F ↔
      restrictsToTerminalOnComplement i F := sorry

/-- The canonical counit of small-étale inverse image and direct image for sheaves of
sets along a closed immersion is invertible. -/
@[stacks 04CA, instance]
theorem isIso_counit_smallEtalePushforward_closedImmersion_type
    [HasWeakSheafify Z.smallEtaleTopology (Type u)]
    [∀ P : X.Etaleᵒᵖ ⥤ Type u, (Scheme.smallEtalePullback i).op.HasLeftKanExtension P] :
    IsIso ((Scheme.smallEtalePullback i).sheafAdjunctionContinuous
      (Type u) X.smallEtaleTopology Z.smallEtaleTopology).counit := by
  letI : ((Scheme.smallEtalePullback i).sheafPushforwardContinuous
      (Type u) X.smallEtaleTopology Z.smallEtaleTopology).Full :=
    smallEtalePushforward_closedImmersion_type_full i
  letI : ((Scheme.smallEtalePullback i).sheafPushforwardContinuous
      (Type u) X.smallEtaleTopology Z.smallEtaleTopology).Faithful :=
    smallEtalePushforward_closedImmersion_type_faithful i
  exact Adjunction.counit_isIso_of_R_fully_faithful _

/-- Small-étale direct image of abelian sheaves along a closed immersion is full. -/
@[stacks 04CA, instance]
theorem smallEtalePushforward_closedImmersion_ab_full :
    ((Scheme.smallEtalePullback i).sheafPushforwardContinuous
      AddCommGrpCat.{u} X.smallEtaleTopology Z.smallEtaleTopology).Full :=
  (smallEtalePushforward_closedImmersion_fullyFaithful i AddCommGrpCat.{u}).full

/-- Small-étale direct image of abelian sheaves along a closed immersion is faithful. -/
@[stacks 04CA, instance]
theorem smallEtalePushforward_closedImmersion_ab_faithful :
    ((Scheme.smallEtalePullback i).sheafPushforwardContinuous
      AddCommGrpCat.{u} X.smallEtaleTopology Z.smallEtaleTopology).Faithful :=
  (smallEtalePushforward_closedImmersion_fullyFaithful i AddCommGrpCat.{u}).faithful

/-- The essential image of small-étale abelian direct image along a closed immersion
consists of abelian sheaves whose support is contained in the closed image. -/
@[stacks 04CA]
theorem mem_essImage_smallEtalePushforward_closedImmersion_ab_iff
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    ((Scheme.smallEtalePullback i).sheafPushforwardContinuous
      AddCommGrpCat.{u} X.smallEtaleTopology Z.smallEtaleTopology).essImage F ↔
      abelianSheafSupport F ⊆ Set.range i.base := sorry

/-- The canonical counit of small-étale inverse image and direct image for abelian
sheaves along a closed immersion is invertible. -/
@[stacks 04CA, instance]
theorem isIso_counit_smallEtalePushforward_closedImmersion_ab
    [HasWeakSheafify Z.smallEtaleTopology AddCommGrpCat.{u}]
    [∀ P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
      (Scheme.smallEtalePullback i).op.HasLeftKanExtension P] :
    IsIso ((Scheme.smallEtalePullback i).sheafAdjunctionContinuous
      AddCommGrpCat.{u} X.smallEtaleTopology Z.smallEtaleTopology).counit :=
  Adjunction.counit_isIso_of_R_fully_faithful _

end AlgebraicGeometry.Scheme.Etale
