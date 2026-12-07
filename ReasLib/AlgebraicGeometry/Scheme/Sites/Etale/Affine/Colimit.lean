module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Affine.Small
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Affine.Pullback
public import ReasLib.CategoryTheory.Sites.Cofiltered.ColimitTopology
public import ReasLib.CategoryTheory.Sites.PrecoverageSite
public import ReasLib.CategoryTheory.Sites.Cofiltered.StageFamily.Colimit

/-!
# Affine etale sites in directed inverse systems

This file constructs the affine etale base-change functors and the resulting
explicit cofiltered site diagram for an inverse system with affine transition
morphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme.AffineEtaleColimit

variable {S T : Scheme.{u}}

/-- Mapping a finite presieve preserves finiteness, even when objects are identified. -/
private theorem finite_map_presieve {C E : Type*} [Category C] [Category E]
    (F : C ⥤ E) {X : C} {R : Presieve X} (hR : R.uncurry.Finite) :
    (R.map F).uncurry.Finite := by
  have hmap : (R.map F).uncurry =
      (fun a : Σ Y, Y ⟶ X => ⟨F.obj a.1, F.map a.2⟩) '' R.uncurry := by
    ext a
    constructor
    · rcases a with ⟨Y, g⟩
      rintro ⟨h⟩
      exact ⟨⟨_, _⟩, h, rfl⟩
    · rintro ⟨⟨Z, k⟩, hk, rfl⟩
      exact Presieve.map_map hk
  rw [hmap]
  exact hR.image _

/-- Covering images are invariant under a specified natural isomorphism. -/
private theorem map_cover_of_iso {C E : Type*} [Category C] [Category E]
    (J : GrothendieckTopology E) {F G : C ⥤ E} (e : F ≅ G)
    {X : C} {R : Presieve X} (hR : R.map F ∈ J.toPrecoverage (F.obj X)) :
    R.map G ∈ J.toPrecoverage (G.obj X) := by
  rw [GrothendieckTopology.mem_toPrecoverage_iff,
    Sieve.generate_map_eq_functorPushforward] at hR ⊢
  apply J.superset_covering _ (J.pullback_stable (e.inv.app X) hR)
  rintro Y g ⟨Z, k, l, hk, hg⟩
  refine ⟨Z, k, l ≫ e.hom.app Z, hk, ?_⟩
  calc
    g = (g ≫ e.inv.app X) ≫ e.hom.app X := by simp
    _ = (l ≫ F.map k) ≫ e.hom.app X := by rw [hg]
    _ = (l ≫ e.hom.app Z) ≫ G.map k := by
      rw [Category.assoc, e.hom.naturality, ← Category.assoc]

/-- The specified comparison with ordinary étale pullback shows that affine
étale pullback preserves pullbacks. -/
private theorem baseChange_preservesPullbacks (f : T ⟶ S) [IsAffineHom f] :
    PreservesLimitsOfShape WalkingCospan (AffineEtale.pullback f) := by
  letI : PreservesLimitsOfShape WalkingCospan (AffineEtale.Spec S) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan
      (MorphismProperty.CostructuredArrow.toOver @Etale Scheme.Spec S))
  letI : PreservesFiniteLimits (smallEtalePullback f) :=
    inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.pullback @Etale ⊤ f))
  letI : PreservesLimitsOfShape WalkingCospan
      (AffineEtale.pullback f ⋙ AffineEtale.Spec T) :=
    preservesLimitsOfShape_of_natIso (AffineEtale.pullbackSpecIso f)
  exact preservesLimitsOfShape_of_reflects_of_preserves
    (AffineEtale.pullback f) (AffineEtale.Spec T)

/-- Affine etale base change preserves the selected finite covering families. -/
theorem baseChange_isContinuous (f : T ⟶ S) [IsAffineHom f] :
    Functor.Precoverage.IsContinuous (AffineEtale.pullback f)
      (smallAffineEtalePrecoverage S) (smallAffineEtalePrecoverage T) := by
  letI := baseChange_preservesPullbacks f
  letI : (AffineEtale.Spec S).IsContinuous (AffineEtale.topology S) S.smallEtaleTopology := {
    op_comp_isSheaf_of_types G := by
      apply Sheaf.sheaf_for_finestTopology
      exact ⟨G, rfl⟩ }
  letI : (AffineEtale.Spec S ⋙ smallEtalePullback f).IsContinuous
      (AffineEtale.topology S) T.smallEtaleTopology :=
    Functor.isContinuous_comp _ _ _ S.smallEtaleTopology _
  letI : (AffineEtale.pullback f ⋙ AffineEtale.Spec T).IsContinuous
      (AffineEtale.topology S) T.smallEtaleTopology :=
    Functor.isContinuous_of_iso (AffineEtale.pullbackSpecIso f) _ _
  refine ⟨?_, fun _ _ _ => inferInstance⟩
  intro X R hR
  refine ⟨?_, finite_map_presieve _ hR.2⟩
  rw [GrothendieckTopology.mem_toPrecoverage_iff,
    ← Functor.functorPushforward_mem_iff (AffineEtale.topology T) T.smallEtaleTopology
      (AffineEtale.Spec T), Sieve.generate_map_eq_functorPushforward,
    ← Sieve.functorPushforward_comp]
  exact (CoverPreserving.of_isContinuous
    (AffineEtale.pullback f ⋙ AffineEtale.Spec T) _ _).cover_preserve hR.1

variable {I : Type u} [Preorder I]
variable (D : OrderDual I ⥤ Scheme.{u})
variable [hD : ∀ {i j : I} (hij : i ≤ j), IsAffineHom (D.map (homOfLE hij))]

/-- Actual affine étale pullback between two stages. These functors are
pseudofunctorial, with the canonical comparisons below. -/
noncomputable def actualTransition {i j : I} (h : i ≤ j) :
    (D.obj (OrderDual.toDual i)).AffineEtale ⥤
      (D.obj (OrderDual.toDual j)).AffineEtale :=
  @AffineEtale.pullback _ _ (D.map (homOfLE h)) (hD h)

/-- The unit comparison uses the diagram's identity law and the canonical
pullback projection, rather than an equality of chosen pullback objects. -/
noncomputable def transitionUnit (i : I) :
    actualTransition D (le_refl i) ≅ 𝟭 (D.obj (OrderDual.toDual i)).AffineEtale :=
  AffineEtale.pullbackCongr (by
    change D.map (𝟙 (OrderDual.toDual i)) = 𝟙 _
    exact D.map_id _) ≪≫ AffineEtale.pullbackId _

/-- Composition is compared by the canonical iterated-pullback isomorphism. -/
noncomputable def transitionComp {i j k : I} (h : i ≤ j) (h' : j ≤ k) :
    actualTransition D h ⋙ actualTransition D h' ≅ actualTransition D (h.trans h') := by
  letI : IsAffineHom (D.map (homOfLE h)) := hD h
  letI : IsAffineHom (D.map (homOfLE h')) := hD h'
  exact AffineEtale.pullbackComp (D.map (homOfLE h)) (D.map (homOfLE h')) ≪≫
    @AffineEtale.pullbackCongr (D.obj (OrderDual.toDual i))
      (D.obj (OrderDual.toDual k))
      (D.map (homOfLE h') ≫ D.map (homOfLE h))
      (D.map (homOfLE (h.trans h'))) inferInstance (hD (h.trans h'))
      (by rw [← D.map_comp]; rfl)

/-- The projection of an actual stage pullback to the original affine scheme. -/
noncomputable def transitionFst {i j : I} (h : i ≤ j)
    (X : (D.obj (OrderDual.toDual i)).AffineEtale) :
    Scheme.Spec.obj ((actualTransition D h).obj X).left ⟶ Scheme.Spec.obj X.left :=
  @AffineEtale.pullbackFst _ _ (D.map (homOfLE h)) (hD h) X
set_option backward.isDefEq.respectTransparency false in
/-- The stage unit comparison is its first projection. -/
theorem transitionUnit_hom_left (i : I) (X : (D.obj (OrderDual.toDual i)).AffineEtale) :
    Scheme.Spec.map ((transitionUnit D i).hom.app X).left = transitionFst D (le_refl i) X := by
  letI : IsAffineHom (D.map (𝟙 (OrderDual.toDual i))) := hD (le_refl i)
  change Scheme.Spec.map
      (((AffineEtale.pullbackCongr (D.map_id (OrderDual.toDual i))).hom.app X).left ≫
        ((AffineEtale.pullbackId _).hom.app X).left) = _
  rw [Functor.map_comp, AffineEtale.pullbackId_hom_left]
  exact AffineEtale.pullbackCongr_hom_fst (D.map_id (OrderDual.toDual i)) X
set_option backward.isDefEq.respectTransparency false in
/-- The stage composition comparison preserves the iterated first projection. -/
@[reassoc]
theorem transitionComp_hom_fst {i j k : I} (h : i ≤ j) (h' : j ≤ k)
    (X : (D.obj (OrderDual.toDual i)).AffineEtale) :
    Scheme.Spec.map ((transitionComp D h h').hom.app X).left ≫
        transitionFst D (h.trans h') X =
      transitionFst D h' ((actualTransition D h).obj X) ≫ transitionFst D h X := by
  letI : IsAffineHom (D.map (homOfLE h)) := hD h
  letI : IsAffineHom (D.map (homOfLE h')) := hD h'
  letI : IsAffineHom (D.map (homOfLE (h.trans h'))) := hD (h.trans h')
  change Scheme.Spec.map
      (((AffineEtale.pullbackComp (D.map (homOfLE h)) (D.map (homOfLE h'))).hom.app X).left ≫
        ((AffineEtale.pullbackCongr (show D.map (homOfLE h') ≫ D.map (homOfLE h) =
          D.map (homOfLE (h.trans h')) from by rw [← D.map_comp]; rfl)).hom.app X).left) ≫ _ = _
  dsimp only [transitionFst]
  rw [Functor.map_comp, Category.assoc, AffineEtale.pullbackCongr_hom_fst]
  exact AffineEtale.pullbackComp_hom_fst _ _ X

/-- The stage projection is natural in the affine étale object. -/
@[reassoc]
theorem transitionFst_naturality {i j : I} (h : i ≤ j)
    {X Y : (D.obj (OrderDual.toDual i)).AffineEtale} (a : X ⟶ Y) :
    Scheme.Spec.map ((actualTransition D h).map a).left ≫ transitionFst D h Y =
      transitionFst D h X ≫ Scheme.Spec.map a.left :=
  @AffineEtale.pullback_map_fst _ _ (D.map (homOfLE h)) (hD h) X Y a

set_option backward.isDefEq.respectTransparency false in
/-- Left unit coherence for the specified canonical stage comparisons. -/
theorem transitionUnit_left {i j : I} (h : i ≤ j)
    (X : (D.obj (OrderDual.toDual i)).AffineEtale) :
    (transitionComp D (le_refl i) h).hom.app X =
      (actualTransition D h).map ((transitionUnit D i).hom.app X) := by
  apply AffineEtale.pullbackFst_ext (D.map (homOfLE h))
  change Scheme.Spec.map ((transitionComp D (le_refl i) h).hom.app X).left ≫
      transitionFst D h X =
    Scheme.Spec.map ((actualTransition D h).map ((transitionUnit D i).hom.app X)).left ≫
      transitionFst D h X
  exact (transitionComp_hom_fst D (le_refl i) h X).trans
    ((transitionFst_naturality D h ((transitionUnit D i).hom.app X)).trans
      (congrArg (fun a => transitionFst D h ((actualTransition D (le_refl i)).obj X) ≫ a)
        (transitionUnit_hom_left D i X))).symm

set_option backward.isDefEq.respectTransparency false in
/-- Right unit coherence for the specified canonical stage comparisons. -/
theorem transitionUnit_right {i j : I} (h : i ≤ j)
    (X : (D.obj (OrderDual.toDual i)).AffineEtale) :
    (transitionComp D h (le_refl j)).hom.app X =
      (transitionUnit D j).hom.app ((actualTransition D h).obj X) := by
  apply AffineEtale.pullbackFst_ext (D.map (homOfLE h))
  change Scheme.Spec.map ((transitionComp D h (le_refl j)).hom.app X).left ≫
      transitionFst D h X =
    Scheme.Spec.map ((transitionUnit D j).hom.app ((actualTransition D h).obj X)).left ≫
      transitionFst D h X
  rw [transitionComp_hom_fst, transitionUnit_hom_left]

set_option backward.isDefEq.respectTransparency false in
/-- Associativity coherence for the canonical iterated-pullback comparisons. -/
theorem transitionComp_assoc {i j k l : I} (h : i ≤ j) (h' : j ≤ k) (h'' : k ≤ l)
    (X : (D.obj (OrderDual.toDual i)).AffineEtale) :
    (actualTransition D h'').map ((transitionComp D h h').hom.app X) ≫
        (transitionComp D (h.trans h') h'').hom.app X =
      (transitionComp D h' h'').hom.app ((actualTransition D h).obj X) ≫
        (transitionComp D h (h'.trans h'')).hom.app X := by
  apply AffineEtale.pullbackFst_ext (D.map (homOfLE ((h.trans h').trans h'')))
  change Scheme.Spec.map
      (((actualTransition D h'').map ((transitionComp D h h').hom.app X)).left ≫
        ((transitionComp D (h.trans h') h'').hom.app X).left) ≫
      transitionFst D ((h.trans h').trans h'') X =
    Scheme.Spec.map
      (((transitionComp D h' h'').hom.app ((actualTransition D h).obj X)).left ≫
        ((transitionComp D h (h'.trans h'')).hom.app X).left) ≫
      transitionFst D (h.trans (h'.trans h'')) X
  simp only [Functor.map_comp, Category.assoc, transitionComp_hom_fst,
    transitionComp_hom_fst_assoc, transitionFst_naturality_assoc]
  rfl

/-- The coherent diagram instantiated with actual affine étale pullbacks.
Only the coherence laws are proof fields; every comparison map is specified. -/
noncomputable def coherentDiagram : CoherentPreorderDiagram.{u, u + 1, u} I where
  category i := Cat.of (D.obj (OrderDual.toDual i)).AffineEtale
  transition := actualTransition D
  unit := transitionUnit D
  comp := transitionComp D
  unit_left := transitionUnit_left D
  unit_right := transitionUnit_right D
  assoc := transitionComp_assoc D

/-- A strict stage consists of a compatible family of actual pullbacks on the
upper set of the stage. -/
abbrev Stage (i : I) := (coherentDiagram D).Split i

/-- Evaluation recovers the original affine étale stage, with an explicit
inverse given by the canonical family of pullbacks of an object. -/
noncomputable def stageEquivalence (i : I) :
    Stage D i ≌ (D.obj (OrderDual.toDual i)).AffineEtale :=
  (coherentDiagram D).splitEquivalence i

local instance stage_hasPullbacks (i : I) : HasPullbacks (Stage D i) :=
  Adjunction.hasLimitsOfShape_of_equivalence (stageEquivalence D i).functor

/-- Strict transition by restriction of a compatible family. -/
noncomputable def stageMap {i j : (OrderDual I)ᵒᵖ} (a : i ⟶ j) :
    Stage D i.unop.ofDual ⥤ Stage D j.unop.ofDual :=
  CoherentPreorderDiagram.Split.restrict (leOfHom a.unop)

/-- Restriction to the same upper set is strictly the identity. -/
theorem stageMap_id (i : (OrderDual I)ᵒᵖ) :
    (stageMap D (𝟙 i)).toCatHom = 𝟙 (Cat.of (Stage D i.unop.ofDual)) := rfl

/-- Successive restrictions compose strictly, without converting a natural
isomorphism into an equality of functors. -/
theorem stageMap_comp {i j k : (OrderDual I)ᵒᵖ} (a : i ⟶ j) (b : j ⟶ k) :
    (stageMap D (a ≫ b)).toCatHom =
      (stageMap D a).toCatHom ≫ (stageMap D b).toCatHom := rfl

/-- The genuine strict `Cat`-valued replacement of the actual pullback diagram. -/
noncomputable def stageDiagram : (OrderDual I)ᵒᵖ ⥤ Cat.{u, u + 1} where
  obj i := Cat.of (Stage D i.unop.ofDual)
  map a := (stageMap D a).toCatHom
  map_id := stageMap_id D
  map_comp := stageMap_comp D

/-- Evaluation intertwines the strict transition and the original pullback. -/
noncomputable def stageComparison {i j : (OrderDual I)ᵒᵖ} (a : i ⟶ j) :
    (stageEquivalence D i.unop.ofDual).functor ⋙
        actualTransition D (leOfHom a.unop) ≅
      stageMap D a ⋙ (stageEquivalence D j.unop.ofDual).functor :=
  CoherentPreorderDiagram.Split.evaluationComparison
    (P := coherentDiagram D) (i := i.unop.ofDual) (j := j.unop.ofDual)
    (leOfHom a.unop)

/-- Every selected affine etale covering family is finite. -/
theorem precoverage_finite (S : Scheme.{u}) {U : S.AffineEtale} {R : Presieve U} :
    R ∈ smallAffineEtalePrecoverage S U →
      R ∈ Precoverage.finite S.AffineEtale U := fun h => h.2

/-- The selected finite affine etale precoverage contains singleton
isomorphisms. -/
theorem precoverage_hasIsos (S : Scheme.{u}) :
    (smallAffineEtalePrecoverage S).HasIsos := by
  rw [← smallAffineEtalePretopology_toPrecoverage]
  infer_instance

/-- Members of selected finite affine etale covers admit pullbacks. -/
theorem precoverage_hasPullbacks (S : Scheme.{u}) :
    (smallAffineEtalePrecoverage S).HasPullbacks := by
  rw [← smallAffineEtalePretopology_toPrecoverage]
  infer_instance

/-- Selected finite affine etale covers are stable under arrowwise
refinement. -/
theorem precoverage_isStableUnderBind (S : Scheme.{u}) :
    (smallAffineEtalePrecoverage S).IsStableUnderBind := by
  rw [← smallAffineEtalePretopology_toPrecoverage]
  infer_instance

/-- Selected finite affine etale covers are stable under chosen pullback
families. -/
theorem precoverage_isStableUnderPullbackArrows (S : Scheme.{u}) :
    (smallAffineEtalePrecoverage S).IsStableUnderPullbackArrows := by
  rw [← smallAffineEtalePretopology_toPrecoverage]
  infer_instance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Affine étale inverse image is left exact by comparison with the ordinary
small étale sites. Representable flatness of the affine site functor is not
required (and does not hold over a general base). -/
theorem baseChange_isExact (f : T ⟶ S) [IsAffineHom f]
    [HasWeakSheafify (smallAffineEtalePrecoverage T).toGrothendieck (Type (u + 1))]
    [∀ P : S.AffineEtaleᵒᵖ ⥤ Type (u + 1),
      (AffineEtale.pullback f).op.HasLeftKanExtension P] :
    IsExactMorphismOfSites (smallAffineEtalePrecoverage S).toGrothendieck
      (smallAffineEtalePrecoverage T).toGrothendieck
      (AffineEtale.pullback f) := by
  let F := AffineEtale.pullback f
  let G := AffineEtale.Spec T
  let H := AffineEtale.Spec S
  let U := smallEtalePullback f
  let J := (smallAffineEtalePrecoverage S).toGrothendieck
  let K := (smallAffineEtalePrecoverage T).toGrothendieck
  let L := T.smallEtaleTopology
  let M := S.smallEtaleTopology
  let A := Type (u + 1)
  letI := precoverage_hasPullbacks S
  letI := precoverage_hasPullbacks T
  letI := precoverage_isStableUnderPullbackArrows S
  letI := precoverage_isStableUnderPullbackArrows T
  letI : F.IsContinuous J K :=
    Functor.Precoverage.IsContinuous.toContinuous (baseChange_isContinuous f)
  letI : G.IsDenseSubsite K L := by
    dsimp [G, K, L]
    rw [← smallAffineEtaleTopology_def T]
    infer_instance
  letI : H.IsDenseSubsite J M := by
    dsimp [H, J, M]
    rw [← smallAffineEtaleTopology_def S]
    infer_instance
  letI : G.IsContinuous K L := by
    dsimp [G, K, L]
    rw [← smallAffineEtaleTopology_def T]
    constructor
    intro Q
    apply Sheaf.sheaf_for_finestTopology
    exact ⟨Q, rfl⟩
  letI : H.IsContinuous J M := by
    dsimp [H, J, M]
    rw [← smallAffineEtaleTopology_def S]
    constructor
    intro Q
    apply Sheaf.sheaf_for_finestTopology
    exact ⟨Q, rfl⟩
  letI : (G.sheafPullback A K L).IsEquivalence :=
    (G.sheafAdjunctionContinuous A K L).isEquivalence_left_of_isEquivalence_right
  letI : (H.sheafPullback A J M).IsEquivalence :=
    (H.sheafAdjunctionContinuous A J M).isEquivalence_left_of_isEquivalence_right
  letI : (F ⋙ G).IsContinuous J L := Functor.isContinuous_comp _ _ _ K _
  letI : (H ⋙ U).IsContinuous J L := Functor.isContinuous_comp _ _ _ M _
  let e : F ⋙ G ≅ H ⋙ U := (AffineEtale.pullbackSpecIso f).symm
  let e' : (F ⋙ G).sheafPullback A J L ≅ (H ⋙ U).sheafPullback A J L :=
    Adjunction.leftAdjointUniq
      ((F ⋙ G).sheafAdjunctionContinuous A J L)
      (((H ⋙ U).sheafAdjunctionContinuous A J L).ofNatIsoRight
        (Functor.sheafPushforwardContinuousIso e A J L).symm)
  let eHU : (H ⋙ U).sheafPullback A J L ≅
      H.sheafPullback A J M ⋙ U.sheafPullback A M L :=
    Adjunction.leftAdjointUniq ((H ⋙ U).sheafAdjunctionContinuous A J L)
      (((H.sheafAdjunctionContinuous A J M).comp
        (U.sheafAdjunctionContinuous A M L)).ofNatIsoRight
          (Functor.sheafPushforwardContinuousComp H U A J M L))
  let eFG : (F ⋙ G).sheafPullback A J L ≅
      F.sheafPullback A J K ⋙ G.sheafPullback A K L :=
    Adjunction.leftAdjointUniq ((F ⋙ G).sheafAdjunctionContinuous A J L)
      (((F.sheafAdjunctionContinuous A J K).comp
        (G.sheafAdjunctionContinuous A K L)).ofNatIsoRight
          (Functor.sheafPushforwardContinuousComp F G A J K L))
  letI : PreservesFiniteLimits ((H ⋙ U).sheafPullback A J L) :=
    preservesFiniteLimits_of_natIso eHU.symm
  letI : PreservesFiniteLimits ((F ⋙ G).sheafPullback A J L) :=
    preservesFiniteLimits_of_natIso e'.symm
  letI : PreservesFiniteLimits (F.sheafPullback A J K ⋙ G.sheafPullback A K L) :=
    preservesFiniteLimits_of_natIso eFG
  refine { preservesFiniteLimits_sheafPullback := ?_ }
  exact preservesFiniteLimits_of_reflects_of_preserves
    (F.sheafPullback A J K) (G.sheafPullback A K L)

/-- Finite covers of the strict stage are detected by evaluation. Taking the
finite part explicitly avoids assuming that evaluation is injective on objects. -/
noncomputable def stagePrecoverage (i : I) : Precoverage (Stage D i) :=
  (smallAffineEtalePrecoverage (D.obj (OrderDual.toDual i))).comap
    (stageEquivalence D i).functor ⊓ Precoverage.finite (Stage D i)

/-- Strict-stage covers are finite by construction. -/
theorem stagePrecoverage_finite (i : I) {X : Stage D i} {R : Presieve X}
    (h : R ∈ stagePrecoverage D i X) : R ∈ Precoverage.finite (Stage D i) X := h.2

/-- Isomorphisms cover in the strict model. -/
theorem stagePrecoverage_hasIsos (i : I) : (stagePrecoverage D i).HasIsos := by
  letI := precoverage_hasIsos (D.obj (OrderDual.toDual i))
  unfold stagePrecoverage
  infer_instance

/-- Cover members in the strict model admit pullbacks. -/
theorem stagePrecoverage_hasPullbacks (i : I) :
    (stagePrecoverage D i).HasPullbacks := by
  letI : HasPullbacks (Stage D i) :=
    Adjunction.hasLimitsOfShape_of_equivalence (stageEquivalence D i).functor
  infer_instance

/-- The stage precoverage is the underlying precoverage of a genuine
pretopology. Finiteness of the image is redundant once the original family is finite. -/
theorem stagePrecoverage_exists_pretopology (i : I) :
    ∃ P : Pretopology (Stage D i), P.toPrecoverage = stagePrecoverage D i := by
  letI : HasPullbacks (Stage D i) :=
    Adjunction.hasLimitsOfShape_of_equivalence (stageEquivalence D i).functor
  let J := (AffineEtale.topology (D.obj (OrderDual.toDual i))).toPrecoverage.comap
    (stageEquivalence D i).functor
  refine ⟨J.toPretopology ⊓ Pretopology.finite (Stage D i), ?_⟩
  ext X R
  change (_ ∧ R.uncurry.Finite) ↔ ((_ ∧ _) ∧ R.uncurry.Finite)
  constructor
  · rintro ⟨hR, hfin⟩
    exact ⟨⟨hR, finite_map_presieve _ hfin⟩, hfin⟩
  · rintro ⟨⟨hR, _⟩, hfin⟩
    exact ⟨hR, hfin⟩

/-- Finite covers in the strict model are stable under refinement. -/
theorem stagePrecoverage_isStableUnderBind (i : I) :
    (stagePrecoverage D i).IsStableUnderBind := by
  obtain ⟨P, hP⟩ := stagePrecoverage_exists_pretopology D i
  rw [← hP]
  exact ⟨fun hR S hS => P.transitive _ S hR hS⟩

/-- Finite covers in the strict model are stable under pullback. -/
theorem stagePrecoverage_isStableUnderPullbackArrows (i : I) :
    (stagePrecoverage D i).IsStableUnderPullbackArrows := by
  obtain ⟨P, hP⟩ := stagePrecoverage_exists_pretopology D i
  rw [← hP]
  exact ⟨fun f R _ hR => P.pullbacks f R hR⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction preserves the finite covers detected by evaluation. -/
theorem stageMap_isContinuous {i j : (OrderDual I)ᵒᵖ} (a : i ⟶ j) :
    Functor.Precoverage.IsContinuous (stageMap D a)
      (stagePrecoverage D i.unop.ofDual) (stagePrecoverage D j.unop.ofDual) := by
  let f := D.map (homOfLE (leOfHom a.unop))
  letI : IsAffineHom f := hD (leOfHom a.unop)
  letI : PreservesLimitsOfShape WalkingCospan (actualTransition D (leOfHom a.unop)) :=
    baseChange_preservesPullbacks f
  letI : PreservesLimitsOfShape WalkingCospan
      (stageMap D a ⋙ (stageEquivalence D j.unop.ofDual).functor) :=
    preservesLimitsOfShape_of_natIso (stageComparison D a)
  letI : PreservesLimitsOfShape WalkingCospan (stageMap D a) :=
    preservesLimitsOfShape_of_reflects_of_preserves _
      (stageEquivalence D j.unop.ofDual).functor
  refine ⟨?_, fun _ _ _ => inferInstance⟩
  intro X R hR
  have hbase := (baseChange_isContinuous f).toLeComap _ hR.1
  have hcover : R.map (stageMap D a ⋙ (stageEquivalence D j.unop.ofDual).functor) ∈
      (AffineEtale.topology (D.obj (OrderDual.toDual j.unop.ofDual))).toPrecoverage _ := by
    apply map_cover_of_iso _ (stageComparison D a)
    obtain ⟨ι, Y, π, rfl⟩ := R.exists_eq_ofArrows
    simpa only [Presieve.map_ofArrows, Functor.comp_obj, Functor.comp_map,
      actualTransition, f, OrderDual.toDual_ofDual] using hbase.1
  refine ⟨⟨?_, finite_map_presieve _ (finite_map_presieve _ hR.2)⟩,
    finite_map_presieve _ hR.2⟩
  obtain ⟨ι, Y, π, rfl⟩ := R.exists_eq_ofArrows
  simpa only [Presieve.map_ofArrows, Functor.comp_obj, Functor.comp_map] using hcover

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation and its specified inverse preserve the selected finite covers. -/
private theorem stageEquivalence_continuous (i : I) :
    Functor.Precoverage.IsContinuous (stageEquivalence D i).functor
      (stagePrecoverage D i) (smallAffineEtalePrecoverage (D.obj (OrderDual.toDual i))) ∧
    Functor.Precoverage.IsContinuous (stageEquivalence D i).inverse
      (smallAffineEtalePrecoverage (D.obj (OrderDual.toDual i))) (stagePrecoverage D i) := by
  constructor
  · exact ⟨fun _ _ h => h.1, fun _ _ _ => inferInstance⟩
  · refine ⟨?_, fun _ _ _ => inferInstance⟩
    intro X R hR
    refine ⟨⟨?_, finite_map_presieve _ (finite_map_presieve _ hR.2)⟩,
      finite_map_presieve _ hR.2⟩
    have h := map_cover_of_iso _ (stageEquivalence D i).counitIso.symm
      (R := R) (by simpa using hR.1)
    obtain ⟨ι, Y, π, rfl⟩ := R.exists_eq_ofArrows
    simpa only [Presieve.map_ofArrows, Functor.comp_obj, Functor.comp_map] using h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction of sheaves along evaluation is an equivalence. Both directions
use the actual evaluation equivalence and its canonical unit and counit. -/
private theorem stageEquivalence_sheaf_isEquivalence (i : I)
    [(stageEquivalence D i).functor.IsContinuous
      (stagePrecoverage D i).toGrothendieck
      (smallAffineEtalePrecoverage (D.obj (OrderDual.toDual i))).toGrothendieck] :
    let J := (stagePrecoverage D i).toGrothendieck
    let K := (smallAffineEtalePrecoverage (D.obj (OrderDual.toDual i))).toGrothendieck
    ((stageEquivalence D i).functor.sheafPushforwardContinuous (Type (u + 1)) J K).IsEquivalence := by
  let J := (stagePrecoverage D i).toGrothendieck
  let K := (smallAffineEtalePrecoverage (D.obj (OrderDual.toDual i))).toGrothendieck
  let e := stageEquivalence D i
  let A := Type (u + 1)
  letI := stagePrecoverage_hasPullbacks D i
  letI := stagePrecoverage_isStableUnderPullbackArrows D i
  letI := precoverage_hasPullbacks (D.obj (OrderDual.toDual i))
  letI := precoverage_isStableUnderPullbackArrows (D.obj (OrderDual.toDual i))
  letI : e.functor.IsContinuous J K :=
    Functor.Precoverage.IsContinuous.toContinuous (stageEquivalence_continuous D i).1
  letI : e.inverse.IsContinuous K J :=
    Functor.Precoverage.IsContinuous.toContinuous (stageEquivalence_continuous D i).2
  exact (CategoryTheory.Equivalence.mk
    (e.functor.sheafPushforwardContinuous A J K)
    (e.inverse.sheafPushforwardContinuous A K J)
    (Functor.sheafPushforwardContinuousComp' e.counitIso A K J K ≪≫
      Functor.sheafPushforwardContinuousId A K).symm
    (Functor.sheafPushforwardContinuousComp' e.unitIso.symm A J K J ≪≫
      Functor.sheafPushforwardContinuousId A J)).isEquivalence_functor

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Exactness transfers along the explicit evaluation equivalences. -/
theorem stageMap_isExact {i j : (OrderDual I)ᵒᵖ} (a : i ⟶ j)
    [HasWeakSheafify (stagePrecoverage D j.unop.ofDual).toGrothendieck (Type (u + 1))]
    [∀ P : (Stage D i.unop.ofDual)ᵒᵖ ⥤ Type (u + 1),
      (stageMap D a).op.HasLeftKanExtension P] :
    IsExactMorphismOfSites (stagePrecoverage D i.unop.ofDual).toGrothendieck
      (stagePrecoverage D j.unop.ofDual).toGrothendieck (stageMap D a) := by
  let Si := D.obj (OrderDual.toDual i.unop.ofDual)
  let Sj := D.obj (OrderDual.toDual j.unop.ofDual)
  let f := D.map (homOfLE (leOfHom a.unop))
  letI : IsAffineHom f := hD (leOfHom a.unop)
  let F := stageMap D a
  let G := (stageEquivalence D j.unop.ofDual).functor
  let H := (stageEquivalence D i.unop.ofDual).functor
  let U := AffineEtale.pullback f
  let J := (stagePrecoverage D i.unop.ofDual).toGrothendieck
  let K := (stagePrecoverage D j.unop.ofDual).toGrothendieck
  let L := (smallAffineEtalePrecoverage Sj).toGrothendieck
  let M := (smallAffineEtalePrecoverage Si).toGrothendieck
  let A := Type (u + 1)
  letI := stagePrecoverage_hasPullbacks D i.unop.ofDual
  letI := stagePrecoverage_hasPullbacks D j.unop.ofDual
  letI := stagePrecoverage_isStableUnderPullbackArrows D i.unop.ofDual
  letI := stagePrecoverage_isStableUnderPullbackArrows D j.unop.ofDual
  letI := precoverage_hasPullbacks Si
  letI := precoverage_hasPullbacks Sj
  letI := precoverage_isStableUnderPullbackArrows Si
  letI := precoverage_isStableUnderPullbackArrows Sj
  letI : F.IsContinuous J K :=
    Functor.Precoverage.IsContinuous.toContinuous (stageMap_isContinuous D a)
  letI : G.IsContinuous K L :=
    Functor.Precoverage.IsContinuous.toContinuous
      (stageEquivalence_continuous D j.unop.ofDual).1
  letI : H.IsContinuous J M :=
    Functor.Precoverage.IsContinuous.toContinuous
      (stageEquivalence_continuous D i.unop.ofDual).1
  letI : U.IsContinuous M L :=
    Functor.Precoverage.IsContinuous.toContinuous (baseChange_isContinuous f)
  letI : (G.sheafPushforwardContinuous A K L).IsEquivalence :=
    stageEquivalence_sheaf_isEquivalence D j.unop.ofDual
  letI : (H.sheafPushforwardContinuous A J M).IsEquivalence :=
    stageEquivalence_sheaf_isEquivalence D i.unop.ofDual
  letI : (G.sheafPullback A K L).IsEquivalence :=
    (G.sheafAdjunctionContinuous A K L).isEquivalence_left_of_isEquivalence_right
  letI : (H.sheafPullback A J M).IsEquivalence :=
    (H.sheafAdjunctionContinuous A J M).isEquivalence_left_of_isEquivalence_right
  letI := baseChange_isExact f
  letI : PreservesFiniteLimits (U.sheafPullback A M L) :=
    IsExactMorphismOfSites.preservesFiniteLimits_sheafPullback
      (self := baseChange_isExact f)
  letI : (F ⋙ G).IsContinuous J L := Functor.isContinuous_comp _ _ _ K _
  letI : (H ⋙ U).IsContinuous J L := Functor.isContinuous_comp _ _ _ M _
  let e : F ⋙ G ≅ H ⋙ U := (stageComparison D a).symm
  let e' : (F ⋙ G).sheafPullback A J L ≅ (H ⋙ U).sheafPullback A J L :=
    Adjunction.leftAdjointUniq
      ((F ⋙ G).sheafAdjunctionContinuous A J L)
      (((H ⋙ U).sheafAdjunctionContinuous A J L).ofNatIsoRight
        (Functor.sheafPushforwardContinuousIso e A J L).symm)
  let eHU : (H ⋙ U).sheafPullback A J L ≅
      H.sheafPullback A J M ⋙ U.sheafPullback A M L :=
    Adjunction.leftAdjointUniq ((H ⋙ U).sheafAdjunctionContinuous A J L)
      (((H.sheafAdjunctionContinuous A J M).comp
        (U.sheafAdjunctionContinuous A M L)).ofNatIsoRight
          (Functor.sheafPushforwardContinuousComp H U A J M L))
  let eFG : (F ⋙ G).sheafPullback A J L ≅
      F.sheafPullback A J K ⋙ G.sheafPullback A K L :=
    Adjunction.leftAdjointUniq ((F ⋙ G).sheafAdjunctionContinuous A J L)
      (((F.sheafAdjunctionContinuous A J K).comp
        (G.sheafAdjunctionContinuous A K L)).ofNatIsoRight
          (Functor.sheafPushforwardContinuousComp F G A J K L))
  letI : PreservesFiniteLimits ((H ⋙ U).sheafPullback A J L) :=
    preservesFiniteLimits_of_natIso eHU.symm
  letI : PreservesFiniteLimits ((F ⋙ G).sheafPullback A J L) :=
    preservesFiniteLimits_of_natIso e'.symm
  letI : PreservesFiniteLimits (F.sheafPullback A J K ⋙ G.sheafPullback A K L) :=
    preservesFiniteLimits_of_natIso eFG
  refine { preservesFiniteLimits_sheafPullback := ?_ }
  exact preservesFiniteLimits_of_reflects_of_preserves
    (F.sheafPullback A J K) (G.sheafPullback A K L)


/-- The explicit cofiltered site diagram uses the strict replacement, with
finite covers detected on the original stages by evaluation. -/
noncomputable def diagram [Nonempty I] [IsDirected I (· ≤ ·)] :
    CofilteredSiteDiagram.{u, u + 1, u} where
  I := OrderDual I
  smallCategoryI := inferInstance
  cofilteredI := inferInstance
  diagram := stageDiagram D
  stageCov i := stagePrecoverage D i.ofDual
  stageCov_finite := stagePrecoverage_finite D _
  stageCov_hasIsos i := stagePrecoverage_hasIsos D i.ofDual
  stageCov_hasPullbacks i := stagePrecoverage_hasPullbacks D i.ofDual
  stageCov_isStableUnderBind i := stagePrecoverage_isStableUnderBind D i.ofDual
  stageCov_isStableUnderPullbackArrows i :=
    stagePrecoverage_isStableUnderPullbackArrows D i.ofDual
  transitionContinuous a := stageMap_isContinuous D a.op
  transition_isExact a := by
    intro _ _
    exact stageMap_isExact D a.op

/-- The category at a stage of the strict site diagram. -/
theorem diagram_obj [Nonempty I] [IsDirected I (· ≤ ·)] (i : OrderDual I) :
    (diagram D).stage i = Stage D i.ofDual := rfl

/-- The finite covers of the strict site diagram, in evaluation normal form. -/
theorem diagram_precoverage [Nonempty I] [IsDirected I (· ≤ ·)] (i : OrderDual I) :
    (diagram D).stageCov i = stagePrecoverage D i.ofDual := rfl

/-! The strict affine diagram can be used with module coefficients in its
object universe. All section maps below are the canonical adjunction/colimit
maps of the general stage-family construction. -/
namespace ModuleSection

open CategoryTheory.CofilteredSiteDiagram

variable [Nonempty I] [IsDirected I (· ≤ ·)]
variable (R : Type u) [Ring R]
variable [ColimitSheafPullback (diagram D) (ModuleCat.{u + 1} R)]
variable [HasColimitsOfShape (diagram D).Iᵒᵖ
  (Sheaf (diagram D).colimitTopology (ModuleCat.{u + 1} R))]
variable (family : StageFamily (diagram D) (ModuleCat.{u + 1} R))

/-- The canonical module section diagram over a strict affine étale stage. -/
noncomputable abbrev sectionDiagram {i : OrderDual I} (X : Stage D i.ofDual) :
    (Over i)ᵒᵖ ⥤ ModuleCat.{u + 1} R :=
  StageFamily.Section.diagram family X

/-- The canonical map from the section colimit to the colimit-sheaf section. -/
noncomputable abbrev comparison {i : OrderDual I} (X : Stage D i.ofDual)
    [HasColimit (sectionDiagram D R family X)] :=
  StageFamily.Section.comparison family X

/-- Each summand maps by the pullback unit followed by the sheaf colimit inclusion. -/
theorem comparison_unit {i : OrderDual I} (X : Stage D i.ofDual)
    [HasColimit (sectionDiagram D R family X)] (A : (Over i)ᵒᵖ) :
    colimit.ι (sectionDiagram D R family X) A ≫ comparison D R family X =
      StageFamily.Section.comparisonLeg family X A :=
  StageFamily.Section.comparison_unit family X A

end ModuleSection

/-- The affine etale site of a limit is the colimit site of an affine-transition
inverse system. -/
theorem isColimitSite {I : Type u} [Preorder I] [Nonempty I]
    [IsDirected I (· ≤ ·)] (D : OrderDual I ⥤ Scheme.{u})
    [∀ {i j : I} (hij : i ≤ j), IsAffineHom (D.map (homOfLE hij))]
    (c : Cone D) (hc : IsLimit c) :
    ∃ e : (diagram D).ColimitCategory ≌ c.pt.AffineEtale,
      e.functor.inducedTopology (Scheme.AffineEtale.topology c.pt) =
        (diagram D).colimitTopology := sorry

end AlgebraicGeometry.Scheme.AffineEtaleColimit
