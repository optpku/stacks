module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SectionsSupportedIn
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Proper.Mapping
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.CategoryTheory.Subobject.FactorThru

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- Small-étale base change along `g` then `f` is naturally isomorphic to base
change along `f ≫ g`. -/
def smallEtalePullbackCompIso :
    smallEtalePullback g ⋙ smallEtalePullback f ≅ smallEtalePullback (f ≫ g) :=
  (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) f g).symm

/-- Iterated direct image of abelian small-étale sheaves is naturally isomorphic
to direct image along the composite morphism. -/
def etaleAbelianPushforwardCompIso :
    (smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
        Y.smallEtaleTopology X.smallEtaleTopology ⋙
      (smallEtalePullback g).sheafPushforwardContinuous AddCommGrpCat.{u}
        Z.smallEtaleTopology Y.smallEtaleTopology ≅
      (smallEtalePullback (f ≫ g)).sheafPushforwardContinuous AddCommGrpCat.{u}
        Z.smallEtaleTopology X.smallEtaleTopology :=
  sheafPushforwardContinuousComp' (smallEtalePullbackCompIso f g) AddCommGrpCat.{u}
    Z.smallEtaleTopology Y.smallEtaleTopology X.smallEtaleTopology

variable [IsSeparated f] [LocallyOfFiniteType f]
variable [IsSeparated g] [LocallyOfFiniteType g]

/-- The canonical inclusion of iterated compact-support direct image into
ordinary direct image along the composite morphism. -/
def etaleLowerShriekCompι :
    etaleLowerShriek f ⋙ etaleLowerShriek g ⟶
      (smallEtalePullback (f ≫ g)).sheafPushforwardContinuous AddCommGrpCat.{u}
        Z.smallEtaleTopology X.smallEtaleTopology :=
  whiskerLeft (etaleLowerShriek f) (etaleLowerShriekι g) ≫
    whiskerRight (etaleLowerShriekι f)
      ((smallEtalePullback g).sheafPushforwardContinuous AddCommGrpCat.{u}
        Z.smallEtaleTopology Y.smallEtaleTopology) ≫
    (etaleAbelianPushforwardCompIso f g).hom

/-- On a sheaf, the composite compact-support inclusion is the composition of
the two compact-support inclusions and the ordinary-pushforward comparison. -/
theorem etaleLowerShriekCompι_app (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleLowerShriekCompι f g).app F =
      (etaleLowerShriekι g).app ((etaleLowerShriek f).obj F) ≫
        ((smallEtalePullback g).sheafPushforwardContinuous AddCommGrpCat.{u}
          Z.smallEtaleTopology Y.smallEtaleTopology).map ((etaleLowerShriekι f).app F) ≫
        (etaleAbelianPushforwardCompIso f g).hom.app F := rfl

/-- The image of iterated compact-support sections in the sections of ordinary
direct image along the composite morphism. -/
def etaleLowerShriekCompSections (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (W : Z.Etale) :
    AddSubgroup (F.obj.obj (op ((smallEtalePullback (f ≫ g)).obj W))) :=
  AddSubgroup.map
    (AddCommGrpCat.Hom.hom
      (((etaleLowerShriekCompι f g).app F).hom.app (op W))) ⊤

/-- A section belongs to the iterated compact-support image precisely when it
is the image of a compact-support section of the first direct image. -/
theorem mem_etaleLowerShriekCompSections_iff
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (W : Z.Etale)
    (σ : F.obj.obj (op ((smallEtalePullback (f ≫ g)).obj W))) :
    σ ∈ etaleLowerShriekCompSections f g F W ↔
      ∃ τ : compactSupportSections g ((etaleLowerShriek f).obj F) W,
        ((etaleLowerShriekCompι f g).app F).hom.app (op W) τ = σ := by
  constructor
  · intro h
    obtain ⟨τ, _, hτ⟩ := AddSubgroup.mem_map.mp h
    exact ⟨τ, hτ⟩
  · rintro ⟨τ, hτ⟩
    exact AddSubgroup.mem_map.mpr ⟨τ, trivial, hτ⟩

private theorem isProperOver_comp_iff_of_closed_image
    {A B C : Scheme.{u}} (p : A ⟶ B) (q : B ⟶ C)
    [LocallyOfFiniteType p] [LocallyOfFiniteType q] [IsSeparated q]
    (T : TopologicalSpace.Closeds A) (himage : IsClosed (p '' (T : Set A))) :
    ClosedSubset.IsProperOver (p ≫ q) T ↔
      ClosedSubset.IsProperOver p T ∧
        ClosedSubset.IsProperOver q
          (⟨p '' (T : Set A), himage⟩ : TopologicalSpace.Closeds B) := by
  constructor
  · intro h
    letI := h
    refine ⟨?_, ?_⟩
    · change IsProper ((ClosedSubschemeStructure.reduced T).ι ≫ p)
      haveI : IsProper (((ClosedSubschemeStructure.reduced T).ι ≫ p) ≫ q) := by
        simpa only [Category.assoc] using h
      exact IsProper.of_comp _ q
    · exact ClosedSubset.IsProperOver.image_of_isSeparated (p ≫ q) q p rfl T
  · rintro ⟨hp, hq⟩
    let k := (ClosedSubschemeStructure.reduced T).ι ≫ p
    letI : IsProper k := hp
    have hrange : Set.range k = p '' (T : Set A) := by
      change Set.range (p ∘ (IdealSheafData.vanishingIdeal T).subschemeι) = _
      rw [Set.range_comp, IdealSheafData.range_vanishingIdeal_subschemeι]
    let I : TopologicalSpace.Closeds B := ⟨p '' (T : Set A), himage⟩
    have hsupport : k.ker.support = I := by
      apply TopologicalSpace.Closeds.ext
      change (k.ker.support : Set B) = p '' (T : Set A)
      rw [Scheme.Hom.support_ker, hrange, himage.closure_eq]
    let structureOnImage : ClosedSubschemeStructure I := ⟨k.ker, hsupport⟩
    letI : IsProper (k.imageι ≫ q) :=
      (show ∀ T' : ClosedSubschemeStructure I, IsProper (T'.ι ≫ q) from
        ((ClosedSubset.isProperOver_tfae q I).out 0 2).mp hq) structureOnImage
    letI : IsProper k.toImage := by
      haveI : IsProper (k.toImage ≫ k.imageι) := by
        simpa only [Scheme.Hom.toImage_imageι] using hp
      exact IsProper.of_comp _ k.imageι
    have h : IsProper (k.toImage ≫ (k.imageι ≫ q)) := inferInstance
    rw [← Category.assoc, Scheme.Hom.toImage_imageι] at h
    exact h



set_option backward.isDefEq.respectTransparency false in
private theorem lowerShriek_vanishesOn_iff
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] [IsSeparated f]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (σ : Scheme.Etale.compactSupportSections f F V) (O : V.left.Opens) :
    Scheme.Etale.vanishesOn ((Scheme.Etale.etaleLowerShriek f).obj F) V σ O ↔
      ∀ x ∈ Scheme.Etale.abelianSheafSectionSupport F ((smallEtalePullback f).obj V) σ.val,
        pullback.fst V.hom f x ∉ O := by
  let V₀ : Y.Etale := Scheme.Etale.mk (O.ι ≫ V.hom)
  let a : V₀ ⟶ V := MorphismProperty.Over.homMk O.ι
  let b := (smallEtalePullback f).map a
  have sq : IsPullback (pullback.fst V₀.hom f) b.left O.ι (pullback.fst V.hom f) := by
    apply IsPullback.of_bot _ (by exact (pullback.lift_fst _ _ _).symm)
      (IsPullback.of_hasPullback V.hom f)
    rw [show b.left ≫ pullback.snd V.hom f = pullback.snd V₀.hom f from
      pullback.lift_snd _ _ _]
    exact IsPullback.of_hasPullback V₀.hom f
  have hrange : Set.range b.left = (pullback.fst V.hom f) ⁻¹' (O : Set V.left) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      have he := congrArg (fun k => k z) sq.w
      change O.ι (pullback.fst V₀.hom f z) = pullback.fst V.hom f (b.left z) at he
      change pullback.fst V.hom f (b.left z) ∈ O
      rw [← he]
      exact (pullback.fst V₀.hom f z).property
    · intro hx
      obtain ⟨z, _, hz⟩ := Scheme.exists_preimage_of_isPullback sq ⟨_, hx⟩ x rfl
      exact ⟨z, hz⟩
  have hz : Scheme.Etale.vanishesOn ((Scheme.Etale.etaleLowerShriek f).obj F) V σ O ↔
      F.obj.map b.op σ.val = 0 := by
    change ((Scheme.Etale.compactSupportSectionsRestrict f F a) σ = 0) ↔ _
    constructor
    · intro h
      exact congrArg Subtype.val h
    · intro h
      exact Subtype.ext h
  rw [hz, Scheme.Etale.restrict_eq_zero_iff_image_subset F _ σ.val _
    (Scheme.Etale.largestVanishingOpen_spec F _ σ.val)
    (Scheme.Etale.le_largestVanishingOpen F _ σ.val) b, hrange]
  constructor
  · intro h x hx ho
    exact hx (h ho)
  · intro h x hx
    by_contra hn
    exact h x hn hx

set_option backward.isDefEq.respectTransparency false in
/-- The support of a compact-support pushforward section is the image of its
support upstairs. Properness makes that image closed. -/
theorem abelianSheafSectionSupport_etaleLowerShriek
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] [IsSeparated f]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (σ : Scheme.Etale.compactSupportSections f F V) :
    (Scheme.Etale.abelianSheafSectionSupport ((Scheme.Etale.etaleLowerShriek f).obj F) V σ :
      Set V.left) =
      (pullback.fst V.hom f) ''
        (Scheme.Etale.abelianSheafSectionSupport F ((smallEtalePullback f).obj V) σ.val :
          Set ((smallEtalePullback f).obj V).left) := by
  let T := Scheme.Etale.abelianSheafSectionSupport F ((smallEtalePullback f).obj V) σ.val
  let k := (ClosedSubschemeStructure.reduced T).ι ≫ pullback.fst V.hom f
  letI : IsProper k := σ.property
  have hrange : Set.range k = (pullback.fst V.hom f) '' (T : Set ((smallEtalePullback f).obj V).left) := by
    change Set.range ((pullback.fst V.hom f) ∘ (IdealSheafData.vanishingIdeal T).subschemeι) = _
    rw [Set.range_comp, IdealSheafData.range_vanishingIdeal_subschemeι]
  have hclosed : IsClosed ((pullback.fst V.hom f) '' (T : Set ((smallEtalePullback f).obj V).left)) :=
    hrange ▸ k.isClosedMap.isClosed_range
  let G := (Scheme.Etale.etaleLowerShriek f).obj F
  let O : V.left.Opens := ⟨((pullback.fst V.hom f) '' (T : Set ((smallEtalePullback f).obj V).left))ᶜ, hclosed.isOpen_compl⟩
  have hv : Scheme.Etale.vanishesOn G V σ O := by
    apply (lowerShriek_vanishesOn_iff f F V σ O).mpr
    intro x hx hn
    exact hn ⟨x, hx, rfl⟩
  have hle := Scheme.Etale.le_largestVanishingOpen G V σ O hv
  apply Set.Subset.antisymm
  · intro y hy
    by_contra hn
    exact hy (hle hn)
  · rintro y ⟨x, hx, rfl⟩ hn
    exact (lowerShriek_vanishesOn_iff f F V σ _).mp
      (Scheme.Etale.largestVanishingOpen_spec G V σ) x hx hn

private theorem isProperOver_preimage_iso
    {A A' B : Scheme.{u}} (e : A' ≅ A) (p : A ⟶ B)
    [LocallyOfFiniteType p] (T : TopologicalSpace.Closeds A) :
    ClosedSubset.IsProperOver (e.hom ≫ p) (T.preimage e.hom.continuous) ↔
      ClosedSubset.IsProperOver p T := by
  have pull {A A' B : Scheme.{u}} (e : A' ≅ A) (p : A ⟶ B) [LocallyOfFiniteType p]
      (T : TopologicalSpace.Closeds A) (h : ClosedSubset.IsProperOver p T) :
      ClosedSubset.IsProperOver (e.hom ≫ p) (T.preimage e.hom.continuous) := by
    letI := h
    exact ClosedSubset.IsProperOver.preimage
      (show IsPullback e.hom (e.hom ≫ p) p (𝟙 B) from
        IsPullback.of_horiz_isIso ⟨by simp⟩) T
  constructor
  · intro h
    have hi := pull e.symm (e.hom ≫ p) (T.preimage e.hom.continuous) h
    change ClosedSubset.IsProperOver (e.inv ≫ (e.hom ≫ p))
      ((T.preimage e.hom.continuous).preimage e.inv.continuous) at hi
    have hs : (T.preimage e.hom.continuous).preimage e.inv.continuous = T := by
      ext x
      change e.hom (e.inv x) ∈ T ↔ x ∈ T
      rw [← Scheme.Hom.comp_apply, e.inv_hom_id]
      rfl
    simpa only [hs, ← Category.assoc, e.inv_hom_id, Category.id_comp] using hi
  · exact pull e p T

set_option backward.isDefEq.respectTransparency false in
private theorem sectionSupport_proper_transport
    {S B : Scheme.{u}} (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u})
    {U V : S.Etale} (e : U ≅ V) (p : V.left ⟶ B) [LocallyOfFiniteType p]
    (σ : F.obj.obj (op V)) :
    ClosedSubset.IsProperOver (e.hom.left ≫ p)
        (Scheme.Etale.abelianSheafSectionSupport F U (F.obj.map e.hom.op σ)) ↔
      ClosedSubset.IsProperOver p (Scheme.Etale.abelianSheafSectionSupport F V σ) := by
  have hs : Scheme.Etale.abelianSheafSectionSupport F U (F.obj.map e.hom.op σ) =
      (Scheme.Etale.abelianSheafSectionSupport F V σ).preimage e.hom.left.continuous := by
    apply TopologicalSpace.Closeds.ext
    exact Scheme.Etale.abelianSheafSectionSupport_restrict_eq F e.hom σ
  rw [hs]
  exact isProperOver_preimage_iso
    ((MorphismProperty.Over.forget @Etale ⊤ S ⋙ Over.forget S).mapIso e) p _



set_option backward.isDefEq.respectTransparency false in
private theorem pushforwardComp_properSupport_iff
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsSeparated f] [LocallyOfFiniteType f] [IsSeparated g] [LocallyOfFiniteType g]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (W : Z.Etale)
    (σ : F.obj.obj (op ((smallEtalePullback f).obj ((smallEtalePullback g).obj W)))) :
    HasProperSupport (f ≫ g) F W
        ((((etaleAbelianPushforwardCompIso f g).hom.app F).hom.app (op W)) σ) ↔
      ClosedSubset.IsProperOver
        (pullback.fst ((smallEtalePullback g).obj W).hom f ≫ pullback.fst W.hom g)
        (abelianSheafSectionSupport F
          ((smallEtalePullback f).obj ((smallEtalePullback g).obj W)) σ) := by
  let e := (smallEtalePullbackCompIso f g).symm.app W
  let p := pullback.fst ((smallEtalePullback g).obj W).hom f
  let q := pullback.fst W.hom g
  letI : LocallyOfFiniteType p :=
    MorphismProperty.pullback_fst _ _ (inferInstance : LocallyOfFiniteType f)
  letI : LocallyOfFiniteType q :=
    MorphismProperty.pullback_fst _ _ (inferInstance : LocallyOfFiniteType g)
  have he : e.hom.left ≫ (p ≫ q) = pullback.fst W.hom (f ≫ g) :=
    MorphismProperty.Over.pullbackComp_left_fst_fst f g W
  have h := sectionSupport_proper_transport F e (p ≫ q) σ
  have h' : ClosedSubset.IsProperOver (pullback.fst W.hom (f ≫ g))
      (abelianSheafSectionSupport F ((smallEtalePullback (f ≫ g)).obj W)
        ((ConcreteCategory.hom (F.obj.map e.hom.op)) σ)) ↔
      ClosedSubset.IsProperOver (p ≫ q)
        (abelianSheafSectionSupport F
          ((smallEtalePullback g ⋙ smallEtalePullback f).obj W) σ) := by
    simpa only [he] using h
  exact h'

set_option backward.isDefEq.respectTransparency false in
/-- For a section with proper support over the intermediate base, proper
support over the final base is equivalent to proper support of its pushforward. -/
theorem etaleLowerShriekComp_properSupport_iff
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsSeparated f] [LocallyOfFiniteType f] [IsSeparated g] [LocallyOfFiniteType g]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (W : Z.Etale)
    (σ : compactSupportSections f F ((smallEtalePullback g).obj W)) :
    HasProperSupport (f ≫ g) F W
        ((((etaleAbelianPushforwardCompIso f g).hom.app F).hom.app (op W)) σ.val) ↔
      HasProperSupport g ((etaleLowerShriek f).obj F) W σ := by
  let V := (smallEtalePullback g).obj W
  let p := pullback.fst V.hom f
  let q := pullback.fst W.hom g
  let T := abelianSheafSectionSupport F ((smallEtalePullback f).obj V) σ.val
  letI : LocallyOfFiniteType p :=
    MorphismProperty.pullback_fst _ _ (inferInstance : LocallyOfFiniteType f)
  letI : LocallyOfFiniteType q :=
    MorphismProperty.pullback_fst _ _ (inferInstance : LocallyOfFiniteType g)
  letI : IsSeparated q :=
    MorphismProperty.pullback_fst _ _ (inferInstance : IsSeparated g)
  letI : ClosedSubset.IsProperOver p T := σ.property
  have hs := abelianSheafSectionSupport_etaleLowerShriek f F V σ
  have hc : IsClosed (p '' (T : Set ((smallEtalePullback f).obj V).left)) := by
    rw [← hs]
    exact (abelianSheafSectionSupport ((etaleLowerShriek f).obj F) V σ).isClosed
  have hs' : (⟨p '' (T : Set ((smallEtalePullback f).obj V).left), hc⟩ : TopologicalSpace.Closeds V.left) =
      abelianSheafSectionSupport ((etaleLowerShriek f).obj F) V σ := by
    apply TopologicalSpace.Closeds.ext
    exact hs.symm
  rw [pushforwardComp_properSupport_iff f g F W σ.val,
    isProperOver_comp_iff_of_closed_image p q T hc, hs']
  exact and_iff_right σ.property

set_option backward.isDefEq.respectTransparency false in
/-- For composable separated locally finite-type scheme morphisms, sections
with proper support along the composite equal the iterated compact-support
sections inside the ordinary direct image. -/
theorem etaleLowerShriek_comp
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (W : Z.Etale) :
    compactSupportSections (f ≫ g) F W =
      etaleLowerShriekCompSections f g F W := by
  let V := (smallEtalePullback g).obj W
  let U := (smallEtalePullback f).obj V
  let p := pullback.fst V.hom f
  let q := pullback.fst W.hom g
  letI : LocallyOfFiniteType p :=
    MorphismProperty.pullback_fst _ _ (inferInstance : LocallyOfFiniteType f)
  letI : LocallyOfFiniteType q :=
    MorphismProperty.pullback_fst _ _ (inferInstance : LocallyOfFiniteType g)
  letI : IsSeparated q :=
    MorphismProperty.pullback_fst _ _ (inferInstance : IsSeparated g)
  ext σ
  rw [mem_etaleLowerShriekCompSections_iff]
  constructor
  · intro hσ
    let τ₀ := (((etaleAbelianPushforwardCompIso f g).inv.app F).hom.app (op W)) σ
    have hback : (((etaleAbelianPushforwardCompIso f g).hom.app F).hom.app (op W)) τ₀ = σ :=
      ConcreteCategory.congr_hom
        (congrArg (fun k => k.hom.app (op W))
          ((etaleAbelianPushforwardCompIso f g).app F).inv_hom_id) σ
    have hiter : ClosedSubset.IsProperOver (p ≫ q) (abelianSheafSectionSupport F U τ₀) := by
      apply (pushforwardComp_properSupport_iff f g F W τ₀).mp
      rw [hback]
      exact hσ
    have hp : ClosedSubset.IsProperOver p (abelianSheafSectionSupport F U τ₀) := by
      change IsProper ((ClosedSubschemeStructure.reduced _).ι ≫ p)
      haveI : IsProper (((ClosedSubschemeStructure.reduced
          (abelianSheafSectionSupport F U τ₀)).ι ≫ p) ≫ q) := by
        simpa only [Category.assoc] using hiter
      exact IsProper.of_comp _ q
    let τ : compactSupportSections f F V := ⟨τ₀, hp⟩
    have hτ : HasProperSupport g ((etaleLowerShriek f).obj F) W τ := by
      apply (etaleLowerShriekComp_properSupport_iff f g F W τ).mp
      change HasProperSupport (f ≫ g) F W
        ((((etaleAbelianPushforwardCompIso f g).hom.app F).hom.app (op W)) τ₀)
      rw [hback]
      exact hσ
    exact ⟨⟨τ, hτ⟩, hback⟩
  · rintro ⟨τ, rfl⟩
    exact (etaleLowerShriekComp_properSupport_iff f g F W τ.val).mpr τ.property

/-- The pushforward comparison `g_! ∘ f_! ⟶ (f ≫ g)_*` factors through the
compact-support inclusion `(f ≫ g)_! ⟶ (f ≫ g)_*`. -/
theorem etaleLowerShriekComp_factors :
    MonoOver.Factors (MonoOver.mk (etaleLowerShriekι (f ≫ g)))
      (etaleLowerShriekCompι f g) :=
  by
    let lift (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (W : Z.Etale) :=
      ((((etaleLowerShriekCompι f g).app F).hom.app (op W)).hom).codRestrict
        (compactSupportSections (f ≫ g) F W) (fun σ ↦ by
          rw [etaleLowerShriek_comp f g F W]
          exact (mem_etaleLowerShriekCompSections_iff f g F W _).mpr ⟨σ, rfl⟩)
    refine ⟨{
      app := fun F ↦ ObjectProperty.homMk {
        app := fun W ↦ AddCommGrpCat.ofHom (lift F W.unop)
        naturality := ?_ }
      naturality := ?_ }, ?_⟩
    · intro V W a
      apply ConcreteCategory.hom_ext
      intro σ
      apply Subtype.ext
      exact ConcreteCategory.congr_hom
        (((etaleLowerShriekCompι f g).app F).hom.naturality a) σ
    · intro F G α
      apply Sheaf.hom_ext
      apply NatTrans.ext
      funext W
      apply ConcreteCategory.hom_ext
      intro σ
      apply Subtype.ext
      exact ConcreteCategory.congr_hom
        (congrArg (fun k ↦ k.hom.app W) ((etaleLowerShriekCompι f g).naturality α)) σ
    · apply NatTrans.ext
      funext F
      apply Sheaf.hom_ext
      apply NatTrans.ext
      funext W
      apply ConcreteCategory.hom_ext
      intro σ
      rfl

/-- The ordinary composition comparison sends iterated compact-support sections
to sections with proper support along the composite. -/
theorem etaleLowerShriekCompSectionMap_mem
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (W : Z.Etale)
    (σ : compactSupportSections g ((etaleLowerShriek f).obj F) W) :
    ((etaleLowerShriekCompι f g).app F).hom.app (op W) σ ∈
      compactSupportSections (f ≫ g) F W :=
  by
    rw [etaleLowerShriek_comp f g F W]
    exact (mem_etaleLowerShriekCompSections_iff f g F W _).mpr ⟨σ, rfl⟩

/-- The ordinary composition comparison restricted to compact-support sections. -/
def etaleLowerShriekCompSectionMap
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (W : Z.Etale) :
    compactSupportSections g ((etaleLowerShriek f).obj F) W →+
      compactSupportSections (f ≫ g) F W :=
  ((((etaleLowerShriekCompι f g).app F).hom.app (op W)).hom).codRestrict
    (compactSupportSections (f ≫ g) F W)
    (etaleLowerShriekCompSectionMap_mem f g F W)

/-- The compact-support composition section maps commute with restriction. -/
theorem etaleLowerShriekComp_sections_naturality
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V W : Z.Etaleᵒᵖ} (a : V ⟶ W) :
    (etaleLowerShriekPresheaf g ((etaleLowerShriek f).obj F)).map a ≫
        AddCommGrpCat.ofHom (etaleLowerShriekCompSectionMap f g F W.unop) =
      AddCommGrpCat.ofHom (etaleLowerShriekCompSectionMap f g F V.unop) ≫
        (etaleLowerShriekPresheaf (f ≫ g) F).map a :=
  by
    apply ConcreteCategory.hom_ext
    intro σ
    apply Subtype.ext
    exact ConcreteCategory.congr_hom
      (((etaleLowerShriekCompι f g).app F).hom.naturality a) σ

/-- The compact-support composition comparison at an abelian étale sheaf. -/
def etaleLowerShriekComp_app
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleLowerShriek g).obj ((etaleLowerShriek f).obj F) ⟶
      (etaleLowerShriek (f ≫ g)).obj F :=
  ObjectProperty.homMk
    { app := fun W ↦ AddCommGrpCat.ofHom
        (etaleLowerShriekCompSectionMap f g F W.unop)
      naturality := fun _ _ a ↦ etaleLowerShriekComp_sections_naturality f g F a }

/-- The compact-support composition comparison is natural in the coefficient sheaf. -/
theorem etaleLowerShriekComp_naturality
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (α : F ⟶ G) :
    (etaleLowerShriek f ⋙ etaleLowerShriek g).map α ≫ etaleLowerShriekComp_app f g G =
      etaleLowerShriekComp_app f g F ≫ (etaleLowerShriek (f ≫ g)).map α :=
  by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext W
    apply ConcreteCategory.hom_ext
    intro σ
    apply Subtype.ext
    exact ConcreteCategory.congr_hom
      (congrArg (fun k ↦ k.hom.app W) ((etaleLowerShriekCompι f g).naturality α)) σ

/-- The canonical comparison `f_! ⋙ g_! ⟶ (f ≫ g)_!` defined by restricting
the ordinary-pushforward comparison to compact-support sections. -/
def etaleLowerShriekComp :
    etaleLowerShriek f ⋙ etaleLowerShriek g ⟶ etaleLowerShriek (f ≫ g) where
  app := etaleLowerShriekComp_app f g
  naturality := fun _ _ α ↦ etaleLowerShriekComp_naturality f g α

/-- The comparison fills the triangle with the compact-support inclusion of
`(f ≫ g)_!`. -/
theorem etaleLowerShriekComp_ι :
    etaleLowerShriekComp f g ≫ etaleLowerShriekι (f ≫ g) =
      etaleLowerShriekCompι f g :=
  by
    apply NatTrans.ext
    funext F
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext W
    apply ConcreteCategory.hom_ext
    intro σ
    rfl

/-- Any morphism making the compact-support triangle commute equals the
canonical comparison. -/
theorem etaleLowerShriekComp_lift_unique
    (α : etaleLowerShriek f ⋙ etaleLowerShriek g ⟶ etaleLowerShriek (f ≫ g))
    (hα : α ≫ etaleLowerShriekι (f ≫ g) = etaleLowerShriekCompι f g) :
    α = etaleLowerShriekComp f g :=
  by
    apply (cancel_mono (etaleLowerShriekι (f ≫ g))).mp
    rw [hα, etaleLowerShriekComp_ι]

/-- Inverse ordinary-pushforward transport of a section with proper support
along the composite, viewed as a section on the iterated pullback. -/
def etaleLowerShriekCompInvAmbient
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (W : Z.Etale) :
    compactSupportSections (f ≫ g) F W →+
      F.obj.obj (op ((smallEtalePullback f).obj ((smallEtalePullback g).obj W))) :=
  ((((etaleAbelianPushforwardCompIso f g).inv.app F).hom.app (op W)).hom).comp
    (compactSupportSections (f ≫ g) F W).subtype

/-- Inverse ordinary transport recovers the underlying section of the iterated
compact-support direct image. -/
theorem etaleLowerShriekCompInvAmbient_sectionMap
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (W : Z.Etale)
    (σ : compactSupportSections g ((etaleLowerShriek f).obj F) W) :
    etaleLowerShriekCompInvAmbient f g F W
        (etaleLowerShriekCompSectionMap f g F W σ) = σ.val.val := by
  exact ConcreteCategory.congr_hom
    (congrArg (fun k ↦ k.hom.app (op W))
      ((etaleAbelianPushforwardCompIso f g).app F).hom_inv_id) σ.val.val

/-- Inverse composition transport of a compact-support section has proper
support over the intermediate base. -/
theorem etaleLowerShriekCompInvAmbient_mem
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (W : Z.Etale)
    (σ : compactSupportSections (f ≫ g) F W) :
    etaleLowerShriekCompInvAmbient f g F W σ ∈
      compactSupportSections f F ((smallEtalePullback g).obj W) :=
  by
    have hσ : σ.val ∈ etaleLowerShriekCompSections f g F W := by
      rw [← etaleLowerShriek_comp f g F W]
      exact σ.property
    obtain ⟨τ, hτ⟩ := (mem_etaleLowerShriekCompSections_iff f g F W σ.val).mp hσ
    have h : etaleLowerShriekCompSectionMap f g F W τ = σ := Subtype.ext hτ
    rw [← h, etaleLowerShriekCompInvAmbient_sectionMap]
    exact τ.val.property

/-- Inverse composition transport restricted to the compact-support direct
image along the first morphism. -/
def etaleLowerShriekCompInvInner
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (W : Z.Etale) :
    compactSupportSections (f ≫ g) F W →+
      compactSupportSections f F ((smallEtalePullback g).obj W) :=
  (etaleLowerShriekCompInvAmbient f g F W).codRestrict
    (compactSupportSections f F ((smallEtalePullback g).obj W))
    (etaleLowerShriekCompInvAmbient_mem f g F W)

/-- Inverse composition transport into the first compact-support direct image
has proper support over the final base. -/
theorem etaleLowerShriekCompInvInner_mem
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (W : Z.Etale)
    (σ : compactSupportSections (f ≫ g) F W) :
    etaleLowerShriekCompInvInner f g F W σ ∈
      compactSupportSections g ((etaleLowerShriek f).obj F) W :=
  by
    have hσ : σ.val ∈ etaleLowerShriekCompSections f g F W := by
      rw [← etaleLowerShriek_comp f g F W]
      exact σ.property
    obtain ⟨τ, hτ⟩ := (mem_etaleLowerShriekCompSections_iff f g F W σ.val).mp hσ
    have h : etaleLowerShriekCompSectionMap f g F W τ = σ := Subtype.ext hτ
    have hi : etaleLowerShriekCompInvInner f g F W σ = τ.val := by
      apply Subtype.ext
      change etaleLowerShriekCompInvAmbient f g F W σ = τ.val.val
      rw [← h, etaleLowerShriekCompInvAmbient_sectionMap]
    rw [hi]
    exact τ.property

/-- The inverse ordinary composition map restricted through both stages of
compact-support direct image. -/
def etaleLowerShriekCompInvSectionMap
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (W : Z.Etale) :
    compactSupportSections (f ≫ g) F W →+
      compactSupportSections g ((etaleLowerShriek f).obj F) W :=
  (etaleLowerShriekCompInvInner f g F W).codRestrict
    (compactSupportSections g ((etaleLowerShriek f).obj F) W)
    (etaleLowerShriekCompInvInner_mem f g F W)

/-- The inverse compact-support composition section maps commute with restriction. -/
theorem etaleLowerShriekCompInv_sections_naturality
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {V W : Z.Etaleᵒᵖ} (a : V ⟶ W) :
    (etaleLowerShriekPresheaf (f ≫ g) F).map a ≫
        AddCommGrpCat.ofHom (etaleLowerShriekCompInvSectionMap f g F W.unop) =
      AddCommGrpCat.ofHom (etaleLowerShriekCompInvSectionMap f g F V.unop) ≫
        (etaleLowerShriekPresheaf g ((etaleLowerShriek f).obj F)).map a :=
  by
    apply ConcreteCategory.hom_ext
    intro σ
    apply Subtype.ext
    apply Subtype.ext
    exact ConcreteCategory.congr_hom
      (((etaleAbelianPushforwardCompIso f g).inv.app F).hom.naturality a) σ.val

/-- The inverse compact-support composition comparison at an abelian étale sheaf. -/
def etaleLowerShriekCompInv_app
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleLowerShriek (f ≫ g)).obj F ⟶
      (etaleLowerShriek g).obj ((etaleLowerShriek f).obj F) :=
  ObjectProperty.homMk
    { app := fun W ↦ AddCommGrpCat.ofHom
        (etaleLowerShriekCompInvSectionMap f g F W.unop)
      naturality := fun _ _ a ↦ etaleLowerShriekCompInv_sections_naturality f g F a }

/-- The inverse compact-support composition comparison is natural in the
coefficient sheaf. -/
theorem etaleLowerShriekCompInv_naturality
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (α : F ⟶ G) :
    (etaleLowerShriek (f ≫ g)).map α ≫ etaleLowerShriekCompInv_app f g G =
      etaleLowerShriekCompInv_app f g F ≫ (etaleLowerShriek f ⋙ etaleLowerShriek g).map α :=
  by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext W
    apply ConcreteCategory.hom_ext
    intro σ
    apply Subtype.ext
    apply Subtype.ext
    exact ConcreteCategory.congr_hom
      (congrArg (fun k ↦ k.hom.app W)
        ((etaleAbelianPushforwardCompIso f g).inv.naturality α)) σ.val

/-- The inverse composition comparison on compact-support direct images,
defined by inverse ordinary-pushforward transport and subgroup restrictions. -/
def etaleLowerShriekCompInv :
    etaleLowerShriek (f ≫ g) ⟶ etaleLowerShriek f ⋙ etaleLowerShriek g where
  app := etaleLowerShriekCompInv_app f g
  naturality := fun _ _ α ↦ etaleLowerShriekCompInv_naturality f g α

/-- Composition comparison followed by inverse comparison is the identity. -/
theorem etaleLowerShriekComp_hom_inv_id :
    etaleLowerShriekComp f g ≫ etaleLowerShriekCompInv f g =
      𝟙 (etaleLowerShriek f ⋙ etaleLowerShriek g) :=
  by
    apply NatTrans.ext
    funext F
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext W
    apply ConcreteCategory.hom_ext
    intro σ
    apply Subtype.ext
    apply Subtype.ext
    exact etaleLowerShriekCompInvAmbient_sectionMap f g F W.unop σ

/-- Inverse composition comparison followed by comparison is the identity. -/
theorem etaleLowerShriekComp_inv_hom_id :
    etaleLowerShriekCompInv f g ≫ etaleLowerShriekComp f g =
      𝟙 (etaleLowerShriek (f ≫ g)) :=
  by
    apply NatTrans.ext
    funext F
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext W
    apply ConcreteCategory.hom_ext
    intro σ
    apply Subtype.ext
    exact ConcreteCategory.congr_hom
      (congrArg (fun k ↦ k.hom.app W)
        ((etaleAbelianPushforwardCompIso f g).app F).inv_hom_id) σ.val

/-- The comparison `f_! ⋙ g_! ⟶ (f ≫ g)_!` is an isomorphism. -/
instance etaleLowerShriekComp_isIso : IsIso (etaleLowerShriekComp f g) where
  out := ⟨etaleLowerShriekCompInv f g, etaleLowerShriekComp_hom_inv_id f g,
    etaleLowerShriekComp_inv_hom_id f g⟩

/-- The functor isomorphism `f_! ⋙ g_! ≅ (f ≫ g)_!`. -/
def etaleLowerShriekCompIso :
    etaleLowerShriek f ⋙ etaleLowerShriek g ≅ etaleLowerShriek (f ≫ g) where
  hom := etaleLowerShriekComp f g
  inv := etaleLowerShriekCompInv f g
  hom_inv_id := etaleLowerShriekComp_hom_inv_id f g
  inv_hom_id := etaleLowerShriekComp_inv_hom_id f g

/-- The forward map of `etaleLowerShriekCompIso` is the compact-support
composition comparison. -/
theorem etaleLowerShriekCompIso_hom :
    (etaleLowerShriekCompIso f g).hom = etaleLowerShriekComp f g :=
  rfl

end AlgebraicGeometry.Scheme.Etale

end
