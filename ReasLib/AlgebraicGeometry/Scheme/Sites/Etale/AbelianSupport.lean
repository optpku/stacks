module

public import Mathlib.Algebra.Category.Grp.Zero
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SectionSupport
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AbelianPullback

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

@[expose] public section

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Etale

variable {S : Scheme.{u}}

/-- The additive-group object obtained by taking the small-étale presheaf fiber of an
abelian sheaf at a geometric point of `S`. -/
noncomputable def geometricStalk
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u})
    (sbar : Scheme.GeometricPoint S) : AddCommGrpCat.{u} :=
  (@Scheme.pointSmallEtale S sbar.K inferInstance
    (@IsSepClosed.of_isAlgClosed sbar.K inferInstance sbar.isAlgClosed) sbar.hom).presheafFiber.obj F.1

/-- Geometric stalks have the same zero-object property for geometric points with the same image.
-/
theorem geometricStalk_isZero_iff_of_image_eq
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u})
    (sbar tbar : Scheme.GeometricPoint S)
    (himage : sbar.image = tbar.image) :
    IsZero (geometricStalk F sbar) ↔ IsZero (geometricStalk F tbar) := by
  set_option backward.isDefEq.respectTransparency false in
  suffices h : ∀ (sbar tbar : Scheme.GeometricPoint S), sbar.image = tbar.image →
      IsZero (geometricStalk F sbar) → IsZero (geometricStalk F tbar) from
    ⟨h sbar tbar himage, h tbar sbar himage.symm⟩
  intro sbar tbar himage hs
  letI := sbar.field
  letI := sbar.isAlgClosed
  letI := tbar.field
  letI := tbar.isAlgClosed
  let p := Scheme.pointSmallEtale tbar.hom
  have hz (z : geometricStalk F tbar) : z = 0 := by
    obtain ⟨U, x, σ, rfl⟩ := p.toPresheafFiber_jointly_surjective z
    change Over.mk tbar.hom ⟶ (Scheme.Etale.forget S).obj U at x
    let ū := Scheme.GeometricPoint.of tbar.K x.left
    obtain ⟨W, hW, hmax⟩ := exists_largest_vanishing_open F U σ
    have hx : U.hom (x.left (default : Spec (.of tbar.K))) = sbar.hom default := by
      exact (congrArg (fun f : Spec (.of tbar.K) ⟶ S => f default) x.w).trans himage.symm
    obtain ⟨l, hl, hli⟩ := Scheme.exists_fac_of_etale_of_isSepClosed
      U.hom sbar.hom (x.left (default : Spec (.of tbar.K))) hx
    let vbar := Scheme.GeometricPoint.of sbar.K l
    have hv : IsZero ((geometricStalkPoint U vbar).presheafFiber.obj F.1) := by
      change IsZero ((Scheme.pointSmallEtale (l ≫ U.hom)).presheafFiber.obj F.1)
      rw [hl]
      exact hs
    have hvz : geometricGerm U F σ vbar = 0 :=
      (AddCommGrpCat.subsingleton_of_isZero hv).elim _ _
    have hw := (geometric_germ_eq_zero_iff_mem F U σ W hW hmax vbar).mp hvz
    change l default ∈ W at hw
    rw [hli] at hw
    have ht := (geometric_germ_eq_zero_iff_mem F U σ W hW hmax ū).mpr hw
    change (Scheme.pointSmallEtale (x.left ≫ U.hom)).toPresheafFiber U
      (Over.homMk x.left) F.1 σ = 0 at ht
    have he : x.left ≫ U.hom = tbar.hom := x.w
    have ht' (s : Spec (.of tbar.K) ⟶ S) (h : x.left ≫ U.hom = s) :
        (Scheme.pointSmallEtale s).toPresheafFiber U (Over.homMk x.left h) F.1 σ = 0 := by
      subst s
      exact ht
    exact ht' tbar.hom he
  letI : Subsingleton (geometricStalk F tbar) := ⟨fun a b => (hz a).trans (hz b).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- The support of an abelian sheaf on the small étale site, as the points admitting a
geometric point with nonzero geometric stalk. -/
noncomputable def abelianSheafSupport
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) : Set S :=
  {s | ∃ sbar : Scheme.GeometricPoint S,
    sbar.image = s ∧ ¬ IsZero (geometricStalk F sbar)}

/-- Membership in the étale abelian-sheaf support is existence of a geometric point over the
point with nonzero geometric stalk. -/
theorem mem_abelianSheafSupport_iff
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) (s : S) :
    s ∈ abelianSheafSupport F ↔
      ∃ sbar : Scheme.GeometricPoint S,
        sbar.image = s ∧ ¬ IsZero (geometricStalk F sbar) := Iff.rfl

/-- For any geometric point, support membership is equivalent to nonvanishing of its geometric
stalk; this is independent of the chosen geometric point over the same scheme point. -/
theorem mem_abelianSheafSupport_iff_geometricStalk
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u})
    (sbar : Scheme.GeometricPoint S) :
    sbar.image ∈ abelianSheafSupport F ↔ ¬ IsZero (geometricStalk F sbar) := by
  constructor
  · rintro ⟨tbar, ht, hnonzero⟩ hs
    exact hnonzero ((geometricStalk_isZero_iff_of_image_eq F sbar tbar ht.symm).mp hs)
  · intro hs
    exact ⟨sbar, rfl, hs⟩

/-- The canonical largest Zariski open on which an étale section vanishes, represented as the
supremum of all vanishing opens. -/
noncomputable def largestVanishingOpen
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) (U : S.Etale)
    (σ : F.1.obj (op U)) : U.left.Opens :=
  sSup {W : U.left.Opens | vanishesOn F U σ W}

/-- The section vanishes on the canonical largest vanishing open. -/
theorem largestVanishingOpen_spec
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) (U : S.Etale)
    (σ : F.1.obj (op U)) :
    vanishesOn F U σ (largestVanishingOpen F U σ) := by
  obtain ⟨W, hW, hmax⟩ := exists_largest_vanishing_open F U σ
  have he : largestVanishingOpen F U σ = W :=
    le_antisymm (sSup_le hmax) (le_sSup hW)
  rw [he]
  exact hW

/-- Every open on which the section vanishes is contained in the canonical largest vanishing
open. -/
theorem le_largestVanishingOpen
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) (U : S.Etale)
    (σ : F.1.obj (op U)) (V : U.left.Opens) :
    vanishesOn F U σ V → V ≤ largestVanishingOpen F U σ :=
  fun h => le_sSup h

/-- The support of an étale section, as the bundled closed complement of its largest vanishing
open. -/
noncomputable def abelianSheafSectionSupport
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) (U : S.Etale)
    (σ : F.1.obj (op U)) : TopologicalSpace.Closeds U.left :=
  TopologicalSpace.Opens.compl (largestVanishingOpen F U σ)

/-- The closed support of a section is the complement of its canonical largest vanishing open. -/
theorem abelianSheafSectionSupport_def
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) (U : S.Etale)
    (σ : F.1.obj (op U)) :
    abelianSheafSectionSupport F U σ =
      TopologicalSpace.Opens.compl (largestVanishingOpen F U σ) := rfl

/-- A geometric point of `U` lies in the section support exactly when the corresponding geometric
germ of the section is nonzero. -/
theorem mem_abelianSheafSectionSupport_iff
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) (U : S.Etale)
    (σ : F.1.obj (op U)) (ū : Scheme.GeometricPoint U.left) :
    ū.image ∈ abelianSheafSectionSupport F U σ ↔
      geometricGerm U F σ ū ≠ 0 := by
  exact not_congr (geometric_germ_eq_zero_iff_mem F U σ _
    (largestVanishingOpen_spec F U σ) (le_largestVanishingOpen F U σ) ū).symm

/-- The support of a section of an abelian sheaf on the small étale site is closed
in the underlying scheme of its étale object. -/
theorem isClosed_abelianSheafSectionSupport
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) (U : S.Etale)
    (σ : F.1.obj (op U)) :
    IsClosed (abelianSheafSectionSupport F U σ : Set U.left) :=
  (abelianSheafSectionSupport F U σ).isClosed

set_option backward.isDefEq.respectTransparency false in
/-- The support of a sum of sections is contained in the union of their supports. -/
theorem abelianSheafSectionSupport_add_subset
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) (U : S.Etale)
    (σ σ' : F.1.obj (op U)) :
    (abelianSheafSectionSupport F U (σ + σ') : Set U.left) ⊆
      (abelianSheafSectionSupport F U σ : Set U.left) ∪
        (abelianSheafSectionSupport F U σ' : Set U.left) := by
  let W := largestVanishingOpen F U σ ⊓ largestVanishingOpen F U σ'
  let ψ : Scheme.Etale.mk (W.ι ≫ U.hom) ⟶ U := MorphismProperty.Over.homMk W.ι
  have hz (τ : F.1.obj (op U)) (h : W ≤ largestVanishingOpen F U τ) :
      F.1.map ψ.op τ = 0 := by
    apply (restrict_eq_zero_iff_image_subset F U τ _
      (largestVanishingOpen_spec F U τ) (le_largestVanishingOpen F U τ) ψ).mpr
    rintro _ ⟨x, rfl⟩
    exact h x.property
  have hv : vanishesOn F U (σ + σ') W := by
    change (F.1.map ψ.op).hom (σ + σ') = 0
    rw [map_add, hz σ inf_le_left, hz σ' inf_le_right, add_zero]
  have hl := le_largestVanishingOpen F U (σ + σ') W hv
  intro x hx
  by_contra hn
  have hn' := not_or.mp hn
  exact hx (hl ⟨by by_contra h; exact hn'.1 h, by by_contra h; exact hn'.2 h⟩)

set_option backward.isDefEq.respectTransparency false in
/-- A morphism of abelian sheaves cannot enlarge the support of a local section. -/
theorem abelianSheafSectionSupport_map_subset
    {F G : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G)
    (U : S.Etale) (σ : F.1.obj (op U)) :
    (abelianSheafSectionSupport G U (φ.hom.app (op U) σ) : Set U.left) ⊆
      (abelianSheafSectionSupport F U σ : Set U.left) := by
  have hv : vanishesOn G U (φ.hom.app (op U) σ) (largestVanishingOpen F U σ) := by
    unfold vanishesOn
    rw [← AddCommGrpCat.comp_apply, ← φ.hom.naturality, AddCommGrpCat.comp_apply]
    rw [largestVanishingOpen_spec]
    exact map_zero _
  have hl := le_largestVanishingOpen G U (φ.hom.app (op U) σ) _ hv
  intro x hx hzero
  exact hx (hl hzero)

/-- Pull back a local section by the inverse-image adjunction unit, then restrict to
an étale object mapping to the base change of its domain. -/
def abelianSheafSectionPullback {T : Scheme.{u}} (g : T ⟶ S)
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u})
    (U : S.Etale) (V : T.Etale) (a : V ⟶ (smallEtalePullback g).obj U) :
    F.obj.obj (op U) ⟶ ((Hom.etaleAbelianSheafPullback g).obj F).obj.obj (op V) :=
  (((smallEtalePullback g).sheafAdjunctionContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology T.smallEtaleTopology).unit.app F).hom.app (op U) ≫
    ((Hom.etaleAbelianSheafPullback g).obj F).obj.map a.op

/-- The section pullback evaluates by the adjunction unit followed by restriction. -/
@[simp]
theorem abelianSheafSectionPullback_apply {T : Scheme.{u}} (g : T ⟶ S)
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u})
    (U : S.Etale) (V : T.Etale) (a : V ⟶ (smallEtalePullback g).obj U)
    (σ : F.obj.obj (op U)) :
    abelianSheafSectionPullback g F U V a σ =
      ((Hom.etaleAbelianSheafPullback g).obj F).obj.map a.op
        ((((smallEtalePullback g).sheafAdjunctionContinuous AddCommGrpCat.{u}
          S.smallEtaleTopology T.smallEtaleTopology).unit.app F).hom.app (op U) σ) :=
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Pullback of sections commutes with restriction of their original domain. -/
theorem abelianSheafSectionPullback_naturality {T : Scheme.{u}} (g : T ⟶ S)
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) {U U' : S.Etale}
    (r : U ⟶ U') (V : T.Etale) (a : V ⟶ (smallEtalePullback g).obj U) :
    F.obj.map r.op ≫ abelianSheafSectionPullback g F U V a =
      abelianSheafSectionPullback g F U' V (a ≫ (smallEtalePullback g).map r) := by
  let G := (Hom.etaleAbelianSheafPullback g).obj F
  let η := ((smallEtalePullback g).sheafAdjunctionContinuous AddCommGrpCat.{u}
    S.smallEtaleTopology T.smallEtaleTopology).unit.app F
  have hn := η.hom.naturality r.op
  change F.obj.map r.op ≫ η.hom.app (op U) =
    η.hom.app (op U') ≫ G.obj.map ((smallEtalePullback g).map r).op at hn
  change F.obj.map r.op ≫ η.hom.app (op U) ≫ G.obj.map a.op =
    η.hom.app (op U') ≫ G.obj.map (a ≫ (smallEtalePullback g).map r).op
  rw [← Category.assoc, hn]
  simp only [op_comp, Functor.map_comp, Category.assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Pulling back an actual section cannot create support outside the inverse image
of its original support. No properness assumption on `g` is required. -/
theorem abelianSheafSectionSupport_pullback_subset {T : Scheme.{u}} (g : T ⟶ S)
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u})
    (U : S.Etale) (V : T.Etale) (a : V ⟶ (smallEtalePullback g).obj U)
    (σ : F.obj.obj (op U)) :
    abelianSheafSectionSupport ((Hom.etaleAbelianSheafPullback g).obj F) V
        (abelianSheafSectionPullback g F U V a σ) ≤
      (abelianSheafSectionSupport F U σ).preimage
        (a.left ≫ pullback.fst U.hom g).continuous := by
  let G := (Hom.etaleAbelianSheafPullback g).obj F
  let η := ((smallEtalePullback g).sheafAdjunctionContinuous AddCommGrpCat.{u}
    S.smallEtaleTopology T.smallEtaleTopology).unit.app F
  let W := largestVanishingOpen F U σ
  let W' : V.left.Opens := (a.left ≫ pullback.fst U.hom g) ⁻¹ᵁ W
  let U₀ : S.Etale := Scheme.Etale.mk (W.ι ≫ U.hom)
  let V₀ : T.Etale := Scheme.Etale.mk (W'.ι ≫ V.hom)
  let r : U₀ ⟶ U := MorphismProperty.Over.homMk W.ι
  let ψ : V₀ ⟶ V := MorphismProperty.Over.homMk W'.ι
  let p := W'.ι ≫ a.left ≫ pullback.fst U.hom g
  have hp : Set.range p ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact x.property
  let l := IsOpenImmersion.lift W.ι p hp
  have hl : l ≫ W.ι = p := IsOpenImmersion.lift_fac W.ι p hp
  have haw : a.left ≫ pullback.snd U.hom g = V.hom := a.w
  have hcomp : l ≫ U₀.hom = (W'.ι ≫ V.hom) ≫ g := by
    change l ≫ (W.ι ≫ U.hom) = _
    rw [← Category.assoc, hl]
    calc
      p ≫ U.hom = W'.ι ≫ a.left ≫ (pullback.fst U.hom g ≫ U.hom) := by
        simp only [p, Category.assoc]
      _ = W'.ι ≫ (a.left ≫ pullback.snd U.hom g) ≫ g := by
        rw [pullback.condition]
        simp only [Category.assoc]
      _ = (W'.ι ≫ V.hom) ≫ g := by rw [haw]; simp only [Category.assoc]
  let a₀ : V₀ ⟶ (smallEtalePullback g).obj U₀ :=
    MorphismProperty.Over.homMk (pullback.lift l (W'.ι ≫ V.hom) hcomp)
      (by
        change pullback.lift l (W'.ι ≫ V.hom) hcomp ≫ pullback.snd U₀.hom g =
          W'.ι ≫ V.hom
        exact pullback.lift_snd _ _ _)
  have ha : a₀ ≫ (smallEtalePullback g).map r = ψ ≫ a := by
    apply (MorphismProperty.Over.forget @Etale ⊤ T ⋙ Over.forget T).map_injective
    apply pullback.hom_ext
    · change (pullback.lift l (W'.ι ≫ V.hom) hcomp ≫
          pullback.lift (pullback.fst U₀.hom g ≫ W.ι)
            (pullback.snd U₀.hom g) _) ≫ pullback.fst U.hom g =
          (W'.ι ≫ a.left) ≫ pullback.fst U.hom g
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      exact hl
    · change (pullback.lift l (W'.ι ≫ V.hom) hcomp ≫
          pullback.lift (pullback.fst U₀.hom g ≫ W.ι)
            (pullback.snd U₀.hom g) _) ≫ pullback.snd U.hom g =
          (W'.ι ≫ a.left) ≫ pullback.snd U.hom g
      simp only [Category.assoc, pullback.lift_snd]
      simpa only [Category.assoc] using (congrArg (fun k => W'.ι ≫ k) haw).symm
  have hz : F.obj.map r.op σ = 0 := largestVanishingOpen_spec F U σ
  have hn := ConcreteCategory.congr_hom (η.hom.naturality r.op) σ
  have hu : G.obj.map ((smallEtalePullback g).map r).op (η.hom.app (op U) σ) = 0 := by
    change η.hom.app (op U₀) (F.obj.map r.op σ) =
      G.obj.map ((smallEtalePullback g).map r).op (η.hom.app (op U) σ) at hn
    rw [← hn, hz]
    exact map_zero _
  have hv : vanishesOn G V (abelianSheafSectionPullback g F U V a σ) W' := by
    change G.obj.map ψ.op (G.obj.map a.op (η.hom.app (op U) σ)) = 0
    have heq := congrArg (fun k => G.obj.map k.op (η.hom.app (op U) σ)) ha
    simp only [op_comp, Functor.map_comp, AddCommGrpCat.comp_apply] at heq
    exact heq.symm.trans
      ((congrArg (fun z => G.obj.map a₀.op z) hu).trans (map_zero _))
  have hle := le_largestVanishingOpen G V
    (abelianSheafSectionPullback g F U V a σ) W' hv
  intro x hx
  exact fun h => hx (hle h)

/-- The support of an abelian sheaf is the union of the images of the supports of
all its local sections. -/
theorem abelianSheafSupport_eq_iUnion_sectionSupport
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) :
    abelianSheafSupport F =
      ⋃ (U : S.Etale) (σ : F.1.obj (op U)),
        U.hom.base '' (abelianSheafSectionSupport F U σ : Set U.left) := by
  set_option backward.isDefEq.respectTransparency false in
  classical
  ext s
  constructor
  · rintro ⟨sbar, rfl, hs⟩
    letI := sbar.field
    letI := sbar.isAlgClosed
    let p := Scheme.pointSmallEtale sbar.hom
    have hn : ∃ z : geometricStalk F sbar, z ≠ 0 := by
      by_contra h
      push Not at h
      letI : Subsingleton (geometricStalk F sbar) := ⟨fun a b => (h a).trans (h b).symm⟩
      exact hs (AddCommGrpCat.isZero_of_subsingleton _)
    obtain ⟨z, hz⟩ := hn
    obtain ⟨U, x, σ, hσ⟩ := p.toPresheafFiber_jointly_surjective z
    change Over.mk sbar.hom ⟶ (Scheme.Etale.forget S).obj U at x
    let ū := Scheme.GeometricPoint.of sbar.K x.left
    have hg : geometricGerm U F σ ū ≠ 0 := by
      intro hg
      change (Scheme.pointSmallEtale (x.left ≫ U.hom)).toPresheafFiber U
        (Over.homMk x.left) F.1 σ = 0 at hg
      have he : x.left ≫ U.hom = sbar.hom := x.w
      apply hz
      have hg' (s : Spec (.of sbar.K) ⟶ S) (h : x.left ≫ U.hom = s) :
          (Scheme.pointSmallEtale s).toPresheafFiber U (Over.homMk x.left h) F.1 σ = 0 := by
        subst s
        exact hg
      exact hσ.symm.trans (hg' sbar.hom he)
    refine Set.mem_iUnion.mpr ⟨U, Set.mem_iUnion.mpr ⟨σ, ū.image,
      (mem_abelianSheafSectionSupport_iff F U σ ū).mpr hg, ?_⟩⟩
    exact congrArg (fun f : Spec (.of sbar.K) ⟶ S => f default) x.w
  · intro hs
    obtain ⟨U, hs⟩ := Set.mem_iUnion.mp hs
    obtain ⟨σ, x, hx, rfl⟩ := Set.mem_iUnion.mp hs
    let K := AlgebraicClosure (U.left.residueField x)
    let ū := Scheme.GeometricPoint.of K
      (Spec.map (CommRingCat.ofHom (algebraMap (U.left.residueField x) K)) ≫
        U.left.fromSpecResidueField x)
    have hu : ū.image = x := by
      change U.left.fromSpecResidueField x _ = x
      exact Scheme.fromSpecResidueField_apply _ _
    let sbar := Scheme.GeometricPoint.of K (ū.hom ≫ U.hom)
    have hg : geometricGerm U F σ ū ≠ 0 := by
      apply (mem_abelianSheafSectionSupport_iff F U σ ū).mp
      change ū.image ∈ (abelianSheafSectionSupport F U σ : Set U.left)
      rw [hu]
      exact hx
    refine ⟨sbar, ?_, ?_⟩
    · change U.hom ū.image = U.hom x
      rw [hu]
    · intro hz
      exact hg ((AddCommGrpCat.subsingleton_of_isZero hz).elim _ _)

/-- An epimorphism of abelian sheaves gives the reverse inclusion of supports. -/
theorem abelianSheafSupport_subset_of_epi
    {F G : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) [Epi φ] :
    abelianSheafSupport G ⊆ abelianSheafSupport F := by
  set_option backward.isDefEq.respectTransparency false in
  rintro s ⟨sbar, hs, hG⟩
  refine ⟨sbar, hs, ?_⟩
  intro hF
  letI := sbar.field
  letI := sbar.isAlgClosed
  let p := Scheme.pointSmallEtale sbar.hom
  let T : Sheaf S.smallEtaleTopology AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} := p.sheafFiber
  haveI : Epi (T.map φ) := inferInstance
  exact hG (IsZero.of_epi (T.map φ) hF)

/-- A monomorphism of abelian sheaves gives an inclusion of supports. -/
theorem abelianSheafSupport_subset_of_mono
    {F G : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G) [Mono φ] :
    abelianSheafSupport F ⊆ abelianSheafSupport G := by
  set_option backward.isDefEq.respectTransparency false in
  rintro s ⟨sbar, hs, hF⟩
  refine ⟨sbar, hs, ?_⟩
  intro hG
  letI := sbar.field
  letI := sbar.isAlgClosed
  let p := Scheme.pointSmallEtale sbar.hom
  let T : Sheaf S.smallEtaleTopology AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} := p.sheafFiber
  haveI : Mono (T.map φ) := inferInstance
  exact hF (IsZero.of_mono (T.map φ) hG)

end AlgebraicGeometry.Scheme.Etale

end
