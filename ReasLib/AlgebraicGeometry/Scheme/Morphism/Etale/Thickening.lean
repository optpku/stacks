module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Thickening.Global
public import ReasLib.RingTheory.RingHom.QuotientLift.LocallyNilpotent

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Etale

/-- Two morphisms into an étale scheme over the base agree if they agree on a
thickening. The diagonal is open, and the thickening is surjective on points. -/
theorem hom_ext_of_isThickening
    {S₀ S X B : Scheme.{u}} (i : S₀ ⟶ S) [IsThickening i]
    (f : X ⟶ B) [Etale f] {g₁ g₂ : S ⟶ X}
    (hig : i ≫ g₁ = i ≫ g₂) (hgf : g₁ ≫ f = g₂ ≫ f) : g₁ = g₂ := by
  let δ : X ⟶ pullback f f := pullback.diagonal f
  let γ : S ⟶ pullback f f := pullback.lift g₁ g₂ hgf
  haveI : IsOpenImmersion δ := inferInstanceAs (IsOpenImmersion (pullback.diagonal f))
  have hiγ : i ≫ γ = (i ≫ g₁) ≫ δ := by
    apply pullback.hom_ext
    · simp [γ, δ, pullback.lift_fst]
    · simpa [γ, δ, pullback.lift_snd] using hig.symm
  have hγ : Set.range γ ⊆ Set.range δ := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨t, rfl⟩ := i.surjective s
    refine ⟨g₁ (i t), ?_⟩
    exact (congrArg (fun k : S₀ ⟶ pullback f f ↦ k t) hiγ).symm
  let l : S ⟶ X := IsOpenImmersion.lift δ γ hγ
  have hl : l ≫ δ = γ := IsOpenImmersion.lift_fac _ _ _
  have h₁ : l = g₁ := by
    simpa [Category.assoc, γ, δ, pullback.lift_fst] using
      congrArg (fun k : S ⟶ pullback f f ↦ k ≫ pullback.fst f f) hl
  have h₂ : l = g₂ := by
    simpa [Category.assoc, γ, δ, pullback.lift_snd] using
      congrArg (fun k : S ⟶ pullback f f ↦ k ≫ pullback.snd f f) hl
  exact h₁.symm.trans h₂

/-- The coordinate-ring kernel of a thickening is locally nilpotent on each affine open.
Surjectivity makes the support of its kernel ideal sheaf the whole target. -/
theorem ker_app_isLocallyNilpotent_of_isThickening
    {T T' : Scheme.{u}} (i : T ⟶ T') [IsThickening i]
    (W : T'.Opens) (hW : IsAffineOpen W) :
    (RingHom.ker (i.app W).hom).IsLocallyNilpotent := by
  have hs : i.ker.support = ⊤ := by
    apply SetLike.coe_injective
    simp [Scheme.Hom.support_ker, range_eq_univ i]
  have hk : i.ker ≤ T'.nilradical := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_top]
    exact Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp hs.ge
  simpa [Ideal.IsLocallyNilpotent, _root_.nilradical, Scheme.Hom.ker_apply,
    Scheme.nilradical] using hk ⟨W, hW⟩

private lemma exists_lift_on_open_of_isThickening {X S T T' : Scheme.{u}} (f : X ⟶ S) [Etale f]
    (i : T ⟶ T') [IsThickening i]
    (g : T ⟶ X) (h : T' ⟶ S) (sq : CommSq g i f h)
    {U : S.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V)
    (e : V ≤ f ⁻¹ᵁ U) (W : T'.Opens) (hW : IsAffineOpen W)
    (eb : W ≤ h ⁻¹ᵁ U) (ea : i ⁻¹ᵁ W ≤ g ⁻¹ᵁ V) :
    ∃ l : W.toScheme ⟶ X,
      (i ∣_ W) ≫ l = (i ⁻¹ᵁ W).ι ≫ g ∧ l ≫ f = W.ι ≫ h := by
  have := f.etale_appLE hU hV e
  algebraize [(f.appLE U V e).hom, (h.appLE U W eb).hom, (i.app W).hom,
    (h.appLE U W eb ≫ i.app W).hom]
  have hcomm : f.appLE U V e ≫ g.appLE V (i ⁻¹ᵁ W) ea =
      h.appLE U W eb ≫ i.app W := by
    simp only [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, sq.w]
  let g₀ : Γ(X, V) →ₐ[Γ(S, U)] Γ(T, i ⁻¹ᵁ W) :=
    ⟨(g.appLE V (i ⁻¹ᵁ W) ea).hom,
      fun r ↦ congrArg (fun k : Γ(S, U) ⟶ Γ(T, i ⁻¹ᵁ W) ↦ k r) hcomm⟩
  let i₀ : Γ(T', W) →ₐ[Γ(S, U)] Γ(T, i ⁻¹ᵁ W) :=
    ⟨(i.app W).hom, fun r ↦ rfl⟩
  have hsurj : Function.Surjective i₀ := i.app_surjective W hW
  have hnil : (RingHom.ker i₀.toRingHom).IsLocallyNilpotent :=
    ker_app_isLocallyNilpotent_of_isThickening i W hW
  let ψ := Algebra.Smooth.liftOfSurjectiveOfLocallyNilpotent g₀ i₀ hsurj hnil
  have hleft : CommRingCat.ofHom ψ.toRingHom ≫ i.app W = g.appLE V (i ⁻¹ᵁ W) ea :=
    CommRingCat.hom_ext (congrArg AlgHom.toRingHom
      (Algebra.Smooth.comp_liftOfSurjectiveOfLocallyNilpotent g₀ i₀ hsurj hnil))
  have hright : f.appLE U V e ≫ CommRingCat.ofHom ψ.toRingHom = h.appLE U W eb :=
    CommRingCat.hom_ext ψ.comp_algebraMap
  refine ⟨W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ hV.fromSpec, ?_, ?_⟩
  · rw [← Scheme.Opens.toSpecΓ_naturality_assoc, ← Spec.map_comp_assoc, hleft,
      Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc, hV.toSpecΓ_fromSpec,
      Scheme.Hom.resLE_comp_ι]
  · rw [Category.assoc, Category.assoc, ← hU.SpecMap_appLE_fromSpec f hV e,
      ← Spec.map_comp_assoc, hright, Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc,
      hU.toSpecΓ_fromSpec, Scheme.Hom.resLE_comp_ι]

/-- An étale scheme morphism has a unique lift across any thickening. Local ring lifts
agree on overlaps by the open-diagonal argument, and hence glue.
This proposition records the lift, both triangle identities, and uniqueness without
selecting a public morphism from the existence proof. -/
theorem existsUnique_lift_of_isThickening
    {X S T T' : Scheme.{u}} (f : X ⟶ S) [Etale f]
    (i : T ⟶ T') [IsThickening i] (g : T ⟶ X)
    (h : T' ⟶ S) (sq : CommSq g i f h) : Nonempty (Unique sq.LiftStruct) := by
  classical
  have hloc : ∀ x : T', ∃ (W : T'.Opens) (_ : x ∈ W) (l : W.toScheme ⟶ X),
      (i ∣_ W) ≫ l = (i ⁻¹ᵁ W).ι ≫ g ∧ l ≫ f = W.ι ≫ h := by
    intro x
    obtain ⟨t, rfl⟩ := i.surjective x
    obtain ⟨_, ⟨U, hU, rfl⟩, htU, -⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f (g t))) isOpen_univ
    obtain ⟨_, ⟨V, hV, rfl⟩, htV, e⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open htU (f ⁻¹ᵁ U).isOpen
    obtain ⟨A, hA, hAi⟩ :=
      i.isClosedEmbedding.isEmbedding.isInducing.isOpen_iff.mp (g ⁻¹ᵁ V).isOpen
    have htA : i t ∈ A := by
      change t ∈ i ⁻¹' A
      rw [hAi]
      exact htV
    have htU' : h (i t) ∈ U := by
      change (i ≫ h) t ∈ (U : Set S)
      rw [← sq.w]
      exact htU
    obtain ⟨_, ⟨W, hW, rfl⟩, htW, hWA⟩ :=
      T'.isBasis_affineOpens.exists_subset_of_mem_open
        (show i t ∈ (⟨A, hA⟩ : T'.Opens) ⊓ h ⁻¹ᵁ U from ⟨htA, htU'⟩)
        ((⟨A, hA⟩ : T'.Opens) ⊓ h ⁻¹ᵁ U).isOpen
    have ea : i ⁻¹ᵁ W ≤ g ⁻¹ᵁ V := by
      intro y hy
      change y ∈ (g ⁻¹ᵁ V : Set T)
      rw [← hAi]
      exact (hWA hy).1
    obtain ⟨l, hl, hr⟩ := exists_lift_on_open_of_isThickening f i g h sq hU hV e W hW
      (hWA.trans inf_le_right) ea
    exact ⟨W, htW, l, hl, hr⟩
  choose W hx l hl hr using hloc
  have hcompat : ∀ j k,
      T'.homOfLE (inf_le_left : W j ⊓ W k ≤ W j) ≫ l j =
        T'.homOfLE (inf_le_right : W j ⊓ W k ≤ W k) ≫ l k := by
    intro j k
    have h₁ : i ∣_ (W j ⊓ W k) ≫ T'.homOfLE inf_le_left =
        T.homOfLE (show i ⁻¹ᵁ (W j ⊓ W k) ≤ i ⁻¹ᵁ W j from fun _ hx ↦ hx.1) ≫
          i ∣_ W j := by
      simp [← cancel_mono (W j).ι]
    have h₂ : i ∣_ (W j ⊓ W k) ≫ T'.homOfLE inf_le_right =
        T.homOfLE (show i ⁻¹ᵁ (W j ⊓ W k) ≤ i ⁻¹ᵁ W k from fun _ hx ↦ hx.2) ≫
          i ∣_ W k := by
      simp [← cancel_mono (W k).ι]
    letI : IsThickening (i ∣_ (W j ⊓ W k)) :=
      { toIsClosedImmersion := inferInstance
        toSurjective := IsZariskiLocalAtTarget.restrict (inferInstance : Surjective i) _ }
    apply hom_ext_of_isThickening (i ∣_ (W j ⊓ W k)) f
    · calc
        _ = (i ⁻¹ᵁ (W j ⊓ W k)).ι ≫ g := by
          rw [← Category.assoc, h₁, Category.assoc, hl j, Scheme.homOfLE_ι_assoc]
        _ = _ := by
          rw [← Category.assoc, h₂, Category.assoc, hl k, Scheme.homOfLE_ι_assoc]
    · simp only [Category.assoc, hr, Scheme.homOfLE_ι_assoc]
  have hc : IsOpenCover W := .mk (top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hx x⟩)
  let 𝒰 := T'.openCoverOfIsOpenCover W hc
  have hglue : ∀ j k, pullback.fst (𝒰.f j) (𝒰.f k) ≫ l j =
      pullback.snd _ _ ≫ l k := by
    change ∀ j k : T', pullback.fst (W j).ι (W k).ι ≫ l j =
      pullback.snd _ _ ≫ l k
    intro j k
    apply (cancel_epi (isPullback_opens_inf (W j) (W k)).isoPullback.hom).mp
    simpa only [IsPullback.isoPullback_hom_fst_assoc,
      IsPullback.isoPullback_hom_snd_assoc] using hcompat j k
  let lift := 𝒰.glueMorphisms l hglue
  have hleft : i ≫ lift = g := by
    let 𝒱 := T.openCoverOfIsOpenCover (fun j ↦ i ⁻¹ᵁ W j)
      (.mk (top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨i x, hx (i x)⟩))
    apply 𝒱.hom_ext
    change ∀ j : T', (i ⁻¹ᵁ W j).ι ≫ i ≫ lift = (i ⁻¹ᵁ W j).ι ≫ g
    intro j
    have hfac : (W j).ι ≫ lift = l j := 𝒰.ι_glueMorphisms l hglue j
    rw [← morphismRestrict_ι_assoc, hfac, hl j]
  have hright : lift ≫ f = h := by
    apply 𝒰.hom_ext
    change ∀ j : T', (W j).ι ≫ lift ≫ f = (W j).ι ≫ h
    intro j
    have hfac : (W j).ι ≫ lift = l j := 𝒰.ι_glueMorphisms l hglue j
    rw [← Category.assoc, hfac, hr j]
  refine ⟨{ default := ⟨lift, hleft, hright⟩, uniq := ?_ }⟩
  intro m
  apply CommSq.LiftStruct.ext
  exact hom_ext_of_isThickening i f
    (m.fac_left.trans hleft.symm) (m.fac_right.trans hright.symm)

set_option backward.isDefEq.respectTransparency false in
/-- Base change along a thickening induces a bijection on morphisms into an étale
scheme over the base. -/
theorem overPullbackMap_bijective_of_isThickening
    {S₀ S : Scheme.{u}} (i : S₀ ⟶ S) [IsThickening i]
    (X Y : Over S) [Etale X.hom] :
    Function.Bijective (fun f : Y ⟶ X ↦ (Over.pullback i).map f) := by
  let t : pullback Y.hom i ⟶ Y.left := pullback.fst Y.hom i
  letI : IsThickening t :=
    { toIsClosedImmersion := inferInstanceAs (IsClosedImmersion (pullback.fst Y.hom i))
      toSurjective := inferInstanceAs (Surjective (pullback.fst Y.hom i)) }
  constructor
  · intro a b hab
    apply Over.OverMorphism.ext
    apply hom_ext_of_isThickening t X.hom
    · have hh := congrArg
        (fun k : (Over.pullback i).obj Y ⟶ (Over.pullback i).obj X ↦
          k.left ≫ pullback.fst X.hom i) hab
      change pullback.lift (pullback.fst Y.hom i ≫ a.left) (pullback.snd Y.hom i) _ ≫
          pullback.fst X.hom i =
        pullback.lift (pullback.fst Y.hom i ≫ b.left) (pullback.snd Y.hom i) _ ≫
          pullback.fst X.hom i at hh
      simpa only [pullback.lift_fst] using hh
    · exact a.w.trans b.w.symm
  · intro a
    let a₀ : pullback Y.hom i ⟶ pullback X.hom i := a.left
    have ha : a₀ ≫ pullback.snd X.hom i = pullback.snd Y.hom i := a.w
    let g : pullback Y.hom i ⟶ X.left := a₀ ≫ pullback.fst X.hom i
    let sq : CommSq g t X.hom Y.hom := ⟨by
      change (a₀ ≫ pullback.fst X.hom i) ≫ X.hom =
        pullback.fst Y.hom i ≫ Y.hom
      calc
        _ = (a₀ ≫ pullback.snd X.hom i) ≫ i := by
          rw [Category.assoc, pullback.condition, Category.assoc]
        _ = pullback.snd Y.hom i ≫ i := congrArg (· ≫ i) ha
        _ = _ := pullback.condition.symm⟩
    obtain ⟨lifting⟩ := existsUnique_lift_of_isThickening X.hom t g Y.hom sq
    let l := lifting.default.l
    refine ⟨Over.homMk l lifting.default.fac_right, ?_⟩
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change pullback.lift (pullback.fst Y.hom i ≫ l) (pullback.snd Y.hom i) _ ≫
        pullback.fst X.hom i = a.left ≫ pullback.fst X.hom i
      rw [pullback.lift_fst]
      exact lifting.default.fac_left
    · change pullback.lift (pullback.fst Y.hom i ≫ l) (pullback.snd Y.hom i) _ ≫
        pullback.snd X.hom i = a.left ≫ pullback.snd X.hom i
      rw [pullback.lift_snd]
      exact a.w.symm

/-- The base-change map on the full category of étale schemes is bijective for
an arbitrary thickening. This is the restriction of the preceding hom-set theorem. -/
theorem etaleOverPullbackMap_bijective_of_isThickening
    {S₀ S : Scheme.{u}} (i : S₀ ⟶ S) [IsThickening i]
    (X Y : MorphismProperty.Over (@Etale) ⊤ S) :
    Function.Bijective
      ((MorphismProperty.Over.pullback (@Etale) ⊤ i).map :
        (X ⟶ Y) → _) := by
  let F := MorphismProperty.Over.forget (@Etale) ⊤ S
  let F₀ := MorphismProperty.Over.forget (@Etale) ⊤ S₀
  letI : Etale (F.obj Y).hom := Y.prop
  have hb := overPullbackMap_bijective_of_isThickening i (F.obj Y) (F.obj X)
  constructor
  · intro f g h
    apply F.map_injective
    apply hb.1
    exact congrArg F₀.map h
  · intro g
    obtain ⟨f, hf⟩ := hb.2 (F₀.map g)
    refine ⟨MorphismProperty.Over.Hom.mk f trivial, ?_⟩
    apply F₀.map_injective
    exact hf

/-- Base change on étale schemes along a general thickening is full. This
Prop-valued interface does not select a lift of a morphism. -/
instance etaleOverPullback_full_of_isThickening
    {S₀ S : Scheme.{u}} (i : S₀ ⟶ S) [IsThickening i] :
    (MorphismProperty.Over.pullback (@Etale) ⊤ i).Full where
  map_surjective {X Y} := (etaleOverPullbackMap_bijective_of_isThickening i X Y).2

/-- Base change on étale schemes along a general thickening is faithful. -/
instance etaleOverPullback_faithful_of_isThickening
    {S₀ S : Scheme.{u}} (i : S₀ ⟶ S) [IsThickening i] :
    (MorphismProperty.Over.pullback (@Etale) ⊤ i).Faithful where
  map_injective {X Y} := (etaleOverPullbackMap_bijective_of_isThickening i X Y).1

/-- Étale schemes lift across any thickening, up to isomorphism. This is kept as
an existence proposition: no lifting object or quasi-inverse is selected from it. -/
theorem etaleOverPullback_essSurj_of_isThickening
    {S₀ S : Scheme.{u}} (i : S₀ ⟶ S) [IsThickening i] :
    (MorphismProperty.Over.pullback (@Etale) ⊤ i).EssSurj := by
  letI : (Scheme.smallEtalePullback i).Full := etaleOverPullback_full_of_isThickening i
  letI : (Scheme.smallEtalePullback i).Faithful := etaleOverPullback_faithful_of_isThickening i
  constructor
  intro Y
  exact nonempty_etaleOverPullbackLift_of_isThickening i Y

end AlgebraicGeometry.Etale
