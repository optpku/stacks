module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Support
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AtlasCoequalizer
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Pullback

/-!
# Factorization through open immersions of algebraic spaces

A morphism of algebraic spaces factors through an open immersion if and only if the
induced map on points lands in the image of that immersion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

private theorem desc_of_etale_atlas {S : Scheme.{u}} {X Y : AlgebraicSpace S} {T : Over S}
    (p : yoneda.obj T ⟶ X.functorOfPoints)
    (he : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf p)
    (hp : Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) p)
    (d : ofOver T ⟶ Y)
    (w : ofOverMap (kernelPair p he.rep).t ≫ d =
      ofOverMap (kernelPair p he.rep).s ≫ d) :
    ∃ g : X ⟶ Y, p ≫ g = d := by
  obtain ⟨hc⟩ := isCoequalizer p he hp
  have hw : (Scheme.fppfTopology.over S).yoneda.map
      (kernelPair p he.rep).t ≫ sheafHom d =
      (Scheme.fppfTopology.over S).yoneda.map
        (kernelPair p he.rep).s ≫ sheafHom d :=
    Sheaf.hom_ext w
  let g := Cofork.IsColimit.desc hc (sheafHom d) hw
  refine ⟨g.hom, ?_⟩
  exact congrArg (fun z ↦ z.hom) (Cofork.IsColimit.π_desc' hc (sheafHom d) hw)

private theorem ext_of_etale_atlas {S : Scheme.{u}} {X Y : AlgebraicSpace S} {T : Over S}
    (p : yoneda.obj T ⟶ X.functorOfPoints)
    (he : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf p)
    (hp : Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) p)
    (g h : X ⟶ Y) (w : (p : ofOver T ⟶ X) ≫ g = p ≫ h) : g = h := by
  obtain ⟨hc⟩ := isCoequalizer p he hp
  have hw : sheafHom (p : ofOver T ⟶ X) ≫ toSmallSheafMap g =
      sheafHom (p : ofOver T ⟶ X) ≫ toSmallSheafMap h := Sheaf.hom_ext w
  have hg : toSmallSheafMap g = toSmallSheafMap h := Cofork.IsColimit.hom_ext hc hw
  exact congrArg (fun z : toSmallSheaf X ⟶ toSmallSheaf Y ↦ z.hom) hg

namespace IsOpenImmersion

set_option backward.isDefEq.respectTransparency false in
/-- A represented pullback of an open immersion contains every scheme point
when the test morphism lands in the open. This is a statement about images,
not a choice of a factorization. -/
theorem range_subset_representedPullback {S : Scheme.{u}} {X Z : AlgebraicSpace S}
    (i : Z ⟶ X) {U V : Over S}
    (f : ofOver U ⟶ X) (a : ofOver V ⟶ Z) (q : V ⟶ U)
    (sq : IsPullback (C := (Over S)ᵒᵖ ⥤ Type u) a (ofOverMap q) i f)
    (h : Set.range (Points.map f) ⊆ Set.range (Points.map i)) :
    Set.range (𝟙 U.left : U.left ⟶ U.left) ⊆ Set.range q.left := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨z, hz⟩ := h ⟨ofOver.pointsEquiv U x, rfl⟩
  have sq' : IsPullback (C := AlgebraicSpace S) a (ofOverMap q) i f :=
    IsPullback.of_isLimit (C := AlgebraicSpace S) (PullbackCone.IsLimit.mk (C := AlgebraicSpace S)
      (f := i) (g := f) (fst := a) (snd := ofOverMap q) sq.w
      (fun c ↦ sq.lift (c.fst : c.pt.functorOfPoints ⟶ Z.functorOfPoints)
        c.snd c.condition)
      (fun c ↦ sq.lift_fst _ _ _)
      (fun c ↦ sq.lift_snd _ _ _)
      (fun c m hm₁ hm₂ ↦ sq.hom_ext
        (hm₁.trans (sq.lift_fst _ _ _).symm)
        (hm₂.trans (sq.lift_snd _ _ _).symm)))
  obtain ⟨v, _, hv⟩ := Points.exists_of_map_eq sq' z (ofOver.pointsEquiv U x) hz
  obtain ⟨y, rfl⟩ := (ofOver.pointsEquiv V).surjective v
  refine ⟨y, ?_⟩
  apply (ofOver.pointsEquiv U).injective
  exact (ofOver.pointsEquiv_naturality q y).trans hv

/-- Lift a scheme test through an open immersion by the scheme open-immersion
lift on its represented pullback. The representation is the existing one
supplied by the input open-immersion property; no factorization is selected. -/
noncomputable def liftOfOver {S : Scheme.{u}} {X Z : AlgebraicSpace S}
    (i : Z ⟶ X) [H : IsOpenImmersion i] {U : Over S} (f : ofOver U ⟶ X)
    (h : Set.range (Points.map f) ⊆ Set.range (Points.map i)) : ofOver U ⟶ Z := by
  let q := H.presheaf.rep.snd f
  letI : AlgebraicGeometry.IsOpenImmersion q.left := H.presheaf.property_snd f
  let s := AlgebraicGeometry.IsOpenImmersion.lift q.left (𝟙 U.left)
    (range_subset_representedPullback i f (H.presheaf.rep.fst f) q
      (H.presheaf.rep.isPullback f) h)
  have hs : s ≫ q.left = 𝟙 U.left := AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _
  exact ofOverMap (Over.homMk s (by
    rw [← q.w, ← Category.assoc, hs, Category.id_comp])) ≫ H.presheaf.rep.fst f

set_option backward.isDefEq.respectTransparency false in
/-- The scheme-test lift retains the specified map into the ambient space. -/
@[reassoc]
theorem liftOfOver_fac {S : Scheme.{u}} {X Z : AlgebraicSpace S}
    (i : Z ⟶ X) [H : IsOpenImmersion i] {U : Over S} (f : ofOver U ⟶ X)
    (h : Set.range (Points.map f) ⊆ Set.range (Points.map i)) :
    liftOfOver i f h ≫ i = f := by
  letI : AlgebraicGeometry.IsOpenImmersion (H.presheaf.rep.snd f).left :=
    H.presheaf.property_snd f
  dsimp only [liftOfOver]
  change (yoneda.map (Over.homMk _ _) ≫ H.presheaf.rep.fst f) ≫
    (i : Z.functorOfPoints ⟶ X.functorOfPoints) = f
  rw [Category.assoc, H.presheaf.rep.w]
  rw [← Category.assoc, ← yoneda.map_comp]
  have hs := AlgebraicGeometry.IsOpenImmersion.lift_fac
    (H.presheaf.rep.snd f).left (𝟙 U.left)
    (range_subset_representedPullback i f (H.presheaf.rep.fst f)
      (H.presheaf.rep.snd f) (H.presheaf.rep.isPullback f) h)
  have he : (Over.homMk
      (AlgebraicGeometry.IsOpenImmersion.lift (H.presheaf.rep.snd f).left (𝟙 U.left)
        (range_subset_representedPullback i f (H.presheaf.rep.fst f)
          (H.presheaf.rep.snd f) (H.presheaf.rep.isPullback f) h)) (by
          rw [← (H.presheaf.rep.snd f).w, ← Category.assoc, hs, Category.id_comp]) ≫
        H.presheaf.rep.snd f : U ⟶ U) = 𝟙 U := by
    apply Over.OverMorphism.ext
    exact hs
  rw [he]
  exact (congrArg (fun t : yoneda.obj U ⟶ yoneda.obj U ↦
    t ≫ (f : yoneda.obj U ⟶ X.functorOfPoints)) (yoneda.map_id U)).trans
      (Category.id_comp f)

/-- The constructed lift is the unique factorization, so it is independent of
the representing pullback used for its construction. -/
theorem liftOfOver_uniq {S : Scheme.{u}} {X Z : AlgebraicSpace S}
    (i : Z ⟶ X) [IsOpenImmersion i] {U : Over S} (f : ofOver U ⟶ X)
    (h : Set.range (Points.map f) ⊆ Set.range (Points.map i))
    (g : ofOver U ⟶ Z) (hg : g ≫ i = f) : g = liftOfOver i f h :=
  (cancel_mono i).mp (hg.trans (liftOfOver_fac i f h).symm)

/-- A morphism of algebraic spaces factors through an open immersion if and only if the
induced map on points lands in the image of that immersion. -/
theorem exists_lift_iff_range_subset {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (i : Z ⟶ X) [IsOpenImmersion i] (f : Y ⟶ X) :
    (∃ g : Y ⟶ Z, g ≫ i = f) ↔
      Set.range (Points.map f) ⊆ Set.range (Points.map i) :=
  by
    constructor
    · rintro ⟨g, rfl⟩ x ⟨y, rfl⟩
      exact ⟨Points.map g y, by simp⟩
    · intro h
      obtain ⟨T, p₀, he, hp⟩ := Y.atlas
      let p : ofOver T ⟶ Y := p₀
      let pf : ofOver T ⟶ X := p ≫ f
      have hpf : Set.range (Points.map pf) ⊆ Set.range (Points.map i) := by
        intro x hx
        obtain ⟨u, rfl⟩ := hx
        refine h ⟨Points.map p u, ?_⟩
        simpa only [← Points.map_comp, pf]
      let d : ofOver T ⟶ Z := IsOpenImmersion.liftOfOver i pf hpf
      have hd : d ≫ i = pf := IsOpenImmersion.liftOfOver_fac i pf hpf
      obtain ⟨g, hg⟩ := desc_of_etale_atlas p₀ he hp d (by
        apply (cancel_mono i).mp
        rw [Category.assoc, hd, Category.assoc, hd]
        change yoneda.map (kernelPair p₀ he.rep).t ≫ p₀ ≫ f =
          yoneda.map (kernelPair p₀ he.rep).s ≫ p₀ ≫ f
        rw [kernelPair_t, kernelPair_s]
        rw [← Category.assoc, ← Category.assoc]
        exact congrArg
          (fun z : yoneda.obj (kernelPair p₀ he.rep).left ⟶ Y.functorOfPoints ↦
            z ≫ (f : Y.functorOfPoints ⟶ X.functorOfPoints))
          (he.rep.isPullback' p₀).w)
      refine ⟨g, ?_⟩
      apply ext_of_etale_atlas p₀ he hp
      change (p₀ ≫ g) ≫ i = p₀ ≫ f
      rw [hg]
      exact hd.trans (by rfl)

/-- A morphism of algebraic spaces factors uniquely through an open immersion if and only if
its image on points is contained in the image of that immersion. -/
theorem existsUnique_lift_iff_range_subset {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (i : Z ⟶ X) [IsOpenImmersion i] (f : Y ⟶ X) :
    (∃! g : Y ⟶ Z, g ≫ i = f) ↔
      Set.range (Points.map f) ⊆ Set.range (Points.map i) := by
  refine Iff.trans ?_ (exists_lift_iff_range_subset i f)
  constructor
  · rintro ⟨g, hg, _⟩
    exact ⟨g, hg⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, hg, fun g' hg' ↦ (cancel_mono i).mp (hg'.trans hg.symm)⟩

end IsOpenImmersion

namespace OpenSubspace

/-- A morphism of algebraic spaces factors through an open subspace if and only if the image of
points is contained in that subspace. -/
theorem exists_lift_iff_range_subset {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (X' : OpenSubspace X) (f : Y ⟶ X) :
    (∃ g : Y ⟶ X'.X, g ≫ X'.ι = f) ↔ Set.range (Points.map f) ⊆ X'.pointsSet := by
  refine Iff.trans
    (@IsOpenImmersion.exists_lift_iff_range_subset S X Y X'.X X'.ι X'.isOpenImmersion f) ?_
  rw [X'.pointsSet_eq]

end OpenSubspace

end AlgebraicGeometry.AlgebraicSpace
