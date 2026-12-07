module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.CategoryTheory.Limits.Shapes.Products

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Size
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.FullSiteTransport
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChosenFppf

/-!
# Fixed-site presentations and relative geometry

The generic transport lemmas preserve the representing objects. The sheaf to
presheaf comparison below uses the actual objects of `Over S` and is independent
of the formal-algebraic-space recognition theorem.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v₁ v₂ v₃ u₁ u₂ u₃

namespace AlgebraicGeometry.ChosenBigFppfSite.PresentationComparison

section Transport

variable {C : Type u₁} [Category.{v₁} C]
  {D : Type u₂} [Category.{v₂} D] {E : Type u₃} [Category.{v₃} E]

/-- A fully faithful functor preserving pullbacks preserves and reflects
relative representability, without changing the representing objects. -/
theorem relativelyRepresentable_map_iff (A : C ⥤ D) (L : D ⥤ E)
    [L.Full] [L.Faithful] [PreservesLimitsOfShape WalkingCospan L]
    {X Y : D} (f : X ⟶ Y) :
    (A ⋙ L).relativelyRepresentable (L.map f) ↔ A.relativelyRepresentable f := by
  constructor
  · intro h U g
    obtain ⟨R, s, t, ht⟩ := h (L.map g)
    obtain ⟨t, rfl⟩ := L.map_surjective t
    exact ⟨R, s, t, ht.of_map_of_faithful L⟩
  · intro h U g
    obtain ⟨g, rfl⟩ := L.map_surjective g
    obtain ⟨R, s, t, ht⟩ := h g
    exact ⟨R, s, L.map t, ht.map L⟩

/-- Relative morphism properties also transport through a fully faithful
functor preserving pullbacks. -/
theorem relative_map_iff (P : MorphismProperty C) (A : C ⥤ D) (L : D ⥤ E)
    [L.Full] [L.Faithful] [PreservesLimitsOfShape WalkingCospan L]
    {X Y : D} (f : X ⟶ Y) :
    P.relative (A ⋙ L) (L.map f) ↔ P.relative A f := by
  constructor
  · rintro ⟨h, hp⟩
    refine ⟨(relativelyRepresentable_map_iff A L f).1 h, ?_⟩
    intro U R g t s ht
    exact hp (L.map g) (L.map t) s (ht.map L)
  · rintro ⟨h, hp⟩
    refine ⟨(relativelyRepresentable_map_iff A L f).2 h, ?_⟩
    intro U R g t s ht
    obtain ⟨g, rfl⟩ := L.map_surjective g
    obtain ⟨t, rfl⟩ := L.map_surjective t
    exact hp g t s (ht.of_map_of_faithful L)

/-- Replacing the representing functor by a naturally isomorphic one does
not change relative representability. -/
theorem relativelyRepresentable_natIso_iff {A B : C ⥤ D} (e : A ≅ B)
    {X Y : D} (f : X ⟶ Y) :
    A.relativelyRepresentable f ↔ B.relativelyRepresentable f := by
  suffices h : ∀ {A B : C ⥤ D} (e : A ≅ B),
      A.relativelyRepresentable f → B.relativelyRepresentable f from
    ⟨h e, h e.symm⟩
  intro A B e h U g
  obtain ⟨R, s, t, ht⟩ := h ((e.app U).hom ≫ g)
  refine ⟨R, s, (e.app R).inv ≫ t, ?_⟩
  apply ht.of_iso (e.app R) (Iso.refl X) (e.app U) (Iso.refl Y)
  · simp
  · exact e.hom.naturality s
  · simp
  · simp

/-- Relative geometric properties are independent of a natural isomorphism
of representing functors. -/
theorem relative_natIso_iff (P : MorphismProperty C) {A B : C ⥤ D} (e : A ≅ B)
    {X Y : D} (f : X ⟶ Y) : P.relative A f ↔ P.relative B f := by
  suffices h : ∀ {A B : C ⥤ D} (e : A ≅ B),
      P.relative A f → P.relative B f from ⟨h e, h e.symm⟩
  intro A B e h
  refine ⟨(relativelyRepresentable_natIso_iff e f).1 h.1, ?_⟩
  intro U R g t s ht
  apply h.2 ((e.app U).hom ≫ g) ((e.app R).hom ≫ t) s
  apply ht.of_iso (e.app R).symm (Iso.refl X) (e.app U).symm (Iso.refl Y)
  · simp
  · exact e.inv.naturality s
  · simp
  · simp

set_option backward.isDefEq.respectTransparency false in
/-- Two covering maps transport using the same two representing objects.
Only morphisms are recovered by fullness, inside this proposition proof. -/
theorem presentation_iff (A : C ⥤ D) (L : D ⥤ E) {B : C ⥤ E}
    [L.Full] [L.Faithful] [HasPullbacks D] [HasPullbacks E]
    [PreservesLimitsOfShape WalkingCospan L] (e : A ⋙ L ≅ B)
    (P : MorphismProperty D) (Q : MorphismProperty E) [Q.RespectsIso]
    (hPQ : ∀ {X Y : D} (f : X ⟶ Y), Q (L.map f) ↔ P f)
    (X : D) (U R : C) :
    (∃ (π : B.obj U ⟶ L.obj X) (σ : B.obj R ⟶ pullback π π), Q π ∧ Q σ) ↔
      ∃ (π : A.obj U ⟶ X) (σ : A.obj R ⟶ pullback π π), P π ∧ P σ := by
  have h (π : A.obj U ⟶ X) :
      (∃ σ : B.obj R ⟶ pullback ((e.app U).inv ≫ L.map π) ((e.app U).inv ≫ L.map π),
        Q σ) ↔ ∃ σ : A.obj R ⟶ pullback π π, P σ := by
    let sq : IsPullback
        (L.map (pullback.fst π π) ≫ (e.app U).hom)
        (L.map (pullback.snd π π) ≫ (e.app U).hom)
        ((e.app U).inv ≫ L.map π) ((e.app U).inv ≫ L.map π) :=
      ((IsPullback.of_hasPullback π π).map L).of_iso
        (Iso.refl _) (e.app U) (e.app U) (Iso.refl _)
        (by simp) (by simp)
        (by simp [Iso.hom_inv_id_app_assoc])
        (by simp [Iso.hom_inv_id_app_assoc])
    let i := sq.isoPullback
    constructor
    · rintro ⟨σ, hσ⟩
      obtain ⟨s, hs⟩ := L.map_surjective ((e.app R).hom ≫ σ ≫ i.inv)
      refine ⟨s, (hPQ s).1 ?_⟩
      rw [hs]
      simpa only [MorphismProperty.cancel_left_of_respectsIso,
        MorphismProperty.cancel_right_of_respectsIso] using hσ
    · rintro ⟨σ, hσ⟩
      refine ⟨(e.app R).inv ≫ L.map σ ≫ i.hom, ?_⟩
      simpa only [MorphismProperty.cancel_left_of_respectsIso,
        MorphismProperty.cancel_right_of_respectsIso] using (hPQ σ).2 hσ
  constructor
  · rintro ⟨π, σ, hπ, hσ⟩
    obtain ⟨p, hp⟩ := L.map_surjective ((e.app U).hom ≫ π)
    have heq : π = (e.app U).inv ≫ L.map p := by simp [hp]
    have hσ' : Q (σ ≫ (pullback.congrHom heq heq).hom) :=
      (Q.cancel_right_of_respectsIso _ _).2 hσ
    obtain ⟨s, hs⟩ := (h p).1 ⟨_, hσ'⟩
    refine ⟨p, s, (hPQ p).1 ?_, hs⟩
    rw [hp]
    exact (Q.cancel_left_of_respectsIso _ _).2 hπ
  · rintro ⟨π, σ, hπ, hσ⟩
    obtain ⟨s, hs⟩ := (h π).2 ⟨σ, hσ⟩
    exact ⟨(e.app U).inv ≫ L.map π, s,
      (Q.cancel_left_of_respectsIso _ _).2 ((hPQ π).2 hπ), hs⟩

end Transport

end AlgebraicGeometry.ChosenBigFppfSite.PresentationComparison

namespace AlgebraicGeometry.ChosenBigFppfSite

section Geometry

variable {𝒮 : ChosenBigFppfSite.{u, v₁}} {S : 𝒮.carrier}
  [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v₁))]
  [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v₁)))]

/-- Changing a sheaf by a specified isomorphism preserves algebraicity,
by transporting the diagonal and the original atlas. -/
theorem isAlgebraicSpace_of_iso
    {X Y : Sheaf (𝒮.bigTopology S) (Type (max u v₁))} (e : X ≅ Y)
    (hY : IsAlgebraicSpace Y) : IsAlgebraicSpace X := by
  constructor
  · exact ((𝒮.bigTopology S).sheafifiedRepresentableFunctor.relativelyRepresentable.arrow_mk_iso_iff
      (Arrow.isoMk e (prod.mapIso e e) (prod.diag_map e.hom).symm)).mpr
        hY.representableDiagonal
  · obtain ⟨U, p, hp, hs⟩ := hY.atlas
    letI := hs
    refine ⟨U, p ≫ e.inv, ?_, inferInstance⟩
    exact (MorphismProperty.cancel_right_of_respectsIso
      ((MorphismProperty.inverseImage (@Etale) (𝒮.bigToScheme S)).relative
        (𝒮.bigTopology S).sheafifiedRepresentableFunctor) p e.inv).2 hp

/-- A specified isomorphism of the source preserves the full atlas geometry:
algebraic-space representability and étaleness after scheme base change. -/
theorem etale_precomp_iso
    {X' X Y : Sheaf (𝒮.bigTopology S) (Type (max u v₁))}
    (e : X' ≅ X) (f : X ⟶ Y) (hf : etale f) : etale (e.hom ≫ f) := by
  have sq (U : 𝒮.bigSite S)
      (ξ : (𝒮.bigTopology S).sheafifiedRepresentable U ⟶ Y) :
      IsPullback (pullback.fst ξ f) (pullback.snd ξ f ≫ e.inv) ξ (e.hom ≫ f) :=
    (IsPullback.of_hasPullback ξ f).of_iso
      (Iso.refl _) (Iso.refl _) e.symm (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  refine ⟨fun {U} ξ ↦ isAlgebraicSpace_of_iso (sq U ξ).isoPullback.symm (hf.1 ξ), ?_⟩
  intro U ξ V φ hφ
  have hφ' : AlgebraicGeometry.relativelyEtale (φ ≫ (sq U ξ).isoPullback.inv) :=
    (MorphismProperty.cancel_right_of_respectsIso
      ((MorphismProperty.inverseImage (@Etale) (𝒮.bigToScheme S)).relative
        (𝒮.bigTopology S).sheafifiedRepresentableFunctor) _ _).2 hφ
  have h := hf.2 ξ (φ ≫ (sq U ξ).isoPullback.inv) hφ'
  simpa only [Category.assoc, IsPullback.isoPullback_inv_fst] using h

/-- A specified source comparison preserves and reflects representability
by algebraic spaces; the base changes are compared by their pullback property. -/
theorem representableByAlgebraicSpaces_precomp_iso_iff
    {X' X Y : Sheaf (𝒮.bigTopology S) (Type (max u v₁))}
    (e : X' ≅ X) (f : X ⟶ Y) :
    representableByAlgebraicSpaces (e.hom ≫ f) ↔
      representableByAlgebraicSpaces f := by
  have transport {A B : Sheaf (𝒮.bigTopology S) (Type (max u v₁))}
      (i : A ≅ B) (g : B ⟶ Y) (hg : representableByAlgebraicSpaces g) :
      representableByAlgebraicSpaces (i.hom ≫ g) := by
    intro U ξ
    let sq : IsPullback (pullback.fst ξ g) (pullback.snd ξ g ≫ i.inv)
        ξ (i.hom ≫ g) :=
      (IsPullback.of_hasPullback ξ g).of_iso
        (Iso.refl _) (Iso.refl _) i.symm (Iso.refl _)
        (by simp) (by simp) (by simp) (by simp)
    exact isAlgebraicSpace_of_iso sq.isoPullback.symm (hg ξ)
  constructor
  · intro h
    simpa using transport e.symm (e.hom ≫ f) h
  · exact transport e f

/-- The complete relative étale predicate is invariant under a specified
source comparison, in both directions. -/
theorem etale_precomp_iso_iff
    {X' X Y : Sheaf (𝒮.bigTopology S) (Type (max u v₁))}
    (e : X' ≅ X) (f : X ⟶ Y) : etale (e.hom ≫ f) ↔ etale f := by
  constructor
  · intro h
    simpa using etale_precomp_iso e.symm (e.hom ≫ f) h
  · exact etale_precomp_iso e f

set_option backward.isDefEq.respectTransparency false in
/-- Replacing each chart by an isomorphic sheaf preserves joint local
surjectivity for the actual copairings of any two specified coproducts. -/
theorem cofan_isLocallySurjective_iff_of_iso
    [HasSheafify (𝒮.bigTopology S) (Type (max u v₁))]
    {ι : Type u₂}
    {X_ Y_ : ι → Sheaf (𝒮.bigTopology S) (Type (max u v₁))}
    {X : Sheaf (𝒮.bigTopology S) (Type (max u v₁))}
    (c : Cofan X_) (hc : IsColimit c) (d : Cofan Y_) (hd : IsColimit d)
    (e : ∀ i, X_ i ≅ Y_ i) (π : ∀ i, Y_ i ⟶ X) :
    Sheaf.IsLocallySurjective (Cofan.IsColimit.desc hc (fun i ↦ (e i).hom ≫ π i)) ↔
      Sheaf.IsLocallySurjective (Cofan.IsColimit.desc hd π) := by
  rw [Sheaf.isLocallySurjective_iff_epi, Sheaf.isLocallySurjective_iff_epi]
  constructor
  · intro h
    letI := h
    refine ⟨fun {Z} a b hab ↦ ?_⟩
    apply (cancel_epi (Cofan.IsColimit.desc hc (fun i ↦ (e i).hom ≫ π i))).1
    apply Cofan.IsColimit.hom_ext hc
    intro i
    simp only [Cofan.IsColimit.fac_assoc]
    have hi := congrArg (fun k ↦ d.inj i ≫ k) hab
    simpa only [Cofan.IsColimit.fac_assoc, Category.assoc] using
      congrArg (fun k ↦ (e i).hom ≫ k) hi
  · intro h
    letI := h
    refine ⟨fun {Z} a b hab ↦ ?_⟩
    apply (cancel_epi (Cofan.IsColimit.desc hd π)).1
    apply Cofan.IsColimit.hom_ext hd
    intro i
    simp only [Cofan.IsColimit.fac_assoc]
    apply (cancel_epi (e i).hom).1
    have hi := congrArg (fun k ↦ c.inj i ≫ k) hab
    simpa only [Cofan.IsColimit.fac_assoc, Category.assoc] using hi

end Geometry

section FullSite

set_option backward.isDefEq.respectTransparency false in
/-- Relative scheme properties transport along the specified full-site
representable comparison. No algebraic-space recognition theorem is used. -/
theorem fullUliftSheafFunctor_relative_iff (S : Scheme.{u})
    (P : MorphismProperty (Over S))
    {F G : Sheaf (Scheme.fppfTopology.over S) (Type u)} (f : F ⟶ G) :
    P.relative (full.bigTopology S).sheafifiedRepresentableFunctor
        ((fullUliftSheafFunctor S).map f) ↔
      P.relative (fullSmallYonedaSheaf S) f := by
  rw [← PresentationComparison.relative_natIso_iff P
    (fullUliftSheafFunctor_representableIso S)]
  exact PresentationComparison.relative_map_iff P _ _ f

set_option backward.isDefEq.respectTransparency false in
/-- Relative representability by schemes has the same fixed representing
objects before and after the universe lift. -/
theorem fullUliftSheafFunctor_relativelyRepresentable_iff (S : Scheme.{u})
    {F G : Sheaf (Scheme.fppfTopology.over S) (Type u)} (f : F ⟶ G) :
    (full.bigTopology S).sheafifiedRepresentableFunctor.relativelyRepresentable
        ((fullUliftSheafFunctor S).map f) ↔
      (fullSmallYonedaSheaf S).relativelyRepresentable f := by
  rw [← PresentationComparison.relativelyRepresentable_natIso_iff
    (fullUliftSheafFunctor_representableIso S)]
  exact PresentationComparison.relativelyRepresentable_map_iff _ _ f

/-- The lifted cofan uses exactly the images of the original injections. -/
def fullUliftCofan {S : Scheme.{u}} {ι : Type u}
    {F : ι → Sheaf (Scheme.fppfTopology.over S) (Type u)} (c : Cofan F) :
    Cofan (fun i ↦ (fullUliftSheafFunctor S).obj (F i)) :=
  Cofan.mk ((fullUliftSheafFunctor S).obj c.pt)
    (fun i ↦ (fullUliftSheafFunctor S).map (c.inj i))

/-- Colimit preservation supplies the universal property of the lifted cofan. -/
def fullUliftCofanIsColimit {S : Scheme.{u}} {ι : Type u}
    {F : ι → Sheaf (Scheme.fppfTopology.over S) (Type u)}
    (c : Cofan F) (hc : IsColimit c) : IsColimit (fullUliftCofan c) :=
  Cofan.isColimitMapCoconeEquiv (fullUliftSheafFunctor S) F c
    (isColimitOfPreserves (fullUliftSheafFunctor S) hc)

/-- The transported atlas copairing is the image of the original copairing. -/
theorem fullUliftCofan_desc {S : Scheme.{u}} {ι : Type u}
    {F : ι → Sheaf (Scheme.fppfTopology.over S) (Type u)}
    {X : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    (c : Cofan F) (hc : IsColimit c) (π : ∀ i, F i ⟶ X) :
    Cofan.IsColimit.desc (fullUliftCofanIsColimit c hc)
        (fun i ↦ (fullUliftSheafFunctor S).map (π i)) =
      (fullUliftSheafFunctor S).map (Cofan.IsColimit.desc hc π) := by
  apply (fullUliftCofanIsColimit c hc).hom_ext
  intro i
  change (fullUliftSheafFunctor S).map (c.inj i.as) ≫ _ =
    (fullUliftSheafFunctor S).map (c.inj i.as) ≫ _
  rw [← Functor.map_comp, Cofan.IsColimit.fac]
  exact Cofan.IsColimit.fac (fullUliftCofanIsColimit c hc) _ i.as

/-- Joint local surjectivity holds for the actual lifted atlas copairing,
including an empty index type. -/
theorem fullUliftCofan_isLocallySurjective_iff {S : Scheme.{u}} {ι : Type u}
    {F : ι → Sheaf (Scheme.fppfTopology.over S) (Type u)}
    {X : Sheaf (Scheme.fppfTopology.over S) (Type u)}
    (c : Cofan F) (hc : IsColimit c) (π : ∀ i, F i ⟶ X) :
    Sheaf.IsLocallySurjective (Cofan.IsColimit.desc (fullUliftCofanIsColimit c hc)
        (fun i ↦ (fullUliftSheafFunctor S).map (π i))) ↔
      Sheaf.IsLocallySurjective (Cofan.IsColimit.desc hc π) := by
  rw [fullUliftCofan_desc]
  exact fullUliftSheafFunctor_isLocallySurjective_iff S _

set_option backward.isDefEq.respectTransparency false in
theorem fullUliftSheafFunctor_presentation_iff (S : Scheme.{u})
    (F : Sheaf (Scheme.fppfTopology.over S) (Type u)) (U R : Over S) :
    (∃ (π : (full.bigTopology S).sheafifiedRepresentable U ⟶
        (fullUliftSheafFunctor S).obj F)
      (σ : (full.bigTopology S).sheafifiedRepresentable R ⟶ pullback π π),
      Sheaf.IsLocallySurjective π ∧ Sheaf.IsLocallySurjective σ) ↔
    ∃ (π : (Scheme.fppfTopology.over S).yoneda.obj U ⟶ F)
      (σ : (Scheme.fppfTopology.over S).yoneda.obj R ⟶ pullback π π),
      Sheaf.IsLocallySurjective π ∧ Sheaf.IsLocallySurjective σ := by
  let P : MorphismProperty (Sheaf (Scheme.fppfTopology.over S) (Type u)) :=
    fun _ _ f ↦ Sheaf.IsLocallySurjective f
  let Q : MorphismProperty (Sheaf (full.bigTopology S) (Type (u + 1))) :=
    fun _ _ f ↦ Sheaf.IsLocallySurjective f
  letI : Q.RespectsIso := {
    precomp := fun e he f hf ↦ by
      letI : IsIso e := he
      letI : Sheaf.IsLocallySurjective f := hf
      change Sheaf.IsLocallySurjective (e ≫ f)
      infer_instance
    postcomp := fun e he f hf ↦ by
      letI : IsIso e := he
      letI : Sheaf.IsLocallySurjective f := hf
      change Sheaf.IsLocallySurjective (f ≫ e)
      infer_instance }
  exact PresentationComparison.presentation_iff
    (fullSmallYonedaSheaf S) (fullUliftSheafFunctor S)
    (fullUliftSheafFunctor_representableIso S) P Q
    (fun {X Y} f ↦ fullUliftSheafFunctor_isLocallySurjective_iff S f)
    F U R

theorem exists_presentation_fullUlift_iff (S : Scheme.{u})
    (F : Sheaf (Scheme.fppfTopology.over S) (Type u)) :
    (∃ (U R : Over S)
      (π : (full.bigTopology S).sheafifiedRepresentable U ⟶
        (fullUliftSheafFunctor S).obj F)
      (σ : (full.bigTopology S).sheafifiedRepresentable R ⟶ pullback π π),
      Sheaf.IsLocallySurjective π ∧ Sheaf.IsLocallySurjective σ) ↔
    ∃ (U R : Over S) (π : (Scheme.fppfTopology.over S).yoneda.obj U ⟶ F)
      (σ : (Scheme.fppfTopology.over S).yoneda.obj R ⟶ pullback π π),
      Sheaf.IsLocallySurjective π ∧ Sheaf.IsLocallySurjective σ :=
  fullUliftSheafFunctor_exists_presentation_iff F

theorem isCoequalizerOfRepresentables_fullUlift_iff (S : Scheme.{u})
    (F : Sheaf (Scheme.fppfTopology.over S) (Type u)) :
    IsCoequalizerOfRepresentables (𝒮 := full.{u}) (S := S)
        ((fullUliftSheafFunctor S).obj F) ↔
      ∃ (U R : Over S)
        (π : (Scheme.fppfTopology.over S).yoneda.obj U ⟶ F)
        (σ : (Scheme.fppfTopology.over S).yoneda.obj R ⟶ pullback π π),
        Sheaf.IsLocallySurjective π ∧ Sheaf.IsLocallySurjective σ := by
  rw [IsCoequalizerOfRepresentables.iff (𝒮 := full.{u}) (S := S)]
  exact exists_congr fun U ↦ exists_congr fun R ↦
    fullUliftSheafFunctor_presentation_iff S F U R

end FullSite

/-- Forgetting a sheaf presentation gives the presheaf presentation with the
same `U` and `R`, and every such presheaf presentation lifts back. -/
theorem smallYonedaSheaf_presentation_iff (S : Scheme.{u})
    (F : Sheaf (Scheme.fppfTopology.over S) (Type u)) (U R : Over S) :
    (∃ (π : (Scheme.fppfTopology.over S).yoneda.obj U ⟶ F)
      (σ : (Scheme.fppfTopology.over S).yoneda.obj R ⟶ pullback π π),
      Sheaf.IsLocallySurjective π ∧ Sheaf.IsLocallySurjective σ) ↔
    ∃ (π : yoneda.obj U ⟶ F.obj) (σ : yoneda.obj R ⟶ pullback π π),
      Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) π ∧
        Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) σ := by
  let V := sheafToPresheaf (Scheme.fppfTopology.over S) (Type u)
  let P : MorphismProperty (Sheaf (Scheme.fppfTopology.over S) (Type u)) :=
    fun _ _ f ↦ Sheaf.IsLocallySurjective f
  let Q : MorphismProperty ((Over S)ᵒᵖ ⥤ Type u) :=
    fun _ _ f ↦ Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) f
  letI : Q.RespectsIso := {
    precomp := fun e he f hf ↦ by
      letI : IsIso e := he
      letI : Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) f := hf
      change Presheaf.IsLocallySurjective _ (e ≫ f)
      infer_instance
    postcomp := fun e he f hf ↦ by
      letI : IsIso e := he
      letI : Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) f := hf
      change Presheaf.IsLocallySurjective _ (f ≫ e)
      infer_instance }
  exact (PresentationComparison.presentation_iff (Scheme.fppfTopology.over S).yoneda V
    (Iso.refl _) P Q (fun _ ↦ Iff.rfl) F U R).symm

/-- Relative scheme properties on small sheaves agree with their presheaf
versions. This includes relative representability and relative étaleness. -/
theorem smallYonedaSheaf_relative_iff {S : Scheme.{u}}
    (P : MorphismProperty (Over S))
    {F G : Sheaf (Scheme.fppfTopology.over S) (Type u)} (f : F ⟶ G) :
    P.relative (Scheme.fppfTopology.over S).yoneda f ↔ P.presheaf f.hom :=
  (PresentationComparison.relative_map_iff P (Scheme.fppfTopology.over S).yoneda
    (sheafToPresheaf _ _) f).symm

/-- The same objects `U` and `R` present the full-site lift and the
underlying small presheaf. In particular no change of big site is hidden here. -/
theorem fullUliftSheafFunctor_presheaf_presentation_iff (S : Scheme.{u})
    (F : Sheaf (Scheme.fppfTopology.over S) (Type u)) (U R : Over S) :
    (∃ (π : (full.bigTopology S).sheafifiedRepresentable U ⟶
        (fullUliftSheafFunctor S).obj F)
      (σ : (full.bigTopology S).sheafifiedRepresentable R ⟶ pullback π π),
      Sheaf.IsLocallySurjective π ∧ Sheaf.IsLocallySurjective σ) ↔
    ∃ (π : yoneda.obj U ⟶ F.obj) (σ : yoneda.obj R ⟶ pullback π π),
      Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) π ∧
        Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) σ :=
  (fullUliftSheafFunctor_presentation_iff S F U R).trans
    (smallYonedaSheaf_presentation_iff S F U R)

/-- In particular this compares relative étaleness by schemes, without using
representability by algebraic spaces or the admitted joint recognition theorem. -/
theorem fullUliftSheafFunctor_relativelyEtale_iff (S : Scheme.{u})
    {F G : Sheaf (Scheme.fppfTopology.over S) (Type u)} (f : F ⟶ G) :
    AlgebraicGeometry.relativelyEtale ((fullUliftSheafFunctor S).map f) ↔
      (MorphismProperty.inverseImage (@Etale) (Over.forget S)).presheaf f.hom :=
  (fullUliftSheafFunctor_relative_iff S _ f).trans
    (smallYonedaSheaf_relative_iff _ f)

section Sheafified

universe v

variable {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
  [(𝒮.bigTopology S).Subcanonical]
  [CategoryTheory.HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]

/-- The sheafification unit supplies the natural comparison with representable
sheaves. This is a specified unit, rather than a selected natural isomorphism. -/
private def representableUnitIso :
    (𝒮.bigTopology S).uliftYoneda.{max u v} ≅
      (𝒮.bigTopology S).sheafifiedRepresentableFunctor :=
  NatIso.ofComponents
    (fun U ↦ CategoryTheory.sheafificationIso
      ((𝒮.bigTopology S).uliftYoneda.{max u v}.obj U))
    (by
      intro U V f
      apply Sheaf.hom_ext
      exact CategoryTheory.toSheafify_naturality _ _)

/-- Relative geometry on a subcanonical chosen site can be checked on the
underlying presheaves. The representing objects and projections do not change. -/
theorem sheafifiedRepresentable_relative_iff
    (P : MorphismProperty (𝒮.bigSite S))
    {X Y : Sheaf (𝒮.bigTopology S) (Type (max u v))} (f : X ⟶ Y) :
    P.relative (𝒮.bigTopology S).sheafifiedRepresentableFunctor f ↔
      P.relative CategoryTheory.uliftYoneda.{max u v} f.hom := by
  rw [← PresentationComparison.relative_natIso_iff P (representableUnitIso (𝒮 := 𝒮) (S := S))]
  exact (PresentationComparison.relative_map_iff P
    (𝒮.bigTopology S).uliftYoneda.{max u v} (sheafToPresheaf _ _) f).symm

/-- In particular, relative étaleness transports through the canonical
sheafification unit, independently of any formal-space comparison. -/
theorem relativelyEtale_iff_uliftPresheaf
    {X Y : Sheaf (𝒮.bigTopology S) (Type (max u v))} (f : X ⟶ Y) :
    AlgebraicGeometry.relativelyEtale f ↔
      (MorphismProperty.inverseImage (@Etale) (𝒮.bigToScheme S)).relative
        CategoryTheory.uliftYoneda.{max u v} f.hom :=
  sheafifiedRepresentable_relative_iff _ f

/-- A fixed pair of objects presents the sheaf if and only if the same pair
presents its underlying presheaf by universe-lifted representables. -/
theorem sheafifiedRepresentable_presentation_iff
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) (U R : 𝒮.bigSite S) :
    (∃ (π : (𝒮.bigTopology S).sheafifiedRepresentable U ⟶ X)
      (σ : (𝒮.bigTopology S).sheafifiedRepresentable R ⟶ pullback π π),
      Sheaf.IsLocallySurjective π ∧ Sheaf.IsLocallySurjective σ) ↔
    ∃ (π : CategoryTheory.uliftYoneda.{max u v}.obj U ⟶ X.obj)
      (σ : CategoryTheory.uliftYoneda.{max u v}.obj R ⟶ pullback π π),
      Presheaf.IsLocallySurjective (𝒮.bigTopology S) π ∧
        Presheaf.IsLocallySurjective (𝒮.bigTopology S) σ := by
  let V := sheafToPresheaf (𝒮.bigTopology S) (Type (max u v))
  let P : MorphismProperty (Sheaf (𝒮.bigTopology S) (Type (max u v))) :=
    fun _ _ f ↦ Sheaf.IsLocallySurjective f
  let Q : MorphismProperty ((𝒮.bigSite S)ᵒᵖ ⥤ Type (max u v)) :=
    fun _ _ f ↦ Presheaf.IsLocallySurjective (𝒮.bigTopology S) f
  letI : Q.RespectsIso := {
    precomp := fun e he f hf ↦ by
      letI : IsIso e := he
      letI : Presheaf.IsLocallySurjective (𝒮.bigTopology S) f := hf
      change Presheaf.IsLocallySurjective _ (e ≫ f)
      infer_instance
    postcomp := fun e he f hf ↦ by
      letI : IsIso e := he
      letI : Presheaf.IsLocallySurjective (𝒮.bigTopology S) f := hf
      change Presheaf.IsLocallySurjective _ (f ≫ e)
      infer_instance }
  let e := Functor.isoWhiskerRight (representableUnitIso (𝒮 := 𝒮) (S := S)).symm V
  exact (PresentationComparison.presentation_iff
    (𝒮.bigTopology S).sheafifiedRepresentableFunctor V e
    P Q (fun _ ↦ Iff.rfl) X U R).symm

/-- The fixed-site presentation class is equivalent to its explicit
presheaf presentation, with the same site and the same representing objects. -/
theorem isCoequalizerOfRepresentables_iff_uliftPresheaf
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) :
    IsCoequalizerOfRepresentables X ↔
      ∃ (U R : 𝒮.bigSite S)
        (π : CategoryTheory.uliftYoneda.{max u v}.obj U ⟶ X.obj)
        (σ : CategoryTheory.uliftYoneda.{max u v}.obj R ⟶ pullback π π),
        Presheaf.IsLocallySurjective (𝒮.bigTopology S) π ∧
          Presheaf.IsLocallySurjective (𝒮.bigTopology S) σ := by
  rw [IsCoequalizerOfRepresentables.iff]
  exact exists_congr fun U ↦ exists_congr fun R ↦
    sheafifiedRepresentable_presentation_iff X U R

end Sheafified

end AlgebraicGeometry.ChosenBigFppfSite
