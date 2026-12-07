module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Descent
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-! # Étaleness of represented morphisms

For morphisms between schemes, the algebraic-space definition agrees with the
represented scheme-morphism property. The bridge uses Yoneda and base change.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A represented morphism property can be cancelled through a monomorphism:
the two pullback problems have the same cones. -/
theorem representedProperty_of_comp_mono {S : Scheme.{u}}
    (P : MorphismProperty (Over S)) {X Y Z : (Over S)ᵒᵖ ⥤ Type u}
    (f : X ⟶ Y) (g : Y ⟶ Z) [Mono g]
    (hfg : P.presheaf (f ≫ g)) : P.presheaf f := by
  refine ⟨?_, ?_⟩
  · intro U h
    obtain ⟨V, q, p, hs⟩ := hfg.rep (h ≫ g)
    have hw : p ≫ f = yoneda.map q ≫ h := by
      apply (cancel_mono g).mp
      simpa only [Category.assoc] using hs.w
    have hb : IsPullback h (𝟙 _) g (h ≫ g) :=
      IsPullback.of_vert_isIso_mono ⟨by simp⟩
    exact ⟨V, q, p, IsPullback.of_bot (by simpa using hs) hw hb⟩
  · intro U V h p q hs
    have hb : IsPullback h (𝟙 _) g (h ≫ g) :=
      IsPullback.of_vert_isIso_mono ⟨by simp⟩
    exact hfg.property (h ≫ g) p q (by simpa using hs.paste_vert hb)

/-- A represented étale morphism preserves étale scheme charts by composition. -/
theorem etale_of_representedProperty {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y)
    (hf : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf f) :
    Etale f := by
  letI : (MorphismProperty.over (@AlgebraicGeometry.Etale) (X := S)).IsStableUnderComposition :=
    { comp_mem f g hf hg := by
        letI : AlgebraicGeometry.Etale f.left := hf
        letI : AlgebraicGeometry.Etale g.left := hg
        exact inferInstanceAs (AlgebraicGeometry.Etale (f.left ≫ g.left)) }
  constructor
  intro U φ hφ
  exact MorphismProperty.comp_mem _ _ _ hφ hf

/-- The represented property of a scheme morphism is exactly scheme étaleness. -/
theorem representedEtale_ofOverMap_iff {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) :
    (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf (ofOverMap f) ↔
      AlgebraicGeometry.Etale f.left := by
  letI : (MorphismProperty.over (@AlgebraicGeometry.Etale) (X := S)).IsStableUnderBaseChange :=
    { of_isPullback := fun sq h ↦ MorphismProperty.of_isPullback
        (P := @AlgebraicGeometry.Etale) (sq.map (Over.forget S)) h }
  exact MorphismProperty.relative_map_iff

/-- On represented schemes the algebraic-space definition of étaleness agrees
with scheme étaleness. No atlas or inverse is selected. -/
theorem etale_ofOverMap_iff {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) :
    Etale (ofOverMap f) ↔ AlgebraicGeometry.Etale f.left := by
  constructor
  · intro hf
    apply (representedEtale_ofOverMap_iff f).mp
    simpa using hf.of_etale (𝟙 _) (ofOver_id_presheaf_etale X)
  · intro hf
    constructor
    intro U φ hφ
    obtain ⟨a, rfl⟩ := yoneda.map_surjective φ
    have ha : AlgebraicGeometry.Etale a.left := (representedEtale_ofOverMap_iff a).mp hφ
    letI := hf
    letI := ha
    change (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf
      (yoneda.map a ≫ yoneda.map f)
    rw [← Functor.map_comp]
    apply (representedEtale_ofOverMap_iff (a ≫ f)).mpr
    change AlgebraicGeometry.Etale (a.left ≫ f.left)
    infer_instance

/-- An étale morphism of schemes remains étale as a morphism of algebraic spaces. -/
instance instEtale_ofOverMap {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y)
    [AlgebraicGeometry.Etale f.left] : Etale (ofOverMap f) :=
  (etale_ofOverMap_iff f).mpr inferInstance

namespace Etale

/-- Represented étaleness descends along a surjective étale scheme cover of
the source. Only the represented pullbacks and scheme descent are used. -/
theorem presheaf_of_etale_cover {S : Scheme.{u}} {G : (Over S)ᵒᵖ ⥤ Type u}
    {U U' : Over S} (f : U ⟶ U')
    [AlgebraicGeometry.Surjective f.left] [AlgebraicGeometry.Etale f.left]
    (φ' : yoneda.obj U' ⟶ G) (hrep : yoneda.relativelyRepresentable φ')
    (hcomp : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf
      (yoneda.map f ≫ φ')) :
    (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf φ' := by
  refine ⟨hrep, ?_⟩
  intro V W a p q sq
  obtain ⟨p, rfl⟩ := yoneda.map_surjective p
  let l := CategoryTheory.Limits.pullback.fst f p
  let r := CategoryTheory.Limits.pullback.snd f p
  have hpb := CategoryTheory.IsPullback.of_hasPullback f p
  have hs : CategoryTheory.IsPullback (yoneda.map l) (yoneda.map r)
      (yoneda.map f) (yoneda.map p) := hpb.map yoneda
  have hscheme := hpb.map (Over.forget S)
  letI : AlgebraicGeometry.Etale r.left :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale) hscheme
      (inferInstanceAs (AlgebraicGeometry.Etale f.left))
  letI : AlgebraicGeometry.Surjective r.left :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective) hscheme
      (inferInstanceAs (AlgebraicGeometry.Surjective f.left))
  have houter : CategoryTheory.IsPullback (yoneda.map l) (yoneda.map (r ≫ q))
      (yoneda.map f ≫ φ') a := by
    simpa only [CategoryTheory.Functor.map_comp] using hs.paste_vert sq
  letI : AlgebraicGeometry.Etale (r.left ≫ q.left) :=
    hcomp.property a (yoneda.map l) (r ≫ q) houter
  exact AlgebraicGeometry.Etale.of_comp_eq_of_surjective
    r.left (r.left ≫ q.left) q.left rfl

/-- Local surjectivity of a map of represented presheaves implies surjectivity
of the scheme map. Covering sieves supply actual pointwise lifts. -/
theorem surjective_of_locallySurjective {S : Scheme.{u}} {U V : Over S}
    (f : U ⟶ V)
    (hf : Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) (yoneda.map f)) :
    AlgebraicGeometry.Surjective f.left := by
  have hs := hf.imageSieve_mem (𝟙 V)
  rw [GrothendieckTopology.mem_over_iff, Scheme.mem_grothendieckTopology_iff] at hs
  obtain ⟨𝒰, h𝒰⟩ := hs
  constructor
  intro y
  obtain ⟨i, z, rfl⟩ := 𝒰.exists_eq y
  have h := h𝒰 _ _ ⟨i⟩
  rw [Sieve.overEquiv_iff] at h
  obtain ⟨a, ha⟩ := h
  have hleft : a.left ≫ f.left = 𝒰.f i := by
    simpa using (Over.forget S).congr_map ha
  exact ⟨a.left z, by change (a.left ≫ f.left) z = _; rw [hleft]; rfl⟩

/-- A surjective étale scheme atlas detects étaleness on its source. This is
independent of the target-atlas and base-change criteria. -/
theorem of_atlas {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    {U : Over S} (φ : ofOver U ⟶ X)
    (hφ : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf φ)
    (hsurj : Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) φ)
    (hcomp : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf (φ ≫ f)) :
    Etale f := by
  constructor
  intro W ψ hψ
  obtain ⟨R, q, p, sq⟩ := hφ.rep ψ
  obtain ⟨p, rfl⟩ := yoneda.map_surjective p
  have hqsurj : Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S)
      (yoneda.map q) := by
    constructor
    intro T s
    refine (Scheme.etaleTopology.over S).superset_covering ?_
      (hsurj.imageSieve_mem (ψ.app _ s))
    intro T' a ha
    obtain ⟨t, ht⟩ := ha
    obtain ⟨z, _, hz⟩ := CategoryTheory.Limits.Types.exists_of_isPullback
      (sq.map ((evaluation _ _).obj (Opposite.op T'))) t ((yoneda.obj W).map a.op s)
      (by change φ.app _ t = ψ.app _ ((yoneda.obj W).map a.op s)
          rw [ht, ψ.naturality_apply])
    exact ⟨z, hz⟩
  letI : AlgebraicGeometry.Surjective q.left := surjective_of_locallySurjective q hqsurj
  letI : AlgebraicGeometry.Etale q.left := hφ.property ψ (yoneda.map p) q sq
  have hp : AlgebraicGeometry.Etale p.left := hψ.property φ (yoneda.map q) p sq.flip
  have hψf : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf
      (yoneda.map q ≫ (ψ ≫ f)) := by
    rw [← Category.assoc, ← sq.w, Category.assoc]
    exact (etale_of_representedProperty (X := ofOver U) (Y := Y) (φ ≫ f) hcomp).of_etale
      (yoneda.map p) ((representedEtale_ofOverMap_iff p).mpr hp)
  exact presheaf_of_etale_cover q (ψ ≫ f)
    (CategoryTheory.Functor.relativelyRepresentable.of_diag Y.representableDiagonal (ψ ≫ f)) hψf

end Etale

end AlgebraicGeometry.AlgebraicSpace
