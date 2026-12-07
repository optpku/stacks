module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChosenFppf
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Affine
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.RelativeComparison

/-!
# Formal algebraic spaces

A sheaf on a chosen big fppf site `(Sch/S)_fppf` is a formal algebraic space when
it admits an étale jointly surjective atlas by affine formal algebraic spaces,
with each chart representable by algebraic spaces, and it satisfies the
coequalizer size condition on that same site.

`AlgebraicGeometry.IsFormalAlgebraicSpace` in this module is the canonical
source-facing owner of Stacks 0AIM. Both
`stacks_project/Chap87/Definition_87_11_1.lean` and its `_Formal` compatibility
bridge use this API, with the canonical Stacks 0AI7 charts from
`ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Affine` and the
fixed-site presentation condition of Stacks 0AIS.

`AlgebraicGeometry.FormalAlgebraicSpace.IsFormalAlgebraicSpace` is a separate
auxiliary predicate on presheaves over all schemes over `S`. The theorem
`IsFormalAlgebraicSpace.exists_small_full_atlas` below shrinks a full-site
atlas to `Type u` while retaining its charts, their relative geometry and
joint local surjectivity. It does not change the charts' value universe or
assert a recognition equivalence with the auxiliary predicate. Results for
that predicate require a proved comparison before use with this canonical
API. Use fully qualified names when both models are in scope.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u v w w' t

namespace CategoryTheory.Sheaf

/-- A discrete diagram of sheaves has a colimit when the coefficient category
has colimits of that shape. Construct it directly by sheafifying the presheaf
colimit, avoiding a search through all colimit shapes of the sheaf category. -/
instance hasColimitDiscrete
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {A : Type w} [Category.{w'} A] [HasWeakSheafify J A]
    {ι : Type t} [HasColimitsOfShape (Discrete ι) A]
    (F : ι → Sheaf J A) : HasColimit (Discrete.functor F) :=
  HasColimit.mk
    ⟨Sheaf.sheafifyCocone
      (colimit.cocone (Discrete.functor F ⋙ sheafToPresheaf J A)),
      Sheaf.isColimitSheafifyCocone _ (colimit.isColimit _)⟩

end CategoryTheory.Sheaf

namespace AlgebraicGeometry

/-- The canonical Stacks 0AIM predicate: a sheaf on `(Sch/S)_fppf` is a formal
algebraic space when it admits an
étale jointly surjective atlas by affine formal algebraic spaces, each chart
representable by algebraic spaces, and it satisfies the coequalizer size
condition. -/
class IsFormalAlgebraicSpace {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) : Prop
    extends IsCoequalizerOfRepresentables X where
  /-- There is an étale jointly surjective atlas by affine formal algebraic
  spaces whose charts are representable by algebraic spaces. -/
  exists_atlas :
    ∃ (ι : Type (max u v))
      (X_ : ι → Sheaf (𝒮.bigTopology S) (Type (max u v)))
      (π : ∀ i, X_ i ⟶ X) (c : Cofan X_) (hc : IsColimit c),
        (∀ i, IsAffineFormalAlgebraicSpace (X_ i)) ∧
          (∀ i, etale (π i)) ∧
            Sheaf.IsLocallySurjective (Cofan.IsColimit.desc hc π)

namespace IsFormalAlgebraicSpace

set_option backward.isDefEq.respectTransparency false in
/-- An affine formal algebraic space is a formal algebraic space. -/
instance ofAffine {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v)))
    [IsAffineFormalAlgebraicSpace X] : IsFormalAlgebraicSpace X := by
  let c : Cofan (fun _ : PUnit.{max u v + 1} ↦ X) :=
    Cofan.mk X (fun _ ↦ 𝟙 X)
  let hc : IsColimit c := Cofan.isColimitMkOfUnique (Iso.refl X) _
  refine { toIsCoequalizerOfRepresentables := inferInstance
           exists_atlas := ⟨PUnit.{max u v + 1}, fun _ ↦ X, fun _ ↦ 𝟙 X,
             c, hc, fun _ ↦ inferInstance, fun _ ↦ ⟨?_, ?_⟩, ?_⟩ }
  · intro U ξ
    let e := (asIso (pullback.fst ξ (𝟙 X))).symm
    have hU : IsAlgebraicSpace ((𝒮.bigTopology S).sheafifiedRepresentable U) :=
      inferInstance
    refine ⟨?_, ?_⟩
    · exact ((𝒮.bigTopology S).sheafifiedRepresentableFunctor.relativelyRepresentable.arrow_mk_iso_iff
        (Arrow.isoMk e (prod.mapIso e e) (prod.diag_map e.hom).symm)).mp
          hU.representableDiagonal
    · obtain ⟨V, p, hp, hsurj⟩ := hU.atlas
      refine ⟨V, p ≫ e.hom, ?_, ?_⟩
      · exact MorphismProperty.RespectsIso.postcomp
          ((MorphismProperty.inverseImage (@Etale) (𝒮.bigToScheme S)).relative
            (𝒮.bigTopology S).sheafifiedRepresentableFunctor) e.hom p hp
      · letI := hsurj
        infer_instance
  · intro U ξ V φ hφ
    exact MorphismProperty.RespectsIso.postcomp
      ((MorphismProperty.inverseImage (@Etale) (𝒮.bigToScheme S)).relative
        (𝒮.bigTopology S).sheafifiedRepresentableFunctor) (pullback.fst ξ (𝟙 X)) φ hφ
  · have hdesc : Cofan.IsColimit.desc hc (fun _ ↦ 𝟙 X) = 𝟙 X := by
      have h := Cofan.IsColimit.fac hc (fun _ ↦ 𝟙 X) PUnit.unit
      change 𝟙 X ≫ Cofan.IsColimit.desc hc (fun _ ↦ 𝟙 X) = 𝟙 X at h
      simpa only [Category.id_comp] using h
    rw [hdesc]
    exact Sheaf.isLocallySurjective_of_iso (𝟙 X)

/-- A sheaf is a formal algebraic space iff it satisfies the coequalizer size
condition and admits an étale jointly surjective affine atlas. -/
theorem iff {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) :
    IsFormalAlgebraicSpace X ↔
      IsCoequalizerOfRepresentables X ∧
        ∃ (ι : Type (max u v))
          (X_ : ι → Sheaf (𝒮.bigTopology S) (Type (max u v)))
          (π : ∀ i, X_ i ⟶ X) (c : Cofan X_) (hc : IsColimit c),
            (∀ i, IsAffineFormalAlgebraicSpace (X_ i)) ∧
              (∀ i, etale (π i)) ∧
                Sheaf.IsLocallySurjective (Cofan.IsColimit.desc hc π) := by
  constructor
  · intro h
    exact ⟨h.toIsCoequalizerOfRepresentables, h.exists_atlas⟩
  · rintro ⟨hsize, hatlas⟩
    exact { toIsCoequalizerOfRepresentables := hsize, exists_atlas := hatlas }

/-- A formal algebraic space unpacks as an étale jointly surjective affine
atlas, with charts representable by algebraic spaces, together with the
coequalizer size condition. -/
theorem spec {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v)))
    [IsFormalAlgebraicSpace X] :
    ∃ (ι : Type (max u v))
      (X_ : ι → Sheaf (𝒮.bigTopology S) (Type (max u v)))
      (π : ∀ i, X_ i ⟶ X) (c : Cofan X_) (hc : IsColimit c),
        (∀ i, IsAffineFormalAlgebraicSpace (X_ i)) ∧
          (∀ i, representableByAlgebraicSpaces (π i)) ∧
            (∀ i ⦃U : 𝒮.bigSite S⦄
              (ξ : (𝒮.bigTopology S).sheafifiedRepresentable U ⟶ X),
                ChosenBigFppfSite.IsEtale (pullback.fst ξ (π i))) ∧
              Sheaf.IsLocallySurjective (Cofan.IsColimit.desc hc π) ∧
                IsCoequalizerOfRepresentables X := by
  obtain ⟨ι, X_, π, c, hc, haff, het, hsurj⟩ :=
    IsFormalAlgebraicSpace.exists_atlas (X := X)
  exact ⟨ι, X_, π, c, hc, haff, fun i ↦ (het i).1,
    fun i _ ξ ↦ (het i).2 ξ, hsurj,
    IsFormalAlgebraicSpace.toIsCoequalizerOfRepresentables (X := X)⟩

end IsFormalAlgebraicSpace

end AlgebraicGeometry

namespace AlgebraicGeometry.ChosenBigFppfSite

open Opposite

set_option backward.isDefEq.respectTransparency false in
/-- A locally surjective family on the full site has a `Type u` subfamily
as soon as its target has a locally surjective represented presentation.
The selected maps are original members of the family. No geometric property
of a chart is changed, and no nonemptiness assumption is needed. -/
theorem exists_small_jointly_epimorphic_subfamily
    {S : Scheme.{u}} {ι : Type (u + 1)}
    (X_ : ι → Sheaf (full.bigTopology S) (Type (u + 1)))
    {X : Sheaf (full.bigTopology S) (Type (u + 1))}
    (π : ∀ i, X_ i ⟶ X) (c : Cofan X_) (hc : IsColimit c)
    (hsurj : Sheaf.IsLocallySurjective (Cofan.IsColimit.desc hc π))
    (U : Over S) (ρ : (full.bigTopology S).sheafifiedRepresentable U ⟶ X)
    (hρ : Sheaf.IsLocallySurjective ρ) :
    ∃ (I : Type u) (stage : I → ι),
      ∀ (Z : Sheaf (full.bigTopology S) (Type (u + 1))) (a b : X ⟶ Z),
        (∀ i, π (stage i) ≫ a = π (stage i) ≫ b) → a = b := by
  classical
  let J := full.bigTopology S
  let q := Cofan.IsColimit.desc hc π
  letI := hsurj
  let η := CategoryTheory.toSheafify J (uliftYoneda.{u + 1}.obj U)
  let x := (η ≫ ρ.hom).app (op U) (ULift.up (𝟙 U))
  obtain ⟨I, V, f, hf, hR⟩ := DirectedComparison.exists_small_full_cover U
    (Presheaf.imageSieve q.hom x) (Presheaf.imageSieve_mem J q.hom x)
  choose y hy using fun i ↦ hR i
  choose K W g stage z hg hz using fun i ↦
    DirectedComparison.exists_small_stage_cover (Discrete.functor X_) c hc (V i) (y i)
  refine ⟨Σ i, K i, fun t ↦ (stage t.1 t.2).as, ?_⟩
  intro Z a b hab
  letI := hρ
  haveI : Epi ρ := by infer_instance
  apply (cancel_epi ρ).1
  apply ((sheafificationAdjunction J (Type (u + 1))).homEquiv _ Z).injective
  apply CategoryTheory.uliftYonedaEquiv.injective
  change a.hom.app (op U) x = b.hom.app (op U) x
  have h := Z.property.hom_ext_ofArrows f hf
    (E := PUnit.{u + 2})
    (x := TypeCat.ofHom (fun _ ↦ a.hom.app (op U) x))
    (y := TypeCat.ofHom (fun _ ↦ b.hom.app (op U) x)) (by
      intro i
      apply Z.property.hom_ext_ofArrows (g i) (hg i)
      intro k
      ext t
      change Z.obj.map ((g i k).op)
          (Z.obj.map (f i).op (a.hom.app _ x)) =
        Z.obj.map ((g i k).op) (Z.obj.map (f i).op (b.hom.app _ x))
      rw [← a.hom.naturality_apply, ← b.hom.naturality_apply, ← hy i]
      rw [← a.hom.naturality_apply, ← b.hom.naturality_apply]
      rw [← q.hom.naturality_apply, ← hz i k]
      have hfac : c.inj (stage i k).as ≫ q = π (stage i k).as :=
        Cofan.IsColimit.fac hc π _
      have hab' : (c.inj (stage i k).as ≫ q) ≫ a =
          (c.inj (stage i k).as ≫ q) ≫ b := by
        rw [hfac]
        exact hab ⟨i, k⟩
      exact ConcreteCategory.congr_hom
        (congrArg (fun h : X_ (stage i k).as ⟶ Z ↦ h.hom.app (op (W i k))) hab') (z i k))
  exact ConcreteCategory.congr_hom h PUnit.unit

end AlgebraicGeometry.ChosenBigFppfSite

namespace AlgebraicGeometry.IsFormalAlgebraicSpace

set_option backward.isDefEq.respectTransparency false in
/-- On the fixed full site, the atlas index of a formal algebraic space can
be taken in the scheme universe. Charts and chart maps are retained from the
original atlas, hence so are their affine formal, relative representability
and étaleness properties. This only shrinks the family; it does not lower
the value universe of its charts. -/
theorem exists_small_full_atlas
    {S : Scheme.{u}} (X : Sheaf (full.bigTopology S) (Type (u + 1)))
    [IsFormalAlgebraicSpace (𝒮 := full.{u}) (S := S) X] :
    ∃ (I : Type u) (X_ : I → Sheaf (full.bigTopology S) (Type (u + 1)))
      (π : ∀ i, X_ i ⟶ X) (c : Cofan X_) (hc : IsColimit c),
        (∀ i, IsAffineFormalAlgebraicSpace (𝒮 := full.{u}) (S := S) (X_ i)) ∧
          (∀ i, representableByAlgebraicSpaces (𝒮 := full.{u}) (S := S) (π i)) ∧
            (∀ i ⦃U : Over S⦄
              (ξ : (full.bigTopology S).sheafifiedRepresentable U ⟶ X),
                ChosenBigFppfSite.IsEtale (𝒮 := full.{u}) (S := S) (pullback.fst ξ (π i))) ∧
              Sheaf.IsLocallySurjective (Cofan.IsColimit.desc hc π) := by
  obtain ⟨ι, X_, π, c, hc, haff, het, hsurj⟩ :=
    IsFormalAlgebraicSpace.exists_atlas (𝒮 := full.{u}) (S := S) (X := X)
  obtain ⟨U, R, ρ, σ, hρ, hσ⟩ :=
    IsCoequalizerOfRepresentables.exists_presentation (𝒮 := full.{u}) (S := S) (X := X)
  obtain ⟨I, stage, hepi⟩ :=
    exists_small_jointly_epimorphic_subfamily X_ π c hc hsurj U ρ hρ
  let X' := fun i ↦ X_ (stage i)
  let π' := fun i ↦ π (stage i)
  letI : HasColimit (Discrete.functor X') := Sheaf.hasColimitDiscrete X'
  let c' : Cofan X' := Cofan.mk (∐ X') (Sigma.ι X')
  let hc' : IsColimit c' := coproductIsCoproduct X'
  refine ⟨I, X', π', c', hc', fun i ↦ haff (stage i),
    fun i ↦ (het (stage i)).1, fun i _ ξ ↦ (het (stage i)).2 ξ, ?_⟩
  apply (Sheaf.isLocallySurjective_iff_epi _).2
  constructor
  intro Z a b hab
  apply hepi Z a b
  intro i
  have h := congrArg (fun k ↦ c'.inj i ≫ k) hab
  simpa only [← Category.assoc, Cofan.IsColimit.fac] using h

end AlgebraicGeometry.IsFormalAlgebraicSpace
