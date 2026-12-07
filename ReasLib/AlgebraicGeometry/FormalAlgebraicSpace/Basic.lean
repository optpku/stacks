module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Sites.LocallyInjective
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.Order.Directed
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Representable.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening

/-!
# Formal algebraic spaces in the functor model

The formal-space recognition predicates and the concrete atlas constructions
used to describe them.

The canonical source-facing owners of Stacks 0AI7 and 0AIM are, respectively,
`AlgebraicGeometry.IsAffineFormalAlgebraicSpace` in
`ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Affine` and
`AlgebraicGeometry.IsFormalAlgebraicSpace` in
`ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Basic`.
The definition tag bridges use those chosen-site predicates, including the
presentation condition on that same fixed site (Stacks 0AIS).

This module retains the auxiliary functor model on all schemes over `S` for
its existing callers. Its directed-colimit predicate alone imposes no
fixed-site presentation condition and allows an empty directed index type.
Its formal-space predicate includes a presentation on `Over S`, rather than
on a chosen site. `ChosenFppf.DirectedComparison` compares the nonempty small
directed diagrams on the full chosen site. Transport of the complete
formal-space predicate additionally requires compatibility of atlases and
size conditions. A categorical equivalence alone does not supply these facts.

When discussing both models, use the fully qualified predicate names:
`AlgebraicGeometry.FormalAlgebraicSpace.IsDirectedAffineThickeningColimit` and
`AlgebraicGeometry.FormalAlgebraicSpace.IsFormalAlgebraicSpace` for this model,
and `AlgebraicGeometry.IsDirectedAffineThickeningColimit`,
`AlgebraicGeometry.IsAffineFormalAlgebraicSpace` and
`AlgebraicGeometry.IsFormalAlgebraicSpace` for the canonical chosen-site model.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

universe u v

namespace AlgebraicGeometry.FormalAlgebraicSpace

/-- The pointwise dependent-sum coproduct of a family of functors of points. -/
def sigmaFunctor {S : Scheme.{u}} {ι : Type u} (F : ι → ((Over S)ᵒᵖ ⥤ Type u)) :
    (Over S)ᵒᵖ ⥤ Type u where
  obj T := Σ i : ι, (F i).obj T
  map {T₁ T₂} f := TypeCat.ofHom fun p ↦ ⟨p.1, (F p.1).map f p.2⟩
  map_id := by
    intro T
    apply ConcreteCategory.hom_ext
    intro p
    rcases p with ⟨i, x⟩
    simp
  map_comp := by
    intros T₁ T₂ T₃ f g
    apply ConcreteCategory.hom_ext
    intro p
    rcases p with ⟨i, x⟩
    simp

/-- Evaluating `sigmaFunctor F` gives the corresponding dependent sum. -/
theorem sigmaFunctor_obj {S : Scheme.{u}} {ι : Type u}
    (F : ι → ((Over S)ᵒᵖ ⥤ Type u)) (T : (Over S)ᵒᵖ) :
    (sigmaFunctor F).obj T = Σ i : ι, (F i).obj T :=
  rfl

/-- The copairing of a family of morphisms out of `sigmaFunctor F`. -/
def sigmaDesc {S : Scheme.{u}} {ι : Type u} {F : ι → ((Over S)ᵒᵖ ⥤ Type u)}
    {X : (Over S)ᵒᵖ ⥤ Type u} (π : (i : ι) → F i ⟶ X) :
    sigmaFunctor F ⟶ X where
  app T := TypeCat.ofHom fun p ↦ (π p.1).app T p.2
  naturality := by
    intros T₁ T₂ f
    ext p
    change (π p.1).app T₂ ((F p.1).map f p.2) =
      X.map f ((π p.1).app T₁ p.2)
    exact congrArg (fun h ↦ h p.2) ((π p.1).naturality f)

/-- The copairing evaluates as the corresponding component. -/
theorem sigmaDesc_app {S : Scheme.{u}} {ι : Type u}
    {F : ι → ((Over S)ᵒᵖ ⥤ Type u)} {X : (Over S)ᵒᵖ ⥤ Type u}
    (π : (i : ι) → F i ⟶ X) (T : (Over S)ᵒᵖ) (p : (sigmaFunctor F).obj T) :
    (sigmaDesc π).app T p = (π p.fst).app T p.snd :=
  rfl

/-- The pointwise sum, with its specified branch injections, is a presheaf coproduct. -/
def sigmaCofan {S : Scheme.{u}} {ι : Type u} (F : ι → ((Over S)ᵒᵖ ⥤ Type u)) :
    Cofan F :=
  Cofan.mk (sigmaFunctor F) (fun i ↦
    { app := fun _ ↦ TypeCat.ofHom (fun x ↦ ⟨i, x⟩)
      naturality := by intros; rfl })

/-- Descent from the pointwise sum is exactly `sigmaDesc`. -/
def sigmaCofanIsColimit {S : Scheme.{u}} {ι : Type u}
    (F : ι → ((Over S)ᵒᵖ ⥤ Type u)) : IsColimit (sigmaCofan F) :=
  Cofan.IsColimit.mk _ (fun s ↦ sigmaDesc s.inj)
    (by intros; rfl)
    (by
      intro s m hm
      ext T p
      obtain ⟨i, x⟩ := p
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (hm i) T) x)

/-- A diagram of schemes over `S` is a directed affine thickening colimit of `X`
in the auxiliary functor model. This predicate does not include the fixed-site
size condition of the canonical Stacks 0AI7 owner
`AlgebraicGeometry.IsAffineFormalAlgebraicSpace`. -/
@[mk_iff]
class IsDirectedAffineThickeningColimit {S : Scheme.{u}} {Λ : Type v} [Preorder Λ]
    [IsDirected Λ (· ≤ ·)] (D : Λ ⥤ Over S) (X : (Over S)ᵒᵖ ⥤ Type u) : Prop where
  /-- Every stage of the diagram is an affine scheme. -/
  isAffine_obj : ∀ i, IsAffine (D.obj i).left
  /-- Every transition of the diagram is a thickening. -/
  isThickening_map : ∀ {i j : Λ} (f : i ⟶ j), IsThickening (D.map f).left
  /-- `X` is a sheaf for the big fppf topology. -/
  isSheaf : Presheaf.IsSheaf (Scheme.fppfTopology.over S) X
  /-- The Yoneda colimit comparison is an fppf-local isomorphism. -/
  exists_colimit :
    ∃ (c : Cocone (D ⋙ yoneda)) (η : c.pt ⟶ X),
      Nonempty (IsColimit c) ∧
        Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) η ∧
          Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S) η

namespace IsDirectedAffineThickeningColimit

set_option backward.isDefEq.respectTransparency false in
/-- A compatible isomorphism of diagrams preserves the affine thickening presentation. -/
theorem of_iso {S : Scheme.{u}} {Λ : Type v} [Preorder Λ]
    [IsDirected Λ (· ≤ ·)] {D E : Λ ⥤ Over S}
    {X : (Over S)ᵒᵖ ⥤ Type u} (e : D ≅ E)
    (h : IsDirectedAffineThickeningColimit D X) :
    IsDirectedAffineThickeningColimit E X := by
  refine ⟨?_, ?_, h.isSheaf, ?_⟩
  · intro i
    letI : IsAffine ((Over.forget S).obj (D.obj i)) := h.isAffine_obj i
    exact IsAffine.of_isIso ((Over.forget S).mapIso (e.app i)).inv
  · intro i j f
    letI := h.isThickening_map f
    have he : E.map f = e.inv.app i ≫ D.map f ≫ e.hom.app j := by
      apply (cancel_epi (e.hom.app i)).1
      simp only [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
      exact (e.hom.naturality f).symm
    have he' := congrArg (fun g : E.obj i ⟶ E.obj j ↦ (Over.forget S).map g) he
    change IsThickening ((Over.forget S).map (E.map f))
    rw [he', Functor.map_comp, Functor.map_comp]
    change IsThickening (((Over.forget S).mapIso (e.app i)).inv ≫
      (D.map f).left ≫ ((Over.forget S).mapIso (e.app j)).hom)
    exact { toIsClosedImmersion := inferInstance, toSurjective := inferInstance }
  · obtain ⟨c, η, ⟨hc⟩, hsurj, hinj⟩ := h.exists_colimit
    let eYoneda := Functor.isoWhiskerRight e.symm yoneda
    exact ⟨(Cocone.precompose eYoneda.hom).obj c, η,
      ⟨(IsColimit.precomposeHomEquiv eYoneda c).symm hc⟩, hsurj, hinj⟩

/-- The constant `PUnit`-indexed diagram on an affine scheme is a directed affine
thickening colimit of its representable functor. -/
instance instConst {S : Scheme.{u}} (U : Over S) [IsAffine U.left] :
    IsDirectedAffineThickeningColimit ((Functor.const PUnit.{u + 1}).obj U) (yoneda.obj U) := by
  let c : Cocone (((Functor.const PUnit.{u + 1}).obj U) ⋙ yoneda) :=
    { pt := yoneda.obj U
      ι := { app := fun _ ↦ 𝟙 _
             naturality := by
               intro i j f
               change yoneda.map (𝟙 U) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
               simp only [CategoryTheory.Functor.map_id, Category.id_comp] } }
  have hc : IsColimit c :=
    { desc := fun s ↦ s.ι.app PUnit.unit
      fac := by
        intro s i
        cases i
        exact Category.id_comp _
      uniq := by
        intro s m hm
        have hm' := hm PUnit.unit
        change 𝟙 _ ≫ m = s.ι.app PUnit.unit at hm'
        simpa only [Category.id_comp] using hm' }
  refine ⟨?_, ?_,
    ((Scheme.fppfTopology.over S).yoneda.obj U).property, c, 𝟙 _, ⟨hc⟩,
      inferInstance, inferInstance⟩
  · intro i
    change IsAffine U.left
    infer_instance
  · intro i j f
    change IsThickening (𝟙 U.left)
    exact {}

end IsDirectedAffineThickeningColimit

/-- The empty scheme is covered by the empty fppf family in every slice. -/
theorem empty_sieve_mem_fppf (S : Scheme.{u}) :
    (⊥ : Sieve (Over.mk (Scheme.emptyTo S))) ∈
      (Scheme.fppfTopology.over S) (Over.mk (Scheme.emptyTo S)) := by
  rw [GrothendieckTopology.mem_over_iff, map_bot]
  let Z : PEmpty.{u + 1} → Scheme.{u} := fun i ↦ PEmpty.elim i
  let f : ∀ i, Z i ⟶ (∅ : Scheme.{u}) := fun i ↦ PEmpty.elim i
  have hf : Presieve.ofArrows Z f ∈ Scheme.fppfPrecoverage (∅ : Scheme.{u}) := by
    rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
    exact ⟨fun x ↦ isEmptyElim x, fun i ↦ PEmpty.elim i⟩
  change (⊥ : Sieve (∅ : Scheme.{u})) ∈ Scheme.fppfTopology (∅ : Scheme.{u})
  simpa only [Presieve.ofArrows_of_isEmpty, Sieve.generate_bot] using
    (Precoverage.generate_mem_toGrothendieck hf)

namespace IsDirectedAffineThickeningColimit

/-- An empty auxiliary diagram can be replaced by the singleton constant
diagram on the empty affine scheme, with exactly the same target functor.
No smallness assumption on the original empty index is needed. -/
theorem empty_index_replacement
    {S : Scheme.{u}} {Λ : Type v} [Preorder Λ] [IsDirected Λ (· ≤ ·)] [IsEmpty Λ]
    (D : Λ ⥤ Over S) {X : (Over S)ᵒᵖ ⥤ Type u}
    (h : IsDirectedAffineThickeningColimit D X) :
    IsDirectedAffineThickeningColimit
      ((Functor.const PUnit.{u + 1}).obj (Over.mk (Scheme.emptyTo S))) X := by
  obtain ⟨c, η, ⟨hc⟩, hs, hi⟩ := h.exists_colimit
  let z := ((isColimitEquivIsInitialOfIsEmpty _ c) hc).to
    ((Functor.const (Over S)ᵒᵖ).obj PEmpty.{u + 1})
  have hx (T : Over S) (x : X.obj (Opposite.op T)) :
      (⊥ : Sieve T) ∈ (Scheme.fppfTopology.over S) T := by
    have he : Presheaf.imageSieve η x = ⊥ := by
      ext V g
      constructor
      · rintro ⟨y, hy⟩
        exact PEmpty.elim (z.app (Opposite.op V) y)
      · exact False.elim
    rw [← he]
    exact hs.imageSieve_mem x
  let F : Sheaf (Scheme.fppfTopology.over S) (Type u) := ⟨X, h.isSheaf⟩
  let U := Over.mk (Scheme.emptyTo S)
  letI : IsAffine U.left := by
    change IsAffine (∅ : Scheme.{u})
    infer_instance
  let Y := (Scheme.fppfTopology.over S).yoneda.obj U
  let t := F.isTerminalOfBotCover U (empty_sieve_mem_fppf S)
  let f : Y ⟶ F := ⟨CategoryTheory.yonedaEquiv.symm
    (t.from PUnit.{u + 1} PUnit.unit)⟩
  haveI hfs : Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) f.hom := by
    constructor
    intro T x
    exact (Scheme.fppfTopology.over S).superset_covering bot_le (hx T x)
  haveI hfi : Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S) f.hom := by
    apply Presheaf.isLocallyInjective_of_injective
    intro T a b hab
    apply Over.OverMorphism.ext
    have hsub : Subsingleton (T.unop.left ⟶ U.left) :=
      (emptyIsInitial : IsInitial (∅ : Scheme.{u})).subsingleton_to
    exact @Subsingleton.elim _ hsub a.left b.left
  let γ : yoneda.obj U ⟶ X := f.hom
  haveI hγs : Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) γ := hfs
  haveI hγi : Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S) γ := hfi
  have hconst := instConst U
  obtain ⟨d, ηd, hd, hds, hdi⟩ := hconst.exists_colimit
  letI hηds : Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) ηd := hds
  letI hηdi : Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S) ηd := hdi
  refine ⟨hconst.isAffine_obj, hconst.isThickening_map, h.isSheaf,
    d, ηd ≫ γ, hd, ?_, ?_⟩
  · exact Presheaf.isLocallySurjective_comp _ ηd γ
  · exact Presheaf.isLocallyInjective_comp _ ηd γ

end IsDirectedAffineThickeningColimit

/-- Empty indices do not change the targets admitting an auxiliary affine
thickening presentation: the empty case has a singleton empty-affine model. -/
theorem exists_directedAffineThickeningColimit_iff_nonempty
    {S : Scheme.{u}} (X : (Over S)ᵒᵖ ⥤ Type u) :
    (∃ (Λ : Type u) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·))
      (D : Λ ⥤ Over S), IsDirectedAffineThickeningColimit D X) ↔
    ∃ (Λ : Type u) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·)) (_ : Nonempty Λ)
      (D : Λ ⥤ Over S), IsDirectedAffineThickeningColimit D X := by
  constructor
  · rintro ⟨Λ, hΛ, hdir, D, hD⟩
    letI := hΛ
    letI := hdir
    cases isEmpty_or_nonempty Λ with
    | inl he =>
      letI := he
      exact ⟨PUnit.{u + 1}, inferInstance, inferInstance, inferInstance, _,
        hD.empty_index_replacement D⟩
    | inr hn =>
      exact ⟨Λ, hΛ, hdir, hn, D, hD⟩
  · rintro ⟨Λ, hΛ, hdir, hn, D, hD⟩
    exact ⟨Λ, hΛ, hdir, D, hD⟩

/-- A sheaf of types on schemes over `S` is a formal algebraic space when it has
an étale atlas by directed affine thickening colimits and a representable presentation.
This is the auxiliary functor-model predicate; the canonical Stacks 0AIM owner is
`AlgebraicGeometry.IsFormalAlgebraicSpace` on a chosen big fppf site. -/
@[mk_iff]
class IsFormalAlgebraicSpace {S : Scheme.{u}} (X : (Over S)ᵒᵖ ⥤ Type u) : Prop where
  /-- `X` is a sheaf for the big fppf topology. -/
  isSheaf : Presheaf.IsSheaf (Scheme.fppfTopology.over S) X
  /-- An étale atlas by directed affine thickening colimits. -/
  exists_atlas :
    ∃ (ι : Type u) (cover : ι → ((Over S)ᵒᵖ ⥤ Type u)) (π : (i : ι) → cover i ⟶ X),
      (∀ i, ∃ (Λ : Type u) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·))
        (D : Λ ⥤ Over S), IsDirectedAffineThickeningColimit D (cover i)) ∧
        (∀ i, AlgebraicSpace.representableByAlgebraicSpaces (π i)) ∧
          (∀ i (ha : AlgebraicSpace.representableByAlgebraicSpaces (π i))
            {U : Over S} (ξ : yoneda.obj U ⟶ X),
            AlgebraicSpace.Etale
              (AlgebraicSpace.representableByAlgebraicSpaces.pullbackHom ha ξ)) ∧
            Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) (sigmaDesc π)
  /-- A representable fppf-locally surjective presentation. -/
  exists_presentation :
    ∃ (U R : Over S) (πU : yoneda.obj U ⟶ X) (σ : yoneda.obj R ⟶ pullback πU πU),
      Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) πU ∧
        Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) σ

namespace IsFormalAlgebraicSpace

/-- The representable functor of an affine scheme is a formal algebraic space. -/
instance instYoneda {S : Scheme.{u}} (U : Over S) [IsAffine U.left] :
    IsFormalAlgebraicSpace (yoneda.obj U) :=
  sorry

end IsFormalAlgebraicSpace

end AlgebraicGeometry.FormalAlgebraicSpace
