module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Order.Directed
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.Data.Tree.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Full
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Size
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening

/-!
# Affine formal algebraic spaces on a chosen big fppf site

Affine formal algebraic spaces are represented by directed systems of affine
objects with thickening transitions and satisfy the fixed-site presentation
condition.

`AlgebraicGeometry.IsAffineFormalAlgebraicSpace` in this module is the
canonical source-facing owner of Stacks 0AI7. Both
`stacks_project/Chap87/Definition_87_9_1.lean` and its `_Affine` compatibility
bridge use this API. The fixed-site presentation condition is the one in
Stacks 0AIS; the directed-colimit predicate alone is only one part of 0AI7.

The predicates in `AlgebraicGeometry.FormalAlgebraicSpace` on presheaves over
`Over S` form a separate auxiliary model. There is no implicit identification
with that model; see `ChosenFppf.DirectedComparison` for the
proved comparison of nonempty small diagrams on the full chosen site. Use fully qualified names
when both models are in scope, and use this chosen-site API for source-facing statements.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u v w t

namespace AlgebraicGeometry

/-- A diagram of affine objects with thickening transitions has sheaf colimit
isomorphic to `X`. The index universe is independent of the site and value
universes; the affine formal-space owner below still quantifies over the
original `Type (max u v)` indices. -/
def IsDirectedAffineThickeningColimit
    {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    {Λ : Type w} [Preorder Λ] [IsDirected Λ (· ≤ ·)]
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    (D : Λ ⥤ 𝒮.bigAffineSite S)
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) : Prop :=
  Nonempty Λ ∧
    (∀ {i j : Λ} (f : i ⟶ j),
        IsThickening ((𝒮.bigAffineToScheme S).map (D.map f))) ∧
      ∃ (c : Cocone
          (D ⋙ 𝒮.bigAffineInclusion S ⋙
            (𝒮.bigTopology S).sheafifiedRepresentableFunctor)),
        Nonempty (IsColimit c) ∧ Nonempty (X ≅ c.pt)

/-- The directed affine thickening colimit predicate is equivalent to its
explicit transition and colimit specification. -/
theorem IsDirectedAffineThickeningColimit_iff
    {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    {Λ : Type w} [Preorder Λ] [IsDirected Λ (· ≤ ·)]
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    (D : Λ ⥤ 𝒮.bigAffineSite S)
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) :
    IsDirectedAffineThickeningColimit D X ↔
      Nonempty Λ ∧
        (∀ {i j : Λ} (f : i ⟶ j),
            IsThickening ((𝒮.bigAffineToScheme S).map (D.map f))) ∧
          ∃ (c : Cocone
              (D ⋙ 𝒮.bigAffineInclusion S ⋙
                (𝒮.bigTopology S).sheafifiedRepresentableFunctor)),
            Nonempty (IsColimit c) ∧ Nonempty (X ≅ c.pt) := Iff.rfl

/-- Reindexing by an order isomorphism retains the target, every thickening
transition, and the specified colimit. The two index universes may differ. -/
theorem IsDirectedAffineThickeningColimit.reindex
    {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    {Λ : Type w} [Preorder Λ] [IsDirected Λ (· ≤ ·)]
    {Κ : Type t} [Preorder Κ] [IsDirected Κ (· ≤ ·)]
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    {D : Λ ⥤ 𝒮.bigAffineSite S}
    {X : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    (h : IsDirectedAffineThickeningColimit D X) (e : Κ ≃o Λ) :
    IsDirectedAffineThickeningColimit (e.equivalence.functor ⋙ D) X := by
  refine ⟨h.1.map e.symm, fun f ↦ h.2.1 (e.equivalence.functor.map f), ?_⟩
  obtain ⟨c, ⟨hc⟩, hi⟩ := h.2.2
  exact ⟨c.whisker e.equivalence.functor, ⟨hc.whiskerEquivalence e.equivalence⟩, hi⟩

/-- The canonical Stacks 0AI7 predicate: a sheaf on the chosen big fppf site is
an affine formal algebraic space if
it is a directed affine thickening colimit satisfying the fixed-site
presentation condition. -/
class IsAffineFormalAlgebraicSpace
    {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) : Prop
    extends IsCoequalizerOfRepresentables X where
  /-- There exist a directed set and a diagram of affine objects with thickening
  transitions whose sheaf colimit is isomorphic to `X`. -/
  exists_colimit :
    ∃ (Λ : Type (max u v)) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·))
      (D : Λ ⥤ 𝒮.bigAffineSite S),
        IsDirectedAffineThickeningColimit D X

namespace IsAffineFormalAlgebraicSpace

/-- A `Type u`-indexed presentation gives the canonical affine formal-space
predicate once the fixed-site presentation condition is supplied. The index
is raised by the explicit order isomorphism `ULift.orderIso`; the represented
objects, transition maps and target are retained. This is the direction from
small presentations to the owner, and asserts no shrinking of large diagrams. -/
theorem of_small_colimit
    {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    {Λ : Type u} [Preorder Λ] [IsDirected Λ (· ≤ ·)]
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (D : Λ ⥤ 𝒮.bigAffineSite S)
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v)))
    (hX : IsCoequalizerOfRepresentables X)
    (hD : IsDirectedAffineThickeningColimit D X) :
    IsAffineFormalAlgebraicSpace X := by
  letI : IsDirected (ULift.{max u v} Λ) (· ≤ ·) := ⟨fun i j ↦ by
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i.down j.down
    exact ⟨⟨k⟩, hik, hjk⟩⟩
  exact { toIsCoequalizerOfRepresentables := hX
          exists_colimit := ⟨ULift.{max u v} Λ, inferInstance, inferInstance,
            ULift.orderIso.equivalence.functor ⋙ D, hD.reindex ULift.orderIso⟩ }

/-- The sheafified representable of an affine object is an affine formal
algebraic space. -/
instance instSheafifiedRepresentable {𝒮 : ChosenBigFppfSite.{u, v}}
    {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (U : 𝒮.bigAffineSite S) :
    IsAffineFormalAlgebraicSpace
      ((𝒮.bigTopology S).sheafifiedRepresentable
        ((𝒮.bigAffineInclusion S).obj U)) := sorry

/-- The affine formal algebraic space condition is equivalent to the directed
colimit and fixed-site presentation conditions. -/
theorem iff {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v))) :
    IsAffineFormalAlgebraicSpace X ↔
      (∃ (Λ : Type (max u v)) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·))
          (D : Λ ⥤ 𝒮.bigAffineSite S),
            IsDirectedAffineThickeningColimit D X) ∧
        IsCoequalizerOfRepresentables X :=
  ⟨fun h ↦ ⟨h.exists_colimit, h.toIsCoequalizerOfRepresentables⟩,
    fun h ↦ { toIsCoequalizerOfRepresentables := h.2, exists_colimit := h.1 }⟩

/-- An affine formal algebraic space admits the directed-system and fixed-site
presentation data appearing in its definition. -/
theorem spec {𝒮 : ChosenBigFppfSite.{u, v}} {S : 𝒮.carrier}
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (X : Sheaf (𝒮.bigTopology S) (Type (max u v)))
    [IsAffineFormalAlgebraicSpace X] :
    ∃ (Λ : Type (max u v)) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·))
      (D : Λ ⥤ 𝒮.bigAffineSite S),
        Nonempty Λ ∧
          (∀ i, IsAffine ((𝒮.bigAffineToScheme S).obj (D.obj i))) ∧
            (∀ {i j : Λ} (f : i ⟶ j),
                IsThickening ((𝒮.bigAffineToScheme S).map (D.map f))) ∧
              (∃ (c : Cocone
                  (D ⋙ 𝒮.bigAffineInclusion S ⋙
                    (𝒮.bigTopology S).sheafifiedRepresentableFunctor)),
                Nonempty (IsColimit c) ∧ Nonempty (X ≅ c.pt)) ∧
                ∃ (U R : 𝒮.bigSite S)
                  (π : (𝒮.bigTopology S).sheafifiedRepresentable U ⟶ X)
                  (σ : (𝒮.bigTopology S).sheafifiedRepresentable R ⟶
                    pullback π π),
                    Sheaf.IsLocallySurjective π ∧
                      Sheaf.IsLocallySurjective σ := by
  obtain ⟨Λ, hΛ, hdir, D, hD⟩ :=
    IsAffineFormalAlgebraicSpace.exists_colimit (X := X)
  letI := hΛ
  letI := hdir
  exact ⟨Λ, hΛ, hdir, D, hD.1, fun i ↦ (D.obj i).property,
    hD.2.1, hD.2.2, IsCoequalizerOfRepresentables.exists_presentation (X := X)⟩

end IsAffineFormalAlgebraicSpace

end AlgebraicGeometry

open Opposite

namespace AlgebraicGeometry.ChosenBigFppfSite.DirectedComparison

set_option backward.isDefEq.respectTransparency false in
/-- Every covering sieve on the full site contains a covering family indexed
in the scheme universe. The family is a cover in the defining pretopology. -/
theorem exists_small_full_cover
    {S : Scheme.{u}} (U : Over S) (R : Sieve U) (hR : R ∈ full.bigTopology S U) :
    ∃ (I : Type u) (V : I → Over S) (f : ∀ i, V i ⟶ U),
      Sieve.generate (Presieve.ofArrows V f) ∈ full.bigTopology S U ∧
        ∀ i, R (f i) := by
  change R ∈ smallPretopology.toGrothendieck.over S U at hR
  rw [GrothendieckTopology.mem_over_iff] at hR
  obtain ⟨P, hP, hPR⟩ := hR
  obtain ⟨𝒰, rfl⟩ := hP
  let V : 𝒰.I₀ → Over S := fun i ↦ Over.mk (𝒰.f i ≫ U.hom)
  let f : ∀ i, V i ⟶ U := fun i ↦ Over.homMk (𝒰.f i)
  refine ⟨𝒰.I₀, V, f, ?_, ?_⟩
  · change Sieve.generate (Presieve.ofArrows V f) ∈ smallPretopology.toGrothendieck.over S U
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    change Sieve.generate (Presieve.ofArrows 𝒰.X 𝒰.f) ∈
      smallPretopology.toGrothendieck U.left
    exact ⟨Presieve.ofArrows 𝒰.X 𝒰.f, ⟨𝒰, rfl⟩, Sieve.le_generate _⟩
  · intro i
    exact (Sieve.overEquiv_iff R (𝒰.f i)).1 (hPR _ _ (Presieve.ofArrows.mk i))

set_option backward.isDefEq.respectTransparency false in
/-- Every section of a sheaf colimit lies locally in one of its stages. The
cocone legs are those of the specified colimit, rather than a chosen presentation. -/
theorem exists_stage_cover_of_isColimit
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasWeakSheafify J (Type (max u v))]
    {K : Type w} [Category K] (D : K ⥤ Sheaf J (Type (max u v)))
    [HasColimitsOfShape K (Type (max u v))]
    (c : Cocone D) (hc : IsColimit c) (U : C) (x : c.pt.obj.obj (op U)) :
    ∃ (R : Sieve U), R ∈ J U ∧
      ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
        ∃ (i : K) (y : (D.obj i).obj.obj (op V)),
          (c.ι.app i).hom.app (op V) y = c.pt.obj.map f.op x := by
  let E := colimit.cocone (D ⋙ sheafToPresheaf J (Type (max u v)))
  let hE := colimit.isColimit (D ⋙ sheafToPresheaf J (Type (max u v)))
  let e := (Sheaf.isColimitSheafifyCocone E hE).coconePointUniqueUpToIso hc
  let η : E.pt ⟶ c.pt.obj := CategoryTheory.toSheafify J E.pt ≫ e.hom.hom
  haveI : Presheaf.IsLocallySurjective J η := by dsimp [η]; infer_instance
  refine ⟨Presheaf.imageSieve η x, Presheaf.imageSieve_mem J η (U := op U) x, ?_⟩
  intro V f hf
  obtain ⟨y, hy⟩ := hf
  obtain ⟨i, z, hz⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj (op V)) hE) y
  refine ⟨i, z, ?_⟩
  have he : (E.ι.app i ≫ η) = (c.ι.app i).hom := by
    change (E.ι.app i ≫ CategoryTheory.toSheafify J E.pt) ≫ e.hom.hom = _
    rw [← Sheaf.sheafifyCocone_ι_app_val]
    exact congrArg (fun g ↦ g.hom)
      (IsColimit.comp_coconePointUniqueUpToIso_hom
        (Sheaf.isColimitSheafifyCocone E hE) hc i)
  rw [← he]
  change η.app _ ((E.ι.app i).app _ z) = _
  change (E.ι.app i).app (op V) z = y at hz
  rw [hz]
  exact hy

set_option backward.isDefEq.respectTransparency false in
/-- A section over an object of the full site is covered by a small family
of sections from specified stages of any given sheaf colimit. -/
theorem exists_small_stage_cover
    {S : Scheme.{u}} {K : Type (u + 1)} [Category.{u + 1} K]
    [HasWeakSheafify (full.bigTopology S) (Type (u + 1))]
    (D : K ⥤ Sheaf (full.bigTopology S) (Type (u + 1)))
    (c : Cocone D) (hc : IsColimit c) (U : Over S) (x : c.pt.obj.obj (op U)) :
    ∃ (I : Type u) (V : I → Over S) (f : ∀ i, V i ⟶ U)
      (stage : I → K) (y : ∀ i, (D.obj (stage i)).obj.obj (op (V i))),
      Sieve.generate (Presieve.ofArrows V f) ∈ full.bigTopology S U ∧
        ∀ i, (c.ι.app (stage i)).hom.app (op (V i)) (y i) = c.pt.obj.map (f i).op x := by
  classical
  obtain ⟨R, hR, hs⟩ := exists_stage_cover_of_isColimit (full.bigTopology S) D c hc U x
  obtain ⟨I, V, f, hf, hR⟩ := exists_small_full_cover U R hR
  choose stage y hy using fun i ↦ hs (f i) (hR i)
  exact ⟨I, V, f, stage, y, hf, hy⟩

set_option backward.isDefEq.respectTransparency false in
/-- A locally surjective represented presentation of a sheaf colimit is
already covered by a `Type u`-indexed family of its original stages. The
universal section and every selected transition are specified explicitly. -/
theorem exists_small_jointly_epimorphic_stages
    {S : Scheme.{u}} {K : Type (u + 1)} [Category.{u + 1} K]
    [HasWeakSheafify (full.bigTopology S) (Type (u + 1))]
    (D : K ⥤ Sheaf (full.bigTopology S) (Type (u + 1)))
    (c : Cocone D) (hc : IsColimit c) (U : Over S)
    (π : (full.bigTopology S).sheafifiedRepresentable U ⟶ c.pt)
    (hπ : Sheaf.IsLocallySurjective π) :
    ∃ (I : Type u) (stage : I → K),
      ∀ (Z : Sheaf (full.bigTopology S) (Type (u + 1))) (a b : c.pt ⟶ Z),
        (∀ i, c.ι.app (stage i) ≫ a = c.ι.app (stage i) ≫ b) → a = b := by
  classical
  let J := full.bigTopology S
  let η := CategoryTheory.toSheafify J (uliftYoneda.{u + 1}.obj U)
  let x := (η ≫ π.hom).app (op U) (ULift.up (𝟙 U))
  obtain ⟨I, V, f, stage, y, hf, hy⟩ := exists_small_stage_cover D c hc U x
  refine ⟨I, stage, ?_⟩
  intro Z a b hab
  letI := hπ
  haveI : Epi π := by infer_instance
  apply (cancel_epi π).1
  apply ((sheafificationAdjunction J (Type (u + 1))).homEquiv _ Z).injective
  apply CategoryTheory.uliftYonedaEquiv.injective
  change a.hom.app (op U) x = b.hom.app (op U) x
  have h := Z.property.hom_ext_ofArrows f hf
    (E := PUnit.{u + 2})
    (x := TypeCat.ofHom (fun _ ↦ a.hom.app (op U) x))
    (y := TypeCat.ofHom (fun _ ↦ b.hom.app (op U) x)) (by
      intro i
      ext t
      change Z.obj.map (f i).op (a.hom.app _ x) =
        Z.obj.map (f i).op (b.hom.app _ x)
      rw [← a.hom.naturality_apply, ← b.hom.naturality_apply, ← hy i]
      have habi := congrArg (fun k : D.obj (stage i) ⟶ Z ↦ k.hom.app (op (V i))) (hab i)
      exact ConcreteCategory.congr_hom habi (y i))
  exact ConcreteCategory.congr_hom h PUnit.unit

end AlgebraicGeometry.ChosenBigFppfSite.DirectedComparison


namespace AlgebraicGeometry.ChosenBigFppfSite.DirectedComparison

set_option backward.isDefEq.respectTransparency false in
/-- A directed jointly epimorphic cocone of monomorphisms is a colimit of
sheaves of sets. Its universal map is the map from the sheafified presheaf
colimit induced by this very cocone. -/
noncomputable def isColimitOfJointlyEpimorphicMono
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J (Type (max u v))]
    {K : Type w} [Preorder K] [IsDirected K (· ≤ ·)] [Nonempty K]
    (D : K ⥤ Sheaf J (Type (max u v)))
    [HasColimitsOfShape K (Type (max u v))]
    (c : Cocone D) (hmono : ∀ i, Mono (c.ι.app i))
    (hepi : ∀ (Z : Sheaf J (Type (max u v))) (a b : c.pt ⟶ Z),
      (∀ i, c.ι.app i ≫ a = c.ι.app i ≫ b) → a = b) : IsColimit c := by
  let E := colimit.cocone (D ⋙ sheafToPresheaf J (Type (max u v)))
  let hE := colimit.isColimit (D ⋙ sheafToPresheaf J (Type (max u v)))
  let hE' := Sheaf.isColimitSheafifyCocone E hE
  let γ := hE'.desc c
  let η : E.pt ⟶ c.pt.obj := CategoryTheory.toSheafify J E.pt ≫ γ.hom
  have hfac (i : K) : E.ι.app i ≫ η = (c.ι.app i).hom := by
    change (E.ι.app i ≫ CategoryTheory.toSheafify J E.pt) ≫ γ.hom = _
    rw [← Sheaf.sheafifyCocone_ι_app_val]
    exact congrArg (fun k : D.obj i ⟶ c.pt ↦ k.hom) (hE'.fac c i)
  have hinj (T : Cᵒᵖ) : Function.Injective (η.app T) := by
    intro x y hxy
    let hET := isColimitOfPreserves ((evaluation _ _).obj T) hE
    obtain ⟨i, xi, rfl⟩ := Types.jointly_surjective_of_isColimit hET x
    obtain ⟨j, yj, rfl⟩ := Types.jointly_surjective_of_isColimit hET y
    apply (Types.FilteredColimit.isColimit_eq_iff _ hET).2
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
    let f : i ⟶ k := homOfLE hik
    let g : j ⟶ k := homOfLE hjk
    refine ⟨k, f, g, ?_⟩
    haveI : Mono (c.ι.app k) := hmono k
    apply (CategoryTheory.injective_of_mono ((c.ι.app k).hom.app T))
    change (c.ι.app k).hom.app T ((D.map f).hom.app T xi) =
      (c.ι.app k).hom.app T ((D.map g).hom.app T yj)
    have hci := congrArg (fun k : D.obj i ⟶ c.pt ↦ k.hom.app T) (c.w f)
    have hcj := congrArg (fun k : D.obj j ⟶ c.pt ↦ k.hom.app T) (c.w g)
    change ((E.ι.app i ≫ η).app T) xi = ((E.ι.app j ≫ η).app T) yj at hxy
    rw [hfac, hfac] at hxy
    exact (ConcreteCategory.congr_hom hci xi).trans
      (hxy.trans (ConcreteCategory.congr_hom hcj yj).symm)
  haveI : Presheaf.IsLocallyInjective J η :=
    Presheaf.isLocallyInjective_of_injective J η hinj
  haveI : Sheaf.IsLocallyInjective γ :=
    Presheaf.isLocallyInjective_of_isLocallyInjective_of_isLocallySurjective_fac J η rfl
  haveI : Epi γ := ⟨fun {Z} a b hab ↦ hepi Z a b (fun i ↦ by
    rw [← hE'.fac c i, Category.assoc, Category.assoc, hab])⟩
  haveI : Sheaf.IsLocallySurjective γ := (Sheaf.isLocallySurjective_iff_epi γ).2 inferInstance
  haveI : IsIso γ := (Sheaf.isLocallyBijective_iff_isIso γ).1 ⟨inferInstance, inferInstance⟩
  exact hE'.ofIsoColimit (Cocone.ext (asIso γ) (fun i ↦ hE'.fac c i))

set_option backward.isDefEq.respectTransparency false in
/-- The legs of a directed sheaf colimit of monomorphisms are monomorphisms.
The proof uses injectivity of filtered colimits of sets and the locally
injective sheafification unit, without choosing represented pullbacks. -/
theorem mono_stage_of_isColimit
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J (Type (max u v))]
    {K : Type w} [Preorder K] [IsDirected K (· ≤ ·)] [Nonempty K]
    (D : K ⥤ Sheaf J (Type (max u v)))
    [HasColimitsOfShape K (Type (max u v))]
    (c : Cocone D) (hc : IsColimit c)
    (hmono : ∀ {i j : K} (f : i ⟶ j), Mono (D.map f)) (i : K) : Mono (c.ι.app i) := by
  let E := colimit.cocone (D ⋙ sheafToPresheaf J (Type (max u v)))
  let hE := colimit.isColimit (D ⋙ sheafToPresheaf J (Type (max u v)))
  let e := (Sheaf.isColimitSheafifyCocone E hE).coconePointUniqueUpToIso hc
  let η : E.pt ⟶ c.pt.obj := CategoryTheory.toSheafify J E.pt ≫ e.hom.hom
  have hfac : E.ι.app i ≫ η = (c.ι.app i).hom := by
    change (E.ι.app i ≫ CategoryTheory.toSheafify J E.pt) ≫ e.hom.hom = _
    rw [← Sheaf.sheafifyCocone_ι_app_val]
    exact congrArg (fun k : D.obj i ⟶ c.pt ↦ k.hom)
      (IsColimit.comp_coconePointUniqueUpToIso_hom
        (Sheaf.isColimitSheafifyCocone E hE) hc i)
  have hinj (T : Cᵒᵖ) : Function.Injective ((E.ι.app i).app T) := by
    intro x y hxy
    let hET := isColimitOfPreserves ((evaluation _ _).obj T) hE
    obtain ⟨j, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hET x y).1 hxy
    haveI : Mono (D.map f) := hmono f
    exact CategoryTheory.injective_of_mono ((D.map f).hom.app T) hf
  haveI : Presheaf.IsLocallyInjective J (E.ι.app i) :=
    Presheaf.isLocallyInjective_of_injective J (E.ι.app i) hinj
  haveI : Presheaf.IsLocallyInjective J η := by dsimp [η]; infer_instance
  haveI : Sheaf.IsLocallyInjective (c.ι.app i) := by
    change Presheaf.IsLocallyInjective J (c.ι.app i).hom
    rw [← hfac]
    infer_instance
  exact Sheaf.mono_of_isLocallyInjective (c.ι.app i)



/-- A small family in an arbitrary nonempty directed preorder is dominated
by a small nonempty directed family. Binary trees record each finite upper
bound, so there is no quotient representative or compatibility choice. -/
theorem exists_small_directed_domination
    {I : Type u} {Λ : Type w} [Preorder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (f : I → Λ) :
    ∃ (K : Type u) (_ : Preorder K) (_ : IsDirected K (· ≤ ·)) (_ : Nonempty K)
      (q : K ⥤ Λ), ∀ i, ∃ k, f i ≤ q.obj k := by
  classical
  let z : Λ := Classical.choice (inferInstance : Nonempty Λ)
  choose upper hleft hright using fun a b : Λ ↦ directed_of (· ≤ ·) a b
  let eval : BinaryTree (Option I) → Λ :=
    BinaryTree.rec (motive := fun _ ↦ Λ) z (fun tag _ _ a b ↦
      match tag with
      | none => upper a b
      | some i => upper (f i) (upper a b))
  letI : Preorder (BinaryTree (Option I)) := Preorder.lift eval
  letI : IsDirected (BinaryTree (Option I)) (· ≤ ·) := ⟨fun a b ↦ by
    refine ⟨.node none a b, ?_, ?_⟩
    · change eval a ≤ eval (.node none a b)
      simpa only [eval] using hleft (eval a) (eval b)
    · change eval b ≤ eval (.node none a b)
      simpa only [eval] using hright (eval a) (eval b)⟩
  let q : BinaryTree (Option I) ⥤ Λ := (show Monotone eval from fun _ _ h ↦ h).functor
  refine ⟨BinaryTree (Option I), inferInstance, inferInstance, ⟨.nil⟩, q, ?_⟩
  intro i
  refine ⟨.node (some i) .nil .nil, ?_⟩
  change f i ≤ eval (.node (some i) .nil .nil)
  simpa only [eval] using hleft (f i) (upper z z)


end AlgebraicGeometry.ChosenBigFppfSite.DirectedComparison


namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false in
/-- A full-site directed affine thickening presentation satisfying the fixed
site presentation condition has a small nonempty directed presentation of the
same sheaf. A small cover of its fixed presentation bounds the selected
stages, and finite binary trees close this family under upper bounds. -/
theorem IsDirectedAffineThickeningColimit.exists_small_full
    {S : Scheme.{u}} {Λ : Type (u + 1)} [Preorder Λ] [IsDirected Λ (· ≤ ·)]
    [HasWeakSheafify (full.bigTopology S) (Type (u + 1))]
    [HasPullbacks (Sheaf (full.bigTopology S) (Type (u + 1)))]
    (D : Λ ⥤ full.bigAffineSite S)
    (X : Sheaf (full.bigTopology S) (Type (u + 1)))
    (hX : IsCoequalizerOfRepresentables (𝒮 := full.{u}) (S := S) X)
    (hD : AlgebraicGeometry.IsDirectedAffineThickeningColimit D X) :
    ∃ (K : Type u) (_ : Preorder K) (_ : IsDirected K (· ≤ ·))
      (D' : K ⥤ full.bigAffineSite S),
        AlgebraicGeometry.IsDirectedAffineThickeningColimit D' X := by
  classical
  letI := hD.1
  obtain ⟨c, ⟨hc⟩, ⟨e⟩⟩ := hD.2.2
  let A := D ⋙ full.bigAffineInclusion S ⋙
    (full.bigTopology S).sheafifiedRepresentableFunctor
  let cX : Cocone A := c.extend e.inv
  have hcX : IsColimit cX := hc.extendIso e.inv
  obtain ⟨U, R, π, σ, hπ, hσ⟩ := hX.exists_presentation
  obtain ⟨I, stage, hepi⟩ := DirectedComparison.exists_small_jointly_epimorphic_stages
    A cX hcX U π hπ
  obtain ⟨K, hK, hdirK, hnK, q, hdom⟩ := DirectedComparison.exists_small_directed_domination stage
  letI := hK
  letI := hdirK
  letI := hnK
  let D' := q ⋙ D
  let c' : Cocone (q ⋙ A) := cX.whisker q
  have hmonoA : ∀ {i j : Λ} (f : i ⟶ j), Mono (A.map f) := by
    intro i j f
    haveI hclosed : IsClosedImmersion ((D.map f).hom.left) := (hD.2.1 f).toIsClosedImmersion
    haveI : SurjectiveOnStalks ((D.map f).hom.left) := hclosed.toSurjectiveOnStalks
    have hm : Mono ((D.map f).hom.left) :=
      SurjectiveOnStalks.mono_of_injective (f := (D.map f).hom.left)
        (IsClosedImmersion.isClosedEmbedding (D.map f).hom.left).injective
    haveI : Mono ((D.map f).hom) := (Over.forget S).mono_of_mono_map hm
    change Mono ((full.bigTopology S).sheafifiedRepresentableFunctor.map (D.map f).hom)
    infer_instance
  have hmono (k : K) : Mono (c'.ι.app k) :=
    DirectedComparison.mono_stage_of_isColimit (full.bigTopology S) A cX hcX hmonoA (q.obj k)
  have hepi' : ∀ (Z : Sheaf (full.bigTopology S) (Type (u + 1))) (a b : c'.pt ⟶ Z),
      (∀ k, c'.ι.app k ≫ a = c'.ι.app k ≫ b) → a = b := by
    intro Z a b hab
    apply hepi Z a b
    intro i
    obtain ⟨k, hik⟩ := hdom i
    let f : stage i ⟶ q.obj k := homOfLE hik
    calc
      cX.ι.app (stage i) ≫ a = A.map f ≫ (cX.ι.app (q.obj k) ≫ a) := by
        rw [← Category.assoc, cX.w f]
      _ = A.map f ≫ (cX.ι.app (q.obj k) ≫ b) := congrArg (fun t ↦ A.map f ≫ t) (hab k)
      _ = cX.ι.app (stage i) ≫ b := by rw [← Category.assoc, cX.w f]
  have hc' : IsColimit c' := DirectedComparison.isColimitOfJointlyEpimorphicMono
    (full.bigTopology S) (q ⋙ A) c' hmono hepi'
  refine ⟨K, hK, hdirK, D', hnK, ?_, c', ⟨hc'⟩, ⟨Iso.refl X⟩⟩
  intro i j f
  exact hD.2.1 (q.map f)


end AlgebraicGeometry
