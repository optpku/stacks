module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Sheafification.Basic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Yoneda
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Flat
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Topology
public import ReasLib.CategoryTheory.Sites.PrecoverageSite

/-!
# Lisse-étale and flat-fppf sites of algebraic stacks

The lisse-étale and flat-fppf categories are the full subcategories on smooth
and flat objects, with selected coverings projected from the corresponding
scheme precoverages.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

open GroupoidsOver

variable {S : Scheme.{u}} (X : GroupoidsOver S)

/-- Objects of `X` whose 2-Yoneda 1-morphism `U ⟶ X` is smooth. -/
def isLisse : ObjectProperty X.total :=
  fun x ↦ Groupoids.Hom.Smooth (yonedaHom X x)

/-- Objects of `X` whose 2-Yoneda 1-morphism `U ⟶ X` is flat. -/
def isFlat : ObjectProperty X.total :=
  fun x ↦ Groupoids.Hom.Flat (yonedaHom X x)

/-- A smooth projected arrow into a lisse object has lisse source. This is
an arrow inside the total category, compared by `yonedaHomCompIso`. -/
theorem isLisse_of_smooth {x y : X.total} (a : y ⟶ x)
    [AlgebraicGeometry.Smooth (X.p.map a).left] (hx : isLisse X x) : isLisse X y := by
  letI : Groupoids.Hom.Smooth (yonedaHom X x) := hx
  exact (Groupoids.Hom.Smooth.iff_of_iso (yonedaHomCompIso X a)).mpr
    (Groupoids.Hom.Smooth.precomp_overMap (X.p.map a) (yonedaHom X x))

/-- In particular, étale arrows into lisse objects have lisse source. -/
theorem isLisse_of_etale {x y : X.total} (a : y ⟶ x)
    [Etale (X.p.map a).left] (hx : isLisse X x) : isLisse X y :=
  isLisse_of_smooth X a hx

/-- Flat projected arrows into flat objects have flat source. -/
theorem isFlat_of_flat {x y : X.total} (a : y ⟶ x)
    [AlgebraicGeometry.Flat (X.p.map a).left] (hx : isFlat X x) : isFlat X y := by
  letI : Groupoids.Hom.Flat (yonedaHom X x) := hx
  exact (Groupoids.Hom.Flat.iff_of_iso (yonedaHomCompIso X a)).mpr
    (Groupoids.Hom.Flat.precomp_overMap (X.p.map a) (yonedaHom X x))

/-- The étale source criterion with an explicitly displayed base arrow. -/
theorem isLisse_of_etale_lift {x y : X.total} {U V : Over S}
    (f : V ⟶ U) (a : y ⟶ x) (ha : X.p.IsHomLift f a)
    [Etale f.left] (hx : isLisse X x) : isLisse X y := by
  cases ha
  exact isLisse_of_etale X a hx

/-- The flat source criterion with an explicitly displayed base arrow. -/
theorem isFlat_of_flat_lift {x y : X.total} {U V : Over S}
    (f : V ⟶ U) (a : y ⟶ x) (ha : X.p.IsHomLift f a)
    [AlgebraicGeometry.Flat f.left] (hx : isFlat X x) : isFlat X y := by
  cases ha
  exact isFlat_of_flat X a hx

/-- The étale restriction of a lisse object is lisse, with its actual
cleavage restriction as underlying object. -/
theorem isLisse_restrictObj {x : X.total} {V : Over S} (f : V ⟶ X.p.obj x)
    [Etale f.left] (hx : isLisse X x) : isLisse X (restrictObj X x f) := by
  exact isLisse_of_etale_lift X f (restrictHom X x f)
    (restrictHom_isHomLift X x f) hx

/-- The flat restriction of a flat object is flat. -/
theorem isFlat_restrictObj {x : X.total} {V : Over S} (f : V ⟶ X.p.obj x)
    [AlgebraicGeometry.Flat f.left] (hx : isFlat X x) :
    isFlat X (restrictObj X x f) := by
  exact isFlat_of_flat_lift X f (restrictHom X x f)
    (restrictHom_isHomLift X x f) hx

/-- Restriction to an affine open subscheme preserves lisse objects. -/
theorem isLisse_affineOpen_restrictObj {x : X.total} {V : Over S}
    (f : V ⟶ X.p.obj x) [IsAffine V.left] [IsOpenImmersion f.left]
    (hx : isLisse X x) : isLisse X (restrictObj X x f) :=
  isLisse_restrictObj X f hx

/-- Restriction to an affine open subscheme preserves flat objects. -/
theorem isFlat_affineOpen_restrictObj {x : X.total} {V : Over S}
    (f : V ⟶ X.p.obj x) [IsAffine V.left] [IsOpenImmersion f.left]
    (hx : isFlat X x) : isFlat X (restrictObj X x f) :=
  isFlat_restrictObj X f hx

/-- The underlying category of the lisse-étale site of `X`. -/
abbrev lisseEtaleSite [AlgebraicStack X] := (isLisse X).FullSubcategory

/-- The underlying category of the flat-fppf site of `X`. -/
abbrev flatFppfSite [AlgebraicStack X] := (isFlat X).FullSubcategory

section SelectedPullbacks

open Limits GroupoidsOver.Sheafification

/-- A selected covering arrow has an actual pullback in a full subsite when
its scheme property is stable under base change and preserves source objects.
Both the total-category and projected scheme squares are certified here. -/
theorem exists_subsitePullback
    (Q : ObjectProperty X.total) (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange]
    (hQ : ∀ {a b : X.total} (f : a ⟶ b), P (X.p.map f).left → Q b → Q a)
    {a b c : Q.FullSubcategory} (f : a ⟶ c) (g : b ⟶ c)
    (hg : P (X.p.map g.hom).left) :
    ∃ (d : Q.FullSubcategory) (l : d ⟶ a) (r : d ⟶ b),
      IsPullback l r f g ∧
      IsPullback (X.p.map l.hom).left (X.p.map r.hom).left
        (X.p.map f.hom).left (X.p.map g.hom).left := by
  letI : HasPullbacks X.total := fiberProjection_hasPullbacks X.p
  have h := IsPullback.of_hasPullback f.hom g.hom
  have hp := (fiberProjection_map_isPullback X.p h).map (Over.forget S)
  let d : Q.FullSubcategory := ⟨pullback f.hom g.hom,
    hQ (pullback.fst f.hom g.hom) (P.of_isPullback hp.flip hg) a.property⟩
  let l : d ⟶ a := ObjectProperty.homMk (pullback.fst f.hom g.hom)
  let r : d ⟶ b := ObjectProperty.homMk (pullback.snd f.hom g.hom)
  exact ⟨d, l, r, IsPullback.of_map_of_faithful Q.ι h, hp⟩

/-- The projection of a full subsite preserves the pullback of a selected
covering arrow, without requiring arbitrary arrows to preserve its objects. -/
theorem subsite_preservesPullback
    (Q : ObjectProperty X.total) (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange]
    (hQ : ∀ {a b : X.total} (f : a ⟶ b), P (X.p.map f).left → Q b → Q a)
    {a b c : Q.FullSubcategory} (f : a ⟶ c) (g : b ⟶ c)
    (hg : P (X.p.map g.hom).left) :
    PreservesLimit (cospan f g) (Q.ι ⋙ X.p ⋙ Over.forget S) := by
  obtain ⟨d, l, r, h, hp⟩ := exists_subsitePullback X Q P hQ f g hg
  exact h.preservesLimit_cospan_iff.mpr hp

/-- Indexed composition also applies to the presieve bind operation: use
all arrows of each presieve as indices, without selecting representatives. -/
theorem precoverage_isStableUnderBind_of_composition
    {C : Type*} [Category* C] (J : Precoverage C)
    [J.IsStableUnderComposition] : J.IsStableUnderBind where
  bind_mem {a} {R} hR T hT := by
    let obj (i : R.uncurry) := i.1.1
    let arr (i : R.uncurry) : obj i ⟶ a := i.1.2
    let obj' (i : R.uncurry) (j : (T (arr i) i.2).uncurry) := j.1.1
    let arr' (i : R.uncurry) (j : (T (arr i) i.2).uncurry) : obj' i j ⟶ obj i := j.1.2
    have all_arrows {b : C} (U : Presieve b) :
        Presieve.ofArrows (fun i : U.uncurry => i.1.1) (fun i => i.1.2) = U := by
      funext c f
      apply propext
      constructor
      · rintro ⟨i⟩
        exact i.2
      · intro hf
        exact Presieve.ofArrows.mk (⟨⟨c, f⟩, hf⟩ : U.uncurry)
    have hcomp := Precoverage.comp_mem_coverings (J := J) arr
      (by simpa only [obj, arr, all_arrows] using hR) arr'
      (fun i => by simpa only [obj', arr', all_arrows] using hT (arr i) i.2)
    convert hcomp using 1
    funext c f
    apply propext
    constructor
    · rintro ⟨b, g, k, hk, hg, rfl⟩
      exact Presieve.ofArrows.mk
        (⟨(⟨⟨b, k⟩, hk⟩ : R.uncurry), ⟨⟨c, g⟩, hg⟩⟩ :
          Σ i : R.uncurry, (T (arr i) i.2).uncurry)
    · rintro ⟨⟨i, j⟩⟩
      exact ⟨obj i, arr' i j, arr i, i.2, j.2, rfl⟩

/-- The selected site axioms for a full subsite follow from base-change
stability on covering arrows, rather than closure under arbitrary limits. -/
theorem subsite_precoverage_isSite
    (Q : ObjectProperty X.total) (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange]
    [(Scheme.precoverage P).HasIsos]
    [(Scheme.precoverage P).IsStableUnderComposition]
    [(Scheme.precoverage P).IsStableUnderBaseChange]
    (hQ : ∀ {a b : X.total} (f : a ⟶ b), P (X.p.map f).left → Q b → Q a) :
    ((Scheme.precoverage P).comap (Q.ι ⋙ X.p ⋙ Over.forget S)).IsSite where
  toHasIsos := inferInstance
  toHasPullbacks := {
    hasPullbacks_of_mem := by
      intro a b R f hR
      constructor
      intro c g hg
      obtain ⟨d, l, r, h, hp⟩ := exists_subsitePullback X Q P hQ f g
        (hR.2 (Presieve.map_map hg))
      exact h.flip.hasPullback }
  toIsStableUnderBind := precoverage_isStableUnderBind_of_composition _
  toIsStableUnderPullbackArrows := {
    pullbackArrows_mem := by
      intro a b f R _ hR
      obtain ⟨ι, Y, g, rfl⟩ := R.exists_eq_ofArrows
      let F := Q.ι ⋙ X.p ⋙ Over.forget S
      have hg (i : ι) : P (X.p.map (g i).hom).left :=
        hR.2 (Presieve.map_map (Presieve.ofArrows.mk i))
      letI (i : ι) : HasPullback (g i) f :=
        Presieve.hasPullback f (Presieve.ofArrows.mk i)
      rw [← Presieve.ofArrows_pullback]
      change Presieve.map F (Presieve.ofArrows _ _) ∈ Scheme.precoverage P _
      rw [Presieve.map_ofArrows]
      change Presieve.map F (Presieve.ofArrows _ _) ∈ Scheme.precoverage P _ at hR
      rw [Presieve.map_ofArrows] at hR
      apply Precoverage.mem_coverings_of_isPullback _ hR (F.map f) _
        (fun i => F.map (pullback.fst (g i) f))
      intro i
      letI := subsite_preservesPullback X Q P hQ f (g i) (hg i)
      exact (IsPullback.of_hasPullback (g i) f).flip.map F }

end SelectedPullbacks

variable [AlgebraicStack X]

omit [AlgebraicStack X] in
/-- An object of `X` is lisse if and only if `yonedaHom X x` is smooth. -/
theorem isLisse_iff [AlgebraicStack X] (x : X.total) :
    isLisse X x ↔ Groupoids.Hom.Smooth (yonedaHom X x) := Iff.rfl

omit [AlgebraicStack X] in
/-- An object of `X` is flat over `X` if and only if `yonedaHom X x` is flat. -/
theorem isFlat_iff [AlgebraicStack X] (x : X.total) :
    isFlat X x ↔ Groupoids.Hom.Flat (yonedaHom X x) := Iff.rfl

/-- The lisse-étale site category is the full subcategory of lisse objects of
`X`. -/
theorem lisseEtaleSite_eq : lisseEtaleSite X = (isLisse X).FullSubcategory :=
  rfl

/-- Pack a lisse object of `X` as an object of the lisse-étale site. -/
def lisseEtaleSite.mk {x : X.total} (hx : isLisse X x) : lisseEtaleSite X :=
  ⟨x, hx⟩

/-- The underlying object of `lisseEtaleSite.mk hx` is `x`. -/
theorem lisseEtaleSite.mk_obj {x : X.total} (hx : isLisse X x) :
    (lisseEtaleSite.mk X hx).obj = x := rfl

omit [AlgebraicStack X] in
/-- Evaluating a smooth slice morphism at the identity gives an object
whose Yoneda morphism is smooth. -/
theorem isLisse_evalId [AlgebraicStack X] {U : Over S} (f : GroupoidsOver.slice U ⟶ X)
    [Groupoids.Hom.Smooth f] : isLisse X (evalId f) := sorry

/-- The object of the lisse-étale site presented by a smooth 1-morphism
`f : slice U ⟶ X`. -/
def lisseEtaleSite.ofHom {U : Over S} (f : GroupoidsOver.slice U ⟶ X) [Groupoids.Hom.Smooth f] :
    lisseEtaleSite X :=
  ⟨evalId f, isLisse_evalId X f⟩

/-- The underlying object of `lisseEtaleSite.ofHom f` is `evalId f`. -/
theorem lisseEtaleSite.ofHom_obj {U : Over S}
    (f : GroupoidsOver.slice U ⟶ X) [Groupoids.Hom.Smooth f] :
    (lisseEtaleSite.ofHom X f).obj = evalId f := rfl

/-- The inclusion of the lisse-étale site of `X` into the total category of
`X`. -/
abbrev lisseEtaleInclusion : lisseEtaleSite X ⥤ X.total :=
  (isLisse X).ι

/-- The lisse-étale inclusion is the full-subcategory inclusion of `isLisse X`. -/
theorem lisseEtaleInclusion_eq :
    lisseEtaleInclusion X = (isLisse X).ι := rfl

/-- Covering families of the lisse-étale site project to étale covering
families of schemes. -/
def lisseEtalePrecoverage : Precoverage (lisseEtaleSite X) :=
  Scheme.etalePrecoverage.comap (lisseEtaleInclusion X ⋙ X.p ⋙ Over.forget S)

/-- The lisse-étale precoverage is the comap of the scheme étale precoverage
along the projection to schemes. -/
theorem lisseEtalePrecoverage_eq :
    lisseEtalePrecoverage X =
      Scheme.etalePrecoverage.comap (lisseEtaleInclusion X ⋙ X.p ⋙ Over.forget S) :=
  rfl

/-- A family in the lisse-étale site is covering if and only if its image is
a covering family in the scheme étale precoverage. -/
theorem ofArrows_mem_lisseEtalePrecoverage_iff {ι : Type u}
    {x : lisseEtaleSite X} {y : ι → lisseEtaleSite X} {f : ∀ i, y i ⟶ x} :
    Presieve.ofArrows y f ∈ lisseEtalePrecoverage X x ↔
      Presieve.ofArrows (fun i ↦ (lisseEtaleInclusion X ⋙ X.p ⋙ Over.forget S).obj (y i))
          (fun i ↦ (lisseEtaleInclusion X ⋙ X.p ⋙ Over.forget S).map (f i)) ∈
        Scheme.etalePrecoverage ((lisseEtaleInclusion X ⋙ X.p ⋙ Over.forget S).obj x) :=
  sorry

/-- The lisse-étale topology of an algebraic stack `X`. -/
def lisseEtaleTopology : GrothendieckTopology (lisseEtaleSite X) :=
  (lisseEtalePrecoverage X).toGrothendieck

/-- The lisse-étale topology is generated by the lisse-étale precoverage. -/
theorem lisseEtaleTopology_def :
    lisseEtaleTopology X = (lisseEtalePrecoverage X).toGrothendieck := rfl

/-- Lisse-étale covering families satisfy the site axioms. -/
instance lisseEtalePrecoverage.instIsSite :
    (lisseEtalePrecoverage X).IsSite := by
  exact subsite_precoverage_isSite X (isLisse X) (@Etale)
    (fun f hf hb => by letI := hf; exact isLisse_of_etale X f hb)

/-- The flat-fppf site category is the full subcategory of flat objects of
`X`. -/
theorem flatFppfSite_eq : flatFppfSite X = (isFlat X).FullSubcategory := rfl

/-- Pack a flat object of `X` as an object of the flat-fppf site. -/
def flatFppfSite.mk {x : X.total} (hx : isFlat X x) : flatFppfSite X :=
  ⟨x, hx⟩

/-- The underlying object of `flatFppfSite.mk hx` is `x`. -/
theorem flatFppfSite.mk_obj {x : X.total} (hx : isFlat X x) :
    (flatFppfSite.mk X hx).obj = x := rfl

omit [AlgebraicStack X] in
/-- Evaluating a flat slice morphism at the identity gives an object
whose Yoneda morphism is flat. -/
theorem isFlat_evalId [AlgebraicStack X] {U : Over S} (f : GroupoidsOver.slice U ⟶ X)
    [Groupoids.Hom.Flat f] : isFlat X (evalId f) := sorry

/-- The object of the flat-fppf site presented by a flat 1-morphism
`f : slice U ⟶ X`. -/
def flatFppfSite.ofHom {U : Over S} (f : GroupoidsOver.slice U ⟶ X) [Groupoids.Hom.Flat f] :
    flatFppfSite X :=
  ⟨evalId f, isFlat_evalId X f⟩

/-- The underlying object of `flatFppfSite.ofHom f` is `evalId f`. -/
theorem flatFppfSite.ofHom_obj {U : Over S}
    (f : GroupoidsOver.slice U ⟶ X) [Groupoids.Hom.Flat f] :
    (flatFppfSite.ofHom X f).obj = evalId f := rfl

/-- The inclusion of the flat-fppf site of `X` into the total category of `X`. -/
abbrev flatFppfInclusion : flatFppfSite X ⥤ X.total :=
  (isFlat X).ι

/-- The flat-fppf inclusion is the full-subcategory inclusion of `isFlat X`. -/
theorem flatFppfInclusion_eq : flatFppfInclusion X = (isFlat X).ι := rfl

/-- Covering families of the flat-fppf site project to fppf covering
families of schemes. -/
def flatFppfPrecoverage : Precoverage (flatFppfSite X) :=
  Scheme.fppfPrecoverage.comap (flatFppfInclusion X ⋙ X.p ⋙ Over.forget S)

/-- The flat-fppf precoverage is the comap of the scheme fppf precoverage
along the projection to schemes. -/
theorem flatFppfPrecoverage_eq :
    flatFppfPrecoverage X =
      Scheme.fppfPrecoverage.comap (flatFppfInclusion X ⋙ X.p ⋙ Over.forget S) :=
  rfl

/-- A family in the flat-fppf site is covering if and only if its image is
a covering family in the scheme fppf precoverage. -/
theorem ofArrows_mem_flatFppfPrecoverage_iff {ι : Type u}
    {x : flatFppfSite X} {y : ι → flatFppfSite X} {f : ∀ i, y i ⟶ x} :
    Presieve.ofArrows y f ∈ flatFppfPrecoverage X x ↔
      Presieve.ofArrows (fun i ↦ (flatFppfInclusion X ⋙ X.p ⋙ Over.forget S).obj (y i))
          (fun i ↦ (flatFppfInclusion X ⋙ X.p ⋙ Over.forget S).map (f i)) ∈
        Scheme.fppfPrecoverage ((flatFppfInclusion X ⋙ X.p ⋙ Over.forget S).obj x) :=
  sorry

/-- The flat-fppf topology of an algebraic stack `X`. -/
def flatFppfTopology : GrothendieckTopology (flatFppfSite X) :=
  (flatFppfPrecoverage X).toGrothendieck

/-- The flat-fppf topology is generated by the flat-fppf precoverage. -/
theorem flatFppfTopology_def :
    flatFppfTopology X = (flatFppfPrecoverage X).toGrothendieck := rfl

/-- Flat-fppf covering families satisfy the site axioms. -/
instance flatFppfPrecoverage.instIsSite :
    (flatFppfPrecoverage X).IsSite := by
  letI : (Scheme.precoverage
      ((@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) ⊓
        @LocallyOfFinitePresentation)).HasIsos := {
    mem_coverings_of_isIso := fun f _ => Scheme.Hom.singleton_mem_fppfPrecoverage f }
  exact subsite_precoverage_isSite X (isFlat X)
    ((@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) ⊓ @LocallyOfFinitePresentation)
    (fun f hf hb => by letI := hf.1; exact isFlat_of_flat X f hb)

end AlgebraicGeometry.AlgebraicStack
