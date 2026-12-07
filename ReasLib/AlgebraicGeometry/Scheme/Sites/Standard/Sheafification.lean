module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Small
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Sheafification.FiniteAffine
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Sheafification.EtaleSlices
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Sheafification
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Zariski.Small

/-!
# Sheafification on small standard scheme sites

This module supplies sheafification properties for the canonical Zariski and
étale small sites and for the small presentations of all five standard sites.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.SmallStandardTopology

/-- Open images provide the small model used by the Zariski reflector.
This local copy also works against baselines predating the public open-range API. -/
private def zariskiOpenRange (S : Scheme.{u}) : S.smallZariskiSite ⥤ S.Opens where
  obj U := by
    letI : IsOpenImmersion U.hom := U.prop
    exact U.hom.opensRange
  map {U V} g := homOfLE (by
    rintro _ ⟨x, rfl⟩
    exact ⟨g.left x, congrArg (fun f : U.left ⟶ S => f x) g.w⟩)

private instance zariskiOpenRange_faithful (S : Scheme.{u}) :
    (zariskiOpenRange S).Faithful where
  map_injective {U V} f g _ := by
    letI : IsOpenImmersion V.hom := V.prop
    apply MorphismProperty.Over.Hom.ext
    exact (cancel_mono V.hom).mp (f.w.trans g.w.symm)

private instance zariskiOpenRange_full (S : Scheme.{u}) :
    (zariskiOpenRange S).Full where
  map_surjective {U V} i := by
    letI : IsOpenImmersion U.hom := U.prop
    letI : IsOpenImmersion V.hom := V.prop
    let l : U.left ⟶ V.left :=
      @IsOpenImmersion.lift V.left U.left S V.hom U.hom V.prop i.le
    refine ⟨MorphismProperty.Over.homMk (A := U) (B := V) l
      (IsOpenImmersion.lift_fac V.hom U.hom i.le), ?_⟩
    exact Subsingleton.elim _ _

local instance zariskiEssentiallySmall (S : Scheme.{u}) :
    EssentiallySmall.{u} S.smallZariskiSite :=
  essentiallySmall_of_fully_faithful (zariskiOpenRange S)

/-- The same-universe étale reflector is obtained from the essentially small
affine étale basis and its dense-subsite equivalence. -/
noncomputable def smallEtaleSheafifyCanonical (S : Scheme.{u}) :
    (S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤
      Sheaf S.smallEtaleTopology AddCommGrpCat.{u} :=
  Functor.IsDenseSubsite.sheafifyOfIsEquivalence (Scheme.AffineEtale.topology S)
    S.smallEtaleTopology (Scheme.AffineEtale.Spec S) AddCommGrpCat.{u}

/-- The affine-basis étale reflector is left adjoint to the sheaf inclusion. -/
noncomputable def smallEtaleSheafificationAdjunctionCanonical (S : Scheme.{u}) :
    smallEtaleSheafifyCanonical S ⊣
      sheafToPresheaf S.smallEtaleTopology AddCommGrpCat.{u} :=
  Functor.IsDenseSubsite.sheafifyAdjunctionOfIsEquivalence
    (Scheme.AffineEtale.topology S) S.smallEtaleTopology
    (Scheme.AffineEtale.Spec S) AddCommGrpCat.{u}

/-- Local bijectivity on the small étale site is transported from its affine
étale dense basis. -/
theorem smallEtaleWEqualsLocallyBijectiveCanonical (S : Scheme.{u}) :
    S.smallEtaleTopology.WEqualsLocallyBijective AddCommGrpCat.{u} := by
  infer_instance

/-- The specified reflector on the canonical Zariski site. -/
noncomputable def zariskiSheafifyCanonical (S : Scheme.{u}) :
    (S.smallZariskiSiteᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤
      Sheaf S.smallZariskiTopology AddCommGrpCat.{u} :=
  smallSheafify _ _

/-- The specified canonical Zariski reflector is left adjoint to inclusion. -/
noncomputable def zariskiSheafificationAdjunctionCanonical (S : Scheme.{u}) :
    zariskiSheafifyCanonical S ⊣
      sheafToPresheaf S.smallZariskiTopology AddCommGrpCat.{u} :=
  smallSheafificationAdjunction _ _

/-- Abelian-group-valued weak sheafification exists on either canonical small
standard site. -/
instance instHasWeakSheafify (σ : SmallStandardTopology) (S : Scheme.{u}) :
    HasWeakSheafify (σ.topology S) AddCommGrpCat.{u} := by
  cases σ with
  | zariski =>
    change HasWeakSheafify S.smallZariskiTopology AddCommGrpCat.{u}
    exact (zariskiSheafificationAdjunctionCanonical S).isRightAdjoint
  | etale =>
    change HasWeakSheafify S.smallEtaleTopology AddCommGrpCat.{u}
    exact (SmallStandardTopology.smallEtaleSheafificationAdjunctionCanonical S).isRightAdjoint

/-- Sheafification equivalences on either canonical small standard site are
exactly the locally bijective morphisms. -/
instance instWEqualsLocallyBijective
    (σ : SmallStandardTopology) (S : Scheme.{u}) :
    (σ.topology S).WEqualsLocallyBijective AddCommGrpCat.{u} := by
  cases σ with
  | zariski =>
    exact GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{_, _, _, _, u}
      S.smallZariskiTopology
  | etale =>
    change S.smallEtaleTopology.WEqualsLocallyBijective AddCommGrpCat.{u}
    exact smallEtaleWEqualsLocallyBijectiveCanonical S

/-- Slices of the canonical Zariski site retain the explicit small model. -/
instance zariskiOverEssentiallySmall (S : Scheme.{u})
    (U : SmallStandardTopology.zariski.site S) :
    EssentiallySmall.{u} (Over U) := by
  letI : EssentiallySmall.{u} (SmallStandardTopology.zariski.site S) := by
    change EssentiallySmall.{u} S.smallZariskiSite
    infer_instance
  change EssentiallySmall.{u} (CostructuredArrow (𝟭 _) U)
  infer_instance

/-- The specified reflector on a canonical Zariski slice. -/
noncomputable def zariskiOverSheafify (S : Scheme.{u})
    (U : SmallStandardTopology.zariski.site S) :
    ((Over U)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤
      Sheaf ((SmallStandardTopology.zariski.topology S).over U)
        AddCommGrpCat.{u} :=
  smallSheafify _ _

/-- The specified canonical Zariski-slice reflector is left adjoint to inclusion. -/
noncomputable def zariskiOverSheafificationAdjunction (S : Scheme.{u})
    (U : SmallStandardTopology.zariski.site S) :
    zariskiOverSheafify S U ⊣
      sheafToPresheaf ((SmallStandardTopology.zariski.topology S).over U)
        AddCommGrpCat.{u} :=
  smallSheafificationAdjunction _ _

/-- Abelian-group-valued weak sheafification exists on every slice of either
canonical small standard site. -/
instance instHasWeakSheafifyOver (σ : SmallStandardTopology) (S : Scheme.{u}) :
    ∀ U : σ.site S,
      HasWeakSheafify ((σ.topology S).over U) AddCommGrpCat.{u} := by
  cases σ
  · intro U
    exact (zariskiOverSheafificationAdjunction S U).isRightAdjoint
  · exact AlgebraicGeometry.Scheme.Etale.Small.over_hasWeakSheafify S

/-- On every slice of either canonical small standard site, sheafification
equivalences are exactly the locally bijective morphisms. -/
instance instWEqualsLocallyBijectiveOver
    (σ : SmallStandardTopology) (S : Scheme.{u}) :
    ∀ U : σ.site S,
      ((σ.topology S).over U).WEqualsLocallyBijective AddCommGrpCat.{u} := by
  cases σ
  · intro U
    exact GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{_, _, _, _, u}
      ((SmallStandardTopology.zariski.topology S).over U)
  · exact AlgebraicGeometry.Scheme.Etale.Small.over_wEqualsLocallyBijective S

/-- Only the canonical Zariski presentation, and hence its slices, is used
as an essentially small site here. This assertion does not apply to the full
small étale category. -/
instance zariskiOverOverEssentiallySmall (S : Scheme.{u})
    (U : SmallStandardTopology.zariski.site S) (V : Over U) :
    EssentiallySmall.{u} (Over V) := by
  letI : EssentiallySmall.{u} (SmallStandardTopology.zariski.site S) := by
    change EssentiallySmall.{u} S.smallZariskiSite
    infer_instance
  letI : EssentiallySmall.{u} (Over U) := by
    change EssentiallySmall.{u} (CostructuredArrow (𝟭 _) U)
    infer_instance
  change EssentiallySmall.{u} (CostructuredArrow (𝟭 _) V)
  infer_instance

/-- The specified reflector on a double Zariski slice, constructed on its
small model rather than selected from a weak-sheafification certificate. -/
noncomputable def zariskiOverOverSheafify (S : Scheme.{u})
    (U : SmallStandardTopology.zariski.site S) (V : Over U) :
    ((Over V)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤
      Sheaf (((SmallStandardTopology.zariski.topology S).over U).over V)
        AddCommGrpCat.{u} :=
  smallSheafify _ _

/-- The adjunction for the specified double-slice Zariski reflector. -/
noncomputable def zariskiOverOverSheafificationAdjunction (S : Scheme.{u})
    (U : SmallStandardTopology.zariski.site S) (V : Over U) :
    zariskiOverOverSheafify S U V ⊣
      sheafToPresheaf (((SmallStandardTopology.zariski.topology S).over U).over V)
        AddCommGrpCat.{u} :=
  smallSheafificationAdjunction _ _

/-- Weak sheafification supplied by the specified double étale slice reflector. -/
theorem etaleOverOverHasWeakSheafify (S : Scheme.{u})
    (U : SmallStandardTopology.etale.site S) (V : Over U) :
    HasWeakSheafify (((SmallStandardTopology.etale.topology S).over U).over V)
      AddCommGrpCat.{u} :=
  (Scheme.Etale.Small.overOverSheafificationAdjunction S U V).isRightAdjoint

/-- Local bijectivity transported through the specified slice equivalences. -/
theorem etaleOverOverWEqualsLocallyBijective (S : Scheme.{u})
    (U : SmallStandardTopology.etale.site S) (V : Over U) :
    (((SmallStandardTopology.etale.topology S).over U).over V).WEqualsLocallyBijective
      AddCommGrpCat.{u} :=
  Scheme.Etale.Small.overOverWEqualsLocallyBijective S U V

/-- Abelian-group-valued weak sheafification exists on twice-iterated slices
of either canonical small standard site. -/
instance instHasWeakSheafifyOverOver
    (σ : SmallStandardTopology) (S : Scheme.{u}) :
    ∀ U : σ.site S, ∀ V : Over U,
      HasWeakSheafify (((σ.topology S).over U).over V) AddCommGrpCat.{u} := by
  cases σ with
  | zariski =>
    intro U V
    exact (zariskiOverOverSheafificationAdjunction S U V).isRightAdjoint
  | etale => exact etaleOverOverHasWeakSheafify S

/-- On twice-iterated slices of either canonical small standard site,
sheafification equivalences are exactly the locally bijective morphisms. -/
instance instWEqualsLocallyBijectiveOverOver
    (σ : SmallStandardTopology) (S : Scheme.{u}) :
    ∀ U : σ.site S, ∀ V : Over U,
      (((σ.topology S).over U).over V).WEqualsLocallyBijective
        AddCommGrpCat.{u} := by
  cases σ with
  | zariski =>
    intro U V
    exact GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{_, _, _, _, u}
      (((SmallStandardTopology.zariski.topology S).over U).over V)
  | etale => exact etaleOverOverWEqualsLocallyBijective S

end AlgebraicGeometry.SmallStandardTopology

namespace AlgebraicGeometry.StandardTopology.Small

/-- Weak sheafification supplied by the specified finite-presentation affine
basis reflector on the three non-canonical standard sites. -/
theorem nonCanonicalHasWeakSheafify (τ : StandardTopology)
    (hτ : τ = .smooth ∨ τ = .syntomic ∨ τ = .fppf) (S : Scheme.{u}) :
    HasWeakSheafify (topology τ S) AddCommGrpCat.{u} :=
  (FiniteAffine.sheafificationAdjunction τ S).isRightAdjoint

/-- Abelian-group-valued weak sheafification exists on every small standard
site. -/
instance instHasWeakSheafify (τ : StandardTopology) (S : Scheme.{u}) :
    HasWeakSheafify (topology τ S) AddCommGrpCat.{u} := by
  cases τ with
  | zariski =>
    change HasWeakSheafify S.smallZariskiTopology AddCommGrpCat.{u}
    exact SmallStandardTopology.instHasWeakSheafify .zariski S
  | etale =>
    change HasWeakSheafify S.smallEtaleTopology AddCommGrpCat.{u}
    exact (SmallStandardTopology.smallEtaleSheafificationAdjunctionCanonical S).isRightAdjoint
  | smooth => exact nonCanonicalHasWeakSheafify .smooth (by simp) S
  | syntomic => exact nonCanonicalHasWeakSheafify .syntomic (by simp) S
  | fppf => exact nonCanonicalHasWeakSheafify .fppf (by simp) S

/-- Sheafification equivalences on every small standard site are exactly the
locally bijective morphisms. -/
theorem nonCanonicalWEqualsLocallyBijective (τ : StandardTopology)
    (hτ : τ = .smooth ∨ τ = .syntomic ∨ τ = .fppf) (S : Scheme.{u}) :
    (topology τ S).WEqualsLocallyBijective AddCommGrpCat.{u} := by
  letI := FiniteAffine.inclusion_isDenseSubsite τ S
  letI := Functor.IsDenseSubsite.isCoverDense (FiniteAffine.topology τ S) (topology τ S)
    (FiniteAffine.inclusion τ S)
  letI : (FiniteAffine.topology τ S).WEqualsLocallyBijective AddCommGrpCat.{u} := by
    infer_instance
  exact .transport (topology τ S) (FiniteAffine.topology τ S)
    (FiniteAffine.inclusion τ S) (Functor.IsDenseSubsite.coverPreserving _ _ _)

instance instWEqualsLocallyBijective (τ : StandardTopology) (S : Scheme.{u}) :
    (topology τ S).WEqualsLocallyBijective AddCommGrpCat.{u} := by
  cases τ with
  | zariski =>
    change S.smallZariskiTopology.WEqualsLocallyBijective AddCommGrpCat.{u}
    exact SmallStandardTopology.instWEqualsLocallyBijective .zariski S
  | etale =>
    change S.smallEtaleTopology.WEqualsLocallyBijective AddCommGrpCat.{u}
    infer_instance
  | smooth => exact nonCanonicalWEqualsLocallyBijective .smooth (by simp) S
  | syntomic => exact nonCanonicalWEqualsLocallyBijective .syntomic (by simp) S
  | fppf => exact nonCanonicalWEqualsLocallyBijective .fppf (by simp) S

/-- Abelian-group-valued weak sheafification exists on every slice of a small
standard site. -/
theorem nonCanonicalHasWeakSheafifyOver (τ : StandardTopology)
    (hτ : τ = .smooth ∨ τ = .syntomic ∨ τ = .fppf) (S : Scheme.{u})
    (U : site τ S) :
    HasWeakSheafify ((topology τ S).over U) AddCommGrpCat.{u} :=
  (FiniteAffine.overSheafificationAdjunction τ S U).isRightAdjoint

instance instHasWeakSheafifyOver (τ : StandardTopology) (S : Scheme.{u}) :
    ∀ U : site τ S,
      HasWeakSheafify ((topology τ S).over U) AddCommGrpCat.{u} := by
  cases τ with
  | zariski =>
    intro U
    exact SmallStandardTopology.instHasWeakSheafifyOver .zariski S U
  | etale =>
    intro U
    exact Scheme.Etale.Small.over_hasWeakSheafify S U
  | smooth =>
    intro U
    exact nonCanonicalHasWeakSheafifyOver .smooth (by simp) S U
  | syntomic =>
    intro U
    exact nonCanonicalHasWeakSheafifyOver .syntomic (by simp) S U
  | fppf =>
    intro U
    exact nonCanonicalHasWeakSheafifyOver .fppf (by simp) S U

/-- On every slice of a small standard site, sheafification equivalences are
exactly the locally bijective morphisms. -/
theorem nonCanonicalWEqualsLocallyBijectiveOver (τ : StandardTopology)
    (hτ : τ = .smooth ∨ τ = .syntomic ∨ τ = .fppf) (S : Scheme.{u})
    (U : site τ S) :
    ((topology τ S).over U).WEqualsLocallyBijective AddCommGrpCat.{u} := by
  letI := FiniteAffine.overInclusion_isDenseSubsite τ S U
  letI := Functor.IsDenseSubsite.isCoverDense (FiniteAffine.overTopology τ S U) ((topology τ S).over U)
    (FiniteAffine.overInclusion τ S U)
  letI : (FiniteAffine.overTopology τ S U).WEqualsLocallyBijective AddCommGrpCat.{u} := by
    infer_instance
  exact .transport ((topology τ S).over U) (FiniteAffine.overTopology τ S U)
    (FiniteAffine.overInclusion τ S U) (Functor.IsDenseSubsite.coverPreserving _ _ _)

instance instWEqualsLocallyBijectiveOver
    (τ : StandardTopology) (S : Scheme.{u}) :
    ∀ U : site τ S,
      ((topology τ S).over U).WEqualsLocallyBijective AddCommGrpCat.{u} := by
  cases τ with
  | zariski =>
    intro U
    exact SmallStandardTopology.instWEqualsLocallyBijectiveOver .zariski S U
  | etale =>
    intro U
    exact Scheme.Etale.Small.over_wEqualsLocallyBijective S U
  | smooth =>
    intro U
    exact nonCanonicalWEqualsLocallyBijectiveOver .smooth (by simp) S U
  | syntomic =>
    intro U
    exact nonCanonicalWEqualsLocallyBijectiveOver .syntomic (by simp) S U
  | fppf =>
    intro U
    exact nonCanonicalWEqualsLocallyBijectiveOver .fppf (by simp) S U

/-- Abelian-group-valued weak sheafification exists on twice-iterated slices
of every small standard site. -/
theorem nonCanonicalHasWeakSheafifyOverOver (τ : StandardTopology)
    (hτ : τ = .smooth ∨ τ = .syntomic ∨ τ = .fppf) (S : Scheme.{u})
    (U : site τ S) (V : Over U) :
    HasWeakSheafify (((topology τ S).over U).over V) AddCommGrpCat.{u} :=
  (FiniteAffine.overOverSheafificationAdjunction τ S U V).isRightAdjoint

instance instHasWeakSheafifyOverOver
    (τ : StandardTopology) (S : Scheme.{u}) :
    ∀ U : site τ S, ∀ V : Over U,
      HasWeakSheafify (((topology τ S).over U).over V) AddCommGrpCat.{u} := by
  cases τ with
  | zariski =>
    intro U V
    exact SmallStandardTopology.instHasWeakSheafifyOverOver .zariski S U V
  | etale =>
    intro U V
    exact SmallStandardTopology.etaleOverOverHasWeakSheafify S U V
  | smooth =>
    intro U V
    exact nonCanonicalHasWeakSheafifyOverOver .smooth (by simp) S U V
  | syntomic =>
    intro U V
    exact nonCanonicalHasWeakSheafifyOverOver .syntomic (by simp) S U V
  | fppf =>
    intro U V
    exact nonCanonicalHasWeakSheafifyOverOver .fppf (by simp) S U V

/-- On twice-iterated slices of every small standard site, sheafification
equivalences are exactly the locally bijective morphisms. -/
theorem nonCanonicalWEqualsLocallyBijectiveOverOver (τ : StandardTopology)
    (hτ : τ = .smooth ∨ τ = .syntomic ∨ τ = .fppf) (S : Scheme.{u})
    (U : site τ S) (V : Over U) :
    (((topology τ S).over U).over V).WEqualsLocallyBijective AddCommGrpCat.{u} := by
  letI := FiniteAffine.overOverInclusion_isDenseSubsite τ S U V
  letI := Functor.IsDenseSubsite.isCoverDense (FiniteAffine.overOverTopology τ S U V) (((topology τ S).over U).over V)
    (FiniteAffine.overOverInclusion τ S U V)
  letI : (FiniteAffine.overOverTopology τ S U V).WEqualsLocallyBijective AddCommGrpCat.{u} := by
    infer_instance
  exact .transport (((topology τ S).over U).over V) (FiniteAffine.overOverTopology τ S U V)
    (FiniteAffine.overOverInclusion τ S U V) (Functor.IsDenseSubsite.coverPreserving _ _ _)

instance instWEqualsLocallyBijectiveOverOver
    (τ : StandardTopology) (S : Scheme.{u}) :
    ∀ U : site τ S, ∀ V : Over U,
      (((topology τ S).over U).over V).WEqualsLocallyBijective
        AddCommGrpCat.{u} := by
  cases τ with
  | zariski =>
    intro U V
    exact SmallStandardTopology.instWEqualsLocallyBijectiveOverOver .zariski S U V
  | etale =>
    intro U V
    exact SmallStandardTopology.etaleOverOverWEqualsLocallyBijective S U V
  | smooth =>
    intro U V
    exact nonCanonicalWEqualsLocallyBijectiveOverOver .smooth (by simp) S U V
  | syntomic =>
    intro U V
    exact nonCanonicalWEqualsLocallyBijectiveOverOver .syntomic (by simp) S U V
  | fppf =>
    intro U V
    exact nonCanonicalWEqualsLocallyBijectiveOverOver .fppf (by simp) S U V

/-- Weak sheafification at the lifted coefficient universe exists on every
small standard site. -/
instance instCommHasWeakSheafify (τ : StandardTopology) (S : Scheme.{u}) :
    HasWeakSheafify (topology τ S) AddCommGrpCat.{u + 1} := by
  infer_instance

/-- At the lifted coefficient universe, sheafification equivalences on every
small standard site are exactly the locally bijective morphisms. -/
instance instCommWEqualsLocallyBijective
    (τ : StandardTopology) (S : Scheme.{u}) :
    (topology τ S).WEqualsLocallyBijective AddCommGrpCat.{u + 1} := by
  infer_instance

end AlgebraicGeometry.StandardTopology.Small
