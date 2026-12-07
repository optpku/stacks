module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.RelativeSpectralSequence
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.CupProduct.FlatHomology
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.GaussManin.DifferentialGraded
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Flat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.DegreeZero
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import ReasLib.CategoryTheory.Homology.SpectralSequence.PageOneRow

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.DerivedCategory
open AlgebraicGeometry.Scheme.Modules.Kunneth
open FilteredComplex.Cohomology.Convergence
open SheafOfModules.RingedSite RingedSite.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

/-- The canonical degree-zero relative form determined by the unit section. -/
noncomputable def relativeFormZeroUnit {Y S : Scheme.{u}} (b : Y ⟶ S) :
    𝟙_ (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y))) ⟶
      relativeFormModule b 0 :=
  (tensorUnitToUnitModule.{u, u, u} :
      𝟙_ (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y))) ⟶ _) ≫
    (relativeFormModule b 0).unitHomEquiv.symm (gaussManinDeRhamOneSection b)

-- Local instance justification (defeq pin): the exact-tensor homology comparison must use the same ringed-site derived-category owner as `relativePageOneTerm`.
attribute [local instance] RingedSite.Hom.moduleCat_hasDerivedCategory

section

variable {X Y S : Scheme.{u}} {f : X ⟶ Y} {b : Y ⟶ S}
variable [hPush : Functor.HasRightDerivedFunctor
  (modulePushforwardToDerived.{u, u, u, u, u, u} (DerivedPushforward.pushforwardHom f))
  (ModuleQis.{u, u, u, u} (coefficientSite f))]

/-- Exact tensoring on the right by the flat relative de Rham cohomology sheaf in degree `q`. -/
noncomputable def gaussManinExactTensor
    (q : ℤ)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r)) :
    (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y))) ⥤ₑ
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y))) :=
  @MonoidalCategory.IsFlat.exactTensorRight _ _ _
    (relativeDeRhamCohomology f q) (hFlat q)

/-- The derived functor induced by exact tensoring with the flat degree-`q` cohomology sheaf. -/
noncomputable def gaussManinExactTensorDerived
    (q : ℤ)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r)) :
    @DerivedCategory _ _ _
        (RingedSite.Hom.moduleCat_hasDerivedCategory (coefficientSite (𝟙 Y))) ⥤
      @DerivedCategory _ _ _
        (RingedSite.Hom.moduleCat_hasDerivedCategory (coefficientSite (𝟙 Y))) :=
  @Functor.mapDerivedCategory _ _ _
    (RingedSite.Hom.moduleCat_hasDerivedCategory (coefficientSite (𝟙 Y)))
    _ _ _ (RingedSite.Hom.moduleCat_hasDerivedCategory (coefficientSite (𝟙 Y)))
    (gaussManinExactTensor q hFlat).obj _ _ _

/-- The homology term obtained by exact tensoring with the flat degree-`q` relative de Rham
cohomology sheaf and then restricting scalars to `b⁻¹𝒪_S`. -/
noncomputable abbrev gaussManinExactTensorHomologyTerm
    (q : ℤ)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r))
    (p : ℕ) :
    RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b) :=
  (modulePushforward (scalarRestrictionHom b)).obj
    ((@DerivedCategory.homologyFunctor _ _ _
      (RingedSite.Hom.moduleCat_hasDerivedCategory (coefficientSite (𝟙 Y))) 0).obj
        ((gaussManinExactTensorDerived q hFlat).obj (formDerived b p)))

/-- The canonical exact-tensor/homology comparison, restricted from `𝒪_Y`-modules to
`b⁻¹𝒪_S`-modules. -/
noncomputable def gaussManinExactTensorHomologyIso
    (q : ℤ)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r))
    (p : ℕ) :
    gaussManinExactTensorHomologyTerm q hFlat p ≅ gaussManinTerm f b p q :=
  (modulePushforward (scalarRestrictionHom b)).mapIso
    ((@Functor.MapDerivedCategory.homologyIso _ _ _
        (RingedSite.Hom.moduleCat_hasDerivedCategory (coefficientSite (𝟙 Y)))
        _ _ _ (RingedSite.Hom.moduleCat_hasDerivedCategory (coefficientSite (𝟙 Y)))
        (gaussManinExactTensor q hFlat).obj _ _ _ (formDerived b p) 0) ≪≫
      (gaussManinExactTensor q hFlat).obj.mapIso
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app
          (relativeFormModule b p)))

end

namespace RelativeSpectralSequence

/-- A page-one chain enhancement. The source action and flat comparisons are fixed
methods, and compatibility with this enhancement is recorded by `cupWedge_induced`. -/
structure CupWedge {X Y S : Scheme.{u}} (f : X ⟶ Y) (b : Y ⟶ S)
    [hPush : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (DerivedPushforward.pushforwardHom f))
      (ModuleQis.{u, u, u, u} (coefficientSite f))]
    [hRestr : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (scalarRestrictionHom b))
      (ModuleQis.{u, u, u, u} (coefficientSite (𝟙 Y)))]
    [hTensor : @DerivedTensor.Bifunctor.Has
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y))) _ _
      (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
        (coefficientSite (𝟙 Y))) _ _ _ _ _ _ _]
    (E : CohomologicalSpectralSequence
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b)) 0) where
  /-- The page-one chain action induced by the relative cup product and wedge product. -/
  relativeCupProductMap : ∀ q : ℤ,
    HomologicalComplex.tensorObj (E.pageOneRow q)
      (gaussManinDeRhamDGA b).toComplex ⟶ E.pageOneRow q
  /-- The page-one action is associative with the relative wedge product. -/
  relativeCupProductMap_assoc : ∀ (q n m k : ℤ),
    (α_ ((E.pageOneRow q).X n) ((gaussManinDeRhamDGA b).toComplex.X m)
          ((gaussManinDeRhamDGA b).toComplex.X k)).hom ≫
        ((E.pageOneRow q).X n ◁ (gaussManinDeRhamDGA b).mul m k) ≫
        HomologicalComplex.Monoidal.tensorHomComponent
          (relativeCupProductMap q) n (m + k) =
      (HomologicalComplex.Monoidal.tensorHomComponent
          (relativeCupProductMap q) n m ▷
            (gaussManinDeRhamDGA b).toComplex.X k) ≫
        HomologicalComplex.Monoidal.tensorHomComponent
          (relativeCupProductMap q) (n + m) k ≫
        eqToHom (congrArg (E.pageOneRow q).X (Int.add_assoc n m k))
  /-- The relative de Rham unit acts identically on the page-one row. -/
  relativeCupProductMap_one : ∀ (q n : ℤ),
    (ρ_ ((E.pageOneRow q).X n)).hom =
      ((E.pageOneRow q).X n ◁ (gaussManinDeRhamDGA b).one) ≫
        HomologicalComplex.Monoidal.tensorHomComponent
          (relativeCupProductMap q) n 0 ≫
        eqToHom (congrArg (E.pageOneRow q).X (add_zero n))

namespace CupWedge

/-- The flat comparison is owned by the canonical flat-homology construction. -/
noncomputable def flatDerivedTensorComparison {X Y S : Scheme.{u}} {f : X ⟶ Y} {b : Y ⟶ S}
    [hPush : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (DerivedPushforward.pushforwardHom f))
      (ModuleQis.{u, u, u, u} (coefficientSite f))]
    [hRestr : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (scalarRestrictionHom b))
      (ModuleQis.{u, u, u, u} (coefficientSite (𝟙 Y)))]
    [hTensor : @DerivedTensor.Bifunctor.Has
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y))) _ _
      (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
        (coefficientSite (𝟙 Y))) _ _ _ _ _ _ _]
    {E : CohomologicalSpectralSequence
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b)) 0}
    (C : CupWedge f b E)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r))
    (p : ℕ) (q : ℤ) :
    relativePageOneTerm f b p q ⟶ gaussManinExactTensorHomologyTerm q hFlat p :=
  (CupProduct.FlatHomology.relativeComparisonIso f b hFlat p q).hom

/-- The inverse of that same specified comparison. -/
noncomputable def flatDerivedTensorComparisonInv {X Y S : Scheme.{u}} {f : X ⟶ Y} {b : Y ⟶ S}
    [hPush : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (DerivedPushforward.pushforwardHom f))
      (ModuleQis.{u, u, u, u} (coefficientSite f))]
    [hRestr : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (scalarRestrictionHom b))
      (ModuleQis.{u, u, u, u} (coefficientSite (𝟙 Y)))]
    [hTensor : @DerivedTensor.Bifunctor.Has
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y))) _ _
      (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
        (coefficientSite (𝟙 Y))) _ _ _ _ _ _ _]
    {E : CohomologicalSpectralSequence
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b)) 0}
    (C : CupWedge f b E)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r))
    (p : ℕ) (q : ℤ) :
    gaussManinExactTensorHomologyTerm q hFlat p ⟶ relativePageOneTerm f b p q :=
  (CupProduct.FlatHomology.relativeComparisonIso f b hFlat p q).inv

/-- The canonical comparison and its specified inverse cancel. -/
theorem flatDerivedTensorComparison_hom_inv {X Y S : Scheme.{u}} {f : X ⟶ Y} {b : Y ⟶ S}
    [hPush : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (DerivedPushforward.pushforwardHom f))
      (ModuleQis.{u, u, u, u} (coefficientSite f))]
    [hRestr : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (scalarRestrictionHom b))
      (ModuleQis.{u, u, u, u} (coefficientSite (𝟙 Y)))]
    [hTensor : @DerivedTensor.Bifunctor.Has
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y))) _ _
      (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
        (coefficientSite (𝟙 Y))) _ _ _ _ _ _ _]
    {E : CohomologicalSpectralSequence
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b)) 0}
    (C : CupWedge f b E)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r))
    (p : ℕ) (q : ℤ) :
    C.flatDerivedTensorComparison hFlat p q ≫ C.flatDerivedTensorComparisonInv hFlat p q = 𝟙 _ :=
  (CupProduct.FlatHomology.relativeComparisonIso f b hFlat p q).hom_inv_id

/-- The canonical inverse and comparison cancel in the other order. -/
theorem flatDerivedTensorComparison_inv_hom {X Y S : Scheme.{u}} {f : X ⟶ Y} {b : Y ⟶ S}
    [hPush : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (DerivedPushforward.pushforwardHom f))
      (ModuleQis.{u, u, u, u} (coefficientSite f))]
    [hRestr : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (scalarRestrictionHom b))
      (ModuleQis.{u, u, u, u} (coefficientSite (𝟙 Y)))]
    [hTensor : @DerivedTensor.Bifunctor.Has
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y))) _ _
      (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
        (coefficientSite (𝟙 Y))) _ _ _ _ _ _ _]
    {E : CohomologicalSpectralSequence
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b)) 0}
    (C : CupWedge f b E)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r))
    (p : ℕ) (q : ℤ) :
    C.flatDerivedTensorComparisonInv hFlat p q ≫ C.flatDerivedTensorComparison hFlat p q = 𝟙 _ :=
  (CupProduct.FlatHomology.relativeComparisonIso f b hFlat p q).inv_hom_id

/-- The source action is a method returning the fixed lower-level construction. -/
noncomputable def relativeCupProductTermAction {X Y S : Scheme.{u}} {f : X ⟶ Y} {b : Y ⟶ S}
    [hPush : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (DerivedPushforward.pushforwardHom f))
      (ModuleQis.{u, u, u, u} (coefficientSite f))]
    [hRestr : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (scalarRestrictionHom b))
      (ModuleQis.{u, u, u, u} (coefficientSite (𝟙 Y)))]
    [hTensor : @DerivedTensor.Bifunctor.Has
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y))) _ _
      (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
        (coefficientSite (𝟙 Y))) _ _ _ _ _ _ _]
    {E : CohomologicalSpectralSequence
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b)) 0}
    (C : CupWedge f b E)
    (q : ℤ) (p m : ℕ) :
    relativePageOneTerm f b p q ⊗ (gaussManinDeRhamDGA b).toComplex.X (m : ℤ) ⟶
      relativePageOneTerm f b (p + m) q :=
  CupProduct.FlatHomology.sourceTermAction f b q p m

/-- The Künneth forward map is the flat derived-tensor comparison followed by exact tensor
commuting with homology. -/
noncomputable def kunnethHom {X Y S : Scheme.{u}} {f : X ⟶ Y} {b : Y ⟶ S}
    [hPush : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (DerivedPushforward.pushforwardHom f))
      (ModuleQis.{u, u, u, u} (coefficientSite f))]
    [hRestr : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (scalarRestrictionHom b))
      (ModuleQis.{u, u, u, u} (coefficientSite (𝟙 Y)))]
    [hTensor : @DerivedTensor.Bifunctor.Has
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y))) _ _
      (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
        (coefficientSite (𝟙 Y))) _ _ _ _ _ _ _]
    {E : CohomologicalSpectralSequence
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b)) 0}
    (C : CupWedge f b E)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r))
    (p : ℕ) (q : ℤ) :
    relativePageOneTerm f b p q ⟶ gaussManinTerm f b p q :=
  (CupProduct.FlatHomology.relativeKunnethIso f b hFlat p q).hom

/-- The Künneth inverse map reverses the exact-tensor/homology and flat derived-tensor
comparisons. -/
noncomputable def kunnethInv {X Y S : Scheme.{u}} {f : X ⟶ Y} {b : Y ⟶ S}
    [hPush : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (DerivedPushforward.pushforwardHom f))
      (ModuleQis.{u, u, u, u} (coefficientSite f))]
    [hRestr : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (scalarRestrictionHom b))
      (ModuleQis.{u, u, u, u} (coefficientSite (𝟙 Y)))]
    [hTensor : @DerivedTensor.Bifunctor.Has
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y))) _ _
      (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
        (coefficientSite (𝟙 Y))) _ _ _ _ _ _ _]
    {E : CohomologicalSpectralSequence
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b)) 0}
    (C : CupWedge f b E)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r))
    (p : ℕ) (q : ℤ) :
    gaussManinTerm f b p q ⟶ relativePageOneTerm f b p q :=
  (CupProduct.FlatHomology.relativeKunnethIso f b hFlat p q).inv

end CupWedge
end RelativeSpectralSequence

/-- A relative de Rham spectral sequence together with concrete Künneth comparisons and a
cup–wedge enhancement. -/
structure RelativeSpectralSequence {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (a : X ⟶ S) (b : Y ⟶ S) (sq : CommSq f a b (𝟙 S))
    [QuasiCompact f] [QuasiSeparated f] [Smooth f]
    [hPush : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (DerivedPushforward.pushforwardHom f))
      (ModuleQis.{u, u, u, u} (coefficientSite f))]
    [hRestr : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (scalarRestrictionHom b))
      (ModuleQis.{u, u, u, u} (coefficientSite (𝟙 Y)))]
    [hRelative : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (relativePushforwardHom sq))
      (ModuleQis.{u, u, u, u} (coefficientSite a))]
    [hTensor : @DerivedTensor.Bifunctor.Has
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y))) _ _
      (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
        (coefficientSite (𝟙 Y))) _ _ _ _ _ _ _] where
  /-- The filtered complex whose spectral sequence is used. -/
  filtration : FilteredComplex (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b))
  /-- The spectral sequence associated with `filtration`. -/
  spectralSequence : CohomologicalSpectralSequence
    (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b)) 0
  /-- The explicit derived-tensor comparisons and cup–wedge maps on the first page. -/
  cupWedge : RelativeSpectralSequence.CupWedge f b spectralSequence
  /-- The chosen spectral sequence is associated with the filtered complex. -/
  associated : filtration.IsAssociated spectralSequence
  /-- The first page is identified with the derived relative tensor expression. -/
  pageOneIso : ∀ (p : ℕ) (q : ℤ),
    (spectralSequence.page 1 zero_le_one).X ((p : ℤ), q) ≅
      relativePageOneTerm f b p q
  /-- The page-one action agrees with the source-level relative cup–wedge action under the
  displayed page-one identifications. -/
  cupWedge_induced : ∀ (q : ℤ) (p m : ℕ),
    (((CohomologicalSpectralSequence.PageOneRow.xIso spectralSequence p q ≪≫
          pageOneIso p q).hom) ⊗ₘ 𝟙 _) ≫
        cupWedge.relativeCupProductTermAction q p m =
      HomologicalComplex.Monoidal.tensorHomComponent
          (cupWedge.relativeCupProductMap q) (p : ℤ) (m : ℤ) ≫
        (CohomologicalSpectralSequence.PageOneRow.xIso spectralSequence (p + m) q ≪≫
          pageOneIso (p + m) q).hom
  /-- The filtered-complex homology has the relative de Rham abutment. -/
  abutmentIso : ∀ n : ℤ,
    filtration.underlying.homology n ≅ relativeAbutment sq n
  /-- The spectral sequence is bounded. -/
  isBounded : spectralSequence.IsBounded
  /-- The spectral sequence converges to the filtered-complex homology. -/
  converges : Converges filtration spectralSequence

namespace RelativeSpectralSequence

/-- Bundle a relative de Rham spectral-sequence witness with an explicit `CupWedge` enhancement. -/
def ofLemmaWitness {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (a : X ⟶ S) (b : Y ⟶ S) (sq : CommSq f a b (𝟙 S))
    [QuasiCompact f] [QuasiSeparated f] [Smooth f]
    [hPush : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (DerivedPushforward.pushforwardHom f))
      (ModuleQis.{u, u, u, u} (coefficientSite f))]
    [hRestr : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (scalarRestrictionHom b))
      (ModuleQis.{u, u, u, u} (coefficientSite (𝟙 Y)))]
    [hRelative : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (relativePushforwardHom sq))
      (ModuleQis.{u, u, u, u} (coefficientSite a))]
    [hTensor : @DerivedTensor.Bifunctor.Has
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y))) _ _
      (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
        (coefficientSite (𝟙 Y))) _ _ _ _ _ _ _]
    (K : FilteredComplex (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b)))
    (E : CohomologicalSpectralSequence
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b)) 0)
    (cupWedge : CupWedge f b E)
    (associated : K.IsAssociated E)
    (pageOneIso : ∀ (p : ℕ) (q : ℤ),
      (E.page 1 zero_le_one).X ((p : ℤ), q) ≅ relativePageOneTerm f b p q)
    (cupWedge_induced : ∀ (q : ℤ) (p m : ℕ),
      (((CohomologicalSpectralSequence.PageOneRow.xIso E p q ≪≫
            pageOneIso p q).hom) ⊗ₘ 𝟙 _) ≫
          cupWedge.relativeCupProductTermAction q p m =
        HomologicalComplex.Monoidal.tensorHomComponent
            (cupWedge.relativeCupProductMap q) (p : ℤ) (m : ℤ) ≫
          (CohomologicalSpectralSequence.PageOneRow.xIso E (p + m) q ≪≫
            pageOneIso (p + m) q).hom)
    (abutmentIso : ∀ n : ℤ, K.underlying.homology n ≅ relativeAbutment sq n)
    (isBounded : E.IsBounded) (converges : Converges K E) :
    RelativeSpectralSequence f a b sq where
  filtration := K
  spectralSequence := E
  cupWedge := cupWedge
  associated := associated
  pageOneIso := pageOneIso
  cupWedge_induced := cupWedge_induced
  abutmentIso := abutmentIso
  isBounded := isBounded
  converges := converges

/-- Retain the compatible page-one enhancement. Its source action and tensor
comparisons are fixed methods from `CupProduct.FlatHomology`. -/
noncomputable def canonicalCupWedge {X Y S : Scheme.{u}}
    {f : X ⟶ Y} {a : X ⟶ S} {b : Y ⟶ S} {sq : CommSq f a b (𝟙 S)}
    [QuasiCompact f] [QuasiSeparated f] [Smooth f]
    [hPush : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (DerivedPushforward.pushforwardHom f))
      (ModuleQis.{u, u, u, u} (coefficientSite f))]
    [hRestr : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (scalarRestrictionHom b))
      (ModuleQis.{u, u, u, u} (coefficientSite (𝟙 Y)))]
    [hRelative : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (relativePushforwardHom sq))
      (ModuleQis.{u, u, u, u} (coefficientSite a))]
    [hTensor : @DerivedTensor.Bifunctor.Has
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y))) _ _
      (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
        (coefficientSite (𝟙 Y))) _ _ _ _ _ _ _]
    (D : RelativeSpectralSequence f a b sq) :
    CupWedge f b D.spectralSequence where
  relativeCupProductMap := D.cupWedge.relativeCupProductMap
  relativeCupProductMap_assoc := D.cupWedge.relativeCupProductMap_assoc
  relativeCupProductMap_one := D.cupWedge.relativeCupProductMap_one

/-- The stored cup-wedge action agrees with its derived-tensor presentation under the
page-one comparison isomorphisms. -/
theorem cupWedge_spec {X Y S : Scheme.{u}}
    {f : X ⟶ Y} {a : X ⟶ S} {b : Y ⟶ S} {sq : CommSq f a b (𝟙 S)}
    [QuasiCompact f] [QuasiSeparated f] [Smooth f]
    [hPush : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (DerivedPushforward.pushforwardHom f))
      (ModuleQis.{u, u, u, u} (coefficientSite f))]
    [hRestr : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (scalarRestrictionHom b))
      (ModuleQis.{u, u, u, u} (coefficientSite (𝟙 Y)))]
    [hRelative : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (relativePushforwardHom sq))
      (ModuleQis.{u, u, u, u} (coefficientSite a))]
    [hTensor : @DerivedTensor.Bifunctor.Has
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y))) _ _
      (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
        (coefficientSite (𝟙 Y))) _ _ _ _ _ _ _]
    (D : RelativeSpectralSequence f a b sq) (q : ℤ) (p m : ℕ) :
    (((CohomologicalSpectralSequence.PageOneRow.xIso D.spectralSequence p q ≪≫
          D.pageOneIso p q).hom) ⊗ₘ 𝟙 _) ≫
        (canonicalCupWedge D).relativeCupProductTermAction q p m =
      HomologicalComplex.Monoidal.tensorHomComponent
          ((canonicalCupWedge D).relativeCupProductMap q) (p : ℤ) (m : ℤ) ≫
        (CohomologicalSpectralSequence.PageOneRow.xIso
          D.spectralSequence (p + m) q ≪≫ D.pageOneIso (p + m) q).hom :=
  D.cupWedge_induced q p m

end RelativeSpectralSequence

/-- A smooth relative de Rham setup with flat cohomology sheaves admits a bounded
spectral sequence equipped with the Kunneth comparisons and cup-wedge action. -/
theorem existsGaussManinSpectralSequence {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (a : X ⟶ S) (b : Y ⟶ S) (sq : CommSq f a b (𝟙 S))
    [QuasiCompact f] [QuasiSeparated f] [Smooth f]
    [hPush : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (DerivedPushforward.pushforwardHom f))
      (ModuleQis.{u, u, u, u} (coefficientSite f))]
    [hRestr : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (scalarRestrictionHom b))
      (ModuleQis.{u, u, u, u} (coefficientSite (𝟙 Y)))]
    [hRelative : Functor.HasRightDerivedFunctor
      (modulePushforwardToDerived.{u, u, u, u, u, u} (relativePushforwardHom sq))
      (ModuleQis.{u, u, u, u} (coefficientSite a))]
    [hTensor : @DerivedTensor.Bifunctor.Has
      (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y))) _ _
      (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
        (coefficientSite (𝟙 Y))) _ _ _ _ _ _ _]
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r)) :
    Nonempty (RelativeSpectralSequence f a b sq) := sorry


end AlgebraicGeometry.Scheme.DeRham
