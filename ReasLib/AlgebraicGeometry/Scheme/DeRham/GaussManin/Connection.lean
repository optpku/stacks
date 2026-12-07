module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.GaussManin.DifferentialGraded
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.GaussManin.SpectralSequence
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module
public import ReasLib.CategoryTheory.Homology.SpectralSequence.PageOneRow

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open CategoryTheory.DerivedCategory
open SheafOfModules.RingedSite RingedSite.Hom
open AlgebraicGeometry.Scheme.Modules.Kunneth

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

-- Local instance justification (defeq pin): the exact-tensor homology comparison must use the same ringed-site derived-category owner as `relativePageOneTerm`.
attribute [local instance] RingedSite.Hom.moduleCat_hasDerivedCategory

section

variable {X Y S : Scheme.{u}}
variable {f : X ⟶ Y} {a : X ⟶ S} {b : Y ⟶ S} {sq : CommSq f a b (𝟙 S)}
variable [QuasiCompact f] [QuasiSeparated f] [Smooth f]
variable [hPush : Functor.HasRightDerivedFunctor
  (modulePushforwardToDerived.{u, u, u, u, u, u} (DerivedPushforward.pushforwardHom f))
  (ModuleQis.{u, u, u, u} (coefficientSite f))]
variable [hRestr : Functor.HasRightDerivedFunctor
  (modulePushforwardToDerived.{u, u, u, u, u, u} (scalarRestrictionHom b))
  (ModuleQis.{u, u, u, u} (coefficientSite (𝟙 Y)))]
variable [hRelative : Functor.HasRightDerivedFunctor
  (modulePushforwardToDerived.{u, u, u, u, u, u} (relativePushforwardHom sq))
  (ModuleQis.{u, u, u, u} (coefficientSite a))]
variable [hTensor : @DerivedTensor.Bifunctor.Has
  (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y))) _ _
  (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
    (coefficientSite (𝟙 Y))) _ _ _ _ _ _ _]

/-- The page-one cup-wedge chain action supplied by the multiplicative enhancement. -/
noncomputable def gaussManinRowAction
    (D : RelativeSpectralSequence f a b sq) (q : ℤ) :
    HomologicalComplex.tensorObj (D.spectralSequence.pageOneRow q)
        (deRhamDGA b).toComplex ⟶ D.spectralSequence.pageOneRow q :=
  (RelativeSpectralSequence.canonicalCupWedge D).relativeCupProductMap q

/-- The homogeneous component of the page-one cup-wedge action. -/
noncomputable abbrev gaussManinRowActionComponent
    (D : RelativeSpectralSequence f a b sq) (q n m : ℤ) :=
  HomologicalComplex.Monoidal.tensorHomComponent (gaussManinRowAction D q) n m

/-- The compatible page-one enhancement transports the fixed cell-model source action. -/
theorem gaussManinRowAction_induced
    (D : RelativeSpectralSequence f a b sq) (q : ℤ) (p m : ℕ) :
    (((CohomologicalSpectralSequence.PageOneRow.xIso D.spectralSequence p q ≪≫
          D.pageOneIso p q).hom) ⊗ₘ 𝟙 _) ≫
        (RelativeSpectralSequence.canonicalCupWedge D).relativeCupProductTermAction q p m =
      gaussManinRowActionComponent D q (p : ℤ) (m : ℤ) ≫
        (CohomologicalSpectralSequence.PageOneRow.xIso
            D.spectralSequence (p + m) q ≪≫ D.pageOneIso (p + m) q).hom :=
  RelativeSpectralSequence.cupWedge_spec D q p m

/-- The canonical flat Künneth forward and reverse maps compose to the identity. -/
theorem gaussManinKunnethHom_inv
    (D : RelativeSpectralSequence f a b sq)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r))
    (p : ℕ) (q : ℤ) :
    (RelativeSpectralSequence.canonicalCupWedge D).kunnethHom hFlat p q ≫
      (RelativeSpectralSequence.canonicalCupWedge D).kunnethInv hFlat p q = 𝟙 _ :=
  (CupProduct.FlatHomology.relativeKunnethIso f b hFlat p q).hom_inv_id

/-- The canonical flat Künneth reverse and forward maps compose to the identity. -/
theorem gaussManinKunnethInv_hom
    (D : RelativeSpectralSequence f a b sq)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r))
    (p : ℕ) (q : ℤ) :
    (RelativeSpectralSequence.canonicalCupWedge D).kunnethInv hFlat p q ≫
      (RelativeSpectralSequence.canonicalCupWedge D).kunnethHom hFlat p q = 𝟙 _ :=
  (CupProduct.FlatHomology.relativeKunnethIso f b hFlat p q).inv_hom_id

/-- The canonical flat Künneth isomorphism, independent of the chosen spectral sequence. -/
noncomputable def gaussManinKunnethIso
    (D : RelativeSpectralSequence f a b sq)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r))
    (p : ℕ) (q : ℤ) :
  relativePageOneTerm f b p q ≅ gaussManinTerm f b p q :=
  CupProduct.FlatHomology.relativeKunnethIso f b hFlat p q

/-- The supplied first-page cup–wedge action is associative. -/
theorem gaussManinRowAction_assoc
    (D : RelativeSpectralSequence f a b sq) (q n m k : ℤ) :
    (α_ ((D.spectralSequence.pageOneRow q).X n)
          ((deRhamDGA b).toComplex.X m)
          ((deRhamDGA b).toComplex.X k)).hom ≫
        ((D.spectralSequence.pageOneRow q).X n ◁
          (deRhamDGA b).mul m k) ≫
        gaussManinRowActionComponent D q n (m + k) =
      (gaussManinRowActionComponent D q n m ▷
          (deRhamDGA b).toComplex.X k) ≫
        gaussManinRowActionComponent D q (n + m) k ≫
        eqToHom (congrArg (D.spectralSequence.pageOneRow q).X
          (Int.add_assoc n m k)) :=
  (RelativeSpectralSequence.canonicalCupWedge D).relativeCupProductMap_assoc q n m k

/-- The relative de Rham unit acts identically on the page-one row. -/
theorem gaussManinRowAction_one
    (D : RelativeSpectralSequence f a b sq) (q n : ℤ) :
    (ρ_ ((D.spectralSequence.pageOneRow q).X n)).hom =
      ((D.spectralSequence.pageOneRow q).X n ◁ (deRhamDGA b).one) ≫
        gaussManinRowActionComponent D q n 0 ≫
        eqToHom (congrArg (D.spectralSequence.pageOneRow q).X (add_zero n)) :=
  (RelativeSpectralSequence.canonicalCupWedge D).relativeCupProductMap_one q n

/-- The first differential obeys the graded Leibniz rule for the supplied cup–wedge action. -/
theorem gaussManinRowAction_leibniz
    (D : RelativeSpectralSequence f a b sq) (q n m : ℤ) :
    gaussManinRowActionComponent D q n m ≫
        (D.spectralSequence.pageOneRow q).d (n + m) (n + m + 1) =
      (((D.spectralSequence.pageOneRow q).d n (n + 1)) ▷
          (deRhamDGA b).toComplex.X m) ≫
          gaussManinRowActionComponent D q (n + 1) m ≫
          eqToHom
            (congrArg (D.spectralSequence.pageOneRow q).X
              ((Int.add_assoc n 1 m).trans
                ((congrArg (fun p : ℤ ↦ n + p) (Int.add_comm 1 m)).trans
                  (Int.add_assoc n m 1).symm))) +
        n.negOnePow •
          (((D.spectralSequence.pageOneRow q).X n ◁
              (deRhamDGA b).toComplex.d m (m + 1)) ≫
            gaussManinRowActionComponent D q n (m + 1) ≫
            eqToHom
              (congrArg (D.spectralSequence.pageOneRow q).X
                (Int.add_assoc n m 1).symm)) := sorry

/-- The differential graded module on the selected page-one row. Its carrier and
cup–wedge action are concrete; only the algebraic laws are deferred. -/
noncomputable def gaussManinModule
    (D : RelativeSpectralSequence f a b sq) (q : ℤ) :
    @SheafOfModules.RingedSite.DifferentialGradedModule.{u, u, u}
      _ _ (Opens.grothendieckTopology Y) _ _ _
      (RingedSpace.DeRham.coefficients b.toLRSHom.toShHom)
      (deRhamDGA b) where
  toComplex := D.spectralSequence.pageOneRow q
  smul := gaussManinRowActionComponent D q
  smul_assoc := gaussManinRowAction_assoc D q
  one_smul := gaussManinRowAction_one D q
  d_smul := gaussManinRowAction_leibniz D q

/-- The module action is exactly the compatible page-one chain action. -/
theorem gaussManinModule_smul
    (D : RelativeSpectralSequence f a b sq) (q n m : ℤ) :
    (gaussManinModule D q).smul n m =
      HomologicalComplex.Monoidal.tensorHomComponent
        ((RelativeSpectralSequence.canonicalCupWedge D).relativeCupProductMap q) n m := rfl

/-- The first-page term identified with its underived Gauss–Manin tensor term. -/
noncomputable def gaussManinPageOneComparison
    (D : RelativeSpectralSequence f a b sq)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r))
    (p : ℕ) (q : ℤ) :
    (D.spectralSequence.page 1 zero_le_one).X ((p : ℤ), q) ≅
      gaussManinTerm f b p q :=
  D.pageOneIso p q ≪≫ gaussManinKunnethIso D hFlat p q

/-- The restricted page-one row entry identified with the corresponding tensor term. -/
noncomputable def gaussManinRowEntryIso
    (D : RelativeSpectralSequence f a b sq)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r))
    (q : ℤ) (p : ℕ) :
    (D.spectralSequence.pageOneRow q).X (p : ℤ) ≅ gaussManinTerm f b p q :=
  CohomologicalSpectralSequence.PageOneRow.xIso D.spectralSequence p q ≪≫
    gaussManinPageOneComparison D hFlat p q

/-- The fixed source cup–wedge action transported through the canonical flat
Künneth identification. Its data do not depend on the page-one enhancement. -/
noncomputable def gaussManinTermAction
    (D : RelativeSpectralSequence f a b sq)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r))
    (q : ℤ) (p m : ℕ) :
    gaussManinTerm f b p q ⊗ (extendedDeRhamComplex b).X (m : ℤ) ⟶
      gaussManinTerm f b (p + m) q :=
  ((gaussManinKunnethIso D hFlat p q).inv ▷ _) ≫
    CupProduct.FlatHomology.sourceTermAction f b q p m ≫
    (gaussManinKunnethIso D hFlat (p + m) q).hom

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The fixed source action agrees with transport of the compatible page-one action. -/
theorem gaussManinTermAction_eq_row_transport
    (D : RelativeSpectralSequence f a b sq)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r))
    (q : ℤ) (p m : ℕ) :
    gaussManinTermAction D hFlat q p m =
      ((gaussManinRowEntryIso D hFlat q p).inv ⊗ₘ 𝟙 _) ≫
        gaussManinRowActionComponent D q (p : ℤ) (m : ℤ) ≫
        (gaussManinRowEntryIso D hFlat q (p + m)).hom := by
  let P (n : ℕ) := CohomologicalSpectralSequence.PageOneRow.xIso
    D.spectralSequence n q ≪≫ D.pageOneIso n q
  have h := gaussManinRowAction_induced D q p m
  simp only [RelativeSpectralSequence.CupWedge.relativeCupProductTermAction,
    MonoidalCategory.tensorHom_id, ← Int.natCast_add] at h
  change ((P p).hom ▷ _) ≫
      CupProduct.FlatHomology.sourceTermAction f b q p m =
    gaussManinRowActionComponent D q (p : ℤ) (m : ℤ) ≫ (P (p + m)).hom at h
  have h' := congrArg (fun k ↦ ((P p).inv ▷ _) ≫ k) h
  simp only [← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp] at h'
  unfold gaussManinTermAction
  rw [h']
  dsimp only [P]
  simp only [gaussManinRowEntryIso, gaussManinPageOneComparison,
    Iso.trans_inv, Iso.trans_hom, MonoidalCategory.tensorHom_id,
    MonoidalCategory.comp_whiskerRight, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- In the ordinary tensor presentation the public action is precisely wedge,
preceded by the forward scalar balancing map. -/
theorem gaussManinTermAction_eq_ordinary
    (D : RelativeSpectralSequence f a b sq)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r))
    (q : ℤ) (p m : ℕ) :
    gaussManinTermAction D hFlat q p m =
      CupProduct.FlatHomology.ordinaryTermAction f b q p m :=
  CupProduct.FlatHomology.sourceTermAction_eq_ordinary f b hFlat q p m

/-- The first-page differential transported through the canonical Künneth comparison. -/
noncomputable def gaussManinRowDifferential
    (D : RelativeSpectralSequence f a b sq)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r))
    (q : ℤ) (p : ℕ) :
    gaussManinTerm f b p q ⟶ gaussManinTerm f b (p + 1) q :=
  (gaussManinRowEntryIso D hFlat q p).inv ≫
    (D.spectralSequence.pageOneRow q).d (p : ℤ) (p + 1 : ℤ) ≫
    (gaussManinRowEntryIso D hFlat q (p + 1)).hom

/-- Consecutive transported first-page differentials compose to zero. -/
theorem gaussManinRowDifferential_sq
    (D : RelativeSpectralSequence f a b sq)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r))
    (q : ℤ) (p : ℕ) :
    gaussManinRowDifferential D hFlat q p ≫
      gaussManinRowDifferential D hFlat q (p + 1) = 0 := sorry

/-- The explicit nonnegative complex with terms
`Ω^p_{Y/S} ⊗_{𝒪_Y} H^q_{dR}(X/Y)` and transported first-page differentials. -/
noncomputable def gaussManinRowComplex
    (D : RelativeSpectralSequence f a b sq)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r))
    (q : ℤ) :
    CochainComplex (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite b)) ℕ :=
  CochainComplex.of (fun p ↦ gaussManinTerm f b p q)
    (gaussManinRowDifferential D hFlat q)
    (gaussManinRowDifferential_sq D hFlat q)

/-- The termwise Künneth comparisons commute with the nonnegative row differentials. -/
theorem gaussManinDeRhamComplexIso_comm
    (D : RelativeSpectralSequence f a b sq)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r))
    (q : ℤ) (i j : ℕ) (hij : (up ℕ).Rel i j) :
    (gaussManinRowEntryIso D hFlat q i).hom ≫
        (gaussManinRowComplex D hFlat q).d i j =
      ((gaussManinModule D q).toComplex.restriction embeddingUpNat).d i j ≫
        (gaussManinRowEntryIso D hFlat q j).hom := sorry

/-- The nonnegative de Rham complex of the canonical Gauss–Manin module is the explicit
tensor-term complex with its transported first-page differentials. -/
noncomputable def gaussManinDeRhamComplexIso
    (D : RelativeSpectralSequence f a b sq)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r))
    (q : ℤ) :
    (gaussManinModule D q).toComplex.restriction embeddingUpNat ≅
      gaussManinRowComplex D hFlat q :=
  HomologicalComplex.Hom.isoOfComponents
    (gaussManinRowEntryIso D hFlat q)
    (gaussManinDeRhamComplexIso_comm D hFlat q)

/-- The canonical inclusion
`H^q_{dR}(X/Y) ⟶ Ω⁰_{Y/S} ⊗ H^q_{dR}(X/Y)` after restriction of scalars. -/
noncomputable def gaussManinFormZeroInclusion (q : ℤ) :
    restrictedRelativeDeRhamCohomology f b q ⟶ gaussManinTerm f b 0 q :=
  (modulePushforward (scalarRestrictionHom b)).map
    ((@MonoidalCategoryStruct.leftUnitor
        (RingedSite.ModuleCat.{u, u, u, u} (coefficientSite (𝟙 Y))) _
        (moduleMonoidalCategory
          (RingedSpace.DeRham.coefficients (𝟙 Y.toRingedSpace))).toMonoidalCategoryStruct
        (relativeDeRhamCohomology f q)).inv ≫
      (relativeFormZeroUnit b ▷ relativeDeRhamCohomology f q))

/-- The degree-zero transported first-page differential, precomposed with the unit inclusion. -/
noncomputable def gaussManinConnectionMap
    (D : RelativeSpectralSequence f a b sq)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r))
    (q : ℤ) :
    restrictedRelativeDeRhamCohomology f b q ⟶ gaussManinTerm f b 1 q :=
  gaussManinFormZeroInclusion q ≫ gaussManinRowDifferential D hFlat q 0

/-- Insert degree-zero cohomology before a term action and perform the fixed
`0 + m = m` transport. This function keeps the composition shared by the
connection action and its ordinary comparison. -/
noncomputable def gaussManinConnectionActionFromTerm
    (q : ℤ) (m : ℕ)
    (action : gaussManinTerm f b 0 q ⊗ (extendedDeRhamComplex b).X (m : ℤ) ⟶
      gaussManinTerm f b (0 + m) q) :
    restrictedRelativeDeRhamCohomology f b q ⊗ (extendedDeRhamComplex b).X (m : ℤ) ⟶
      gaussManinTerm f b m q :=
  (gaussManinFormZeroInclusion q ▷ (extendedDeRhamComplex b).X (m : ℤ)) ≫ action ≫
    eqToHom (congrArg (fun p ↦ gaussManinTerm f b p q) (Nat.zero_add m))

/-- The canonical action of a relative `m`-form on relative de Rham cohomology, with the
cohomology sheaf inserted as the degree-zero Gauss–Manin term. -/
noncomputable def gaussManinConnectionAction
    (D : RelativeSpectralSequence f a b sq)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r))
    (q : ℤ) (m : ℕ) :
    restrictedRelativeDeRhamCohomology f b q ⊗
        (extendedDeRhamComplex b).X (m : ℤ) ⟶
      gaussManinTerm f b m q :=
  gaussManinConnectionActionFromTerm q m (gaussManinTermAction D hFlat q 0 m)

set_option backward.isDefEq.respectTransparency false in
/-- Degree-zero insertion followed by the ordinary fixed wedge action. -/
theorem gaussManinConnectionAction_eq_ordinary
    (D : RelativeSpectralSequence f a b sq)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r))
    (q : ℤ) (m : ℕ) :
    gaussManinConnectionAction D hFlat q m =
      gaussManinConnectionActionFromTerm q m
        (CupProduct.FlatHomology.ordinaryTermAction f b q 0 m) :=
  congrArg (gaussManinConnectionActionFromTerm (f := f) (b := b) q m)
    (gaussManinTermAction_eq_ordinary D hFlat q 0 m)

/-- Ordinary extension of the connection to forms, after the actual balanced map.
The sign is the form degree `p`; flatness is required only on right-hand cohomology. -/
theorem gaussManinRowDifferential_ordinary_formula
    (D : RelativeSpectralSequence f a b sq)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r))
    (q : ℤ) (p : ℕ) :
    CupProduct.FlatHomology.ordinaryBalance f b q p ≫
        gaussManinRowDifferential D hFlat q p =
      ((deRhamDGA b).toComplex.d (p : ℤ) (p + 1 : ℤ) ▷
          restrictedRelativeDeRhamCohomology f b q) ≫
          CupProduct.FlatHomology.ordinaryBalance f b q (p + 1) +
        ((-1 : ℤ) ^ p) •
          (((deRhamDGA b).toComplex.X (p : ℤ) ◁
              gaussManinConnectionMap D hFlat q) ≫
            CupProduct.FlatHomology.ordinaryLeftFormAction f b q p 1) := by
  sorry

/-- The Gauss–Manin connection is the degree-zero page-one differential. -/
theorem gaussManinConnectionMap_eq_pageOneDifferential
    (D : RelativeSpectralSequence f a b sq)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r))
    (q : ℤ) :
    gaussManinConnectionMap D hFlat q = gaussManinFormZeroInclusion q ≫
      (gaussManinRowEntryIso D hFlat q 0).inv ≫
      (D.spectralSequence.pageOneRow q).d 0 1 ≫
      (gaussManinRowEntryIso D hFlat q 1).hom := rfl

/-- Integrability of the Gauss–Manin connection: its first two transported differentials
compose to zero. -/
theorem gaussManinConnectionMap_integrable
    (D : RelativeSpectralSequence f a b sq)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r))
    (q : ℤ) :
    gaussManinConnectionMap D hFlat q ≫
      gaussManinRowDifferential D hFlat q 1 = 0 := by
  unfold gaussManinConnectionMap
  rw [Category.assoc, gaussManinRowDifferential_sq D hFlat q 0, Limits.comp_zero]

/-- The Gauss–Manin connection satisfies the ordinary Leibniz identity for the canonical
right action of degree-zero relative forms. -/
theorem gaussManinConnectionMap_leibniz
    (D : RelativeSpectralSequence f a b sq)
    (hFlat : ∀ r : ℤ, MonoidalCategory.IsFlat (relativeDeRhamCohomology f r))
    (q : ℤ) :
    gaussManinConnectionAction D hFlat q 0 ≫
        gaussManinRowDifferential D hFlat q 0 =
      (gaussManinConnectionMap D hFlat q ▷
          (deRhamDGA b).toComplex.X 0) ≫
          gaussManinTermAction D hFlat q 1 0 +
        (restrictedRelativeDeRhamCohomology f b q ◁
            (deRhamDGA b).toComplex.d 0 1) ≫
          gaussManinConnectionAction D hFlat q 1 := sorry

end

end AlgebraicGeometry.Scheme.DeRham
