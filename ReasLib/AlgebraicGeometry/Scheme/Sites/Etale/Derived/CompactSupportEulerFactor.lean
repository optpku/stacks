module

public import ReasLib.LinearAlgebra.Determinant.EulerFactor
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.CompactSupportTrace
public import ReasLib.AlgebraicGeometry.Scheme.AffineStratification
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.Nagata
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero.Exactness
public import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale
open AlgebraicGeometry.Scheme.Hom AlgebraicGeometry.SchemeOverField
open CategoryTheory.DerivedCategory CategoryTheory.MonoidalCategory Opposite ComplexShape
open scoped AlgebraicGeometry MonoidalCategory

universe u

noncomputable section

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k] [Fintype k]
variable {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
variable {Λ : Type u} [CommRing Λ] [Finite Λ] [IsNoetherianRing Λ]
variable [HasColimitsOfSize.{u, u} (ModuleCat.{u} Λ)]
variable [∀ {Y : Scheme.{u}}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ {Y : Scheme.{u}}, HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ {Y : Scheme.{u}} (U : Y.Etale),
    HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [∀ {Y : Scheme.{u}},
    HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (F : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ),
    (smallEtalePullback f).op.HasLeftKanExtension F]
variable [∀ {Y : Scheme.{u}},
    ((sheafSections Y.smallEtaleTopology (ModuleCat.{u} Λ)).obj
      (op (Etale.globalEtale Y))).Additive]
variable [∀ {Y : Scheme.{u}},
    HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((sheafSections Y.smallEtaleTopology (ModuleCat.{u} Λ)).obj
          (op (Etale.globalEtale Y))))
      (HomologicalComplex.quasiIso
        (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ))]
variable [∀ Z : Scheme.{u},
    HasInjectiveResolutions (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})]
variable [hPullbackAdditive : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology).Additive]
variable [hPullbackFiniteLimits : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    PreservesFiniteLimits
      ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
        Y.smallEtaleTopology X.smallEtaleTopology)]
variable [hPullbackFiniteColimits : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    PreservesFiniteColimits
      ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
        Y.smallEtaleTopology X.smallEtaleTopology)]
variable [hPullbackCompAdditive : ∀ {A B C : Scheme.{u}} (p : B ⟶ A) (q : C ⟶ B),
    (((smallEtalePullback p).sheafPullback (ModuleCat.{u} Λ)
        A.smallEtaleTopology B.smallEtaleTopology) ⋙
      ((smallEtalePullback q).sheafPullback (ModuleCat.{u} Λ)
        B.smallEtaleTopology C.smallEtaleTopology)).Additive]
variable [hPullbackCompFiniteLimits : ∀ {A B C : Scheme.{u}} (p : B ⟶ A) (q : C ⟶ B),
    PreservesFiniteLimits
      (((smallEtalePullback p).sheafPullback (ModuleCat.{u} Λ)
          A.smallEtaleTopology B.smallEtaleTopology) ⋙
        ((smallEtalePullback q).sheafPullback (ModuleCat.{u} Λ)
          B.smallEtaleTopology C.smallEtaleTopology))]
variable [hPullbackCompFiniteColimits : ∀ {A B C : Scheme.{u}} (p : B ⟶ A) (q : C ⟶ B),
    PreservesFiniteColimits
      (((smallEtalePullback p).sheafPullback (ModuleCat.{u} Λ)
          A.smallEtaleTopology B.smallEtaleTopology) ⋙
        ((smallEtalePullback q).sheafPullback (ModuleCat.{u} Λ)
          B.smallEtaleTopology C.smallEtaleTopology))]
variable [∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    (Sheaf.smallEtaleInverseImage f (ModuleCat.{u} Λ)).Additive]
variable [∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    PreservesFiniteLimits (Sheaf.smallEtaleInverseImage f (ModuleCat.{u} Λ))]
variable [∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    PreservesFiniteColimits (Sheaf.smallEtaleInverseImage f (ModuleCat.{u} Λ))]
variable [∀ {A B C : Scheme.{u}} (p : B ⟶ A) (q : C ⟶ B),
    (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ) ⋙
      Sheaf.smallEtaleInverseImage q (ModuleCat.{u} Λ)).Additive]
variable [∀ {A B C : Scheme.{u}} (p : B ⟶ A) (q : C ⟶ B),
    PreservesFiniteLimits
      (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ) ⋙
        Sheaf.smallEtaleInverseImage q (ModuleCat.{u} Λ))]
variable [∀ {A B C : Scheme.{u}} (p : B ⟶ A) (q : C ⟶ B),
    PreservesFiniteColimits
      (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ) ⋙
        Sheaf.smallEtaleInverseImage q (ModuleCat.{u} Λ))]
variable [∀ {Y : Scheme.{u}},
    (Y.smallEtaleTopology.W (A := ModuleCat.{u} Λ)).IsMonoidal]

/-- Compactly supported geometric derived sections of a constructible flat sheaf with
finite coefficients of order invertible in the base field are perfect. -/
theorem isPerfect_geometricRGammaCompactSupport_of_constructibleFlat
    (X : SchemeOverField k) [Scheme.Hom.FiniteType X.hom]
    (P : Compactification.Of (Spec (CommRingCat.of k)) X)
    (hΛ : Nat.Coprime (Nat.card Λ) p)
    (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ))
    (hF : Sheaf.IsConstructibleEtaleModule F)
    [IsFlat F] :
    DerivedCategory.IsPerfect
      (geometricRGammaCompactSupport X P
        ((DerivedCategory.singleFunctor
          (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ)) (0 : ℤ)).obj F)) := sorry

/-- The inverse determinant of compact-support geometric Frobenius is independent of the
compactification. -/
theorem eulerFactor_geometricFrobeniusCompactSupport_independent
    (X : SchemeOverField k) [Scheme.Hom.FiniteType X.hom]
    (P Q : Compactification.Of (Spec (CommRingCat.of k)) X)
    (hΛ : Nat.Coprime (Nat.card Λ) p)
    (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ))
    (hF : Sheaf.IsConstructibleEtaleModule F)
    [IsFlat F] :
    (isPerfect_geometricRGammaCompactSupport_of_constructibleFlat X P hΛ F hF).eulerFactor
      (geometricFrobeniusRGammaCompactSupport X P
        ((DerivedCategory.singleFunctor
          (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ)) (0 : ℤ)).obj F)) 1 =
    (isPerfect_geometricRGammaCompactSupport_of_constructibleFlat X Q hΛ F hF).eulerFactor
      (geometricFrobeniusRGammaCompactSupport X Q
        ((DerivedCategory.singleFunctor
          (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ)) (0 : ℤ)).obj F)) 1 := sorry

namespace CompactSupport

/-- The reduced scheme of a locally closed affine stratum, with its induced map to the
base field. -/
def stratum (X : SchemeOverField k) (S : FiniteAffineStratification.{u, 0} X.left)
    (i : S.index) : SchemeOverField k :=
  Over.mk (LocallyClosedReduction.ι
    ⟨S.strata i, @IsStratification.locallyClosed X.left _ S.index S.instPartialOrder
      S.strata S.isStratification i⟩ ≫ X.hom)

/-- The canonical immersion of a reduced affine stratum into its ambient scheme. -/
def stratumι (X : SchemeOverField k) (S : FiniteAffineStratification.{u, 0} X.left)
    (i : S.index) : (stratum X S i).left ⟶ X.left :=
  LocallyClosedReduction.ι
    ⟨S.strata i, @IsStratification.locallyClosed X.left _ S.index S.instPartialOrder
      S.strata S.isStratification i⟩

/-- The inverse-image coefficient sheaf on a reduced affine stratum. -/
def stratumSheaf (X : SchemeOverField k) (S : FiniteAffineStratification.{u, 0} X.left)
    (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ)) (i : S.index) :
    Sheaf (stratum X S i).left.smallEtaleTopology (ModuleCat.{u} Λ) :=
  (Sheaf.smallEtaleInverseImage (stratumι X S i) (ModuleCat.{u} Λ)).obj F

/-- Compactly supported geometric derived sections of the restriction of a constructible
flat sheaf to a reduced affine stratum are perfect. -/
theorem isPerfect_stratumRGammaCompactSupport
    (X : SchemeOverField k) [Scheme.Hom.FiniteType X.hom]
    (S : FiniteAffineStratification.{u, 0} X.left) (i : S.index)
    (P : Compactification.Of (Spec (CommRingCat.of k)) (stratum X S i))
    (hΛ : Nat.Coprime (Nat.card Λ) p)
    (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ))
    (hF : Sheaf.IsConstructibleEtaleModule F)
    [IsFlat F] :
    DerivedCategory.IsPerfect
      (geometricRGammaCompactSupport (stratum X S i) P
        ((DerivedCategory.singleFunctor
          (Sheaf (stratum X S i).left.smallEtaleTopology (ModuleCat.{u} Λ)) (0 : ℤ)).obj (stratumSheaf X S F i))) := sorry

/-- The product of compact-support Frobenius inverse determinants over the reduced affine
strata, with an explicit compactification of each stratum. -/
def stratifiedEulerFactor
    (X : SchemeOverField k) [Scheme.Hom.FiniteType X.hom]
    (S : FiniteAffineStratification.{u, 0} X.left)
    (P : ∀ i : S.index, Compactification.Of (Spec (CommRingCat.of k)) (stratum X S i))
    (hΛ : Nat.Coprime (Nat.card Λ) p)
    (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ))
    (hF : Sheaf.IsConstructibleEtaleModule F)
    [IsFlat F] : PowerSeries Λ :=
  (@Finset.univ S.index (@Fintype.ofFinite S.index S.instFinite)).prod fun i ↦
    (isPerfect_stratumRGammaCompactSupport X S i (P i) hΛ F hF).eulerFactor
      (geometricFrobeniusRGammaCompactSupport (stratum X S i) (P i)
        ((DerivedCategory.singleFunctor
          (Sheaf (stratum X S i).left.smallEtaleTopology (ModuleCat.{u} Λ)) (0 : ℤ)).obj (stratumSheaf X S F i))) 1

/-- Products of compact-support Frobenius inverse determinants agree for all finite affine
stratifications and all compactifications of their strata. -/
theorem stratifiedEulerFactor_independent
    (X : SchemeOverField k) [Scheme.Hom.FiniteType X.hom]
    (S T : FiniteAffineStratification.{u, 0} X.left)
    (P : ∀ i : S.index, Compactification.Of (Spec (CommRingCat.of k)) (stratum X S i))
    (Q : ∀ i : T.index, Compactification.Of (Spec (CommRingCat.of k)) (stratum X T i))
    (hΛ : Nat.Coprime (Nat.card Λ) p)
    (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ))
    (hF : Sheaf.IsConstructibleEtaleModule F)
    [IsFlat F] :
    stratifiedEulerFactor X S P hΛ F hF = stratifiedEulerFactor X T Q hΛ F hF := sorry

/-- The compactification of a reduced affine stratum is its explicit closure in
projective space, with source exactly the specified stratum over the base field. -/
def stratumCompactification
    (X : SchemeOverField k) [Scheme.Hom.FiniteType X.hom]
    (S : FiniteAffineStratification.{u, 0} X.left) (i : S.index) :
    Compactification.Of (Spec (CommRingCat.of k)) (stratum X S i) :=
  letI : IsAffine (stratum X S i).left := S.stratum_isAffine i
  letI : LocallyOfFiniteType (stratum X S i).hom :=
    inferInstanceAs (LocallyOfFiniteType (LocallyClosedReduction.ι
      ⟨S.strata i, @IsStratification.locallyClosed X.left _ S.index S.instPartialOrder
        S.strata S.isStratification i⟩ ≫ X.hom))
  Compactification.Of.ofAffine (stratum X S i).hom

omit [Fintype k]
  [∀ Z : Scheme.{u}, HasInjectiveResolutions (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})] in
/-- The stratum's open immersion followed by the proper ambient map recovers
its original structure map, hence the immersion into `X` followed by `X.hom`. -/
theorem stratumCompactification_over
    (X : SchemeOverField k) [Scheme.Hom.FiniteType X.hom]
    (S : FiniteAffineStratification.{u, 0} X.left) (i : S.index) :
    Compactification.Of.ι (stratumCompactification X S i) ≫
        (stratumCompactification X S i).obj.right.hom =
      stratumι X S i ≫ X.hom :=
  Over.w (stratumCompactification X S i).obj.hom

/-- The actual map of a reduced stratum into a specified affine open containing it.
Only the proved set containment is used to lift through the open immersion. -/
def stratumToAffineOpen
    (X : SchemeOverField k) (S : FiniteAffineStratification.{u, 0} X.left)
    (i : S.index) (V : X.left.affineOpens) (h : S.strata i ⊆ V.1) :
    (stratum X S i).left ⟶ V.1.toScheme :=
  IsOpenImmersion.lift V.1.ι (stratumι X S i) (by
    rw [Scheme.Opens.range_ι]
    change Set.range (LocallyClosedReduction.ι _) ⊆ _
    rw [LocallyClosedReduction.range_ι]
    exact h)

omit [Fintype k]
  [∀ Z : Scheme.{u}, HasInjectiveResolutions (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})] in
/-- The map into the recorded affine open factors the original stratum immersion. -/
theorem stratumToAffineOpen_ι
    (X : SchemeOverField k) (S : FiniteAffineStratification.{u, 0} X.left)
    (i : S.index) (V : X.left.affineOpens) (h : S.strata i ⊆ V.1) :
    stratumToAffineOpen X S i V h ≫ V.1.ι = stratumι X S i :=
  IsOpenImmersion.lift_fac _ _ _

/-- The explicit immersion into projective space through the containing affine open.
Both maps are constructed before using the stratum's affine property. -/
def stratumAffineEmbedding
    (X : SchemeOverField k) [Scheme.Hom.FiniteType X.hom]
    (S : FiniteAffineStratification.{u, 0} X.left) (i : S.index)
    (V : X.left.affineOpens) (h : S.strata i ⊆ V.1) :
    (stratum X S i).left ⟶
      ProjectiveSpace.scheme k
        (@Algebra.Presentation.ofFinitePresentationVars k Γ(V.1.toScheme, ⊤) _ _
          (Compactification.Of.affineAlgebra (V.1.ι ≫ X.hom))
          ((@Algebra.FinitePresentation.of_finiteType k Γ(V.1.toScheme, ⊤) _ _
            (Compactification.Of.affineAlgebra (V.1.ι ≫ X.hom)) _).mp
            (letI : IsAffine V.1.toScheme := V.2
             Compactification.Of.affineAlgebra_finiteType (V.1.ι ≫ X.hom)))) :=
  letI : IsAffine V.1.toScheme := V.2
  stratumToAffineOpen X S i V h ≫
    Compactification.Of.affineEmbedding (V.1.ι ≫ X.hom)

/-- Compactify a stratum through a containing affine open of the original scheme.
The polynomial presentation is that of this genuine affine open, so the data
never selects a presentation using the admitted affineness of a constructed stratum. -/
def stratumCompactificationInAffine
    (X : SchemeOverField k) [Scheme.Hom.FiniteType X.hom]
    (S : FiniteAffineStratification.{u, 0} X.left) (i : S.index)
    (V : X.left.affineOpens) (h : S.strata i ⊆ V.1) :
    Compactification.Of (Spec (CommRingCat.of k)) (stratum X S i) := by
  letI : IsAffine V.1.toScheme := V.2
  let f := V.1.ι ≫ X.hom
  letI := Compactification.Of.affineAlgebra f
  letI : Algebra.FiniteType k Γ(V.1.toScheme, ⊤) :=
    Compactification.Of.affineAlgebra_finiteType f
  letI : Algebra.FinitePresentation k Γ(V.1.toScheme, ⊤) :=
    (Algebra.FinitePresentation.of_finiteType).mp inferInstance
  let n := Algebra.Presentation.ofFinitePresentationVars k Γ(V.1.toScheme, ⊤)
  let Y : Over (Spec (CommRingCat.of k)) := Over.mk (ProjectiveSpace.toSpec k n)
  let a := stratumToAffineOpen X S i V h
  let e : stratum X S i ⟶ Y := Over.homMk
    (stratumAffineEmbedding X S i V h) (by
      change (a ≫ Compactification.Of.affineEmbedding f) ≫ Y.hom = _
      calc
        (a ≫ Compactification.Of.affineEmbedding f) ≫ Y.hom =
            a ≫ (Compactification.Of.affineEmbedding f ≫ Y.hom) := Category.assoc _ _ _
        _ = a ≫ (V.1.ι ≫ X.hom) := congrArg (fun g ↦ a ≫ g) (Compactification.Of.affineEmbedding_over f)
        _ = (a ≫ V.1.ι) ≫ X.hom := (Category.assoc _ _ _).symm
        _ = stratumι X S i ≫ X.hom :=
          congrArg (fun g ↦ g ≫ X.hom) (stratumToAffineOpen_ι X S i V h))
  letI : IsImmersion (a ≫ V.1.ι) := by
    rw [show a ≫ V.1.ι = stratumι X S i from stratumToAffineOpen_ι X S i V h]
    exact inferInstanceAs (IsImmersion (LocallyClosedReduction.ι
      ⟨S.strata i, @IsStratification.locallyClosed X.left _ S.index S.instPartialOrder
        S.strata S.isStratification i⟩))
  let ha : IsImmersion a := IsImmersion.of_comp a V.1.ι
  letI : IsImmersion a := ha
  let hb : IsImmersion (Compactification.Of.affineEmbedding f) :=
    Compactification.Of.affineEmbedding_isImmersion f
  letI : IsImmersion e.left := @IsImmersion.comp _ _ _ a (Compactification.Of.affineEmbedding f) ha hb
  -- The source is a subspace of a Noetherian affine open. This proves its
  -- quasi-compactness without using any stratum-affineness certificate.
  letI : IsLocallyNoetherian V.1.toScheme := LocallyOfFiniteType.isLocallyNoetherian f
  letI : IsNoetherian V.1.toScheme := ⟨⟩
  letI : TopologicalSpace.NoetherianSpace (stratum X S i).left := a.isEmbedding.isInducing.noetherianSpace
  letI : QuasiCompact e.left := inferInstance
  letI : IsProper Y.hom := ProjectiveSpace.toSpec_isProper k n
  exact Compactification.Of.ofImmersion Y e

omit [Fintype k]
  [∀ Z : Scheme.{u}, HasInjectiveResolutions (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})] in
/-- The compactification's ambient is the actual image of the specified immersion. -/
theorem stratumCompactificationInAffine_ambient
    (X : SchemeOverField k) [Scheme.Hom.FiniteType X.hom]
    (S : FiniteAffineStratification.{u, 0} X.left) (i : S.index)
    (V : X.left.affineOpens) (h : S.strata i ⊆ V.1) :
    (stratumCompactificationInAffine X S i V h).obj.right.left =
      (stratumAffineEmbedding X S i V h).image := rfl

omit [Fintype k]
  [∀ Z : Scheme.{u}, HasInjectiveResolutions (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})] in
/-- Its open immersion is precisely the canonical map to that image. -/
theorem stratumCompactificationInAffine_ι
    (X : SchemeOverField k) [Scheme.Hom.FiniteType X.hom]
    (S : FiniteAffineStratification.{u, 0} X.left) (i : S.index)
    (V : X.left.affineOpens) (h : S.strata i ⊆ V.1) :
    Compactification.Of.ι (stratumCompactificationInAffine X S i V h) =
      (stratumAffineEmbedding X S i V h).toImage := rfl

omit [Fintype k]
  [∀ Z : Scheme.{u}, HasInjectiveResolutions (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})] in
/-- The explicit open immersion is a morphism over the original stratum structure map. -/
theorem stratumCompactificationInAffine_over
    (X : SchemeOverField k) [Scheme.Hom.FiniteType X.hom]
    (S : FiniteAffineStratification.{u, 0} X.left) (i : S.index)
    (V : X.left.affineOpens) (h : S.strata i ⊆ V.1) :
    Compactification.Of.ι (stratumCompactificationInAffine X S i V h) ≫
        (stratumCompactificationInAffine X S i V h).obj.right.hom =
      stratumι X S i ≫ X.hom :=
  Over.w (stratumCompactificationInAffine X S i V h).obj.hom

/-- The compact-support geometric Frobenius inverse determinant, extended to finite-type
schemes by the finite product over an explicitly constructed reduced affine stratification. -/
def eulerFactor
    (X : SchemeOverField k) [Scheme.Hom.FiniteType X.hom]
    (hΛ : Nat.Coprime (Nat.card Λ) p)
    (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ))
    (hF : Sheaf.IsConstructibleEtaleModule F)
    [IsFlat F] : PowerSeries Λ :=
  letI : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  letI : QuasiSeparatedSpace X.left :=
    @IsLocallyNoetherian.quasiSeparatedSpace X.left
      (LocallyOfFiniteType.isLocallyNoetherian X.hom)
  let S := FiniteAffineStratification.ofQuasiCompactQuasiSeparated X.left
  let P := fun i : S.index ↦ stratumCompactificationInAffine X S i
    (FiniteAffineStratification.affinePieceAmbient
      (FiniteAffineStratification.finiteAffineOpens X.left) i)
    (FiniteAffineStratification.affinePiece_subset_ambient
      (FiniteAffineStratification.finiteAffineOpens X.left) i)
  stratifiedEulerFactor X S P hΛ F hF

omit hPullbackAdditive hPullbackFiniteLimits hPullbackFiniteColimits hPullbackCompAdditive hPullbackCompFiniteLimits hPullbackCompFiniteColimits in
/-- The compact-support inverse determinant is computed using any finite affine
stratification and any family of compactifications of its strata. -/
theorem eulerFactor_spec
    (X : SchemeOverField k) [Scheme.Hom.FiniteType X.hom]
    (S : FiniteAffineStratification.{u, 0} X.left)
    (P : ∀ i : S.index, Compactification.Of (Spec (CommRingCat.of k)) (stratum X S i))
    (hΛ : Nat.Coprime (Nat.card Λ) p)
    (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ))
    (hF : Sheaf.IsConstructibleEtaleModule F)
    [IsFlat F] :
    eulerFactor X hΛ F hF = stratifiedEulerFactor X S P hΛ F hF := by
  unfold eulerFactor
  exact stratifiedEulerFactor_independent X _ S _ P hΛ F hF

/-- On a compactifiable scheme, the stratification-defined inverse determinant agrees
with the determinant on its compactly supported geometric derived sections. -/
theorem eulerFactor_eq_compactification
    (X : SchemeOverField k) [Scheme.Hom.FiniteType X.hom]
    (P : Compactification.Of (Spec (CommRingCat.of k)) X)
    (hΛ : Nat.Coprime (Nat.card Λ) p)
    (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ))
    (hF : Sheaf.IsConstructibleEtaleModule F)
    [IsFlat F] :
    eulerFactor X hΛ F hF =
      (isPerfect_geometricRGammaCompactSupport_of_constructibleFlat X P hΛ F hF).eulerFactor
        (geometricFrobeniusRGammaCompactSupport X P
          ((DerivedCategory.singleFunctor
          (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ)) (0 : ℤ)).obj F)) 1 := sorry

end CompactSupport

end AlgebraicGeometry.SchemeOverField
