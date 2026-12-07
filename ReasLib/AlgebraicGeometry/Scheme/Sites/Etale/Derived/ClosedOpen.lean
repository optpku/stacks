module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import ReasLib.Algebra.Homology.DerivedCategory.Adjunction
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ClosedImmersion.Complement
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.ExtensionByZero

/-!
# Complementary closed/open triangle in `D(X_étale, Λ)`

Sheaf-level complementary SES and the derived triangle
`j_! j⁻¹ K ⟶ K ⟶ i_* i⁻¹ K ⟶ j_! j⁻¹ K⟦1⟧` attached to a closed immersion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open CategoryTheory.Pretriangulated CategoryTheory.Localization
open AlgebraicGeometry ComplexShape

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Etale

/-- Pin `HasZeroMorphisms` on étale `Λ`-module sheaves to the preadditive instance
used by `DerivedCategory.Q` and cochain complexes. -/
instance (priority := 10000) etaleModuleSheaf_hasZeroMorphisms
    (Y : Scheme.{u}) (Λ : Type v) [CommRing Λ]
    [Abelian (Sheaf Y.smallEtaleTopology (ModuleCat.{v} Λ))] :
    HasZeroMorphisms (Sheaf Y.smallEtaleTopology (ModuleCat.{v} Λ)) :=
  Preadditive.preadditiveHasZeroMorphisms

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
variable (Λ : Type v) [CommRing Λ]
variable [∀ F : (closedImmersionComplement i).toScheme.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ,
    (etaleRestriction (closedImmersionComplement i).ι).op.HasLeftKanExtension F]
variable [∀ G : X.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ,
    (smallEtalePullback i).op.HasLeftKanExtension G]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [HasWeakSheafify Z.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [HasWeakSheafify (closedImmersionComplement i).toScheme.smallEtaleTopology
    (ModuleCat.{v} Λ)]
variable [Abelian (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [Abelian (Sheaf Z.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [Abelian (Sheaf (closedImmersionComplement i).toScheme.smallEtaleTopology
    (ModuleCat.{v} Λ))]

/-- The exact endofunctor `j_! ∘ j⁻¹` on sheaves of `Λ`-modules on `X_étale`,
where `j = (closedImmersionComplement i).ι`. -/
def moduleClosedOpenLower :
    Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ) ⥤
      Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ) :=
  etaleRestrictionSheaf (closedImmersionComplement i).ι (ModuleCat.{v} Λ) ⋙
    etaleExtensionByZero (closedImmersionComplement i).ι (ModuleCat.{v} Λ)

/-- `moduleClosedOpenLower` is extension by zero after étale restriction along
the open complement inclusion. -/
theorem moduleClosedOpenLower_obj
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) :
    (moduleClosedOpenLower i Λ).obj F =
      (etaleExtensionByZero (closedImmersionComplement i).ι (ModuleCat.{v} Λ)).obj
        ((etaleRestrictionSheaf (closedImmersionComplement i).ι
          (ModuleCat.{v} Λ)).obj F) := rfl

/-- The exact endofunctor `i_* ∘ i⁻¹` on sheaves of `Λ`-modules on `X_étale`. -/
def moduleClosedOpenClosed :
    Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ) ⥤
      Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ) :=
  (smallEtalePullback i).sheafPullback (ModuleCat.{v} Λ)
      X.smallEtaleTopology Z.smallEtaleTopology ⋙
    (smallEtalePullback i).sheafPushforwardContinuous (ModuleCat.{v} Λ)
      X.smallEtaleTopology Z.smallEtaleTopology

/-- `moduleClosedOpenClosed` is small-étale pushforward after pullback along
the closed immersion. -/
theorem moduleClosedOpenClosed_obj
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) :
    (moduleClosedOpenClosed i Λ).obj F =
      ((smallEtalePullback i).sheafPushforwardContinuous (ModuleCat.{v} Λ)
          X.smallEtaleTopology Z.smallEtaleTopology).obj
        (((smallEtalePullback i).sheafPullback (ModuleCat.{v} Λ)
            X.smallEtaleTopology Z.smallEtaleTopology).obj F) := rfl

/-- The adjunction counit natural transformation `j_! ∘ j⁻¹ ⟶ 𝟭`. -/
def moduleClosedOpenCounitNat :
    moduleClosedOpenLower i Λ ⟶
      𝟭 (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) :=
  (etaleExtensionByZero_adjunction (closedImmersionComplement i).ι
    (ModuleCat.{v} Λ)).counit

/-- The adjunction unit natural transformation `𝟭 ⟶ i_* ∘ i⁻¹`. -/
def moduleClosedOpenUnitNat :
    𝟭 (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) ⟶
      moduleClosedOpenClosed i Λ :=
  ((smallEtalePullback i).sheafAdjunctionContinuous (ModuleCat.{v} Λ)
      X.smallEtaleTopology Z.smallEtaleTopology).unit

/-- The adjunction counit `j_! (j⁻¹ F) ⟶ F` for the open complement inclusion
`j = (closedImmersionComplement i).ι`. -/
def moduleClosedOpenCounit (F : Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) :
    (moduleClosedOpenLower i Λ).obj F ⟶ F :=
  (moduleClosedOpenCounitNat i Λ).app F

/-- The adjunction unit `F ⟶ i_* (i⁻¹ F)` of small-étale inverse image and
direct image along a closed immersion. -/
def moduleClosedOpenUnit (F : Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) :
    F ⟶ (moduleClosedOpenClosed i Λ).obj F :=
  (moduleClosedOpenUnitNat i Λ).app F

/-- The two complementary maps compose to zero. -/
theorem moduleClosedOpen_comp_zero
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) :
    moduleClosedOpenCounit i Λ F ≫ moduleClosedOpenUnit i Λ F = 0 := by
  let j := (closedImmersionComplement i).ι
  let G := ((smallEtalePullback i).sheafPullback (ModuleCat.{v} Λ)
    X.smallEtaleTopology Z.smallEtaleTopology).obj F
  apply ((etaleExtensionByZero_adjunction j (ModuleCat.{v} Λ)).homEquiv _ _).injective
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  let W := (smallEtalePullback i).obj ((etaleRestriction j).obj V.unop)
  haveI : IsEmpty W.left := by
    change IsEmpty ↑(pullback (V.unop.hom ≫ j) i)
    apply Scheme.isEmpty_pullback
    rw [Set.disjoint_left]
    rintro x ⟨v, rfl⟩ ⟨z, hz⟩
    exact (V.unop.hom v).property ⟨z, hz⟩
  let f : ∀ t : PEmpty.{1}, (nomatch t : Z.Etale) ⟶ W := fun t => nomatch t
  have hf : Sieve.ofArrows (fun t : PEmpty.{1} => nomatch t) f ∈ Z.smallEtaleTopology W := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
    intro x
    exact isEmptyElim x
  apply G.property.hom_ext_ofArrows f hf
  intro t
  exact t.elim

/-- The underived complementary closed/open short complex
`j_! j⁻¹ F ⟶ F ⟶ i_* i⁻¹ F` of sheaves of `Λ`-modules on `X_étale`. -/
def moduleClosedOpenShortComplex
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) :
    ShortComplex (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) where
  f := moduleClosedOpenCounit i Λ F
  g := moduleClosedOpenUnit i Λ F
  zero := moduleClosedOpen_comp_zero i Λ F

/-- The first map of `moduleClosedOpenShortComplex` is the extension-by-zero
counit. -/
theorem moduleClosedOpenShortComplex_f
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) :
    (moduleClosedOpenShortComplex i Λ F).f = moduleClosedOpenCounit i Λ F := rfl

/-- The second map of `moduleClosedOpenShortComplex` is the closed-immersion
direct-image unit. -/
theorem moduleClosedOpenShortComplex_g
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) :
    (moduleClosedOpenShortComplex i Λ F).g = moduleClosedOpenUnit i Λ F := rfl

/-- The complementary sequence of sheaves of `Λ`-modules is short exact. -/
theorem moduleClosedOpenShortComplex_shortExact
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) :
    (moduleClosedOpenShortComplex i Λ F).ShortExact := sorry

variable [(etaleRestrictionSheaf (closedImmersionComplement i).ι (ModuleCat.{v} Λ)).Additive]
variable [PreservesFiniteLimits
    (etaleRestrictionSheaf (closedImmersionComplement i).ι (ModuleCat.{v} Λ))]
variable [PreservesFiniteColimits
    (etaleRestrictionSheaf (closedImmersionComplement i).ι (ModuleCat.{v} Λ))]
variable [(etaleExtensionByZero (closedImmersionComplement i).ι (ModuleCat.{v} Λ)).Additive]
variable [PreservesFiniteLimits
    (etaleExtensionByZero (closedImmersionComplement i).ι (ModuleCat.{v} Λ))]
variable [PreservesFiniteColimits
    (etaleExtensionByZero (closedImmersionComplement i).ι (ModuleCat.{v} Λ))]
variable [((smallEtalePullback i).sheafPullback (ModuleCat.{v} Λ)
    X.smallEtaleTopology Z.smallEtaleTopology).Additive]
variable [PreservesFiniteLimits
    ((smallEtalePullback i).sheafPullback (ModuleCat.{v} Λ)
      X.smallEtaleTopology Z.smallEtaleTopology)]
variable [PreservesFiniteColimits
    ((smallEtalePullback i).sheafPullback (ModuleCat.{v} Λ)
      X.smallEtaleTopology Z.smallEtaleTopology)]
variable [((smallEtalePullback i).sheafPushforwardContinuous (ModuleCat.{v} Λ)
    X.smallEtaleTopology Z.smallEtaleTopology).Additive]
variable [PreservesFiniteLimits
    ((smallEtalePullback i).sheafPushforwardContinuous (ModuleCat.{v} Λ)
      X.smallEtaleTopology Z.smallEtaleTopology)]
variable [PreservesFiniteColimits
    ((smallEtalePullback i).sheafPushforwardContinuous (ModuleCat.{v} Λ)
      X.smallEtaleTopology Z.smallEtaleTopology)]
variable [(moduleClosedOpenLower i Λ).Additive]
variable [(moduleClosedOpenClosed i Λ).Additive]
variable [PreservesFiniteLimits (moduleClosedOpenLower i Λ)]
variable [PreservesFiniteColimits (moduleClosedOpenLower i Λ)]
variable [PreservesFiniteLimits (moduleClosedOpenClosed i Λ)]
variable [PreservesFiniteColimits (moduleClosedOpenClosed i Λ)]

/-- Degreewise cochain map associated to the extension-by-zero counit. -/
def moduleClosedOpenCochainCounit
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) ℤ) :
    ((etaleRestrictionSheaf (closedImmersionComplement i).ι
            (ModuleCat.{v} Λ)).mapHomologicalComplex (up ℤ) ⋙
        (etaleExtensionByZero (closedImmersionComplement i).ι
          (ModuleCat.{v} Λ)).mapHomologicalComplex (up ℤ)).obj K ⟶ K where
  f n := moduleClosedOpenCounit i Λ (K.X n)
  comm' := by
    intro m n _
    exact ((moduleClosedOpenCounitNat i Λ).naturality (K.d m n)).symm

/-- Degreewise cochain map associated to the closed-immersion unit. -/
def moduleClosedOpenCochainUnit
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) ℤ) :
    K ⟶ (((smallEtalePullback i).sheafPullback (ModuleCat.{v} Λ)
            X.smallEtaleTopology Z.smallEtaleTopology).mapHomologicalComplex (up ℤ) ⋙
        ((smallEtalePullback i).sheafPushforwardContinuous (ModuleCat.{v} Λ)
          X.smallEtaleTopology Z.smallEtaleTopology).mapHomologicalComplex (up ℤ)).obj K where
  f n := moduleClosedOpenUnit i Λ (K.X n)
  comm' := by
    intro m n _
    exact ((moduleClosedOpenUnitNat i Λ).naturality (K.d m n)).symm

/-- The complementary maps remain zero after applying the functors degreewise
to a cochain complex. -/
theorem moduleClosedOpenCochain_comp_zero
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) ℤ) :
    moduleClosedOpenCochainCounit i Λ K ≫ moduleClosedOpenCochainUnit i Λ K = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  exact moduleClosedOpen_comp_zero i Λ (K.X n)

/-- The cochain-complex lift of the complementary closed/open short complex. -/
def moduleClosedOpenCochainShortComplex
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) ℤ) :
    ShortComplex
      (CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) ℤ) where
  X₁ := ((etaleRestrictionSheaf (closedImmersionComplement i).ι
            (ModuleCat.{v} Λ)).mapHomologicalComplex (up ℤ) ⋙
        (etaleExtensionByZero (closedImmersionComplement i).ι
          (ModuleCat.{v} Λ)).mapHomologicalComplex (up ℤ)).obj K
  X₂ := K
  X₃ := (((smallEtalePullback i).sheafPullback (ModuleCat.{v} Λ)
            X.smallEtaleTopology Z.smallEtaleTopology).mapHomologicalComplex (up ℤ) ⋙
        ((smallEtalePullback i).sheafPushforwardContinuous (ModuleCat.{v} Λ)
          X.smallEtaleTopology Z.smallEtaleTopology).mapHomologicalComplex (up ℤ)).obj K
  f := moduleClosedOpenCochainCounit i Λ K
  g := moduleClosedOpenCochainUnit i Λ K
  zero := moduleClosedOpenCochain_comp_zero i Λ K

/-- The cochain-level complementary sequence is short exact. -/
theorem moduleClosedOpenCochainShortComplex_shortExact
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) ℤ) :
    (moduleClosedOpenCochainShortComplex i Λ K).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact moduleClosedOpenShortComplex_shortExact i Λ (K.X n)

variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasDerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasDerivedCategory
    (Sheaf (closedImmersionComplement i).toScheme.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [∀ U : X.Etale,
    HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{v} Λ)]
variable [∀ U : Z.Etale,
    HasWeakSheafify (Z.smallEtaleTopology.over U) (ModuleCat.{v} Λ)]
variable [∀ U : (closedImmersionComplement i).toScheme.Etale,
    HasWeakSheafify
      ((closedImmersionComplement i).toScheme.smallEtaleTopology.over U) (ModuleCat.{v} Λ)]

/-- The derived adjunction counit `j_! j⁻¹ ⟶ 𝟭` on `DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))`. -/
def etaleDerivedClosedOpenCounit :
    etaleDerivedExtensionByZeroRestrict (closedImmersionComplement i).ι Λ ⟶
      𝟭 (DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))) :=
  (etaleDerivedExtensionByZeroAdjunction (closedImmersionComplement i).ι Λ).counit

/-- The derived functor `i_* i⁻¹` on `DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))`. -/
def etaleDerivedClosedOpenClosed :
    DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) ⥤ DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) :=
  ((smallEtalePullback i).sheafPullback (ModuleCat.{v} Λ)
      X.smallEtaleTopology Z.smallEtaleTopology).mapDerivedCategory ⋙
    ((smallEtalePullback i).sheafPushforwardContinuous (ModuleCat.{v} Λ)
      X.smallEtaleTopology Z.smallEtaleTopology).mapDerivedCategory

/-- `etaleDerivedClosedOpenClosed` evaluates as derived pushforward after derived
pullback along the closed immersion. -/
theorem etaleDerivedClosedOpenClosed_obj (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))) :
    (etaleDerivedClosedOpenClosed i Λ).obj K =
      ((smallEtalePullback i).sheafPushforwardContinuous (ModuleCat.{v} Λ)
          X.smallEtaleTopology Z.smallEtaleTopology).mapDerivedCategory.obj
        (((smallEtalePullback i).sheafPullback (ModuleCat.{v} Λ)
            X.smallEtaleTopology Z.smallEtaleTopology).mapDerivedCategory.obj K) :=
  rfl

/-- The derived adjunction unit `𝟭 ⟶ i_* i⁻¹` on `DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))`. -/
def etaleDerivedClosedOpenUnit :
    𝟭 (DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))) ⟶ etaleDerivedClosedOpenClosed i Λ :=
  (Adjunction.mapDerivedCategory
    ((smallEtalePullback i).sheafAdjunctionContinuous (ModuleCat.{v} Λ)
      X.smallEtaleTopology Z.smallEtaleTopology)).unit

/-- The connecting morphism of the complementary triangle, obtained from
`triangleOfSESδ` of a cochain representative and transported along
`mapDerivedCategoryFactors`. -/
def etaleDerivedClosedOpenδ (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))) :
    (etaleDerivedClosedOpenClosed i Λ).obj K ⟶
      ((etaleDerivedExtensionByZeroRestrict (closedImmersionComplement i).ι Λ).obj K)⟦(1 : ℤ)⟧ :=
  let j := (closedImmersionComplement i).ι
  let K' := DerivedCategory.Q.objPreimage K
  let e := DerivedCategory.Q.objObjPreimageIso K
  let res := etaleRestrictionSheaf j (ModuleCat.{v} Λ)
  let ext0 := etaleExtensionByZero j (ModuleCat.{v} Λ)
  let pull := (smallEtalePullback i).sheafPullback (ModuleCat.{v} Λ)
    X.smallEtaleTopology Z.smallEtaleTopology
  let push := (smallEtalePullback i).sheafPushforwardContinuous (ModuleCat.{v} Λ)
    X.smallEtaleTopology Z.smallEtaleTopology
  (etaleDerivedClosedOpenClosed i Λ).map e.inv ≫
    push.mapDerivedCategory.map (pull.mapDerivedCategoryFactors.hom.app K') ≫
      push.mapDerivedCategoryFactors.hom.app ((pull.mapHomologicalComplex (up ℤ)).obj K') ≫
        DerivedCategory.triangleOfSESδ
          (moduleClosedOpenCochainShortComplex_shortExact i Λ K') ≫
          (ext0.mapDerivedCategoryFactors.inv.app
              ((res.mapHomologicalComplex (up ℤ)).obj K'))⟦(1 : ℤ)⟧' ≫
            (ext0.mapDerivedCategory.map
                (res.mapDerivedCategoryFactors.inv.app K'))⟦(1 : ℤ)⟧' ≫
              ((etaleDerivedExtensionByZeroRestrict j Λ).map e.hom)⟦(1 : ℤ)⟧'

/-- The complementary closed/open triangle
`j_! j⁻¹ K ⟶ K ⟶ i_* i⁻¹ K ⟶ j_! j⁻¹ K⟦1⟧` in `DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))`. -/
def etaleDerivedClosedOpenTriangle (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))) :
    Triangle (DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))) :=
  Triangle.mk ((etaleDerivedClosedOpenCounit i Λ).app K)
    ((etaleDerivedClosedOpenUnit i Λ).app K) (etaleDerivedClosedOpenδ i Λ K)

/-- The first vertex of the complementary triangle is `j_! j⁻¹ K`. -/
theorem etaleDerivedClosedOpenTriangle_obj₁ (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))) :
    (etaleDerivedClosedOpenTriangle i Λ K).obj₁ =
      (etaleDerivedExtensionByZeroRestrict (closedImmersionComplement i).ι Λ).obj K :=
  rfl

/-- The middle vertex of the complementary triangle is `K`. -/
theorem etaleDerivedClosedOpenTriangle_obj₂ (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))) :
    (etaleDerivedClosedOpenTriangle i Λ K).obj₂ = K := rfl

/-- The third vertex of the complementary triangle is `i_* i⁻¹ K`. -/
theorem etaleDerivedClosedOpenTriangle_obj₃ (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))) :
    (etaleDerivedClosedOpenTriangle i Λ K).obj₃ =
      (etaleDerivedClosedOpenClosed i Λ).obj K := rfl

/-- The first morphism of the complementary triangle is the derived counit. -/
theorem etaleDerivedClosedOpenTriangle_mor₁ (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))) :
    (etaleDerivedClosedOpenTriangle i Λ K).mor₁ =
      (etaleDerivedClosedOpenCounit i Λ).app K := rfl

/-- The second morphism of the complementary triangle is the derived unit. -/
theorem etaleDerivedClosedOpenTriangle_mor₂ (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))) :
    (etaleDerivedClosedOpenTriangle i Λ K).mor₂ =
      (etaleDerivedClosedOpenUnit i Λ).app K := rfl

/-- The third morphism of the complementary triangle is the transported
connecting map of the cochain-level short exact sequence. -/
theorem etaleDerivedClosedOpenTriangle_mor₃ (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))) :
    (etaleDerivedClosedOpenTriangle i Λ K).mor₃ =
      etaleDerivedClosedOpenδ i Λ K := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The complementary closed/open triangle is distinguished. -/
theorem etaleDerivedClosedOpenTriangle_distinguished
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))) :
    etaleDerivedClosedOpenTriangle i Λ K ∈
      distTriang (DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))) := by
  let j := (closedImmersionComplement i).ι
  let K' := DerivedCategory.Q.objPreimage K
  let e := DerivedCategory.Q.objObjPreimageIso K
  let res := etaleRestrictionSheaf j (ModuleCat.{v} Λ)
  let ext0 := etaleExtensionByZero j (ModuleCat.{v} Λ)
  let pull := (smallEtalePullback i).sheafPullback (ModuleCat.{v} Λ)
    X.smallEtaleTopology Z.smallEtaleTopology
  let push := (smallEtalePullback i).sheafPushforwardContinuous (ModuleCat.{v} Λ)
    X.smallEtaleTopology Z.smallEtaleTopology
  let eU' : (etaleDerivedExtensionByZeroRestrict j Λ).obj (DerivedCategory.Q.obj K') ≅
      DerivedCategory.Q.obj (moduleClosedOpenCochainShortComplex i Λ K').X₁ :=
    ext0.mapDerivedCategory.mapIso (res.mapDerivedCategoryFactors.app K') ≪≫
      ext0.mapDerivedCategoryFactors.app ((res.mapHomologicalComplex (up ℤ)).obj K')
  let eZ' : (etaleDerivedClosedOpenClosed i Λ).obj (DerivedCategory.Q.obj K') ≅
      DerivedCategory.Q.obj (moduleClosedOpenCochainShortComplex i Λ K').X₃ :=
    push.mapDerivedCategory.mapIso (pull.mapDerivedCategoryFactors.app K') ≪≫
      push.mapDerivedCategoryFactors.app ((pull.mapHomologicalComplex (up ℤ)).obj K')
  let eU := (etaleDerivedExtensionByZeroRestrict j Λ).mapIso e.symm ≪≫ eU'
  let eZ := (etaleDerivedClosedOpenClosed i Λ).mapIso e.symm ≪≫ eZ'
  have hc : (etaleDerivedClosedOpenCounit i Λ).app (DerivedCategory.Q.obj K') =
      eU'.hom ≫ DerivedCategory.Q.map (moduleClosedOpenCochainCounit i Λ K') := by
    change ((etaleExtensionByZero_adjunction j (ModuleCat.{v} Λ)).mapDerivedCategory).counit.app
      (DerivedCategory.Q.obj K') = _
    rw [Adjunction.mapDerivedCategory, Adjunction.localization_counit_app]
    simp only [eU', Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
    rfl
  have hu : (etaleDerivedClosedOpenUnit i Λ).app (DerivedCategory.Q.obj K') =
      DerivedCategory.Q.map (moduleClosedOpenCochainUnit i Λ K') ≫ eZ'.inv := by
    change (((smallEtalePullback i).sheafAdjunctionContinuous (ModuleCat.{v} Λ)
      X.smallEtaleTopology Z.smallEtaleTopology).mapDerivedCategory).unit.app
        (DerivedCategory.Q.obj K') = _
    rw [Adjunction.mapDerivedCategory, Adjunction.localization_unit_app]
    rfl
  refine isomorphic_distinguished _ (DerivedCategory.triangleOfSES_distinguished
    (moduleClosedOpenCochainShortComplex_shortExact i Λ K')) _ ?_
  refine Triangle.isoMk _ _ eU e.symm eZ ?_ ?_ ?_
  · change (etaleDerivedClosedOpenCounit i Λ).app K ≫ e.inv =
      eU.hom ≫ DerivedCategory.Q.map (moduleClosedOpenCochainCounit i Λ K')
    calc
      _ = (etaleDerivedExtensionByZeroRestrict j Λ).map e.inv ≫
          (etaleDerivedClosedOpenCounit i Λ).app (DerivedCategory.Q.obj K') :=
        ((etaleDerivedClosedOpenCounit i Λ).naturality e.inv).symm
      _ = _ := by
        rw [hc]
        simp only [eU, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom, Category.assoc]
  · change (etaleDerivedClosedOpenUnit i Λ).app K ≫
      ((etaleDerivedClosedOpenClosed i Λ).map e.inv ≫ eZ'.hom) =
        e.inv ≫ DerivedCategory.Q.map (moduleClosedOpenCochainUnit i Λ K')
    rw [← Category.assoc, ← (etaleDerivedClosedOpenUnit i Λ).naturality e.inv]
    change (e.inv ≫ (etaleDerivedClosedOpenUnit i Λ).app (DerivedCategory.Q.obj K')) ≫
      eZ'.hom = _
    rw [hu]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · change etaleDerivedClosedOpenδ i Λ K ≫ eU.hom⟦(1 : ℤ)⟧' =
      eZ.hom ≫ DerivedCategory.triangleOfSESδ
        (moduleClosedOpenCochainShortComplex_shortExact i Λ K')
    have hδ : etaleDerivedClosedOpenδ i Λ K =
        eZ.hom ≫ DerivedCategory.triangleOfSESδ
          (moduleClosedOpenCochainShortComplex_shortExact i Λ K') ≫ eU.inv⟦(1 : ℤ)⟧' := by
      simp only [etaleDerivedClosedOpenδ, eU, eZ, eU', eZ', Iso.trans_hom, Iso.trans_inv,
        Functor.mapIso_hom, Functor.mapIso_inv, Iso.symm_hom, Iso.symm_inv,
        Iso.app_hom, Iso.app_inv, Functor.map_comp, Category.assoc]
      rfl
    have heU : eU.inv⟦(1 : ℤ)⟧' ≫ eU.hom⟦(1 : ℤ)⟧' = 𝟙 _ :=
      ((shiftFunctor _ (1 : ℤ)).mapIso eU).inv_hom_id
    rw [hδ]
    simp only [Category.assoc, heU, Category.comp_id]

end AlgebraicGeometry.Scheme.Etale
