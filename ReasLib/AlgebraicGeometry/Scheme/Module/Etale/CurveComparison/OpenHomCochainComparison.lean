module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.OpenHomRestrictionComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.LocalHomDiagonalProduct
public import ReasLib.Algebra.Homology.Embedding.Functor
public import Mathlib.Data.Fintype.Fin

@[expose] public section
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace OpenHomCochainComparison
variable {A R : Type (u + 1)} [CommRing A] [Ring R]
variable (h : A →+* R) (hc : ∀ (a : A) (r : R), h a * r = r * h a)
variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
variable [X.smallEtaleTopology.HasSheafCompose (NoncommLocalHom.modules h)]
variable [Y.smallEtaleTopology.HasSheafCompose (NoncommLocalHom.modules h)]
variable [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} R)]
variable [∀ F : X.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} R, (etaleRestriction j).op.HasLeftKanExtension F]

instance extension_additive : (etaleExtensionByZero j (ModuleCat.{u + 1} R)).Additive := by
  letI : (etaleRestrictionSheaf j (ModuleCat.{u + 1} R)).Additive :=
    { map_add := by intros; rfl }
  exact (etaleExtensionByZero_adjunction j (ModuleCat.{u + 1} R)).left_adjoint_additive
instance restriction_additive : (etaleRestrictionSheaf j (ModuleCat.{u + 1} A)).Additive where
  map_add := by intros; rfl
instance pushforward_additive : (LocalHomDirectImage.pushforward j Rᵐᵒᵖ).Additive where
  map_add := by intros; rfl
instance pushforward_preservesFiniteLimits : PreservesFiniteLimits (LocalHomDirectImage.pushforward j Rᵐᵒᵖ) where
  preservesFiniteLimits K _ _ := by
    letI : ReflectsLimitsOfShape K
        (sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ)) :=
      (fullyFaithful_reflectsLimits
        (sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ))).reflectsLimitsOfShape
    letI : PreservesLimitsOfShape K (LocalHomDirectImage.pushforward j Rᵐᵒᵖ ⋙
        sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ)) := by
      change PreservesLimitsOfShape K (sheafToPresheaf X.smallEtaleTopology
        (ModuleCat.{u + 1} Rᵐᵒᵖ) ⋙ (Functor.whiskeringLeft _ _ _).obj (smallEtalePullback j).op)
      infer_instance
    exact preservesLimitsOfShape_of_reflects_of_preserves
      (LocalHomDirectImage.pushforward j Rᵐᵒᵖ)
      (sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ))

variable (L : ChainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} R)) ℕ)
variable (J : CochainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A)) ℕ)

abbrev extendedL := ((etaleExtensionByZero j (ModuleCat.{u + 1} R)).mapHomologicalComplex (ComplexShape.down ℕ)).obj L
abbrev restrictedJ := ((etaleRestrictionSheaf j (ModuleCat.{u + 1} A)).mapHomologicalComplex (ComplexShape.up ℕ)).obj J
abbrev sourceComplex := NoncommLocalHomComplex.complex h hc Y (extendedL j L) J
abbrev targetComplex := NoncommLocalHomComplex.complex h hc X L (restrictedJ j J)

def factorIso (n : ℕ) (i : Fin (n + 1)) :=
  OpenHomRestrictionComparison.iso h hc j (L.X i.val) (J.X (n - i.val))

def toTargetCone (n : ℕ) : Cone
    (LocalHomDiagonalProduct.diagram h hc X L (restrictedJ j J) n ⋙ LocalHomDirectImage.pushforward j Rᵐᵒᵖ) where
  pt := (sourceComplex h hc j L J).X n
  π := Discrete.natTrans (fun i ↦
    NoncommLocalHomComplex.projection h hc Y (extendedL j L) J n i.as ≫
      (factorIso h hc j L J n i.as).hom)

def toSourceCone (n : ℕ) : Cone (LocalHomDiagonalProduct.diagram h hc Y (extendedL j L) J n) where
  pt := (LocalHomDirectImage.pushforward j Rᵐᵒᵖ).obj ((targetComplex h hc j L J).X n)
  π := Discrete.natTrans (fun i ↦
    (LocalHomDirectImage.pushforward j Rᵐᵒᵖ).map
      (NoncommLocalHomComplex.projection h hc X L (restrictedJ j J) n i.as) ≫
    (factorIso h hc j L J n i.as).inv)

set_option backward.isDefEq.respectTransparency false in
/-- Diagonal comparison from actual projections and the specified open-Hom
unit/counit maps. Every lift is the established finite-product universal lift. -/
def degreeIso (n : ℕ) : (sourceComplex h hc j L J).X n ≅
    (LocalHomDirectImage.pushforward j Rᵐᵒᵖ).obj ((targetComplex h hc j L J).X n) where
  hom := (isLimitOfPreserves (LocalHomDirectImage.pushforward j Rᵐᵒᵖ)
    (LocalHomDiagonalProduct.isLimit h hc X L (restrictedJ j J) n)).lift (toTargetCone h hc j L J n)
  inv := (LocalHomDiagonalProduct.isLimit h hc Y (extendedL j L) J n).lift (toSourceCone h hc j L J n)
  hom_inv_id := by
    apply (LocalHomDiagonalProduct.isLimit h hc Y (extendedL j L) J n).hom_ext
    intro i
    rw [Category.assoc, (LocalHomDiagonalProduct.isLimit h hc Y (extendedL j L) J n).fac]
    change _ ≫ ((LocalHomDirectImage.pushforward j Rᵐᵒᵖ).map
      (NoncommLocalHomComplex.projection h hc X L (restrictedJ j J) n i.as) ≫
        (factorIso h hc j L J n i.as).inv) = 𝟙 _ ≫ _
    rw [← Category.assoc]
    erw [(isLimitOfPreserves (LocalHomDirectImage.pushforward j Rᵐᵒᵖ)
      (LocalHomDiagonalProduct.isLimit h hc X L (restrictedJ j J) n)).fac]
    change (_ ≫ (factorIso h hc j L J n i.as).hom) ≫
      (factorIso h hc j L J n i.as).inv = 𝟙 _ ≫ _
    simp [LocalHomDiagonalProduct.cone]
  inv_hom_id := by
    apply (isLimitOfPreserves (LocalHomDirectImage.pushforward j Rᵐᵒᵖ)
      (LocalHomDiagonalProduct.isLimit h hc X L (restrictedJ j J) n)).hom_ext
    intro i
    rw [Category.assoc, (isLimitOfPreserves (LocalHomDirectImage.pushforward j Rᵐᵒᵖ)
      (LocalHomDiagonalProduct.isLimit h hc X L (restrictedJ j J) n)).fac]
    change _ ≫ (NoncommLocalHomComplex.projection h hc Y (extendedL j L) J n i.as ≫
      (factorIso h hc j L J n i.as).hom) = 𝟙 _ ≫ _
    rw [← Category.assoc]
    erw [(LocalHomDiagonalProduct.isLimit h hc Y (extendedL j L) J n).fac]
    change (_ ≫ (factorIso h hc j L J n i.as).inv) ≫
      (factorIso h hc j L J n i.as).hom = 𝟙 _ ≫ _
    simp [LocalHomDiagonalProduct.cone]

set_option backward.isDefEq.respectTransparency false in
/-- The degree comparison has the prescribed coordinate maps. -/
@[reassoc] theorem degreeIso_hom_projection (n : ℕ) (i : Fin (n + 1)) :
    (degreeIso h hc j L J n).hom ≫ (LocalHomDirectImage.pushforward j Rᵐᵒᵖ).map
      (NoncommLocalHomComplex.projection h hc X L (restrictedJ j J) n i) =
    NoncommLocalHomComplex.projection h hc Y (extendedL j L) J n i ≫
      (factorIso h hc j L J n i).hom :=
  (isLimitOfPreserves (LocalHomDirectImage.pushforward j Rᵐᵒᵖ)
    (LocalHomDiagonalProduct.isLimit h hc X L (restrictedJ j J) n)).fac
      (toTargetCone h hc j L J n) (Discrete.mk i)

set_option backward.isDefEq.respectTransparency false in
/-- Target postcomposition commutes with the comparison, including the last coordinate. -/
theorem degreeIso_hom_targetComponent (n : ℕ) (i : Fin (n + 2)) :
    (degreeIso h hc j L J n).hom ≫ (LocalHomDirectImage.pushforward j Rᵐᵒᵖ).map
      (NoncommLocalHomComplex.targetComponent h hc X L (restrictedJ j J) n i) =
    NoncommLocalHomComplex.targetComponent h hc Y (extendedL j L) J n i ≫
      (factorIso h hc j L J (n + 1) i).hom := by
  by_cases hi : i.val ≤ n
  · simp only [NoncommLocalHomComplex.targetComponent, dif_pos hi, Functor.map_comp]
    rw [← Category.assoc, degreeIso_hom_projection, Category.assoc, Category.assoc]
    have hi' : i.val < n + 1 := by omega
    apply congrArg (fun f ↦ NoncommLocalHomComplex.projection h hc Y (extendedL j L) J n
      ⟨i.val, hi'⟩ ≫ f)
    dsimp only [factorIso, OpenHomRestrictionComparison.iso, extendedL, restrictedJ,
      Functor.mapHomologicalComplex]
    have hn := (OpenHomRestrictionComparison.naturality h hc j (𝟙 (L.X i.val))
      (J.d (n - i.val) (n + 1 - i.val))).symm
    erw [(etaleExtensionByZero j (ModuleCat.{u + 1} R)).map_id (L.X i.val)] at hn
    simpa only [NoncommLocalHom.postcomp] using hn
  · simp [NoncommLocalHomComplex.targetComponent, hi]

set_option backward.isDefEq.respectTransparency false in
/-- Source precomposition commutes with comparison and with its index transport. -/
theorem degreeIso_hom_sourceComponent (n : ℕ) (i : Fin (n + 2)) :
    (degreeIso h hc j L J n).hom ≫ (LocalHomDirectImage.pushforward j Rᵐᵒᵖ).map
      (NoncommLocalHomComplex.sourceComponent h hc X L (restrictedJ j J) n i) =
    NoncommLocalHomComplex.sourceComponent h hc Y (extendedL j L) J n i ≫
      (factorIso h hc j L J (n + 1) i).hom := by
  by_cases hi : 0 < i.val
  · simp only [NoncommLocalHomComplex.sourceComponent, dif_pos hi, Functor.map_comp]
    rw [← Category.assoc, degreeIso_hom_projection, Category.assoc, Category.assoc]
    have hi' : i.val - 1 < n + 1 := by omega
    apply congrArg (fun f ↦ NoncommLocalHomComplex.projection h hc Y (extendedL j L) J n
      ⟨i.val - 1, hi'⟩ ≫ f)
    dsimp only [factorIso, OpenHomRestrictionComparison.iso, extendedL, restrictedJ,
      Functor.mapHomologicalComplex]
    simpa only [eqToHom_map] using
      (OpenHomRestrictionComparison.naturality h hc j (L.d i.val (i.val - 1))
        (eqToHom (congrArg J.X (NoncommLocalHomComplex.sourceIndex n i.val hi)))).symm
  · simp [NoncommLocalHomComplex.sourceComponent, hi]

set_option backward.isDefEq.respectTransparency false in
/-- Naturality in both variables preserves the signed differential components. -/
theorem degreeIso_hom_component (n : ℕ) (i : Fin (n + 2)) :
    (degreeIso h hc j L J n).hom ≫ (LocalHomDirectImage.pushforward j Rᵐᵒᵖ).map
      (NoncommLocalHomComplex.component h hc X L (restrictedJ j J) n i) =
    NoncommLocalHomComplex.component h hc Y (extendedL j L) J n i ≫
      (factorIso h hc j L J (n + 1) i).hom := by
  simp only [NoncommLocalHomComplex.component, Functor.map_add, Functor.map_zsmul,
    Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, degreeIso_hom_targetComponent, degreeIso_hom_sourceComponent]

set_option backward.isDefEq.respectTransparency false in
/-- The degree comparison intertwines the actual finite-product Hom differentials. -/
theorem degreeIso_differential (n : ℕ) :
    (degreeIso h hc j L J n).hom ≫ (LocalHomDirectImage.pushforward j Rᵐᵒᵖ).map
      (NoncommLocalHomComplex.differential h hc X L (restrictedJ j J) n) =
    NoncommLocalHomComplex.differential h hc Y (extendedL j L) J n ≫
      (degreeIso h hc j L J (n + 1)).hom := by
  apply (isLimitOfPreserves (LocalHomDirectImage.pushforward j Rᵐᵒᵖ)
    (LocalHomDiagonalProduct.isLimit h hc X L (restrictedJ j J) (n + 1))).hom_ext
  intro i
  change (_ ≫ (LocalHomDirectImage.pushforward j Rᵐᵒᵖ).map _) ≫
      (LocalHomDirectImage.pushforward j Rᵐᵒᵖ).map
        (NoncommLocalHomComplex.projection h hc X L (restrictedJ j J) (n + 1) i.as) =
    (_ ≫ (degreeIso h hc j L J (n + 1)).hom) ≫
      (LocalHomDirectImage.pushforward j Rᵐᵒᵖ).map
        (NoncommLocalHomComplex.projection h hc X L (restrictedJ j J) (n + 1) i.as)
  rw [Category.assoc, ← Functor.map_comp]
  simp only [NoncommLocalHomComplex.differential, NoncommLocalHomComplex.lift_projection]
  rw [Category.assoc, degreeIso_hom_projection, ← Category.assoc]
  rw [NoncommLocalHomComplex.lift_projection]
  exact degreeIso_hom_component h hc j L J n i.as

/-- Naturality in both variables intertwines the actual signed Hom differentials. -/
def cochainIso : sourceComplex h hc j L J ≅
    ((LocalHomDirectImage.pushforward j Rᵐᵒᵖ).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (targetComplex h hc j L J) :=
  HomologicalComplex.Hom.isoOfComponents (degreeIso h hc j L J) (by
    intro p q hpq
    change p + 1 = q at hpq
    subst q
    change (degreeIso h hc j L J p).hom ≫
        (LocalHomDirectImage.pushforward j Rᵐᵒᵖ).map ((targetComplex h hc j L J).d p (p + 1)) =
      (sourceComplex h hc j L J).d p (p + 1) ≫ (degreeIso h hc j L J (p + 1)).hom
    simpa only [sourceComplex, targetComplex, NoncommLocalHomComplex.complex, CochainComplex.of_d] using
      degreeIso_differential h hc j L J p)

/-- Full integer-cochain comparison representing Rj_*; no degree-zero
concentration or arbitrary comparison package appears. -/
def integerIso : (sourceComplex h hc j L J).extend ComplexShape.embeddingUpNat ≅
    ((LocalHomDirectImage.pushforward j Rᵐᵒᵖ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((targetComplex h hc j L J).extend ComplexShape.embeddingUpNat) :=
  (ComplexShape.embeddingUpNat.extendFunctor _).mapIso (cochainIso h hc j L J) ≪≫
  (ComplexShape.embeddingUpNat.mapAppIso (LocalHomDirectImage.pushforward j Rᵐᵒᵖ)
    (targetComplex h hc j L J)).symm

end OpenHomCochainComparison
