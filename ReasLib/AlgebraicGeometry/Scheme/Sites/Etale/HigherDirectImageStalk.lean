module

public import ReasLib.AlgebraicGeometry.Scheme.Henselization
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.StalkBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Acyclicity
public import ReasLib.CategoryTheory.Sites.HigherDirectImage
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Types

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Functor
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open Opposite

noncomputable section

-- Use the canonical Abelian parent structures consistently in derived functors.
attribute [local instance 1001] CategoryTheory.Abelian.toPreadditive
  CategoryTheory.Preadditive.preadditiveHasZeroMorphisms

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X S : Scheme.{u}} (f : X ⟶ S)
variable (s : GeometricPoint S)
variable (Rsh : Type u) [CommRing Rsh]
variable [Algebra (S.presheaf.stalk s.image) Rsh]
variable [IsStrictHenselizationOf (S.presheaf.stalk s.image) Rsh]

/-- Base change to a chosen intrinsic strict henselization of the Zariski stalk.
To compare with the stalk at the specified geometric point, a compatible model
identification with `etaleLocalRing S s` must also be supplied. -/
abbrev henselizedFiber : Scheme.{u} :=
  pullback f (strictHenselizationMap S s Rsh)

/-- The henselized fibre is the chosen fibre product of `f` with the
strict-henselization map. -/
theorem henselizedFiber_def :
    henselizedFiber f s Rsh = pullback f (strictHenselizationMap S s Rsh) :=
  rfl

/-- The projection `p : X ×_S Spec(Rsh) ⟶ X` of the henselized fibre. -/
def henselizedFiberToX : henselizedFiber f s Rsh ⟶ X :=
  pullback.fst f (strictHenselizationMap S s Rsh)

/-- The projection is the first projection of the chosen fibre product. -/
theorem henselizedFiberToX_def :
    henselizedFiberToX f s Rsh = pullback.fst f (strictHenselizationMap S s Rsh) :=
  rfl

/-- A supplied algebra identification with the actual étale stalk induces an
identification of spectra. Both directions come from the supplied equivalence;
no isomorphism is selected from an existence statement. -/
def henselizationModelSchemeIso
    (model : etaleLocalRing S s ≃ₐ[S.presheaf.stalk s.image] Rsh) :
    strictHenselizationScheme S s Rsh ≅
      strictHenselizationScheme S s (etaleLocalRing S s) :=
  Scheme.Spec.mapIso model.toRingEquiv.toCommRingCatIso.op

/-- The model identification respects the structural maps to the base scheme. -/
theorem henselizationModelSchemeIso_over
    (model : etaleLocalRing S s ≃ₐ[S.presheaf.stalk s.image] Rsh) :
    (henselizationModelSchemeIso s Rsh model).hom ≫
        strictHenselizationMap S s (etaleLocalRing S s) =
      strictHenselizationMap S s Rsh := by
  change Spec.map (CommRingCat.ofHom model.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap (S.presheaf.stalk s.image) (etaleLocalRing S s))) ≫
        S.fromSpecStalk s.image) = _
  rw [← Spec.map_comp_assoc]
  congr 1
  congr 1
  ext a
  exact model.commutes a

set_option backward.isDefEq.respectTransparency false in
/-- Transport from a compatible strict-henselization model to the fiber formed
using the actual étale stalk of the specified geometric point. -/
def henselizedFiberModelIso
    (model : etaleLocalRing S s ≃ₐ[S.presheaf.stalk s.image] Rsh) :
    henselizedFiber f s Rsh ≅ henselizedFiber f s (etaleLocalRing S s) where
  hom := pullback.map _ _ _ _ (𝟙 X)
    (henselizationModelSchemeIso s Rsh model).hom (𝟙 S)
    (by simp) (by simpa using (henselizationModelSchemeIso_over s Rsh model).symm)
  inv := pullback.map _ _ _ _ (𝟙 X)
    (henselizationModelSchemeIso s Rsh model).inv (𝟙 S)
    (by simp) (by
      simpa using
        ((henselizationModelSchemeIso s Rsh model).inv_comp_eq.mpr
          (henselizationModelSchemeIso_over s Rsh model).symm).symm)
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

/-- Compatible model transport preserves the projection to the original scheme. -/
@[reassoc (attr := simp)]
theorem henselizedFiberModelIso_hom_toX
    (model : etaleLocalRing S s ≃ₐ[S.presheaf.stalk s.image] Rsh) :
    (henselizedFiberModelIso f s Rsh model).hom ≫
        henselizedFiberToX f s (etaleLocalRing S s) =
      henselizedFiberToX f s Rsh := by
  exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)

set_option backward.isDefEq.respectTransparency false in
/-- Transport the pointed neighborhood data, including its closed geometric point
and normalized lifts, along the supplied algebra identification. -/
def henselizationModelNeighborhood
    (model : etaleLocalRing S s ≃ₐ[S.presheaf.stalk s.image] Rsh) :
    StrictHenselianNeighborhood s (strictHenselizationMap S s Rsh) where
  closedPoint := StrictHenselization.closedPoint s ≫
    (henselizationModelSchemeIso s Rsh model).inv
  closedPoint_over := by
    rw [Category.assoc, ← henselizationModelSchemeIso_over s Rsh model]
    simp only [Iso.inv_hom_id_assoc]
    exact StrictHenselization.closedPoint_over s
  lift U point := Over.homMk
    ((henselizationModelSchemeIso s Rsh model).hom ≫ StrictHenselization.lift s U point)
    (by change ((henselizationModelSchemeIso s Rsh model).hom ≫
          StrictHenselization.lift s U point) ≫ U.hom = strictHenselizationMap S s Rsh
        rw [Category.assoc, StrictHenselization.lift_over]
        exact henselizationModelSchemeIso_over s Rsh model)
  lift_closedPoint U point := by
    simp only [Over.homMk_left, Category.assoc, Iso.inv_hom_id_assoc]
    exact StrictHenselization.lift_closedPoint s U point
  lift_unique U point other hother := by
    have h := StrictHenselization.lift_unique s U point
      (Over.homMk ((henselizationModelSchemeIso s Rsh model).inv ≫ other.left)
        (by rw [Category.assoc, other.w, ← henselizationModelSchemeIso_over s Rsh model]
            simp
            rfl)) (by
        change StrictHenselization.closedPoint s ≫
          ((henselizationModelSchemeIso s Rsh model).inv ≫ other.left) = point.left
        rw [← Category.assoc]
        exact hother)
    apply Over.OverMorphism.ext
    have hleft : (henselizationModelSchemeIso s Rsh model).inv ≫ other.left =
        StrictHenselization.lift s U point := congrArg Over.Hom.left h
    exact (henselizationModelSchemeIso s Rsh model).inv_comp_eq.mp hleft

/-- Compatible model transport carries the specified closed geometric point. -/
@[simp]
theorem henselizationModelNeighborhood_closedPoint
    (model : etaleLocalRing S s ≃ₐ[S.presheaf.stalk s.image] Rsh) :
    (henselizationModelNeighborhood s Rsh model).closedPoint =
      StrictHenselization.closedPoint s ≫ (henselizationModelSchemeIso s Rsh model).inv := rfl

/-- The normalized neighborhood lifts are transported by the same model identification. -/
@[simp]
theorem henselizationModelNeighborhood_lift_left
    (model : etaleLocalRing S s ≃ₐ[S.presheaf.stalk s.image] Rsh)
    (U : S.Etale) (point : s.toSmallEtalePoint.fiber.obj U) :
    ((henselizationModelNeighborhood s Rsh model).lift U point).left =
      (henselizationModelSchemeIso s Rsh model).hom ≫ StrictHenselization.lift s U point := rfl

section LegacyPullback

variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify (henselizedFiber f s Rsh).smallEtaleTopology AddCommGrpCat.{u}]
variable [HasExt (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasExt (Sheaf (henselizedFiber f s Rsh).smallEtaleTopology AddCommGrpCat.{u})]
variable [HasInjectiveResolutions (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable [Abelian (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable [Abelian (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
variable [Abelian (Sheaf (henselizedFiber f s Rsh).smallEtaleTopology AddCommGrpCat.{u})]
variable [EnoughInjectives (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory (Sheaf S.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory (Sheaf (henselizedFiber f s Rsh).smallEtaleTopology
    AddCommGrpCat.{u})]
variable [HasDerivedCategory AddCommGrpCat.{u}]
variable [(etaleAbelianPushforward f).Additive]
variable [((smallEtalePullback (henselizedFiberToX f s Rsh)).sheafPushforwardContinuous
    AddCommGrpCat.{u} X.smallEtaleTopology
    (henselizedFiber f s Rsh).smallEtaleTopology).IsRightAdjoint]
variable [((smallEtalePullback (henselizedFiberToX f s Rsh)).sheafPullback AddCommGrpCat.{u}
    X.smallEtaleTopology (henselizedFiber f s Rsh).smallEtaleTopology).Additive]
variable [PreservesFiniteLimits
    ((smallEtalePullback (henselizedFiberToX f s Rsh)).sheafPullback AddCommGrpCat.{u}
      X.smallEtaleTopology (henselizedFiber f s Rsh).smallEtaleTopology)]
variable [PreservesFiniteColimits
    ((smallEtalePullback (henselizedFiberToX f s Rsh)).sheafPullback AddCommGrpCat.{u}
      X.smallEtaleTopology (henselizedFiber f s Rsh).smallEtaleTopology)]
variable [(sheafToPresheaf S.smallEtaleTopology AddCommGrpCat.{u} ⋙
    s.toSmallEtalePoint.presheafFiber).Additive]
variable [PreservesFiniteLimits
    (sheafToPresheaf S.smallEtaleTopology AddCommGrpCat.{u} ⋙
      s.toSmallEtalePoint.presheafFiber)]
variable [PreservesFiniteColimits
    (sheafToPresheaf S.smallEtaleTopology AddCommGrpCat.{u} ⋙
      s.toSmallEtalePoint.presheafFiber)]
variable [IsGrothendieckAbelian
    (Sheaf (henselizedFiber f s Rsh).smallEtaleTopology AddCommGrpCat.{u})]
variable [(siteAbelianSectionsFunctor (henselizedFiber f s Rsh).smallEtaleTopology
    (globalEtale (henselizedFiber f s Rsh))).Additive]
variable [Functor.HasRightDerivedFunctor
    (RightDerived.Cochain.toDerived
      (siteAbelianSectionsFunctor (henselizedFiber f s Rsh).smallEtaleTopology
        (globalEtale (henselizedFiber f s Rsh))))
    (HomologicalComplex.quasiIso
      (Sheaf (henselizedFiber f s Rsh).smallEtaleTopology AddCommGrpCat.{u})
      (ComplexShape.up ℤ))]

/-- Inverse image of an abelian étale sheaf along the henselized-fibre projection. -/
def henselizedSheafPullback
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    Sheaf (henselizedFiber f s Rsh).smallEtaleTopology AddCommGrpCat.{u} :=
  ((smallEtalePullback (henselizedFiberToX f s Rsh)).sheafPullback
    AddCommGrpCat.{u} X.smallEtaleTopology
    (henselizedFiber f s Rsh).smallEtaleTopology).obj F

/-- Derived inverse image of an object of `D(X_étale)` along the henselized-fibre projection. -/
noncomputable def henselizedDerivedPullback
    (K : DerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})) :
    DerivedCategory
      (Sheaf (henselizedFiber f s Rsh).smallEtaleTopology AddCommGrpCat.{u}) :=
  ((smallEtalePullback (henselizedFiberToX f s Rsh)).sheafPullback
    AddCommGrpCat.{u} X.smallEtaleTopology
    (henselizedFiber f s Rsh).smallEtaleTopology).mapDerivedCategory.obj K

/-- Derived étale global sections on the henselized fibre. -/
noncomputable def henselizedDerivedGlobalSections :
    DerivedCategory
      (Sheaf (henselizedFiber f s Rsh).smallEtaleTopology AddCommGrpCat.{u}) ⥤
      DerivedCategory AddCommGrpCat.{u} :=
  RightDerived.Cochain.functor
    (siteAbelianSectionsFunctor (henselizedFiber f s Rsh).smallEtaleTopology
      (globalEtale (henselizedFiber f s Rsh)))

end LegacyPullback

/-- Canonical comparison from the derived stalk to derived sections on a compatible
strict-henselization model. Both the closed point and the neighborhood lifts are
transported using `model`; the cochain map is restriction of sections. -/
def derivedPushforwardStalkComparison
    (model : etaleLocalRing S s ≃ₐ[S.presheaf.stalk s.image] Rsh)
    (K : DerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})) :=
  (Derived.pointedDirectImageDerivedSections f (henselizedFiberToX f s Rsh)
    (pullback.snd f (strictHenselizationMap S s Rsh)) (strictHenselizationMap S s Rsh)
    (pullback.condition ..) s (henselizationModelNeighborhood s Rsh model)).app K

/-- The integer-degree comparison is induced by the same derived comparison,
using exactness of the geometric stalk to commute it with cohomology. -/
def derivedHigherDirectImageStalkComparison
    (model : etaleLocalRing S s ≃ₐ[S.presheaf.stalk s.image] Rsh)
    (K : DerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})) (n : ℤ) :=
  ((etaleStalkExact s).homologyIso ((Derived.directImage f).obj K) n).inv ≫
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} n).map
      (derivedPushforwardStalkComparison f s Rsh model K)

/-- For a sheaf in degree zero, the comparison is the degree-`n` cohomology of
`derivedPushforwardStalkComparison`. Its source is the stalk of the canonical
higher-direct-image owner `Derived.higherDirectImage`; its target computes
étale cohomology with inverse-image coefficients. -/
def higherDirectImageStrictHenselianComparison
    (model : etaleLocalRing S s ≃ₐ[S.presheaf.stalk s.image] Rsh)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (n : ℕ) :=
  derivedHigherDirectImageStalkComparison f s Rsh model
    ((DerivedCategory.singleFunctor
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) 0).obj F) (n : ℤ)

/-- For bounded-below coefficients the canonical map from the derived stalk to
derived global sections of the strict-henselian base change is invertible (03Q9).
The target uses the canonical unbounded sections owner, viewed in `D(Ab)`. -/
theorem derivedPushforward_stalk_eq_derivedGlobalSections
    (model : etaleLocalRing S s ≃ₐ[S.presheaf.stalk s.image] Rsh)
    [QuasiCompact f] [QuasiSeparated f]
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})) :
    IsIso (derivedPushforwardStalkComparison f s Rsh model K.obj) := sorry

set_option backward.isDefEq.respectTransparency false in
/-- For bounded-below coefficients, all integer-degree comparisons are induced
by the same derived neighborhood-restriction map and are invertible (03Q9). -/
theorem derivedHigherDirectImage_stalk_eq_etaleCohomology
    (model : etaleLocalRing S s ≃ₐ[S.presheaf.stalk s.image] Rsh)
    [QuasiCompact f] [QuasiSeparated f]
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}))
    (n : ℤ) :
    IsIso (derivedHigherDirectImageStalkComparison f s Rsh model K.obj n) := by
  letI := derivedPushforward_stalk_eq_derivedGlobalSections f s Rsh model K
  unfold derivedHigherDirectImageStalkComparison
  infer_instance

/-- The canonical stalk/strict-henselian cohomology comparison for a sheaf is
invertible for a quasi-compact quasi-separated morphism (03Q9). -/
theorem higherDirectImage_stalk_eq_etaleCohomology
    (model : etaleLocalRing S s ≃ₐ[S.presheaf.stalk s.image] Rsh)
    [QuasiCompact f] [QuasiSeparated f]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    IsIso (higherDirectImageStrictHenselianComparison f s Rsh model F n) := by
  exact derivedHigherDirectImage_stalk_eq_etaleCohomology f s Rsh model
    ((DerivedCategory.Plus.singleFunctor
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) 0).obj F) (n : ℤ)

end AlgebraicGeometry.Scheme.Etale

end
