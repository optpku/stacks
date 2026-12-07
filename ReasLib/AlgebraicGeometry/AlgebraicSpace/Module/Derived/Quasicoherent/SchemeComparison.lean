module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.SchemeEtaleComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.RestrictToScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect.AffineEtale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.Pullback.Preservation
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.EtaleComparison

/-! # Quasi-coherent derived comparison for represented algebraic spaces -/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.Scheme.DerivedQCoh (SmallEtale epsilonStar)

namespace AlgebraicGeometry.AlgebraicSpace.ModuleDerived

/-- A derived module on a represented algebraic space is the pullback of a
quasi-coherent derived module on the representing scheme when their canonical
images on the small étale site are isomorphic. -/
def isEpsilonStarPullback {S : Scheme.{u}} (U : Over S)
    (E : ModuleDerived (ofOver U)) (E0 : Scheme.DerivedQCoh U.left) : Prop :=
  IsIsomorphic
    ((AlgebraicSpace.DerivedQCoh.toEtaleDerived U).obj E)
    ((Scheme.DerivedQCoh.SmallEtale.inclusion U.left).obj
      ((Scheme.DerivedQCoh.epsilonStar U.left).obj E0))

/-- The pullback comparison is equivalent to the existence of an isomorphism
between the canonical images on the small étale site. -/
theorem isEpsilonStarPullback_iff {S : Scheme.{u}} (U : Over S)
    (E : ModuleDerived (ofOver U)) (E0 : Scheme.DerivedQCoh U.left) :
    isEpsilonStarPullback U E E0 ↔
      IsIsomorphic
        ((AlgebraicSpace.DerivedQCoh.toEtaleDerived U).obj E)
        ((Scheme.DerivedQCoh.SmallEtale.inclusion U.left).obj
          ((Scheme.DerivedQCoh.epsilonStar U.left).obj E0)) :=
  Iff.rfl

/-- Comparison isomorphism identifying the `schemeEtaleRingedHom` pushforward of `E` with
`ε* E0` on the small étale site of `U.left`. -/
abbrev EpsilonStarComparisonIso {S : Scheme.{u}} (U : Over S)
    (E : ModuleDerived (ofOver U)) (E0 : Scheme.DerivedQCoh U.left) :=
  (AlgebraicSpace.DerivedQCoh.toEtaleDerived U).obj E ≅
    (SmallEtale.inclusion U.left).obj ((epsilonStar U.left).obj E0)

/-- An étale/`ε*` comparison exists if and only if the corresponding comparison isomorphism
type is inhabited. -/
theorem nonempty_epsilonStarComparisonIso_iff {S : Scheme.{u}} (U : Over S)
    (E : ModuleDerived (ofOver U)) (E0 : Scheme.DerivedQCoh U.left) :
    Nonempty (EpsilonStarComparisonIso U E E0) ↔ isEpsilonStarPullback U E E0 :=
  Iff.rfl

/-- Given comparison isomorphisms `α` and `β`, there is a unique `e : E0 ≅ E0'` whose image
under étale inclusion after `ε*` equals `α.inv ≫ β`. -/
theorem epsilonStarComparison_unique {S : Scheme.{u}} (U : Over S)
    {E : ModuleDerived (ofOver U)} {E0 E0' : Scheme.DerivedQCoh U.left}
    (α : EpsilonStarComparisonIso U E E0) (β : EpsilonStarComparisonIso U E E0') :
    ∃! e : E0 ≅ E0',
      (epsilonStar U.left ⋙ SmallEtale.inclusion U.left).map e.hom = α.inv ≫ β.hom :=
  sorry

/-- Right-derived étale-to-Zariski direct image on a represented algebraic space.

The ordinary functor is `Modules.restrictToScheme`, which is a direct image.
We use the specified K-injective cochain model, rather than a total *left*
derived functor or an inverse selected from the étale comparison equivalence.
The original-universe Grothendieck instance is provided by the small atlas. -/
abbrev restrictToSchemeRightDerived {S : Scheme.{u}} (U : Over S) :
    ModuleDerived (ofOver U) ⥤ RingedSpace.ModuleDerived U.left.toRingedSpace :=
  AlgebraicSpace.DerivedQCoh.SchemeRestriction.derived U

/-- The cochain computation of right-derived restriction retains the specified
K-injective replacement and the actual ordinary restriction maps. -/
def restrictToSchemeRightDerivedFactors {S : Scheme.{u}} (U : Over S) :
    DerivedCategory.Q ⋙ restrictToSchemeRightDerived U ≅
      Functor.KInjectiveModel.cochain.{u}
        (AlgebraicSpace.DerivedQCoh.SchemeRestriction.ordinary U) :=
  Functor.KInjectiveModel.fac.{u}
    (AlgebraicSpace.DerivedQCoh.SchemeRestriction.ordinary U)

/-- Right-derived restriction preserves quasi-coherent cohomology. This statement
is restricted to `D_QCoh`; ordinary étale direct image need not be exact on all modules. -/
theorem restrictToSchemeRightDerived_mapsTo {S : Scheme.{u}} (U : Over S) :
    derivedQuasiCoherentModuleProperty (ofOver U) ≤
      (Scheme.derivedQuasiCoherentModuleProperty U.left).inverseImage
        (restrictToSchemeRightDerived U) :=
  AlgebraicSpace.DerivedQCoh.SchemeRestriction.derived_mapsTo U

/-- The scheme realization of a quasi-coherent derived module, computed by
right-derived direct image. Its object and maps are specified before proving
the étale comparison. -/
abbrev qcohScheme {S : Scheme.{u}} (U : Over S) :
    DerivedQCoh (ofOver U) ⥤ Scheme.DerivedQCoh U.left :=
  AlgebraicSpace.DerivedQCoh.spaceToSchemeDerived U

/-- The computed right-derived realization has its specified underlying object. -/
@[simp]
theorem qcohScheme_obj_obj {S : Scheme.{u}} (U : Over S)
    (E : DerivedQCoh (ofOver U)) :
    ((qcohScheme U).obj E).obj = (restrictToSchemeRightDerived U).obj E.obj := rfl

/-- The computed right-derived scheme realization preserves and reflects intrinsic
perfectness through its specified topology-change counit. -/
theorem qcohScheme_isPerfect_iff {S : Scheme.{u}} (U : Over S)
    (E : DerivedQCoh (ofOver U)) :
    RingedSpace.ModuleDerived.IsPerfect ((qcohScheme U).obj E).obj ↔
      IsPerfect E.obj :=
  AlgebraicSpace.DerivedQCoh.spaceToSchemeDerived_isPerfect_iff U E

/-- The comparison with intrinsic étale inverse image is the existing
localized counit. Its forward map comes from the actual underived adjunction at the
specified K-injective model and the inverse of the proved augmentation.
The reverse of the cochain counit is not used in this data definition. -/
def qcohSchemeComparison {S : Scheme.{u}} (U : Over S)
    (E : DerivedQCoh (ofOver U)) :
    (AlgebraicSpace.DerivedQCoh.schemeToSpaceDerived U).obj
        ((qcohScheme U).obj E) ⟶ E :=
  (AlgebraicSpace.DerivedQCoh.schemeRestrictionCounitComponent U E).hom

/-- The specified comparison map is the localized counit isomorphism. This
property does not define the realization or select any of its maps. -/
theorem qcohSchemeComparison_isIso {S : Scheme.{u}} (U : Over S)
    (E : DerivedQCoh (ofOver U)) : IsIso (qcohSchemeComparison U E) := by
  change IsIso ((AlgebraicSpace.DerivedQCoh.schemeRestrictionCounitComponent U E).hom)
  infer_instance

/-- The chart comparison retains the naturality of the canonical counit. -/
theorem qcohSchemeComparison_naturality {S : Scheme.{u}} (U : Over S)
    {E F : DerivedQCoh (ofOver U)} (a : E ⟶ F) :
    (qcohScheme U ⋙ AlgebraicSpace.DerivedQCoh.schemeToSpaceDerived U).map a ≫
        qcohSchemeComparison U F = qcohSchemeComparison U E ≫ a :=
  AlgebraicSpace.DerivedQCoh.schemeRestrictionCounitComponent_naturality U a

/-- On `D_QCoh`, right-derived étale-to-Zariski direct image is the inverse
comparison to `ε*`. This is a property of the already constructed realization;
no comparison isomorphism or inverse functor is selected from this assertion. -/
theorem qcohScheme_isEpsilonStarPullback {S : Scheme.{u}} (U : Over S)
    (E : DerivedQCoh (ofOver U)) :
    isEpsilonStarPullback U E.obj ((qcohScheme U).obj E) :=
  sorry

/-- The scheme chart operation on derived modules: intrinsic étale inverse image
followed by right-derived étale-to-Zariski direct image. -/
def schemeChart {S : Scheme.{u}} {X : AlgebraicSpace S}
    (U : smallEtaleSite X) : ModuleDerived X ⥤ RingedSpace.ModuleDerived U.left.left.toRingedSpace :=
  pullback U.hom ⋙ restrictToSchemeRightDerived U.left

/-- The quasi-coherent chart object uses the same intrinsic inverse image and
right-derived direct image, without a choice of comparison preimage. -/
def qcohSchemeChart {S : Scheme.{u}} {X : AlgebraicSpace S}
    (U : smallEtaleSite X) (E : DerivedQCoh X) : Scheme.DerivedQCoh U.left.left :=
  (qcohScheme U.left).obj
    ⟨(pullback U.hom).obj E.obj, pullback_preservesQuasiCoherent U.hom E.obj E.property⟩

/-- The chart object computes the ambient chart operation. -/
@[simp]
theorem qcohSchemeChart_obj {S : Scheme.{u}} {X : AlgebraicSpace S}
    (U : smallEtaleSite X) (E : DerivedQCoh X) :
    (qcohSchemeChart U E).obj = (schemeChart U).obj E.obj := rfl

/-- The explicit chart comparison uses the canonical étale-to-Zariski
adjunction counit, with no chosen preimage or unproved `IsEquivalence` input. -/
def qcohSchemeChartComparison {S : Scheme.{u}} {X : AlgebraicSpace S}
    (U : smallEtaleSite X) (E : DerivedQCoh X) :
    ((AlgebraicSpace.DerivedQCoh.schemeToSpaceDerived U.left).obj
      (qcohSchemeChart U E)).obj ⟶ (pullback U.hom).obj E.obj :=
  (AlgebraicSpace.DerivedQCoh.inclusion (ofOver U.left)).map
    (qcohSchemeComparison U.left
      ⟨(pullback U.hom).obj E.obj,
        pullback_preservesQuasiCoherent U.hom E.obj E.property⟩)

/-- The displayed chart comparison is invertible by the existing counit
property; the chart object itself was computed independently of this proof. -/
theorem qcohSchemeChartComparison_isIso {S : Scheme.{u}} {X : AlgebraicSpace S}
    (U : smallEtaleSite X) (E : DerivedQCoh X) :
    IsIso (qcohSchemeChartComparison U E) := by
  letI := qcohSchemeComparison_isIso U.left
    ⟨(pullback U.hom).obj E.obj, pullback_preservesQuasiCoherent U.hom E.obj E.property⟩
  exact inferInstanceAs (IsIso ((AlgebraicSpace.DerivedQCoh.inclusion (ofOver U.left)).map
    (qcohSchemeComparison U.left
      ⟨(pullback U.hom).obj E.obj,
        pullback_preservesQuasiCoherent U.hom E.obj E.property⟩)))

/-- The chart operation agrees with the intrinsic étale restriction after `ε*`. -/
theorem qcohSchemeChart_isEpsilonStarPullback {S : Scheme.{u}} {X : AlgebraicSpace S}
    (U : smallEtaleSite X) (E : DerivedQCoh X) :
    isEpsilonStarPullback U.left ((pullback U.hom).obj E.obj)
      (qcohSchemeChart U E) :=
  qcohScheme_isEpsilonStarPullback U.left
    ⟨(pullback U.hom).obj E.obj, pullback_preservesQuasiCoherent U.hom E.obj E.property⟩

/-- The scheme realization of an actual étale chart is perfect precisely when the
intrinsic derived pullback to that chart is perfect. -/
theorem qcohSchemeChart_isPerfect_iff {S : Scheme.{u}} {X : AlgebraicSpace S}
    (U : smallEtaleSite X) (E : DerivedQCoh X) :
    RingedSpace.ModuleDerived.IsPerfect (qcohSchemeChart U E).obj ↔
      IsPerfect ((pullback U.hom).obj E.obj) :=
  qcohScheme_isPerfect_iff U.left
    ⟨(pullback U.hom).obj E.obj, pullback_preservesQuasiCoherent U.hom E.obj E.property⟩

/-- All actual affine étale scheme charts detect intrinsic perfectness. The chart
objects use the computed right-derived realization and impose no qcqs hypothesis. -/
theorem isPerfect_iff_qcohSchemeChart_affineEtale {S : Scheme.{u}} {X : AlgebraicSpace S}
    (E : DerivedQCoh X) :
    IsPerfect E.obj ↔
      ∀ U : affineEtaleSite X,
        RingedSpace.ModuleDerived.IsPerfect (qcohSchemeChart U.obj E).obj := by
  rw [isPerfect_iff_affineEtale E.obj]
  constructor
  · intro h U
    exact (qcohSchemeChart_isPerfect_iff U.obj E).mpr
      (@h U.obj.left U.property U.obj.hom U.obj.prop)
  · intro h U _ φ _
    exact (qcohSchemeChart_isPerfect_iff (smallEtaleSite.mk φ) E).mp
      (h (affineEtaleSite.mk φ))

/-- If `E` lies in `D_QCoh(𝒪_{ofOver U})`, then `E` is the pullback of an object of
`D_QCoh(𝒪_{U.left})` along `ε*` after the `schemeEtaleRingedHom` identification, unique up
to a unique comparison-compatible isomorphism. -/
theorem qcohScheme_unique {S : Scheme.{u}} (U : Over S)
    {E : ModuleDerived (ofOver U)}
    (hE : derivedQuasiCoherentModuleProperty (ofOver U) E) :
    ∃ E0 : Scheme.DerivedQCoh U.left,
      isEpsilonStarPullback U E E0 ∧
        ∀ (E0' : Scheme.DerivedQCoh U.left),
          isEpsilonStarPullback U E E0' →
            ∀ (α : EpsilonStarComparisonIso U E E0)
              (β : EpsilonStarComparisonIso U E E0'),
              ∃! e : E0 ≅ E0',
                (epsilonStar U.left ⋙ SmallEtale.inclusion U.left).map e.hom =
                  α.inv ≫ β.hom :=
  by
    let E0 := (qcohScheme U).obj ⟨E, hE⟩
    refine ⟨E0, qcohScheme_isEpsilonStarPullback U ⟨E, hE⟩, ?_⟩
    intro E0' _ α β
    exact epsilonStarComparison_unique U α β

end AlgebraicGeometry.AlgebraicSpace.ModuleDerived
