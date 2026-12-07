module

public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import ReasLib.AlgebraicGeometry.RingedSpace.IdealSubobject.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.IdealSubobject.Kernel
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.IdealStalk
public import ReasLib.RingTheory.Ideal.LocallyNilpotent

/-!
# Thickenings of ringed spaces

A morphism of ringed spaces is a thickening when the underlying map is a homeomorphism, the
structure-sheaf map is locally surjective, and the kernel ideal sheaf is locally nilpotent.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

namespace IdealSubobject

/-- A sheaf of ideals on a ringed space is locally nilpotent if every local section is locally
nilpotent. -/
def IsLocallyNilpotent {X : RingedSpace.{u}} (I : X.IdealSubobject) : Prop :=
  ∀ (U : Opens X) (s : X.presheaf.obj (op U)),
    s ∈ SheafOfModules.RingedSite.IdealSheaf.sections I (op U) →
      ∀ (x : X) (hx : x ∈ U), IsNilpotent (X.presheaf.germ U x hx s)

/-- Local nilpotence of an ideal sheaf is equivalent to local nilpotence of every stalk ideal. -/
theorem isLocallyNilpotent_iff {X : RingedSpace.{u}} (I : X.IdealSubobject) :
    I.IsLocallyNilpotent ↔
      ∀ x : X, (idealSheafStalkIdeal I x).IsLocallyNilpotent := by
  have germ_image (U : Opens X) (x : X) (hx : x ∈ U)
      (s : I.toModule.val.obj (op U)) :
      idealSheafStalkToRing I x
          (TopCat.Presheaf.germ I.toModule.val.presheaf U x hx s) =
        X.presheaf.germ U x hx
          (SheafOfModules.Subobject.inclusionApp I (op U) s) := by
    change (unitStalkLinearMap x).hom
      (((stalkModuleFunctor x).map I.arrow).hom
        (TopCat.Presheaf.germ I.toModule.val.presheaf U x hx s)) = _
    have h := SheafOfModules.stalkFunctorOfCommRing_map_germ
      (𝒪 := X.sheaf) I.arrow U x hx s
    exact (congrArg (fun z => (unitStalkLinearMap x).hom z) h).trans
      (SheafOfModules.unitStalkLinearMap_germ x U hx (I.arrow.val.app (op U) s))
  constructor
  · intro h x
    rw [Ideal.isLocallyNilpotent_iff]
    intro r hr
    obtain ⟨s, rfl⟩ := hr
    obtain ⟨U, hx, s, rfl⟩ :=
      TopCat.Presheaf.exists_germ_eq I.toModule.val.presheaf s
    rw [germ_image]
    exact h U _ (SheafOfModules.RingedSite.IdealSheaf.inclusionApp_mem_sections
      I (op U) s) x hx
  · intro h U s hs x hx
    obtain ⟨t, rfl⟩ :=
      (SheafOfModules.RingedSite.IdealSheaf.mem_sections I (op U) s).mp hs
    apply (Ideal.isLocallyNilpotent_iff _).mp (h x)
    exact ⟨TopCat.Presheaf.germ I.toModule.val.presheaf U x hx t, germ_image U x hx t⟩

end IdealSubobject

/-- A morphism of ringed spaces is a thickening if it is a homeomorphism on underlying spaces,
the structure-sheaf map is locally surjective, and the kernel ideal sheaf is locally nilpotent. -/
class IsThickening {X X' : RingedSpace.{u}} (i : X ⟶ X') : Prop where
  /-- The underlying continuous map is an isomorphism of topological spaces. -/
  base_isIso : IsIso i.hom.base
  /-- The structure-sheaf map `i^♯ : 𝒪_{X'} ⟶ i_* 𝒪_X` is locally surjective. -/
  c_locallySurjective : TopCat.Presheaf.IsLocallySurjective i.hom.c
  /-- The kernel of `i^♯` is a locally nilpotent sheaf of ideals. -/
  kernel_locallyNilpotent : (Hom.kernelIdealSubobject i).IsLocallyNilpotent

/-- A ringed-space morphism is a thickening iff it is a homeomorphism on spaces, has locally
surjective structure-sheaf map, and has locally nilpotent kernel ideal. -/
theorem isThickening_iff {X X' : RingedSpace.{u}} (i : X ⟶ X') :
    IsThickening i ↔
      IsIso i.hom.base ∧
        TopCat.Presheaf.IsLocallySurjective i.hom.c ∧
          (Hom.kernelIdealSubobject i).IsLocallyNilpotent := by
  constructor
  · intro h
    exact ⟨h.base_isIso, h.c_locallySurjective, h.kernel_locallyNilpotent⟩
  · rintro ⟨hbase, hsurj, hnil⟩
    exact ⟨hbase, hsurj, hnil⟩

/-- The identity morphism of a ringed space is a thickening. -/
instance IsThickening.id (X : RingedSpace.{u}) : IsThickening (𝟙 X) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · apply (TopCat.Presheaf.isLocallySurjective_iff ((𝟙 X : X ⟶ X).hom.c)).mpr
    intro U t x hx
    refine ⟨U, le_rfl, ⟨t, ?_⟩, hx⟩
    simp
    rfl
  · intro U s hs x hx
    have hk : s ∈ SheafOfModules.RingedSite.KernelIdeal.sectionIdeal
        (Hom.commRingSheafPushforwardMap (𝟙 X)) (op U) :=
      (congrArg (fun J : Ideal (X.presheaf.obj (op U)) => s ∈ J)
        (SheafOfModules.RingedSite.KernelIdeal.sections_eq_sectionIdeal
          (Hom.commRingSheafPushforwardMap (𝟙 X)) (op U))).mp hs
    have hz : s = 0 := by
      change ((𝟙 X : X ⟶ X).hom.c.app (op U)).hom s = 0 at hk
      exact hk
    rw [hz, map_zero]
    exact ⟨1, pow_one 0⟩

/-- The underlying map of a thickening of ringed spaces is a homeomorphism. -/
theorem IsThickening.isHomeomorph_base {X X' : RingedSpace.{u}} (i : X ⟶ X')
    [IsThickening i] : IsHomeomorph i.hom.base := by
  exact (TopCat.isIso_iff_isHomeomorph i.hom.base).mp
    (IsThickening.base_isIso (i := i))

/-- The category of ringed-space thickenings, with commutative squares as morphisms. -/
abbrev Thickening :=
  MorphismProperty.Arrow (@IsThickening : MorphismProperty RingedSpace.{u}) ⊤ ⊤

namespace Thickening

/-- Construct a bundled thickening from a ringed-space morphism carrying the thickening
property. -/
def of {X X' : RingedSpace.{u}} (i : X ⟶ X') [IsThickening i] : Thickening.{u} :=
  MorphismProperty.Arrow.mk i (inferInstance : IsThickening i)

/-- The defining morphism of a bundled thickening constructed by `Thickening.of`. -/
theorem of_hom {X X' : RingedSpace.{u}} (i : X ⟶ X') [IsThickening i] :
    (of i).hom = i := rfl

/-- Construct a morphism of thickenings from its maps on the closed spaces and ambient
spaces, together with their commutative-square equation. -/
def homMk {T U : Thickening.{u}} (f : T.left ⟶ U.left) (f' : T.right ⟶ U.right)
    (w : f ≫ U.hom = T.hom ≫ f') : T ⟶ U :=
  MorphismProperty.Arrow.homMk f f' w

/-- The map on closed spaces of a morphism constructed by `Thickening.homMk`. -/
theorem homMk_left {T U : Thickening.{u}} (f : T.left ⟶ U.left)
    (f' : T.right ⟶ U.right) (w : f ≫ U.hom = T.hom ≫ f') :
    (homMk f f' w).left = f := rfl

/-- The map on ambient spaces of a morphism constructed by `Thickening.homMk`. -/
theorem homMk_right {T U : Thickening.{u}} (f : T.left ⟶ U.left)
    (f' : T.right ⟶ U.right) (w : f ≫ U.hom = T.hom ≫ f') :
    (homMk f f' w).right = f' := rfl

/-- The kernel ideal sheaf of a bundled thickening: `ℐ = Ker(i^♯)` on the source and
`𝒥 = Ker(t^♯)` on the target. -/
noncomputable abbrev ker (T : Thickening.{u}) : T.right.IdealSubobject :=
  Hom.kernelIdealSubobject T.hom

namespace Hom

/-- The commutative-square equation satisfied by a morphism of thickenings. -/
theorem w {T U : Thickening.{u}} (g : T ⟶ U) :
    g.left ≫ U.hom = T.hom ≫ g.right := MorphismProperty.Arrow.w g

/-- A morphism of thickenings is a commutative square of ringed spaces. -/
theorem toCommSq {T U : Thickening.{u}} (g : T ⟶ U) :
    CommSq T.hom g.left g.right U.hom := ⟨(w g).symm⟩

set_option maxHeartbeats 800000 in
/-- The pulled-back kernel `(f')^* 𝒥` factors through `ℐ = Ker(i^♯)` as subobjects of
`𝒪_{X'}`. -/
theorem idealMap_factors {T U : Thickening.{u}} (g : T ⟶ U) :
    (ker T).Factors ((ker U).pullbackMap g.right) := by
  apply CategoryTheory.Limits.kernelSubobject_factors
  apply (RingedSpace.Hom.pullbackPushforwardAdjunction g.right).homEquiv _ _ |>.injective
  simp only [IdealSubobject.pullbackMap, Category.assoc]
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  simp only [RingedSpace.Hom.pullbackPushforwardAdjunction,
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit]
  rw [Adjunction.homEquiv_unit]
  simp only [Functor.map_zero]
  ext openSet localSection
  change T.hom.hom.c.app _
    (g.right.hom.c.app openSet ((ker U).arrow.val.app openSet localSection)) = 0
  have killed : U.hom.hom.c.app openSet
      ((ker U).arrow.val.app openSet localSection) = 0 := by
    exact congrArg (fun morphism => (morphism.val.app openSet).hom localSection)
      (CategoryTheory.Limits.kernelSubobject_arrow_comp
        (SheafOfModules.RingedSite.KernelIdeal.map
          (RingedSpace.Hom.commRingSheafPushforwardMap U.hom)))
  have square := SheafedSpace.congr_hom_app
    (MorphismProperty.Arrow.w g).symm openSet
  rw [SheafedSpace.comp_hom_c_app, SheafedSpace.comp_hom_c_app] at square
  have evaluated := ConcreteCategory.congr_hom square
    ((ker U).arrow.val.app openSet localSection)
  change T.hom.hom.c.app _
      (g.right.hom.c.app openSet ((ker U).arrow.val.app openSet localSection)) =
    T.left.presheaf.map _ (g.left.hom.c.app _
      (U.hom.hom.c.app openSet ((ker U).arrow.val.app openSet localSection))) at evaluated
  rw [killed] at evaluated
  exact evaluated.trans (by
    change (T.left.presheaf.map _).hom
      ((g.left.hom.c.app ((Opens.map U.hom.hom.base).op.obj openSet)).hom 0) = 0
    simp only [map_zero]
    exact map_zero _)

/-- The comparison `(f')^* 𝒥 ⟶ ℐ` induced by `(f')^♯` on the target kernel. -/
noncomputable def idealMap {T U : Thickening.{u}} (g : T ⟶ U) :
    (RingedSpace.Hom.pullback g.right).obj (ker U).toModule ⟶ (ker T).toModule :=
  (ker T).factorThru ((ker U).pullbackMap g.right) (idealMap_factors g)

/-- The comparison `(f')^* 𝒥 ⟶ ℐ` followed by the inclusion of `ℐ` recovers
`(f')^* 𝒥 ⟶ 𝒪_{X'}`. -/
theorem idealMap_arrow {T U : Thickening.{u}} (g : T ⟶ U) :
    idealMap g ≫ (ker T).arrow = (ker U).pullbackMap g.right :=
  Subobject.factorThru_arrow _ _ (idealMap_factors g)

/-- The inverse-image ideal `(f')^{-1} 𝒥` is contained in `ℐ = Ker(i^♯)`. -/
theorem idealMap_le {T U : Thickening.{u}} (g : T ⟶ U) :
    (ker U).pullback g.right ≤ ker T := by
  exact CategoryTheory.Limits.imageSubobject_le _ (idealMap g) (idealMap_arrow g)

end Hom

end Thickening

end AlgebraicGeometry.RingedSpace
