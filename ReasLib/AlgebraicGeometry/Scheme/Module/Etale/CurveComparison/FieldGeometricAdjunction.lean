module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FieldModuleDescent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommGeometricSource
public import ReasLib.CategoryTheory.Adjunction.HomotopyCategory

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
open AlgebraicGeometry.Scheme.AmbientAssociatedSheaf
noncomputable section
universe u

namespace FieldGeometricAdjunction
variable {k : Type u} [Field k]
variable (R : Type (u + 1)) [Ring R]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} R)]
variable [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} R),
    (smallEtalePullback f).op.HasLeftKanExtension F]
variable (X : SchemeOverField k) [CompactSpace X.left] [QuasiSeparatedSpace X.left]

/-- The actual arithmetic direct image to the field's etale site. -/
def directImage := (smallEtalePullback X.hom).sheafPushforwardContinuous
  (ModuleCat.{u + 1} R) (Spec (.of k)).smallEtaleTopology X.left.smallEtaleTopology

/-- Pull a Galois module back via its concrete field sheaf. -/
def pullback := FieldModuleDescent.inverse k R ⋙ NoncommGeometricSource.modulePullback R X.hom

/-- The actual etale object over X obtained from a field-etale neighborhood. -/
abbrev pulledObject (U : (Spec (.of k)).Etale) := (smallEtalePullback X.hom).obj U

set_option backward.isDefEq.respectTransparency false in
/-- The pointing over kbar gives a specified map from Xbar to that etale object. -/
def pointedLift (U : (Spec (.of k)).Etale) (x : (FieldModuleDescent.point k).fiber.obj U) :
    geometricBaseChange X ⟶ (pulledObject X U).left :=
  pullback.lift (FieldExtension.toBase k (AlgebraicClosure k) X.hom ≫ x.left)
    (geometricToArithmeticHom X) (by
      have hx : x.left ≫ U.hom = FieldModuleDescent.pointHom k := Over.w x
      rw [Category.assoc, hx]
      exact pullback.condition.symm)

set_option backward.isDefEq.respectTransparency false in
/-- The same pointing as a section of the geometrically pulled-back etale object. -/
def pointedSection (U : (Spec (.of k)).Etale) (x : (FieldModuleDescent.point k).fiber.obj U) :
    AlgebraicGeometry.Scheme.Etale.globalEtale (geometricBaseChange X) ⟶
      (smallEtalePullback (geometricToArithmeticHom X)).obj (pulledObject X U) :=
  MorphismProperty.Over.homMk
    (pullback.lift (pointedLift X U x) (𝟙 (geometricBaseChange X)) (by
      change pointedLift X U x ≫ pullback.snd U.hom X.hom =
        𝟙 (geometricBaseChange X) ≫ geometricToArithmeticHom X
      simpa only [pointedLift, pullback.lift_snd, Category.id_comp]))
    (by exact pullback.lift_snd _ _ _)

omit [CompactSpace X.left] [QuasiSeparatedSpace X.left] in
set_option backward.isDefEq.respectTransparency false in
/-- Refining a pointed field neighbourhood refines the same geometric lift. -/
theorem pointedLift_naturality {U V : (Spec (.of k)).Etale} (f : U ⟶ V)
    (x : (FieldModuleDescent.point k).fiber.obj U) :
    pointedLift X U x ≫ ((smallEtalePullback X.hom).map f).left =
      pointedLift X V ((FieldModuleDescent.point k).fiber.map f x) := by
  apply pullback.hom_ext
  · simp [pointedLift, Category.assoc]
    rfl
  · simp [pointedLift]

omit [CompactSpace X.left] [QuasiSeparatedSpace X.left] in
set_option backward.isDefEq.respectTransparency false in
/-- The geometric section is compatible with refinement of pointed neighbourhoods. -/
theorem pointedSection_naturality {U V : (Spec (.of k)).Etale} (f : U ⟶ V)
    (x : (FieldModuleDescent.point k).fiber.obj U) :
    pointedSection X U x ≫
        (smallEtalePullback (geometricToArithmeticHom X)).map
          ((smallEtalePullback X.hom).map f) =
      pointedSection X V ((FieldModuleDescent.point k).fiber.map f x) := by
  apply MorphismProperty.Over.Hom.ext
  change (pointedSection X U x).left ≫
      ((smallEtalePullback (geometricToArithmeticHom X)).map
        ((smallEtalePullback X.hom).map f)).left = _
  apply pullback.hom_ext <;>
    simp [pointedSection, Category.assoc]
  exact pointedLift_naturality X f x

/-- Pull a section through the actual inverse-image unit and then restrict
along the specified geometric section. -/
def sectionMap (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} R))
    (U : (Spec (.of k)).Etale) (x : (FieldModuleDescent.point k).fiber.obj U) :
    ((directImage R X).obj F).obj.obj (op U) ⟶
      ((NoncommGeometricSource.sectionAction R X).obj F).V :=
  (((smallEtalePullback_sheafAdjunction (geometricToArithmeticHom X)
      (ModuleCat.{u + 1} R)).unit.app F).hom.app (op (pulledObject X U))) ≫
    ((NoncommGeometricSource.modulePullback R (geometricToArithmeticHom X)).obj F).obj.map
      (pointedSection X U x).op

omit [CompactSpace X.left] [QuasiSeparatedSpace X.left] in
set_option backward.isDefEq.respectTransparency false in
/-- Pullback of sections is compatible with the actual pointed-neighbourhood maps. -/
theorem sectionMap_naturality
    (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} R))
    {U V : (Spec (.of k)).Etale} (f : U ⟶ V)
    (x : (FieldModuleDescent.point k).fiber.obj U) :
    ((directImage R X).obj F).obj.map f.op ≫ sectionMap R X F U x =
      sectionMap R X F V ((FieldModuleDescent.point k).fiber.map f x) := by
  let G := (NoncommGeometricSource.modulePullback R (geometricToArithmeticHom X)).obj F
  let η : F.obj ⟶ (smallEtalePullback (geometricToArithmeticHom X)).op ⋙ G.obj :=
    ((smallEtalePullback_sheafAdjunction (geometricToArithmeticHom X)
      (ModuleCat.{u + 1} R)).unit.app F).hom
  have h := η.naturality (((smallEtalePullback X.hom).map f).op)
  change F.obj.map ((smallEtalePullback X.hom).map f).op ≫
      (η.app (op (pulledObject X U)) ≫ G.obj.map (pointedSection X U x).op) =
    η.app (op (pulledObject X V)) ≫
      G.obj.map (pointedSection X V ((FieldModuleDescent.point k).fiber.map f x)).op
  rw [← Category.assoc, h, Category.assoc]
  change η.app (op (pulledObject X V)) ≫
      (G.obj.map ((smallEtalePullback (geometricToArithmeticHom X)).map
        ((smallEtalePullback X.hom).map f)).op ≫
          G.obj.map (pointedSection X U x).op) = _
  rw [← Functor.map_comp]
  exact congrArg (fun s ↦ η.app (op (pulledObject X V)) ≫ G.obj.map s.op)
    (pointedSection_naturality X f x)

/-- Actual filtered-stalk map from the arithmetic direct image to geometric sections. -/
def stalkMap (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} R)) :
    ((FieldModuleDescent.forward k R).obj ((directImage R X).obj F)).obj.V ⟶
      ((NoncommGeometricSource.sectionAction R X).obj F).V :=
  (FieldModuleDescent.point k).presheafFiberDesc (sectionMap R X F)
    (by intro U V f x; exact sectionMap_naturality R X F f x)

omit [CompactSpace X.left] [QuasiSeparatedSpace X.left] in
/-- On every specified neighbourhood germ, the comparison is the original
inverse-image unit followed by restriction along its geometric section. -/
@[reassoc (attr := simp)]
theorem toPresheafFiber_stalkMap
    (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} R))
    (U : (Spec (.of k)).Etale) (x : (FieldModuleDescent.point k).fiber.obj U) :
    (FieldModuleDescent.point k).toPresheafFiber U x ((directImage R X).obj F).obj ≫
        stalkMap R X F = sectionMap R X F U x := by
  exact (FieldModuleDescent.point k).toPresheafFiber_presheafFiberDesc
    (sectionMap R X F) (by intro U V f x; exact sectionMap_naturality R X F f x) U x

omit [CompactSpace X.left] [QuasiSeparatedSpace X.left] in
/-- The algebraic-closure action has no extra automorphisms over the purely
inseparable part. Thus it factors through restriction to the separable
closure, even when `k` is imperfect. -/
theorem sectionAction_purelyInseparable_invariant
    (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} R))
    {σ τ : Gal(AlgebraicClosure k/k)}
    (hστ : (AlgEquiv.restrictNormalHom (F := k)
      (K₁ := AlgebraicClosure k) (separableClosure k (AlgebraicClosure k))) σ =
      (AlgEquiv.restrictNormalHom (F := k)
        (K₁ := AlgebraicClosure k) (separableClosure k (AlgebraicClosure k))) τ) :
    ((NoncommGeometricSource.sectionAction R X).obj F).ρ σ =
      ((NoncommGeometricSource.sectionAction R X).obj F).ρ τ := by
  have hστ' : σ = τ := by
    apply AlgEquiv.coe_toAlgHom_injective
    apply IsPurelyInseparable.injective_restrictDomain
      (separableClosure k (AlgebraicClosure k)) (AlgebraicClosure k) k (AlgebraicClosure k)
    ext x
    exact (AlgEquiv.restrictNormal_commutes σ _ x).symm.trans
      ((congrArg (fun f ↦ ((f x : separableClosure k (AlgebraicClosure k)) : AlgebraicClosure k))
        hστ).trans (AlgEquiv.restrictNormal_commutes τ _ x))
  subst τ
  rfl

/-- Named prove-only obligation for RL-8414. The qcqs finite-separable
extension continuity theorem must identify the canonical germ map
`toPresheafFiber_stalkMap` with the filtered-colimit comparison and prove
that this specified `stalkMap` is invertible. The separate
`sectionAction_purelyInseparable_invariant` theorem records the
purely-inseparable step, so this obligation cannot assume a perfect base
field. -/
theorem stalkMap_isIso_of_qcqs_finite_extension_continuity
    (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} R)) :
    IsIso (stalkMap R X F) := by sorry

/-- Galois compatibility follows by moving the same pointing on both sides. -/
theorem stalkMap_equivariant (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} R))
    (σ : Gal(AlgebraicClosure k/k)) :
    (((FieldModuleDescent.forward k R).obj ((directImage R X).obj F)).obj.ρ σ) ≫ stalkMap R X F =
      stalkMap R X F ≫ ((NoncommGeometricSource.sectionAction R X).obj F).ρ σ := by sorry

/-- The comparison is the displayed section-pullback/stalk map, naturally in F. -/
def comparison : directImage R X ⋙ FieldModuleDescent.forward k R ⟶
    NoncommGeometricSource.discreteSections R X where
  app F := ObjectProperty.homMk { hom := stalkMap R X F, comm := stalkMap_equivariant R X F }
  naturality := by sorry

/-- Prove-only obligation (RL-8414): invertibility of this specified degree-zero
base-change map. The remaining proof must identify `toPresheafFiber_stalkMap`
with qcqs finite separable-extension continuity, then use invariance under the
purely inseparable extension from the separable closure to the algebraic closure.
No perfectness assumption on `k` is imposed. -/
instance comparison_isIso : IsIso (comparison R X) := by
  letI : ∀ F, IsIso ((comparison R X).app F) := fun F => by
    letI : IsIso (stalkMap R X F) :=
      stalkMap_isIso_of_qcqs_finite_extension_continuity R X F
    apply (ObjectProperty.isIso_hom_iff ((comparison R X).app F)).mp
    letI : IsIso (((comparison R X).app F).hom.hom) := by
      change IsIso (stalkMap R X F)
      infer_instance
    infer_instance
  exact NatIso.isIso_of_isIso_app (comparison R X)

/-- The geometric-sections adjunction is the field germ/evaluation adjunction
composed with actual etale pullback, then the specified base-change comparison. -/
def adjunction : pullback R X ⊣ NoncommGeometricSource.discreteSections R X :=
  Adjunction.ofNatIsoRight
    ((FieldModuleDescent.equivalence k R).symm.toAdjunction.comp
      (smallEtalePullback_sheafAdjunction X.hom (ModuleCat.{u + 1} R)))
    (@asIso _ _ _ _ (comparison R X) (comparison_isIso R X))

/-- Pointwise linear maps and exact module pullback make the concrete left adjoint additive. -/
instance pullback_additive : (pullback R X).Additive := by sorry

/-- Apply the actual germ/evaluation adjunction termwise to cochains. -/
def cochainAdjunction :=
  (adjunction R X).mapHomologicalComplexAdjunction (ComplexShape.up ℤ)

/-- Convert a specified Galois-equivariant section-complex map to its actual
arithmetic sheaf map. This is the bridge used by the enhanced evaluation. -/
def adjointCochainMap
    {P : CochainComplex (DiscreteModuleCat R Gal(AlgebraicClosure k/k)) ℤ}
    {J : CochainComplex (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} R)) ℤ}
    (f : P ⟶ ((NoncommGeometricSource.discreteSections R X).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj J) :
    ((pullback R X).mapHomologicalComplex (ComplexShape.up ℤ)).obj P ⟶ J :=
  ((cochainAdjunction R X).homEquiv P J).symm f

/-- Its components are the specified pullback map followed by the specified counit. -/
theorem adjointCochainMap_component
    {P : CochainComplex (DiscreteModuleCat R Gal(AlgebraicClosure k/k)) ℤ}
    {J : CochainComplex (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} R)) ℤ}
    (f : P ⟶ ((NoncommGeometricSource.discreteSections R X).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj J) (i : ℤ) :
    (adjointCochainMap R X f).f i = (pullback R X).map (f.f i) ≫
      (adjunction R X).counit.app (J.X i) := by sorry

/-- Explicit zero-extension comparison for actual arithmetic sheaf resolutions.
In nonnegative degree use the extension identifications; in negative degree use zero. -/
def sectionsExtensionMap
    (J : CochainComplex (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} R)) ℕ) :
    (((NoncommGeometricSource.discreteSections R X).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj J).extend ComplexShape.embeddingUpNat ⟶
    ((NoncommGeometricSource.discreteSections R X).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (J.extend ComplexShape.embeddingUpNat) where
  f i := if h : 0 ≤ i then
      ((((NoncommGeometricSource.discreteSections R X).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj J).extendXIso ComplexShape.embeddingUpNat
          (i := i.toNat) (i' := i) (by simp [Int.toNat_of_nonneg h])).hom ≫
      (NoncommGeometricSource.discreteSections R X).map
        (J.extendXIso ComplexShape.embeddingUpNat
          (i := i.toNat) (i' := i) (by simp [Int.toNat_of_nonneg h])).inv
    else 0
  comm' := by sorry

/-- Apply the actual adjunction to a specified map into a resolution's sections.
No desired geometric comparison is supplied as existential data. -/
def adjointExtendedMap
    {P : CochainComplex (DiscreteModuleCat R Gal(AlgebraicClosure k/k)) ℤ}
    (J : CochainComplex (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} R)) ℕ)
    (f : P ⟶ (((NoncommGeometricSource.discreteSections R X).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj J).extend ComplexShape.embeddingUpNat) :
    ((pullback R X).mapHomologicalComplex (ComplexShape.up ℤ)).obj P ⟶
      J.extend ComplexShape.embeddingUpNat :=
  adjointCochainMap R X (f ≫ sectionsExtensionMap R X J)

end FieldGeometricAdjunction
