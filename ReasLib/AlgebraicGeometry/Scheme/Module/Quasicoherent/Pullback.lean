module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Descent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatMorphism
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous.Quasicoherent
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty

@[expose] public section

open CategoryTheory
open scoped CategoryTheory.Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Pullback along a morphism of schemes preserves quasicoherence of module sheaves. -/
instance pullback_isQuasicoherent {X Y : Scheme.{u}} (f : X ⟶ Y) (F : Y.Modules)
    [F.IsQuasicoherent] : ((pullback f).obj F).IsQuasicoherent := sorry

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.QCoh

/-- Quasi-coherence as an object property on the fibres of the module-sheaf
pseudofunctor. -/
def descentObjectProperty : Modules.descentPseudofunctor.ObjectProperty where
  prop X := Scheme.quasiCoherentModuleProperty X.as.unop

/-- Pullback of module sheaves preserves the fibrewise quasi-coherence property. -/
instance descentObjectPropertyIsClosedUnderMapObj :
    descentObjectProperty.IsClosedUnderMapObj := sorry

/-- The contravariant pseudofunctor sending a scheme to its category of quasi-coherent
modules and a scheme morphism to pullback. -/
noncomputable def pseudofunctor :
    LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat :=
  descentObjectProperty.fullsubcategory

/-- Pullback of quasi-coherent modules along a scheme morphism. -/
noncomputable def pullback {X Y : Scheme.{u}} (g : Y ⟶ X) : QCoh X ⥤ QCoh Y :=
  (pseudofunctor.map g.op.toLoc).toFunctor

/-- Pullback of quasi-coherent modules is additive. -/
instance pullback_additive {X Y : Scheme.{u}} (g : Y ⟶ X) :
    (pullback g).Additive := by
  constructor
  intro F H a b
  apply ObjectProperty.hom_ext
  change (Modules.pullback g).map (a.hom + b.hom) =
    (Modules.pullback g).map a.hom + (Modules.pullback g).map b.hom
  exact Functor.map_add _

/-- Pullback preserves finite colimits of quasi-coherent modules without flatness. -/
theorem pullback_preservesFiniteColimits {X Y : Scheme.{u}} (g : Y ⟶ X) :
    CategoryTheory.Limits.PreservesFiniteColimits (pullback g) := by
  let e : pullback g ⋙ inclusion Y ≅ inclusion X ⋙ Modules.pullback g :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; simp; rfl)
  letI : CategoryTheory.Limits.PreservesFiniteColimits (inclusion X ⋙ Modules.pullback g) :=
    CategoryTheory.Limits.comp_preservesFiniteColimits _ _
  letI := CategoryTheory.Limits.preservesFiniteColimits_of_natIso e.symm
  exact CategoryTheory.Limits.preservesFiniteColimits_of_reflects_of_preserves _ (inclusion Y)

/-- Flat pullback preserves finite limits of quasi-coherent modules. The inclusion into
module sheaves reflects limits, and the module-sheaf assertion is checked on stalks. -/
theorem pullback_preservesFiniteLimits_of_flat {X Y : Scheme.{u}} (g : Y ⟶ X) [Flat g] :
    CategoryTheory.Limits.PreservesFiniteLimits (pullback g) := by
  letI : CategoryTheory.Limits.PreservesFiniteLimits (Modules.pullback g) :=
    RingedSpace.Hom.pullback_preservesFiniteLimits_of_isFlat g.toLRSHom.toShHom
  let e : pullback g ⋙ inclusion Y ≅ inclusion X ⋙ Modules.pullback g :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; simp; rfl)
  letI : CategoryTheory.Limits.PreservesFiniteLimits (inclusion X ⋙ Modules.pullback g) :=
    CategoryTheory.Limits.comp_preservesFiniteLimits _ _
  letI := CategoryTheory.Limits.preservesFiniteLimits_of_natIso e.symm
  exact CategoryTheory.Limits.preservesFiniteLimits_of_reflects_of_preserves _ (inclusion Y)

/-- The underlying module sheaf of a pulled-back quasi-coherent module is the usual
module pullback. -/
theorem pullback_obj {X Y : Scheme.{u}} (g : Y ⟶ X) (F : QCoh X) :
    ((pullback g).obj F).obj = (Modules.pullback g).obj F.obj := rfl

/-- The underlying map of a pulled-back morphism is the usual module-pullback map. -/
theorem pullback_map {X Y : Scheme.{u}} (g : Y ⟶ X) {F G : QCoh X} (a : F ⟶ G) :
    ((pullback g).map a).hom = (Modules.pullback g).map a.hom := rfl

/-- The fibre of the quasi-coherent-module pseudofunctor at `X` is `QCoh X`. -/
theorem pseudofunctor_obj (X : Scheme.{u}) :
    pseudofunctor.obj (.mk (.op X)) = Cat.of (QCoh X) := sorry

/-- The action of the quasi-coherent-module pseudofunctor is pullback. -/
theorem pseudofunctor_map {X Y : Scheme.{u}} (g : Y ⟶ X) :
    (pseudofunctor.map g.op.toLoc).toFunctor = pullback g := sorry

/-- The pseudofunctorial comparison between pullback along a composite and successive
pullbacks of quasi-coherent modules. -/
noncomputable def pullbackCompIso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullback (f ≫ g) ≅ pullback g ⋙ pullback f :=
  Cat.Hom.toNatIso (pseudofunctor.mapComp g.op.toLoc f.op.toLoc)

/-- Equal scheme morphisms induce canonically isomorphic pullback functors. -/
noncomputable def pullbackEqIso {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) :
    pullback f ≅ pullback g :=
  Cat.Hom.toNatIso
    (pseudofunctor.map₂Iso
      (eqToIso (congrArg (fun k : X ⟶ Y ↦ k.op.toLoc) h)))

/-- Pullback along an identity morphism is canonically isomorphic to the identity functor. -/
noncomputable def pullbackIdIso (X : Scheme.{u}) :
    pullback (𝟙 X) ≅ 𝟭 (Scheme.QCoh X) :=
  Cat.Hom.toNatIso
    (pseudofunctor.mapId (LocallyDiscrete.mk (Opposite.op X)))

/-- The forward composition comparison is the canonical module-sheaf comparison. -/
@[simp]
theorem pullbackCompIso_hom_app {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : QCoh Z) :
    ((pullbackCompIso f g).hom.app F).hom = (Modules.pullbackComp f g).inv.app F.obj := rfl

/-- The inverse composition comparison is the canonical module-sheaf comparison. -/
@[simp]
theorem pullbackCompIso_inv_app {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : QCoh Z) :
    ((pullbackCompIso f g).inv.app F).hom = (Modules.pullbackComp f g).hom.app F.obj := rfl

/-- The equality comparison is transport of the pullback functor along that equality. -/
theorem pullbackEqIso_eqToIso {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) :
    pullbackEqIso h = eqToIso (congrArg pullback h) := by
  subst h
  simp [pullbackEqIso]
  rfl

/-- The forward equality comparison is transport of the pulled-back object. -/
@[simp]
theorem pullbackEqIso_hom_app {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    (F : QCoh Y) :
    (pullbackEqIso h).hom.app F =
      eqToHom (congrArg (fun k ↦ (pullback k).obj F) h) := by
  subst h
  simp [pullbackEqIso_eqToIso]

/-- The inverse equality comparison is transport in the reverse direction. -/
@[simp]
theorem pullbackEqIso_inv_app {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    (F : QCoh Y) :
    (pullbackEqIso h).inv.app F =
      eqToHom (congrArg (fun k ↦ (pullback k).obj F) h.symm) := by
  subst h
  simp [pullbackEqIso_eqToIso]

/-- The forward identity comparison is the canonical module-sheaf comparison. -/
@[simp]
theorem pullbackIdIso_hom_app (X : Scheme.{u}) (F : QCoh X) :
    ((pullbackIdIso X).hom.app F).hom = (Modules.pullbackId X).hom.app F.obj := rfl

/-- The inverse identity comparison is the canonical module-sheaf comparison. -/
@[simp]
theorem pullbackIdIso_inv_app (X : Scheme.{u}) (F : QCoh X) :
    ((pullbackIdIso X).inv.app F).hom = (Modules.pullbackId X).inv.app F.obj := rfl

end AlgebraicGeometry.Scheme.QCoh
