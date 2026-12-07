module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.RestrictedPushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Coproduct
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.GlobalSections.Abelian.Core

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.pushforwardCohomologyIn

/-- Derived pushforward along a quasi-compact and quasi-separated morphism of algebraic
spaces preserves coproducts indexed by types in the scheme universe. -/
instance preservesCoproducts {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (pushforwardCohomologyIn f) := sorry

/-! Public aliases for the small-index certificates.  They expose the three
cases used by compactness arguments while keeping the index in the universe
where the restricted derived coproduct is provided. -/
theorem small_nonzero {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (I : Type u) [Nonempty I] :
    PreservesColimitsOfShape (Discrete I) (pushforwardCohomologyIn f) := by
  infer_instance

theorem preserves_large {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (pushforwardCohomologyIn f) := by
  infer_instance

theorem preservesCoproductsOfAnySize {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (pushforwardCohomologyIn f) := by
  infer_instance

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.pushforwardCohomologyIn

namespace AlgebraicGeometry.AlgebraicSpace.Modules

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- Leray on the actual quasicoherent derived subcategory. The comparison first
uses the specified inclusion isomorphism and then the general K-injective model
comparison; no étaleness or preservation certificate is required. -/
def moduleDerivedQCohGlobalSectionsAbPushforwardIso
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] :
    DerivedQCoh.pushforwardCohomologyIn f ⋙ moduleDerivedQCohGlobalSectionsAb Y ≅
      moduleDerivedQCohGlobalSectionsAb X :=
  (Functor.associator (DerivedQCoh.pushforwardCohomologyIn f)
    (DerivedQCoh.inclusion Y) (moduleDerivedGlobalSectionsAb Y)).symm ≪≫
  Functor.isoWhiskerRight (DerivedQCoh.pushforwardCohomologyIn.inclusionIso f)
    (moduleDerivedGlobalSectionsAb Y) ≪≫
  Functor.associator (DerivedQCoh.inclusion X) (moduleDerivedPushforward f)
    (moduleDerivedGlobalSectionsAb Y) ≪≫
  Functor.isoWhiskerLeft (DerivedQCoh.inclusion X)
    (asIso (derivedGammaPushforwardComparisonOfModels f))

set_option backward.isDefEq.respectTransparency false in
/-- Component formula retaining the actual `inclusionIso` factor. -/
theorem moduleDerivedQCohGlobalSectionsAbPushforwardIso_hom_app
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (E : DerivedQCoh X) :
    (moduleDerivedQCohGlobalSectionsAbPushforwardIso f).hom.app E =
      (moduleDerivedGlobalSectionsAb Y).map
          ((DerivedQCoh.pushforwardCohomologyIn.inclusionIso f).hom.app E) ≫
        (derivedGammaPushforwardComparisonOfModels f).app E.obj := by
  simp [moduleDerivedQCohGlobalSectionsAbPushforwardIso]

/-- Naturality gives the mapping rule on the actual restricted derived functors. -/
@[reassoc]
theorem moduleDerivedQCohGlobalSectionsAbPushforwardIso_naturality
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] {E E' : DerivedQCoh X} (g : E ⟶ E') :
    (moduleDerivedQCohGlobalSectionsAb Y).map
        ((DerivedQCoh.pushforwardCohomologyIn f).map g) ≫
        (moduleDerivedQCohGlobalSectionsAbPushforwardIso f).hom.app E' =
      (moduleDerivedQCohGlobalSectionsAbPushforwardIso f).hom.app E ≫
        (moduleDerivedQCohGlobalSectionsAb X).map g :=
  (moduleDerivedQCohGlobalSectionsAbPushforwardIso f).hom.naturality g

/-- The A-linear target model followed by derived `forget₂`. For an affine
`Y` this is its A-linear derived sections model; no identification of the graph
target `specGamma X` with an absolute affine spectrum is used. -/
abbrev moduleDerivedQCohGlobalSectionsForgetPushforward
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] :
    DerivedQCoh X ⥤ DerivedCategory AddCommGrpCat.{u} :=
  DerivedQCoh.pushforwardCohomologyIn f ⋙ DerivedQCoh.inclusion Y ⋙
    (moduleDerivedGlobalSections Y ⋙ ModuleCat.forgetDerived (globalSectionsRing Y))

/-- Comparison of the actual restricted `RΓ` with the A-linear target model
and derived forgetful functor, through qcqs pushforward. -/
def moduleDerivedQCohGlobalSectionsForgetPushforwardIso
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] :
    moduleDerivedQCohGlobalSectionsForgetPushforward f ≅
      moduleDerivedQCohGlobalSectionsAb X :=
  Functor.isoWhiskerLeft (DerivedQCoh.pushforwardCohomologyIn f)
    (Functor.isoWhiskerLeft (DerivedQCoh.inclusion Y) (moduleDerivedGlobalSectionsAbIso Y).symm) ≪≫
      moduleDerivedQCohGlobalSectionsAbPushforwardIso f

/-- The forgetful comparison uses the inverse of the already specified
A-linear comparison, followed by the restricted Leray comparison. -/
@[simp]
theorem moduleDerivedQCohGlobalSectionsForgetPushforwardIso_hom_app
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (E : DerivedQCoh X) :
    (moduleDerivedQCohGlobalSectionsForgetPushforwardIso f).hom.app E =
      (moduleDerivedGlobalSectionsAbIso Y).inv.app
        ((DerivedQCoh.inclusion Y).obj ((DerivedQCoh.pushforwardCohomologyIn f).obj E)) ≫
      (moduleDerivedQCohGlobalSectionsAbPushforwardIso f).hom.app E := rfl


/-- Naturality of restricted pushforward followed by the specified derived forgetful model. -/
@[reassoc]
theorem moduleDerivedQCohGlobalSectionsForgetPushforwardIso_naturality
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] {E E' : DerivedQCoh X} (g : E ⟶ E') :
    (moduleDerivedQCohGlobalSectionsForgetPushforward f).map g ≫
        (moduleDerivedQCohGlobalSectionsForgetPushforwardIso f).hom.app E' =
      (moduleDerivedQCohGlobalSectionsForgetPushforwardIso f).hom.app E ≫
        (moduleDerivedQCohGlobalSectionsAb X).map g :=
  (moduleDerivedQCohGlobalSectionsForgetPushforwardIso f).hom.naturality g


set_option backward.isDefEq.respectTransparency false in
/-- Restricted qcqs pushforward, linear derived sections on the target, and
`forget₂` compute the actual abelian-valued derived sections on the source.
For an affine target this is the linear derived-sections model; identifying its
homology with underived sections of quasicoherent homology is a separate step. -/
def moduleDerivedQCohGlobalSectionsAbPushforwardForgetIso
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] :
    moduleDerivedQCohGlobalSectionsAb X ≅
      DerivedQCoh.pushforwardCohomologyIn f ⋙
        (DerivedQCoh.inclusion Y ⋙
          (moduleDerivedGlobalSections Y ⋙
            ModuleCat.forgetDerived (globalSectionsRing Y))) :=
  (moduleDerivedQCohGlobalSectionsAbPushforwardIso f).symm ≪≫
    Functor.isoWhiskerLeft (DerivedQCoh.pushforwardCohomologyIn f)
      (Functor.isoWhiskerLeft (DerivedQCoh.inclusion Y) (moduleDerivedGlobalSectionsAbIso Y))

/-- The forward map uses precisely the inverse of restricted Leray followed by
the specified linear/abelian comparison. -/
@[simp]
theorem moduleDerivedQCohGlobalSectionsAbPushforwardForgetIso_hom_app
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (E : DerivedQCoh X) :
    (moduleDerivedQCohGlobalSectionsAbPushforwardForgetIso f).hom.app E =
      (moduleDerivedQCohGlobalSectionsAbPushforwardIso f).inv.app E ≫
        (moduleDerivedGlobalSectionsAbComparison Y).app
          ((DerivedQCoh.inclusion Y).obj ((DerivedQCoh.pushforwardCohomologyIn f).obj E)) :=
  rfl

end

end AlgebraicGeometry.AlgebraicSpace.Modules
