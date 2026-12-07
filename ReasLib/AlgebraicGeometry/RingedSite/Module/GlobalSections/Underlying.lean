module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Underlying
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward

/-!
# Underlying additive sections of module sheaves

The additive sections of a module sheaf are obtained by evaluating the module sheaf
and then forgetting the scalar action.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe z u v w uX vX uY vY

namespace RingedSite.Hom.ModuleSections

variable (X : RingedSite.{u, v, w})

namespace Underlying

/-- The sections over `U`, after forgetting module structure, valued in additive groups. -/
@[stacks 0D6J "underlying additive sections"]
abbrev sections (U : X) :
    RingedSite.ModuleCat.{z} X ⥤ AddCommGrpCat.{z} :=
  underlyingAbelianSheafFunctor.{z} X ⋙
    sheafToPresheaf X.siteTopology AddCommGrpCat.{z} ⋙
      (evaluation X.carrierᵒᵖ AddCommGrpCat.{z}).obj (op U)

end Underlying

/-- The forgetful functor from modules over the section ring to additive groups. -/
@[stacks 0D6J "section-module forgetful functor"]
abbrev sectionForget (U : X) :
    _root_.ModuleCat.{z} (X.structureSheaf.1.obj (op U)) ⥤
      AddCommGrpCat.{z} :=
  forget₂ (_root_.ModuleCat.{z} (X.structureSheaf.1.obj (op U)))
    AddCommGrpCat.{z}

namespace Underlying

/-- The underived sections functor is identified with evaluation followed by forgetting
scalars. -/
@[stacks 0D6J "objectwise sections underlying bridge"]
noncomputable def sectionsForgetIso (U : X) :
    sections X U ≅
      SheafOfModules.evaluation.{z} X.structureSheaf (op U) ⋙
        sectionForget.{z} X U :=
  Functor.isoWhiskerRight
    (SheafOfModules.toSheafCompSheafToPresheafIso X.structureSheaf)
    ((evaluation X.carrierᵒᵖ AddCommGrpCat.{z}).obj (op U))

/-- Direct image does not change the additive group of sections: over `V` it is
literally the group of sections over `f.base.obj V`. The structure-ring map
only restricts scalars, so both arrows here are identities on additive groups. -/
def pushforwardSectionsIso
    {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
    (f : RingedSite.Hom X Y) (V : Y.carrier) :
    modulePushforward.{z} f ⋙ sections.{z} Y V ≅ sections.{z} X (f.base.obj V) :=
  Iso.refl _

/-- The section comparison is the identity on the underlying additive group. -/
@[simp]
theorem pushforwardSectionsIso_hom_app
    {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
    (f : RingedSite.Hom X Y) (V : Y.carrier) (M : ModuleCat.{z} X) :
    (pushforwardSectionsIso f V).hom.app M = 𝟙 _ := rfl

/-- The inverse is the same identity; no invertibility certificate is selected. -/
@[simp]
theorem pushforwardSectionsIso_inv_app
    {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
    (f : RingedSite.Hom X Y) (V : Y.carrier) (M : ModuleCat.{z} X) :
    (pushforwardSectionsIso f V).inv.app M = 𝟙 _ := rfl

/-- The section identity respects restriction along every target-site arrow. -/
theorem pushforwardSectionsIso_restriction
    {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
    (f : RingedSite.Hom X Y) {V W : Y.carrier} (i : V ⟶ W) (M : ModuleCat.{z} X) :
    ((underlyingAbelianPresheafFunctor Y).obj ((modulePushforward f).obj M)).map i.op ≫
        (pushforwardSectionsIso f V).hom.app M =
      (pushforwardSectionsIso f W).hom.app M ≫
        ((underlyingAbelianPresheafFunctor X).obj M).map (f.base.map i).op := by
  simp only [pushforwardSectionsIso_hom_app, Category.comp_id, Category.id_comp]
  rfl

end Underlying

end RingedSite.Hom.ModuleSections
