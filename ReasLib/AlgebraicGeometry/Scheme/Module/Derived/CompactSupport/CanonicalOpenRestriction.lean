module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.DeligneSystem.ExtensionByZeroRestriction

/-!
# The specified pro-object map for restriction between open complements

The map is the component of the canonical extension-by-zero restriction natural
transformation. Its action on represented Hom is the existing restriction map.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.DeligneSystem

variable {X U U' : Scheme.{u}}
variable (i : U' ⟶ U) (j : U ⟶ X)
variable [IsNoetherian X] [IsNoetherian U] [IsNoetherian U']
variable [IsOpenImmersion i] [IsOpenImmersion j]
variable (K : Dᵇ[SheafOfModules.isCoherent U.ringCatSheaf])

/-- The prescribed operation on Hom into every constant coherent pro-object:
restrict the corresponding bounded-coherent morphism and use the canonical
composition comparison of open pullbacks. -/
def openRestrictionHomAction (L : Dᵇ[SheafOfModules.isCoherent X.ringCatSheaf])
    (a : (extensionByZero j).obj K ⟶ Pro.yoneda.obj L) :
    (extensionByZero (i ≫ j)).obj ((restriction i).obj K) ⟶ Pro.yoneda.obj L :=
  extensionByZeroRestrictionHomApp i j K L a

/-- The represented-Hom operation is natural in the constant target. -/
def openRestrictionRealization :
    ((Pro.inclusion Dᵇ[SheafOfModules.isCoherent X.ringCatSheaf]).obj
      ((extensionByZero j).obj K)).unop ⟶
    ((Pro.inclusion Dᵇ[SheafOfModules.isCoherent X.ringCatSheaf]).obj
      ((extensionByZero (i ≫ j)).obj ((restriction i).obj K))).unop :=
  ((Pro.inclusion Dᵇ[SheafOfModules.isCoherent X.ringCatSheaf]).map
    ((extensionByZeroRestriction i j).app K)).unop

/-- The geometric extension-by-zero restriction is the component of the existing
canonical restriction natural transformation. -/
def canonicalOpenRestriction :
    (extensionByZero (i ≫ j)).obj ((restriction i).obj K) ⟶
      (extensionByZero j).obj K :=
  (extensionByZeroRestriction i j).app K

/-- The constructed morphism acts on represented Hom by the actual
restriction operation used in its definition. -/
theorem canonicalOpenRestriction_comp
    (L : Dᵇ[SheafOfModules.isCoherent X.ringCatSheaf])
    (a : (extensionByZero j).obj K ⟶ Pro.yoneda.obj L) :
    canonicalOpenRestriction i j K ≫ a = openRestrictionHomAction i j K L a := by
  exact extensionByZeroRestriction_comp i j K L a

/-- The constructed pro-morphism satisfies the existing geometric
restriction specification, with the restricted complex taken literally. -/
theorem canonicalOpenRestriction_isRestriction :
    IsExtensionByZeroRestriction i j K ((restriction i).obj K) (Iso.refl _)
      (canonicalOpenRestriction i j K) := by
  intro L a
  rw [canonicalOpenRestriction_comp]
  change (extensionByZeroHomEquiv (i ≫ j) ((restriction i).obj K) L)
      ((extensionByZeroHomEquiv (i ≫ j) ((restriction i).obj K) L).symm
        ((restriction i).map (extensionByZeroHomMap j K L a) ≫
          (restrictionCompIso i j).hom.app L)) = _
  simpa using (extensionByZeroHomEquiv (i ≫ j) ((restriction i).obj K) L).apply_symm_apply
    ((restriction i).map (extensionByZeroHomMap j K L a) ≫
      (restrictionCompIso i j).hom.app L)

end AlgebraicGeometry.Scheme.ModuleDerived.DeligneSystem
