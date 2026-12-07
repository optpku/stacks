module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommIntrinsicDual
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.ModuleRestrictionIso
public import ReasLib.CategoryTheory.Sites.Point.MorphismOfSites

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.GeometricPoint
noncomputable section
universe u

namespace NoncommIntrinsicDualTransport

/-- Compatibility alias for the canonical scalar-restriction isomorphism.

Use `ActualModuleRestriction.restrictionIso` in new code. -/
@[deprecated ActualModuleRestriction.restrictionIso (since := "2026-11-14")]
def restrictionIso {A B : Type*} [Ring A] [Ring B] (h : A →+* B)
    (N : ModuleCat.{u + 1} B) (M : ModuleCat.{u + 1} A) (e : N ≃+ M)
    (he : ∀ (a : A) (x : N), e (h a • x) = a • e x) :
    (ModuleCat.restrictScalars h).obj N ≅ M :=
  ActualModuleRestriction.restrictionIso h N M e he

variable (R : Type (u + 1)) [Ring R] [Finite R]

/-- The integer-quotient map into the opposite ring. Multiplicativity follows
from commutativity of its coefficient source. -/
def rightScalarHom : ActualRootsModule.Coeff.{u} (Nat.card R) →+* Rᵐᵒᵖ where
  toFun a := MulOpposite.op (NoncommFiniteCoefficient.scalarHom R a)
  map_zero' := by simp
  map_one' := by simp
  map_add' := by intros; simp
  map_mul' := by
    intro a b
    apply MulOpposite.unop_injective
    change NoncommFiniteCoefficient.scalarHom R (a * b) =
      NoncommFiniteCoefficient.scalarHom R b * NoncommFiniteCoefficient.scalarHom R a
    rw [mul_comm a b, map_mul]

/-- Restrict only along the specified central coefficient homomorphism. -/
abbrev modules := ModuleCat.restrictScalars (rightScalarHom R)

instance modules_preservesPointColimits : PreservesFilteredColimitsOfSize.{u,u}
    (modules R : ModuleCat.{u + 1} Rᵐᵒᵖ ⥤
      ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card R))) := by
  letI : HasColimitsOfSize.{u, u} AddCommGrpCat.{u + 1} :=
    hasColimitsOfSizeShrink.{u, u, u + 1, u + 1} AddCommGrpCat.{u + 1}
  constructor
  intro J _ _
  constructor
  intro D
  exact ModuleCat.preservesColimit_restrictScalars _ D

variable (Y : Scheme.{u})
-- The filtered stalk comparison is indexed by the étale category.  The
-- category is locally small at the scheme universe, but this instance is no
-- longer inferred through the point API after its universe parameters were
-- made explicit.
local instance : LocallySmall.{u} Y.Etale := locallySmall_self _
variable [Y.smallEtaleTopology.HasSheafCompose (NoncommFiniteCoefficient.modules R)]
variable [Y.smallEtaleTopology.HasSheafCompose (modules R)]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))

/-- Restricting the precomposition action along the central coefficient map recovers
pointwise coefficient multiplication on local linear morphisms. -/
theorem coefficient_smul (U : Y.Etaleᵒᵖ)
    (a : ActualRootsModule.Coeff.{u} (Nat.card R))
    (φ : (NoncommIntrinsicDual.obj R Y F).obj.obj U) :
    rightScalarHom R a • φ =
      a • (show (NoncommFiniteCoefficient.dual R Y F).obj.obj U from φ) := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  change (φ.app V).hom (a • m) = a • (φ.app V).hom m
  exact (φ.app V).hom.map_smul a m

/-- Forgetting the right action recovers precisely the original A-linear
local-Hom sheaf, by identity on actual local morphisms. -/
def underlyingIso :
    (sheafCompose Y.smallEtaleTopology (modules R)).obj (NoncommIntrinsicDual.obj R Y F) ≅
      NoncommFiniteCoefficient.dual R Y F where
  hom := ObjectProperty.homMk
    { app := fun U ↦
        (ActualModuleRestriction.restrictionIso (rightScalarHom R)
          ((NoncommIntrinsicDual.obj R Y F).obj.obj U)
          ((NoncommFiniteCoefficient.dual R Y F).obj.obj U) (AddEquiv.refl _)
          (coefficient_smul R Y F U)).hom
      naturality := by intros; rfl }
  inv := ObjectProperty.homMk
    { app := fun U ↦
        (ActualModuleRestriction.restrictionIso (rightScalarHom R)
          ((NoncommIntrinsicDual.obj R Y F).obj.obj U)
          ((NoncommFiniteCoefficient.dual R Y F).obj.obj U) (AddEquiv.refl _)
          (coefficient_smul R Y F U)).inv
      naturality := by intros; rfl }
  hom_inv_id := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    rfl
  inv_hom_id := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    rfl

/-- Exact scalar restriction through the actual filtered stalk, followed by
the identity on local-Hom sections. -/
def stalkIso (x : GeometricPoint Y) :
    (modules R).obj ((StalkRepresentation.stalk Rᵐᵒᵖ x).obj (NoncommIntrinsicDual.obj R Y F)) ≅
    (StalkRepresentation.stalk (ActualRootsModule.Coeff.{u} (Nat.card R)) x).obj
      (NoncommFiniteCoefficient.dual R Y F) :=
  (((AlgebraicGeometry.Scheme.GeometricPoint.toSmallEtalePoint x).presheafFiberCompIso
    (modules R : ModuleCat.{u + 1} Rᵐᵒᵖ ⥤
      ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card R)))).app
      (NoncommIntrinsicDual.obj R Y F).obj).symm ≪≫
    (StalkRepresentation.stalk (ActualRootsModule.Coeff.{u} (Nat.card R)) x).mapIso
      (underlyingIso R Y F)

end NoncommIntrinsicDualTransport
