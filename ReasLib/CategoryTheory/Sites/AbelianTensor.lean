module

public import ReasLib.Algebra.Category.AddCommGrp.Monoidal
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Integer
public import Mathlib.CategoryTheory.Sites.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Closed.Transport
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.Abelian

@[expose] public section

open CategoryTheory.MonoidalCategory

noncomputable section

universe u v w

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
-- These structures use the very same integer-module equivalence as the tensor owner.
-- Keep them local: this file does not install a second global closed or braided structure.
private local instance abelianTensorClosed : MonoidalClosed AddCommGrpCat.{w} :=
  inferInstanceAs (MonoidalClosed (Monoidal.Transported AddCommGrpCat.integerModuleEquivalence))

private local instance abelianTensorSymmetric : SymmetricCategory AddCommGrpCat.{w} :=
  inferInstanceAs (SymmetricCategory (Monoidal.Transported AddCommGrpCat.integerModuleEquivalence))

private theorem abelianTensorIsMonoidal_smallSite
    {D : Type w} [Category.{w} D] (K : GrothendieckTopology D) :
    (K.W (A := AddCommGrpCat.{w})).IsMonoidal := by
  exact GrothendieckTopology.W.monoidal (J := K)

/-- Integer tensor preserves sheafification equivalences on an essentially small site.
The proof transports along the existing small-model equivalence; it does not require a
choice of sheafification or a locally-bijective characterization of its weak equivalences. -/
theorem abelianTensorIsMonoidal_of_essentiallySmall [EssentiallySmall.{w} C] :
    (J.W (A := AddCommGrpCat.{w})).IsMonoidal := by
  let K := (equivSmallModel.{w} C).inverse.inducedTopology J
  letI : (K.W (A := AddCommGrpCat.{w})).IsMonoidal := abelianTensorIsMonoidal_smallSite K
  letI : ((equivSmallModel C).inverse.sheafPushforwardContinuous AddCommGrpCat K J).EssSurj := by
    change ((equivSmallModel C).sheafCongr J K AddCommGrpCat).functor.EssSurj
    infer_instance
  exact GrothendieckTopology.W.transport_isMonoidal J AddCommGrpCat K
    (equivSmallModel C).inverse

variable [HasWeakSheafify J AddCommGrpCat.{w}]

/-- Sheafification equivalences of abelian presheaves are stable under integer tensor. -/
instance abelianTensorIsMonoidal : (J.W (A := AddCommGrpCat.{w})).IsMonoidal :=
  sorry

/-- Integer tensor on abelian sheaves is induced by monoidal sheafification. -/
instance abelianTensorMonoidalCategory : MonoidalCategory (Sheaf J AddCommGrpCat.{w}) :=
  Sheaf.monoidalCategory J AddCommGrpCat.{w}

/-- Integer tensor of abelian sheaves is additive in both variables. -/
instance abelianTensorMonoidalPreadditive :
    MonoidalPreadditive (Sheaf J AddCommGrpCat.{w}) :=
  sorry

/-- Tensor of abelian sheaves is the sheafification of pointwise integer tensor. -/
def abelianTensorIsoSheafify (F G : Sheaf J AddCommGrpCat.{w}) :
    F ⊗ G ≅ (presheafToSheaf J AddCommGrpCat.{w}).obj (F.obj ⊗ G.obj) :=
  ((asIso ((sheafificationAdjunction J AddCommGrpCat.{w}).counit.app F)).symm ⊗ᵢ
    (asIso ((sheafificationAdjunction J AddCommGrpCat.{w}).counit.app G)).symm) ≪≫
      Functor.Monoidal.μIso (presheafToSheaf J AddCommGrpCat.{w}) F.obj G.obj

/-- The unit of integer tensor on abelian sheaves is the constant integer sheaf. -/
def abelianTensorUnitIsoInteger :
    𝟙_ (Sheaf J AddCommGrpCat.{w}) ≅ constantIntegerSheaf J :=
  Functor.Monoidal.εIso (presheafToSheaf J AddCommGrpCat.{w}) ≪≫
    (presheafToSheaf J AddCommGrpCat.{w}).mapIso
      ((Functor.const Cᵒᵖ).mapIso AddCommGrpCat.tensorUnitIsoInteger)

end CategoryTheory.Sheaf
