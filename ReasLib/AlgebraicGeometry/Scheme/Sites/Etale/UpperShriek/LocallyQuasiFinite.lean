module

public import ReasLib.CategoryTheory.Adjunction
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.Adjunction.Mates
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.LocallyQuasiFinite.Properties
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk.SkyscraperProduct

/-!
# Non-derived upper shriek for locally quasi-finite morphisms

The right adjoint of compact-support direct image on abelian étale sheaves,
together with its fibrewise skyscraper formula.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.GeometricPoint

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable [LocallyQuasiFinite f]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]

/-- Every abelian étale sheaf is the kernel of the specified map between
its first two Godement products. -/
def abelianGodementKernelIso (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    G ≅ kernel (Adjunction.PartialRightAdjoint.differential
      abelianGodement abelianGodementEmbedding G) :=
  Adjunction.PartialRightAdjoint.presentationIso abelianGodement abelianGodementEmbedding G

variable [LocallyOfFiniteType f]

/-- The canonical forward stalk comparison, obtained by sheafification followed
by the finite-support germ-sum map. -/
def lowerShriekStalkComparison (ybar : GeometricPoint Y) :
    lowerShriek f ⋙ (toSmallEtalePoint ybar).sheafFiber ⟶
      abelianStalkCoproduct f ybar :=
  (Functor.isoWhiskerLeft (lowerShriekPresheaf f)
      ((toSmallEtalePoint ybar).presheafToSheafCompSheafFiberIso AddCommGrpCat.{u})).hom ≫
    lowerShriekPresheafStalkComparison f ybar

/-- The canonical stalk comparison is invertible, witnessed by the existing
finite-neighbourhood inverse of the presheaf stalk comparison. -/
theorem lowerShriekStalkComparison_isIso (ybar : GeometricPoint Y) :
    IsIso (lowerShriekStalkComparison f ybar) :=
  Iso.isIso_hom (lowerShriekStalkIso f ybar)

/-- The stalk comparison with its specified finite-neighbourhood inverse.
In particular, the kernel construction below uses this inverse directly,
without choosing inverse data from an `IsIso` proof. -/
def lowerShriekStalkCanonicalIso (ybar : GeometricPoint Y) :
    lowerShriek f ⋙ (toSmallEtalePoint ybar).sheafFiber ≅
      abelianStalkCoproduct f ybar :=
  lowerShriekStalkIso f ybar

/-- The forward map of the stalk isomorphism is the germ-sum comparison. -/
theorem lowerShriekStalkCanonicalIso_hom (ybar : GeometricPoint Y) :
    (lowerShriekStalkCanonicalIso f ybar).hom =
      lowerShriekStalkComparison f ybar := rfl

/-- Its inverse is the coproduct of the finite-neighbourhood stalk maps,
followed by the inverse of the sheafification comparison. -/
theorem lowerShriekStalkCanonicalIso_inv (ybar : GeometricPoint Y) :
    (lowerShriekStalkCanonicalIso f ybar).inv =
      lowerShriekPresheafStalkComparisonInv f ybar ≫
        (Functor.isoWhiskerLeft (lowerShriekPresheaf f)
          ((toSmallEtalePoint ybar).presheafToSheafCompSheafFiberIso
            AddCommGrpCat.{u})).inv := rfl

/-- The partial adjoint on a skyscraper, obtained directly from the stalk
formula and the two stalk/skyscraper adjunctions. -/
def lowerShriekSkyscraperHomEquiv (p : GeometricPoint Y)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (A : AddCommGrpCat.{u}) :
    ((lowerShriek f).obj F ⟶ (toSmallEtalePoint p).skyscraperSheafFunctor.obj A) ≃
      (F ⟶ (abelianSkyscraperProduct f p).obj A) :=
  ((toSmallEtalePoint p).skyscraperSheafAdjunction.homEquiv _ A).symm.trans
    (((abelianStalkCoproductAdjunction f p).ofNatIsoLeft
      (lowerShriekStalkCanonicalIso f p).symm).homEquiv F A)

/-- The skyscraper representation is natural in the source sheaf. -/
theorem lowerShriekSkyscraperHomEquiv_naturality (p : GeometricPoint Y)
    {F' F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (a : F' ⟶ F) (A : AddCommGrpCat.{u})
    (g : (lowerShriek f).obj F ⟶ (toSmallEtalePoint p).skyscraperSheafFunctor.obj A) :
    lowerShriekSkyscraperHomEquiv f p F' A ((lowerShriek f).map a ≫ g) =
      a ≫ lowerShriekSkyscraperHomEquiv f p F A g := by
  dsimp only [lowerShriekSkyscraperHomEquiv, Equiv.trans_apply]
  rw [Adjunction.homEquiv_naturality_left_symm]
  exact ((abelianStalkCoproductAdjunction f p).ofNatIsoLeft
    (lowerShriekStalkCanonicalIso f p).symm).homEquiv_naturality_left a _

/-- The representing object for a product of skyscrapers, allowing varying
coefficients and any small indexing family. -/
def lowerShriekSkyscraperFamilyRepresentative {I : Type u}
    (p : I → GeometricPoint Y) (A : I → AddCommGrpCat.{u}) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  ∏ᶜ fun i ↦ (abelianSkyscraperProduct f (p i)).obj (A i)

/-- Products of the skyscraper hom-equivalences give the partial adjoint
on every small product of skyscrapers. -/
def lowerShriekSkyscraperFamilyHomEquiv {I : Type u}
    (p : I → GeometricPoint Y) (A : I → AddCommGrpCat.{u})
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    ((lowerShriek f).obj F ⟶ abelianSkyscraperFamilyProduct p A) ≃
      (F ⟶ lowerShriekSkyscraperFamilyRepresentative f p A) where
  toFun g := Pi.lift fun i ↦ lowerShriekSkyscraperHomEquiv f (p i) F (A i)
    (g ≫ Pi.π _ i)
  invFun g := Pi.lift fun i ↦ (lowerShriekSkyscraperHomEquiv f (p i) F (A i)).symm
    (g ≫ Pi.π _ i)
  left_inv g := by
    apply Pi.hom_ext
    intro i
    simp only [Pi.lift_π, Equiv.symm_apply_apply]
  right_inv g := by
    apply Pi.hom_ext
    intro i
    simp only [Pi.lift_π, Equiv.apply_symm_apply]

/-- Naturality of the product representation. -/
theorem lowerShriekSkyscraperFamilyHomEquiv_naturality {I : Type u}
    (p : I → GeometricPoint Y) (A : I → AddCommGrpCat.{u})
    (F' F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (a : F' ⟶ F)
    (g : (lowerShriek f).obj F ⟶ abelianSkyscraperFamilyProduct p A) :
    lowerShriekSkyscraperFamilyHomEquiv f p A F' ((lowerShriek f).map a ≫ g) =
      a ≫ lowerShriekSkyscraperFamilyHomEquiv f p A F g := by
  apply Pi.hom_ext
  intro i
  simp only [lowerShriekSkyscraperFamilyHomEquiv, Equiv.coe_fn_mk,
    Pi.lift_π, Category.assoc,
    lowerShriekSkyscraperHomEquiv_naturality]

/-- The partial right adjoint on the canonical Godement products. -/
def lowerShriekGodementRepresentative
    (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  lowerShriekSkyscraperFamilyRepresentative f
    (fun y : Y ↦ residueGeometricPoint y)
    (fun y ↦ (toSmallEtalePoint (residueGeometricPoint y)).sheafFiber.obj G)

/-- The representation of maps into the Godement product. -/
def lowerShriekGodementHomEquiv
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    ((lowerShriek f).obj F ⟶ abelianGodement G) ≃
      (F ⟶ lowerShriekGodementRepresentative f G) :=
  lowerShriekSkyscraperFamilyHomEquiv f _ _ F

/-- Source naturality for the specified Godement representations. -/
theorem lowerShriekGodementHomEquiv_naturality
    (F' F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) (a : F' ⟶ F)
    (g : (lowerShriek f).obj F ⟶ abelianGodement G) :
    lowerShriekGodementHomEquiv f F' G ((lowerShriek f).map a ≫ g) =
      a ≫ lowerShriekGodementHomEquiv f F G g :=
  lowerShriekSkyscraperFamilyHomEquiv_naturality f _ _ F' F a g

/-- Non-derived upper shriek, constructed as the kernel of the map between
representatives of the two Godement products of the target. -/
def upperShriek :
    Sheaf Y.smallEtaleTopology AddCommGrpCat.{u} ⥤
      Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  Adjunction.PartialRightAdjoint.functor (lowerShriek f) abelianGodement
    (lowerShriekGodementRepresentative f) (lowerShriekGodementHomEquiv f)
    (lowerShriekGodementHomEquiv_naturality f) abelianGodementEmbedding

/-- The adjunction for the explicit kernel construction of upper shriek. -/
def lowerShriekAdjunction : lowerShriek f ⊣ upperShriek f :=
  Adjunction.PartialRightAdjoint.adjunction (lowerShriek f) abelianGodement
    (lowerShriekGodementRepresentative f) (lowerShriekGodementHomEquiv f)
    (lowerShriekGodementHomEquiv_naturality f) abelianGodementEmbedding

/-- Compact-support direct image is a left adjoint, witnessed by the
constructed upper-shriek functor. -/
instance lowerShriek_isLeftAdjoint : (lowerShriek f).IsLeftAdjoint :=
  (lowerShriekAdjunction f).isLeftAdjoint

/-- The object formula exposes the kernel used to construct upper shriek. -/
theorem upperShriek_def (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    (upperShriek f).obj G =
      Adjunction.PartialRightAdjoint.obj (lowerShriek f) abelianGodement
        (lowerShriekGodementRepresentative f) (lowerShriekGodementHomEquiv f)
        abelianGodementEmbedding G := rfl

/-- The unit and counit of the constructed adjunction satisfy the left
triangle identity. -/
theorem lowerShriekAdjunction_left_triangle
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (lowerShriek f).map ((lowerShriekAdjunction f).unit.app F) ≫
      (lowerShriekAdjunction f).counit.app ((lowerShriek f).obj F) = 𝟙 _ :=
  (lowerShriekAdjunction f).left_triangle_components F

/-- The unit and counit of the constructed adjunction satisfy the right
triangle identity. -/
theorem lowerShriekAdjunction_right_triangle
    (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    (lowerShriekAdjunction f).unit.app ((upperShriek f).obj G) ≫
      (upperShriek f).map ((lowerShriekAdjunction f).counit.app G) = 𝟙 _ :=
  (lowerShriekAdjunction f).right_triangle_components G

/-- The hom-equivalence of the abelian compact-support adjunction. -/
def lowerShriekAdjunction_homEquiv
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    ((lowerShriek f).obj F ⟶ G) ≃ (F ⟶ (upperShriek f).obj G) :=
  (lowerShriekAdjunction f).homEquiv F G

variable (ybar : GeometricPoint Y)
variable [HasProducts.{u} AddCommGrpCat.{u}]

/-- `f^!` of a skyscraper at `ybar` is the product of fibre skyscrapers,
naturally in the abelian group. -/
def upperShriekSkyscraperIso :
    (toSmallEtalePoint ybar).skyscraperSheafFunctor ⋙ upperShriek f ≅
      abelianSkyscraperProduct f ybar :=
  conjugateIsoEquiv
    ((lowerShriekAdjunction f).comp
      (toSmallEtalePoint ybar).skyscraperSheafAdjunction)
    (abelianStalkCoproductAdjunction f ybar)
    (lowerShriekStalkCanonicalIso f ybar).symm

/-- The skyscraper identification of `upperShriek`, evaluated at an abelian
group. -/
def upperShriekSkyscraperIso_app (A : AddCommGrpCat.{u}) :
    (upperShriek f).obj
        ((toSmallEtalePoint ybar).skyscraperSheafFunctor.obj A) ≅
      (abelianSkyscraperProduct f ybar).obj A :=
  (upperShriekSkyscraperIso f ybar).app A

end AlgebraicGeometry.Scheme.Etale

end
