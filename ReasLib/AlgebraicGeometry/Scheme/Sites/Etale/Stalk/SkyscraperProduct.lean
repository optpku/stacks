module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk.Coproduct

/-!
# Fibrewise products of abelian étale skyscraper sheaves

Products of skyscraper sheaves over same-field geometric lifts are right
adjoint to the corresponding coproducts of stalks.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.GeometricPoint

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (ybar : GeometricPoint Y)
variable [HasProducts.{u} AddCommGrpCat.{u}]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The fibrewise product of abelian skyscraper sheaves at geometric points of
`X` over `ybar`. -/
def abelianSkyscraperProduct :
    AddCommGrpCat.{u} ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{u} where
  obj A := ∏ᶜ fun x : Fiber f ybar ↦
    (toSmallEtalePoint x.point).skyscraperSheafFunctor.obj A
  map {A B} φ := Limits.Pi.map fun x : Fiber f ybar ↦
    (toSmallEtalePoint x.point).skyscraperSheafFunctor.map φ
  map_id A := by
    apply Limits.Pi.hom_ext
    intro x
    rw [Limits.Pi.map_π, (toSmallEtalePoint x.point).skyscraperSheafFunctor.map_id A,
      Category.comp_id, Category.id_comp]
  map_comp φ ψ := by
    simp only [Functor.map_comp, Limits.Pi.map_comp_map]

/-- Evaluating the fibrewise abelian skyscraper product recovers the product of
skyscrapers. -/
theorem abelianSkyscraperProduct_obj (A : AddCommGrpCat.{u}) :
    (abelianSkyscraperProduct f ybar).obj A =
      ∏ᶜ fun x : Fiber f ybar ↦
        (toSmallEtalePoint x.point).skyscraperSheafFunctor.obj A :=
  rfl

/-- The skyscraper-product functor acts on a morphism of abelian groups by the
product of the induced skyscraper maps. -/
theorem abelianSkyscraperProduct_map {A B : AddCommGrpCat.{u}} (φ : A ⟶ B) :
    (abelianSkyscraperProduct f ybar).map φ =
      Limits.Pi.map fun x : Fiber f ybar ↦
        (toSmallEtalePoint x.point).skyscraperSheafFunctor.map φ :=
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The fibrewise coproduct of abelian stalks is left adjoint to the fibrewise
product of skyscrapers, via the product/coproduct and skyscraper
hom-equivalences. -/
def abelianStalkCoproductAdjunction :
    abelianStalkCoproduct f ybar ⊣ abelianSkyscraperProduct f ybar :=
  Adjunction.mkOfHomEquiv
    { homEquiv F A :=
        { toFun g :=
            Pi.lift fun x : Fiber f ybar ↦
              ((toSmallEtalePoint x.point).skyscraperSheafAdjunction.homEquiv
                  F A)
                (Sigma.ι (fun y : Fiber f ybar ↦
                    (toSmallEtalePoint y.point).sheafFiber.obj F) x ≫ g)
          invFun h :=
            Sigma.desc fun x : Fiber f ybar ↦
              ((toSmallEtalePoint x.point).skyscraperSheafAdjunction.homEquiv
                  F A).symm
                (h ≫ Pi.π (fun y : Fiber f ybar ↦
                    (toSmallEtalePoint y.point).skyscraperSheafFunctor.obj A) x)
          left_inv g := by
            apply Sigma.hom_ext
            intro x
            simp only [Sigma.ι_desc, Limits.Pi.lift_π, Equiv.symm_apply_apply]
          right_inv h := by
            apply Pi.hom_ext
            intro x
            simp only [Limits.Pi.lift_π, Sigma.ι_desc, Equiv.apply_symm_apply] }
      homEquiv_naturality_left_symm := by
        intro F' F A φ h
        dsimp only [Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
        apply Sigma.hom_ext
        intro x
        simp only [abelianStalkCoproduct_map, Category.assoc,
          Sigma.ι_desc, Sigma.ι_map_assoc]
        exact (toSmallEtalePoint x.point).skyscraperSheafAdjunction.homEquiv_naturality_left_symm
          φ (h ≫ Pi.π _ x)
      homEquiv_naturality_right := by
        intro F A B g φ
        dsimp only [Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
        apply Pi.hom_ext
        intro x
        simp only [abelianSkyscraperProduct_map, Category.assoc,
          Limits.Pi.map_π, Limits.Pi.lift_π, Limits.Pi.lift_π_assoc]
        simpa only [Category.assoc] using
          (toSmallEtalePoint x.point).skyscraperSheafAdjunction.homEquiv_naturality_right
            (Sigma.ι (fun y : Fiber f ybar ↦
                (toSmallEtalePoint y.point).sheafFiber.obj F) x ≫ g) φ }

/-- The hom-equivalence of `abelianStalkCoproductAdjunction`. -/
def abelianStalkCoproductAdjunction_homEquiv
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (A : AddCommGrpCat.{u}) :
    ((abelianStalkCoproduct f ybar).obj F ⟶ A) ≃
      (F ⟶ (abelianSkyscraperProduct f ybar).obj A) :=
  (abelianStalkCoproductAdjunction f ybar).homEquiv F A

section Families

variable {S : Scheme.{u}}

/-- A product over any small family of geometric points, with varying
coefficients. The small index is essential: the type of all geometric points
itself lives in a larger universe. -/
def abelianSkyscraperFamilyProduct {I : Type u} (p : I → GeometricPoint S)
    (A : I → AddCommGrpCat.{u}) : Sheaf S.smallEtaleTopology AddCommGrpCat.{u} :=
  ∏ᶜ fun i ↦ (toSmallEtalePoint (p i)).skyscraperSheafFunctor.obj (A i)

/-- A specified geometric point over each underlying point, using the
algebraic closure of its residue field. -/
def residueGeometricPoint (s : S) : GeometricPoint S :=
  GeometricPoint.of (AlgebraicClosure (S.residueField s))
    ((Scheme.SpecToEquivOfField (AlgebraicClosure (S.residueField s)) S).symm
      ⟨s, CommRingCat.ofHom (algebraMap (S.residueField s) _)⟩)

omit [HasProducts.{u} AddCommGrpCat.{u}] in
set_option backward.isDefEq.respectTransparency false in
/-- One specified geometric point over each point is already conservative;
no product indexed by the large type of all geometric points is needed. -/
theorem isConservativeFamily_residueGeometricPoint (S : Scheme.{u}) :
    (ObjectProperty.ofObj (fun s : S ↦
      toSmallEtalePoint (residueGeometricPoint s))).IsConservativeFamilyOfPoints := by
  letI : ∀ s : S, IsSepClosed (residueGeometricPoint s).K := fun s ↦
    @IsSepClosed.of_isAlgClosed _ (residueGeometricPoint s).field
      (residueGeometricPoint s).isAlgClosed
  apply Scheme.isConservative_pointSmallEtale
    (fun s : S ↦ (residueGeometricPoint s).hom)
  ext s
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  refine ⟨s, default, ?_⟩
  change ((Scheme.SpecToEquivOfField (AlgebraicClosure (S.residueField s)) S).symm
    ⟨s, CommRingCat.ofHom (algebraMap (S.residueField s) _)⟩) default = s
  simp [Scheme.SpecToEquivOfField]

/-- The degree-zero Godement object, with the stalk at each specified
geometric point as coefficient. -/
def abelianGodement (G : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) :
    Sheaf S.smallEtaleTopology AddCommGrpCat.{u} :=
  abelianSkyscraperFamilyProduct (fun s : S ↦ residueGeometricPoint s)
    (fun s ↦ (toSmallEtalePoint (residueGeometricPoint s)).sheafFiber.obj G)

/-- The canonical map into the Godement object is the product of the stalk
adjunction units. -/
def abelianGodementEmbedding (G : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) :
    G ⟶ abelianGodement G :=
  Pi.lift fun s : S ↦
    (toSmallEtalePoint (residueGeometricPoint s)).skyscraperSheafAdjunction.unit.app G

@[reassoc (attr := simp)]
theorem abelianGodementEmbedding_π
    (G : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) (s : S) :
    abelianGodementEmbedding G ≫ Pi.π _ s =
      (toSmallEtalePoint (residueGeometricPoint s)).skyscraperSheafAdjunction.unit.app G :=
  Pi.lift_π _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The Godement map is monic because its components detect every stalk map. -/
instance abelianGodementEmbedding_mono
    (G : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) :
    Mono (abelianGodementEmbedding G) where
  right_cancellation {F} g h w := by
    apply ((isConservativeFamily_residueGeometricPoint S).jointlyFaithful
      AddCommGrpCat.{u}).map_injective
    rintro ⟨_, ⟨s⟩⟩
    apply ((toSmallEtalePoint (residueGeometricPoint s)).skyscraperSheafAdjunction.homEquiv
      F ((toSmallEtalePoint (residueGeometricPoint s)).sheafFiber.obj G)).injective
    have w' := congrArg (fun k ↦ k ≫ Pi.π _ s) w
    simpa only [Category.assoc, abelianGodementEmbedding_π,
      ← Adjunction.homEquiv_id, ← Adjunction.homEquiv_naturality_left,
      Category.comp_id] using w'

end Families

end AlgebraicGeometry.Scheme.Etale

end
