module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
public import ReasLib.CategoryTheory.Limits.FiniteConnected.Preserves
import ReasLib.CategoryTheory.Filtered.Colimits
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Sites.Pullback
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.Grothendieck.SimplicialTopos

/-!
# Fiber restriction, lower shriek, and component comparisons
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.MorphismOfTopoiIn

noncomputable section

universe u v w

open Functor

namespace CategoryTheory.Grothendieck

variable (F : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (F.obj n))

/-- Fiber inclusions of a fiberwise simplicial site are continuous. -/
instance fiberInclusion_isContinuous [IsFiberwiseSite F J] (n : SimplexCategory) :
    (ι F (op n)).IsContinuous (J (op n)).toGrothendieck (topology F J) :=
  HasSheafTransitions.component_continuous (F := F) (J := J) n

/-- Fiber inclusions of a fiberwise simplicial site are cocontinuous. -/
instance fiberInclusion_isCocontinuous [IsFiberwiseSite F J] (n : SimplexCategory) :
    (ι F (op n)).IsCocontinuous (J (op n)).toGrothendieck (topology F J) :=
  HasSheafTransitions.component_cocontinuous (F := F) (J := J) n

end CategoryTheory.Grothendieck

namespace CategoryTheory.Grothendieck

variable (F : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (F.obj n))

/-- The morphism of topoi `g_n : Sh(C_n) ⟶ Sh(C_total)` associated to the fiber inclusion
`ι F (op n)`. -/
def fiberMorphism (n : SimplexCategory)
    [(ι F (op n)).IsCocontinuous (J (op n)).toGrothendieck (topology F J)]
    [HasSheafify (J (op n)).toGrothendieck (Type w)]
    [∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w, (ι F (op n)).op.HasPointwiseRightKanExtension P] :
    MorphismOfTopoiIn (topology F J) (J (op n)).toGrothendieck :=
  (ι F (op n)).morphismOfTopoiInOfCocontinuous (J (op n)).toGrothendieck (topology F J)

/-- Inverse image of `g_n` is the sheafified cocontinuous pullback along `ι F (op n)`. -/
theorem fiberMorphism_inverseImage (n : SimplexCategory)
    [(ι F (op n)).IsCocontinuous (J (op n)).toGrothendieck (topology F J)]
    [HasSheafify (J (op n)).toGrothendieck (Type w)]
    [∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w, (ι F (op n)).op.HasPointwiseRightKanExtension P] :
    (fiberMorphism F J n)⁻¹ =
      (ι F (op n)).sheafPullbackCocontinuous (Type w)
        (J (op n)).toGrothendieck (topology F J) :=
  rfl

/-- Restriction of sheaves along the degree-`n` fiber inclusion, i.e. `F ↦ F_n`. -/
abbrev fiberRestrict (A : Type (w + 1)) [Category.{w} A] (n : SimplexCategory)
    [(ι F (op n)).IsContinuous (J (op n)).toGrothendieck (topology F J)] :
    Sheaf (topology F J) A ⥤ Sheaf ((J (op n)).toGrothendieck) A :=
  (ι F (op n)).sheafPushforwardContinuous A (J (op n)).toGrothendieck (topology F J)

/-- Type-valued lower shriek `g^{Sh}_{n!}` along the degree-`n` fiber inclusion. -/
abbrev fiberSheafLowerShriek (n : SimplexCategory)
    [(ι F (op n)).IsContinuous (J (op n)).toGrothendieck (topology F J)]
    [HasWeakSheafify (topology F J) (Type w)]
    [∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w, (ι F (op n)).op.HasLeftKanExtension P] :
    Sheaf ((J (op n)).toGrothendieck) (Type w) ⥤ Sheaf (topology F J) (Type w) :=
  (ι F (op n)).sheafPullback (Type w) (J (op n)).toGrothendieck (topology F J)

/-- Abelian lower shriek `g_{n!}` along the degree-`n` fiber inclusion. -/
abbrev fiberAbelianLowerShriek (n : SimplexCategory)
    [(ι F (op n)).IsContinuous (J (op n)).toGrothendieck (topology F J)]
    [HasWeakSheafify (topology F J) AddCommGrpCat.{w}]
    [∀ P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w}, (ι F (op n)).op.HasLeftKanExtension P] :
    Sheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w} ⥤
      Sheaf (topology F J) AddCommGrpCat.{w} :=
  (ι F (op n)).sheafPullback AddCommGrpCat.{w} (J (op n)).toGrothendieck (topology F J)

/-- The canonical cocontinuous-to-continuous comparison along `ι F (op n)`. -/
def fiberInverseImageIso (n : SimplexCategory)
    [(ι F (op n)).IsContinuous (J (op n)).toGrothendieck (topology F J)]
    [(ι F (op n)).IsCocontinuous (J (op n)).toGrothendieck (topology F J)]
    [HasWeakSheafify (J (op n)).toGrothendieck (Type w)]
    [HasWeakSheafify (topology F J) (Type w)]
    [∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w, (ι F (op n)).op.HasPointwiseRightKanExtension P] :
    (ι F (op n)).sheafPullbackCocontinuous (Type w)
        (J (op n)).toGrothendieck (topology F J) ≅
      fiberRestrict F J (Type w) n :=
  Functor.CocontinuousPullback.comparisonIso (ι F (op n))
    (J (op n)).toGrothendieck (topology F J)

/-- The forward map of `fiberInverseImageIso` is the canonical comparison. -/
theorem fiberInverseImageIso_hom (n : SimplexCategory)
    [(ι F (op n)).IsContinuous (J (op n)).toGrothendieck (topology F J)]
    [(ι F (op n)).IsCocontinuous (J (op n)).toGrothendieck (topology F J)]
    [HasWeakSheafify (J (op n)).toGrothendieck (Type w)]
    [HasWeakSheafify (topology F J) (Type w)]
    [∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w, (ι F (op n)).op.HasPointwiseRightKanExtension P] :
    (fiberInverseImageIso F J n).hom =
      Functor.CocontinuousPullback.comparison (ι F (op n))
        (J (op n)).toGrothendieck (topology F J) :=
  rfl

/-- Type-valued lower shriek is left adjoint to restriction along `ι F (op n)`. -/
def fiberSheafLowerShriek_adjunction (n : SimplexCategory)
    [(ι F (op n)).IsContinuous (J (op n)).toGrothendieck (topology F J)]
    [HasWeakSheafify (topology F J) (Type w)]
    [∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w, (ι F (op n)).op.HasLeftKanExtension P] :
    fiberSheafLowerShriek F J n ⊣ fiberRestrict F J (Type w) n :=
  (ι F (op n)).sheafAdjunctionContinuous (Type w)
    (J (op n)).toGrothendieck (topology F J)

/-- Abelian lower shriek is left adjoint to restriction along `ι F (op n)`. -/
def fiberAbelianLowerShriek_adjunction (n : SimplexCategory)
    [(ι F (op n)).IsContinuous (J (op n)).toGrothendieck (topology F J)]
    [HasWeakSheafify (topology F J) AddCommGrpCat.{w}]
    [∀ P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w}, (ι F (op n)).op.HasLeftKanExtension P] :
    fiberAbelianLowerShriek F J n ⊣ fiberRestrict F J AddCommGrpCat.{w} n :=
  (ι F (op n)).sheafAdjunctionContinuous AddCommGrpCat.{w}
    (J (op n)).toGrothendieck (topology F J)

variable [IsFiberwiseSite F J]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [HasWeakSheafify (topology F J) (Type w)]
variable [∀ n, HasSheafify (J n).toGrothendieck (Type w)]
variable [∀ n, ∀ P : (F.obj n)ᵒᵖ ⥤ Type w, (ι F n).op.HasPointwiseRightKanExtension P]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w, (ι F (op n)).op.HasLeftKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ Type w),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]

/-- The canonical component map `f_φ⁻¹ G ⟶ (g^{Sh}_{n!} G)_m`. -/
def fiberSheafLowerShriek_component {n m : SimplexCategory} (φ : n ⟶ m)
    (G : Sheaf ((J (op n)).toGrothendieck) (Type w)) :
    ((F.map φ.op).toFunctor.sheafPullbackCocontinuous (Type w)
      (J (op m)).toGrothendieck (J (op n)).toGrothendieck).obj G ⟶
      (fiberRestrict F J (Type w) m).obj ((fiberSheafLowerShriek F J n).obj G) :=
  (presheafToSheaf ((J (op m)).toGrothendieck) (Type w)).map
      (whiskerLeft (F.map φ.op).toFunctor.op
        ((sheafToPresheaf ((J (op n)).toGrothendieck) (Type w)).map
          ((fiberSheafLowerShriek_adjunction F J n).unit.app G))) ≫
    (presheafToSheaf ((J (op m)).toGrothendieck) (Type w)).map
      (whiskerRight (NatTrans.op (ιNatTrans φ.op))
        (((fiberSheafLowerShriek F J n).obj G).obj)) ≫
    (sheafificationAdjunction ((J (op m)).toGrothendieck) (Type w)).counit.app
      ((fiberRestrict F J (Type w) m).obj ((fiberSheafLowerShriek F J n).obj G))

omit [∀ n, HasSheafify (J n).toGrothendieck (Type w)]
  [∀ n, ∀ P : (F.obj n)ᵒᵖ ⥤ Type w, (ι F n).op.HasPointwiseRightKanExtension P]
  [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ Type w),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P] in
set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the canonical type-valued component map. -/
theorem fiberSheafLowerShriek_component_naturality {n m : SimplexCategory}
    (φ : n ⟶ m)
    {G H : Sheaf (J (op n)).toGrothendieck (Type w)} (f : G ⟶ H) :
    ((F.map φ.op).toFunctor.sheafPullbackCocontinuous (Type w)
        (J (op m)).toGrothendieck (J (op n)).toGrothendieck).map f ≫
        fiberSheafLowerShriek_component F J φ H =
      fiberSheafLowerShriek_component F J φ G ≫
        (fiberRestrict F J (Type w) m).map
          ((fiberSheafLowerShriek F J n).map f) := by
  let A := presheafToSheaf (J (op m)).toGrothendieck (Type w)
  let t := (F.map φ.op).toFunctor.op
  let adj := fiberSheafLowerShriek_adjunction F J n
  let l := (fiberSheafLowerShriek F J n).map f
  let r := (fiberRestrict F J (Type w) m).map l
  let aG := whiskerLeft t (adj.unit.app G).hom
  let aH := whiskerLeft t (adj.unit.app H).hom
  let bG := whiskerRight (NatTrans.op (ιNatTrans φ.op))
    ((fiberSheafLowerShriek F J n).obj G).obj
  let bH := whiskerRight (NatTrans.op (ιNatTrans φ.op))
    ((fiberSheafLowerShriek F J n).obj H).obj
  have ha : whiskerLeft t f.hom ≫ aH =
      aG ≫ whiskerLeft t ((fiberRestrict F J (Type w) n).map l).hom := by
    apply NatTrans.ext
    funext X
    exact congrArg (fun k => k.hom.app (t.obj X)) (adj.unit.naturality f)
  have hb : whiskerLeft t ((fiberRestrict F J (Type w) n).map l).hom ≫ bH =
      bG ≫ r.hom := by
    apply NatTrans.ext
    funext X
    exact (l.hom.naturality ((NatTrans.op (ιNatTrans φ.op)).app X)).symm
  have hab : (whiskerLeft t f.hom ≫ aH) ≫ bH = (aG ≫ bG) ≫ r.hom := by
    rw [ha, Category.assoc, hb, ← Category.assoc]
  have hc := (sheafificationAdjunction (J (op m)).toGrothendieck
    (Type w)).counit.naturality r
  change A.map r.hom ≫ _ = _ ≫ r at hc
  change A.map (whiskerLeft t f.hom) ≫ (A.map aH ≫ (A.map bH ≫ _)) =
    A.map aG ≫ (A.map bG ≫ (_ ≫ r))
  rw [← hc]
  simpa only [Functor.map_comp, Category.assoc] using
    congrArg (fun k => A.map k ≫
      (sheafificationAdjunction (J (op m)).toGrothendieck (Type w)).counit.app
        ((fiberRestrict F J (Type w) m).obj
          ((fiberSheafLowerShriek F J n).obj H))) hab

/-- The coproduct comparison morphism
`∐_{φ : n ⟶ m} f_φ⁻¹ G ⟶ (g^{Sh}_{n!} G)_m`. -/
def fiberSheafLowerShriek_componentCoproductHom (n m : SimplexCategory)
    [HasColimitsOfShape (Discrete (n ⟶ m))
      (Sheaf ((J (op m)).toGrothendieck) (Type w))]
    (G : Sheaf ((J (op n)).toGrothendieck) (Type w)) :
    (∐ fun φ : n ⟶ m =>
      ((F.map φ.op).toFunctor.sheafPullbackCocontinuous (Type w)
        (J (op m)).toGrothendieck (J (op n)).toGrothendieck).obj G) ⟶
      (fiberRestrict F J (Type w) m).obj ((fiberSheafLowerShriek F J n).obj G) :=
  Limits.Sigma.desc fun φ => fiberSheafLowerShriek_component F J φ G

/-- The coproduct comparison morphism is an isomorphism. -/
instance fiberSheafLowerShriek_componentCoproductHom_isIso (n m : SimplexCategory)
    [HasColimitsOfShape (Discrete (n ⟶ m))
      (Sheaf ((J (op m)).toGrothendieck) (Type w))]
    (G : Sheaf ((J (op n)).toGrothendieck) (Type w)) :
    IsIso (fiberSheafLowerShriek_componentCoproductHom F J n m G) :=
  sorry

/-- The coproduct inclusion of `f_φ⁻¹ G` followed by the comparison is the component map. -/
theorem fiberSheafLowerShriek_componentCoproduct_ι (n m : SimplexCategory)
    [HasColimitsOfShape (Discrete (n ⟶ m))
      (Sheaf ((J (op m)).toGrothendieck) (Type w))]
    (G : Sheaf ((J (op n)).toGrothendieck) (Type w)) (φ : n ⟶ m) :
    Sigma.ι (fun ψ : n ⟶ m =>
        ((F.map ψ.op).toFunctor.sheafPullbackCocontinuous (Type w)
          (J (op m)).toGrothendieck (J (op n)).toGrothendieck).obj G) φ ≫
      fiberSheafLowerShriek_componentCoproductHom F J n m G =
      fiberSheafLowerShriek_component F J φ G :=
  by
    apply Sigma.ι_desc

omit [∀ n, HasSheafify (J n).toGrothendieck (Type w)]
  [∀ n, ∀ P : (F.obj n)ᵒᵖ ⥤ Type w, (ι F n).op.HasPointwiseRightKanExtension P]
  [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ Type w),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P] in
/-- Naturality of the specified coproduct comparison, with its actual coproduct map. -/
theorem fiberSheafLowerShriek_componentCoproductHom_naturality (n m : SimplexCategory)
    [HasColimitsOfShape (Discrete (n ⟶ m))
      (Sheaf ((J (op m)).toGrothendieck) (Type w))]
    {G H : Sheaf ((J (op n)).toGrothendieck) (Type w)} (f : G ⟶ H) :
    Limits.Sigma.map (fun φ : n ⟶ m =>
      ((F.map φ.op).toFunctor.sheafPullbackCocontinuous (Type w)
        (J (op m)).toGrothendieck (J (op n)).toGrothendieck).map f) ≫
      fiberSheafLowerShriek_componentCoproductHom F J n m H =
    fiberSheafLowerShriek_componentCoproductHom F J n m G ≫
      (fiberRestrict F J (Type w) m).map ((fiberSheafLowerShriek F J n).map f) := by
  apply Sigma.hom_ext
  intro φ
  simpa only [fiberSheafLowerShriek_componentCoproductHom, Category.assoc,
    Sigma.ι_desc_assoc, Sigma.ι_desc, Sigma.ι_map_assoc] using
    fiberSheafLowerShriek_component_naturality F J φ f

set_option backward.isDefEq.respectTransparency false in
/-- The component formula as a natural isomorphism. Its forward map is precisely
`fiberSheafLowerShriek_componentCoproductHom`; only its specified inverse uses D1. -/
def fiberSheafLowerShriek_componentCoproductIso (n m : SimplexCategory)
    [HasColimitsOfShape (Discrete (n ⟶ m))
      (Sheaf ((J (op m)).toGrothendieck) (Type w))] :
    Functor.pi' (fun φ : n ⟶ m =>
      (F.map φ.op).toFunctor.sheafPullbackCocontinuous (Type w)
        (J (op m)).toGrothendieck (J (op n)).toGrothendieck) ⋙ Sigma.functor (n ⟶ m) ≅
      fiberSheafLowerShriek F J n ⋙ fiberRestrict F J (Type w) m :=
  NatIso.ofComponents (fun G =>
    @asIso _ _ _ _ (fiberSheafLowerShriek_componentCoproductHom F J n m G)
      (fiberSheafLowerShriek_componentCoproductHom_isIso F J n m G))
    (fun f => fiberSheafLowerShriek_componentCoproductHom_naturality F J n m f)

omit [∀ n, HasSheafify (J n).toGrothendieck (Type w)]
  [∀ n, ∀ P : (F.obj n)ᵒᵖ ⥤ Type w, (ι F n).op.HasPointwiseRightKanExtension P]
  [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ Type w),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P] in
/-- The natural component formula retains the prescribed canonical forward map. -/
theorem fiberSheafLowerShriek_componentCoproductIso_hom_app (n m : SimplexCategory)
    [HasColimitsOfShape (Discrete (n ⟶ m))
      (Sheaf ((J (op m)).toGrothendieck) (Type w))]
    (G : Sheaf ((J (op n)).toGrothendieck) (Type w)) :
    (fiberSheafLowerShriek_componentCoproductIso F J n m).hom.app G =
      fiberSheafLowerShriek_componentCoproductHom F J n m G := rfl

end CategoryTheory.Grothendieck

namespace CategoryTheory.Grothendieck

variable (F : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (F.obj n))
variable [IsFiberwiseSite F J]
variable [HasWeakSheafify (topology F J) AddCommGrpCat.{w}]

/-- The canonical component map `f_φ⁻¹ G ⟶ (g_{n!} G)_m` of abelian sheaves. -/
def fiberAbelianLowerShriek_component {n m : SimplexCategory}
    [HasWeakSheafify (J (op n)).toGrothendieck AddCommGrpCat.{w}]
    [HasWeakSheafify (J (op m)).toGrothendieck AddCommGrpCat.{w}]
    [∀ P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w},
      (ι F (op n)).op.HasLeftKanExtension P]
    (φ : n ⟶ m)
    (G : Sheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w}) :
    ((F.map φ.op).toFunctor.sheafPullbackCocontinuous AddCommGrpCat.{w}
      (J (op m)).toGrothendieck (J (op n)).toGrothendieck).obj G ⟶
      (fiberRestrict F J AddCommGrpCat.{w} m).obj
        ((fiberAbelianLowerShriek F J n).obj G) :=
  (presheafToSheaf ((J (op m)).toGrothendieck) AddCommGrpCat.{w}).map
      (whiskerLeft (F.map φ.op).toFunctor.op
        ((sheafToPresheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w}).map
          ((fiberAbelianLowerShriek_adjunction F J n).unit.app G))) ≫
    (presheafToSheaf ((J (op m)).toGrothendieck) AddCommGrpCat.{w}).map
      (whiskerRight (NatTrans.op (ιNatTrans φ.op))
        (((fiberAbelianLowerShriek F J n).obj G).obj)) ≫
    (sheafificationAdjunction ((J (op m)).toGrothendieck) AddCommGrpCat.{w}).counit.app
      ((fiberRestrict F J AddCommGrpCat.{w} m).obj
        ((fiberAbelianLowerShriek F J n).obj G))

/-- The direct-sum comparison morphism of abelian sheaves. -/
def fiberAbelianLowerShriek_componentBiproductHom (n m : SimplexCategory)
    [HasWeakSheafify (J (op n)).toGrothendieck AddCommGrpCat.{w}]
    [HasWeakSheafify (J (op m)).toGrothendieck AddCommGrpCat.{w}]
    [∀ P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w},
      (ι F (op n)).op.HasLeftKanExtension P]
    [HasColimitsOfShape (Discrete (n ⟶ m))
      (Sheaf ((J (op m)).toGrothendieck) AddCommGrpCat.{w})]
    (G : Sheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w}) :
    (∐ fun φ : n ⟶ m =>
      ((F.map φ.op).toFunctor.sheafPullbackCocontinuous AddCommGrpCat.{w}
        (J (op m)).toGrothendieck (J (op n)).toGrothendieck).obj G) ⟶
      (fiberRestrict F J AddCommGrpCat.{w} m).obj
        ((fiberAbelianLowerShriek F J n).obj G) :=
  Limits.Sigma.desc fun φ => fiberAbelianLowerShriek_component F J φ G

/-- The abelian direct-sum comparison morphism is an isomorphism. -/
instance fiberAbelianLowerShriek_componentBiproductHom_isIso (n m : SimplexCategory)
    [HasWeakSheafify (J (op n)).toGrothendieck AddCommGrpCat.{w}]
    [HasWeakSheafify (J (op m)).toGrothendieck AddCommGrpCat.{w}]
    [∀ P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w},
      (ι F (op n)).op.HasLeftKanExtension P]
    [HasColimitsOfShape (Discrete (n ⟶ m))
      (Sheaf ((J (op m)).toGrothendieck) AddCommGrpCat.{w})]
    (G : Sheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w}) :
    IsIso (fiberAbelianLowerShriek_componentBiproductHom F J n m G) :=
  sorry

/-- The direct-sum inclusion of `f_φ⁻¹ G` followed by the comparison is the component map. -/
theorem fiberAbelianLowerShriek_componentBiproduct_ι (n m : SimplexCategory)
    [HasWeakSheafify (J (op n)).toGrothendieck AddCommGrpCat.{w}]
    [HasWeakSheafify (J (op m)).toGrothendieck AddCommGrpCat.{w}]
    [∀ P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w},
      (ι F (op n)).op.HasLeftKanExtension P]
    [HasColimitsOfShape (Discrete (n ⟶ m))
      (Sheaf ((J (op m)).toGrothendieck) AddCommGrpCat.{w})]
    (G : Sheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w}) (φ : n ⟶ m) :
    Sigma.ι (fun ψ : n ⟶ m =>
        ((F.map ψ.op).toFunctor.sheafPullbackCocontinuous AddCommGrpCat.{w}
          (J (op m)).toGrothendieck (J (op n)).toGrothendieck).obj G) φ ≫
      fiberAbelianLowerShriek_componentBiproductHom F J n m G =
      fiberAbelianLowerShriek_component F J φ G :=
  by
    apply Sigma.ι_desc

end CategoryTheory.Grothendieck

namespace CategoryTheory.Grothendieck

variable (F : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (F.obj n))
variable [IsFiberwiseSite F J]

variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [HasWeakSheafify (topology F J) (Type w)]
variable [∀ n, HasSheafify (J n).toGrothendieck (Type w)]
variable [HasSheafify (topology F J) (Type w)]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w, (ι F (op n)).op.HasLeftKanExtension P]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w, (ι F (op n)).op.HasPointwiseRightKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ Type w),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]

/-- The inverse image of the canonical fiber topos morphism is naturally isomorphic to restriction. -/
def fiberMorphism_inverseImage_iso_fiberRestrict (n : SimplexCategory) :
    (fiberMorphism F J n)⁻¹ ≅ fiberRestrict F J (Type w) n :=
  CategoryTheory.eqToIso (fiberMorphism_inverseImage F J n) ≪≫ fiberInverseImageIso F J n

/-- Discrete colimits of sheaves preserve finite connected limits: compute the colimit
in presheaves and sheafify. The Type-valued assertion is the componentwise-filtered
colimit theorem (each discrete component has one object). -/
private theorem sheafCoproduct_preservesFiniteConnectedLimits
    {C : Type u} [Category.{v} C] (K : GrothendieckTopology C)
    [HasSheafify K (Type w)] (α : Type) :
    PreservesFiniteConnectedLimits (colim : (Discrete α ⥤ Sheaf K (Type w)) ⥤ _) := by
  letI : HasSpanCocones (Discrete α) := HasSpanCocones.of (by
    intro X Y Z f g
    exact ⟨X, Discrete.eqToHom (Discrete.eq_of_hom f).symm,
      Discrete.eqToHom (Discrete.eq_of_hom g).symm, Subsingleton.elim _ _⟩)
  letI : HasParallelPairCocones (Discrete α) := ⟨fun {X Y} f g =>
    ⟨Cofork.ofπ (𝟙 Y) (Subsingleton.elim _ _)⟩⟩
  letI : PreservesFiniteConnectedLimits (colim : (Discrete α ⥤ Type w) ⥤ _) :=
    Types.FilteredColimit.preservesFiniteConnectedLimits
  let U := sheafToPresheaf K (Type w)
  let A := presheafToSheaf K (Type w)
  let W := (whiskeringRight (Discrete α) _ _).obj U
  let e : W ⋙ colim ⋙ A ≅ (colim : (Discrete α ⥤ Sheaf K (Type w)) ⥤ _) :=
    isoWhiskerLeft W (preservesColimitNatIso A) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight (whiskeringRightObjCompIso U A) colim ≪≫
      isoWhiskerRight ((whiskeringRight (Discrete α) _ _).mapIso
        (asIso (sheafificationAdjunction K (Type w)).counit)) colim ≪≫
      isoWhiskerRight (whiskeringRightObjIdIso) colim ≪≫ Functor.leftUnitor colim
  refine ⟨fun I _ _ _ => ?_⟩
  letI : PreservesLimitsOfShape I (colim : (Discrete α ⥤ Cᵒᵖ ⥤ Type w) ⥤ _) :=
    inferInstance
  exact preservesLimitsOfShape_of_natIso e

/-- Type-valued fiber lower shriek preserves finite connected limits. The canonical
simplex-indexed coproduct formula gives preservation on each fiber, and fiberwise
evaluations jointly reflect limits. -/
instance fiberSheafLowerShriek_preservesFiniteConnectedLimits (n : SimplexCategory)
    [∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w, (ι F (op n)).op.HasPointwiseLeftKanExtension P] :
    PreservesFiniteConnectedLimits (fiberSheafLowerShriek F J n) := by
  let L := fiberSheafLowerShriek F J n
  have hm (m : SimplexCategory) :
      PreservesFiniteConnectedLimits (L ⋙ fiberRestrict F J (Type w) m) := by
    let T (φ : n ⟶ m) := (F.map φ.op).toFunctor.sheafPullbackCocontinuous (Type w)
      (J (op m)).toGrothendieck (J (op n)).toGrothendieck
    let D := Functor.pi' T ⋙
      (piEquivalenceFunctorDiscrete (n ⟶ m) (Sheaf (J (op m)).toGrothendieck (Type w))).functor
    haveI (φ : n ⟶ m) : PreservesFiniteLimits (T φ) := by
      dsimp [T, Functor.sheafPullbackCocontinuous]
      infer_instance
    letI : PreservesFiniteConnectedLimits D := ⟨fun I _ _ _ =>
      preservesLimitsOfShape_of_evaluation D I (fun φ => by
        change PreservesLimitsOfShape I (T φ.as)
        infer_instance)⟩
    letI := sheafCoproduct_preservesFiniteConnectedLimits (J (op m)).toGrothendieck (n ⟶ m)
    have hD : PreservesFiniteConnectedLimits (D ⋙ colim) := inferInstance
    change PreservesFiniteConnectedLimits (Functor.pi' T ⋙ Sigma.functor (n ⟶ m)) at hD
    letI := hD
    exact PreservesFiniteConnectedLimits.ofIso
      (fiberSheafLowerShriek_componentCoproductIso F J n m)
  refine ⟨fun I _ _ _ => ⟨fun {D} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩
  apply isLimitOfReflects (sheafToPresheaf (topology F J) (Type w))
  apply evaluationJointlyReflectsLimits
  intro X
  let m := X.unop.base.unop
  letI := hm m
  exact isLimitOfPreserves
    (((L ⋙ fiberRestrict F J (Type w) m) ⋙ sheafToPresheaf (J (op m)).toGrothendieck (Type w)) ⋙
      (evaluation (F.obj (op m))ᵒᵖ (Type w)).obj (op X.unop.fiber)) hc

end CategoryTheory.Grothendieck

namespace CategoryTheory.Grothendieck

variable (F : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (F.obj n))
variable [IsFiberwiseSite F J]

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the canonical abelian component map. -/
theorem fiberAbelianLowerShriek_component_naturality {n m : SimplexCategory}
    [HasWeakSheafify (topology F J) AddCommGrpCat.{w}]
    [HasWeakSheafify (J (op n)).toGrothendieck AddCommGrpCat.{w}]
    [HasWeakSheafify (J (op m)).toGrothendieck AddCommGrpCat.{w}]
    [∀ P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w},
      (ι F (op n)).op.HasLeftKanExtension P]
    (φ : n ⟶ m)
    {G H : Sheaf (J (op n)).toGrothendieck AddCommGrpCat.{w}} (f : G ⟶ H) :
    ((F.map φ.op).toFunctor.sheafPullbackCocontinuous AddCommGrpCat.{w}
        (J (op m)).toGrothendieck (J (op n)).toGrothendieck).map f ≫
        fiberAbelianLowerShriek_component F J φ H =
      fiberAbelianLowerShriek_component F J φ G ≫
        (fiberRestrict F J AddCommGrpCat.{w} m).map
          ((fiberAbelianLowerShriek F J n).map f) := by
  let A := presheafToSheaf (J (op m)).toGrothendieck AddCommGrpCat.{w}
  let t := (F.map φ.op).toFunctor.op
  let adj := fiberAbelianLowerShriek_adjunction F J n
  let l := (fiberAbelianLowerShriek F J n).map f
  let r := (fiberRestrict F J AddCommGrpCat.{w} m).map l
  let aG := whiskerLeft t (adj.unit.app G).hom
  let aH := whiskerLeft t (adj.unit.app H).hom
  let bG := whiskerRight (NatTrans.op (ιNatTrans φ.op))
    ((fiberAbelianLowerShriek F J n).obj G).obj
  let bH := whiskerRight (NatTrans.op (ιNatTrans φ.op))
    ((fiberAbelianLowerShriek F J n).obj H).obj
  have ha : whiskerLeft t f.hom ≫ aH =
      aG ≫ whiskerLeft t ((fiberRestrict F J AddCommGrpCat.{w} n).map l).hom := by
    apply NatTrans.ext
    funext X
    exact congrArg (fun k => k.hom.app (t.obj X)) (adj.unit.naturality f)
  have hb : whiskerLeft t ((fiberRestrict F J AddCommGrpCat.{w} n).map l).hom ≫ bH =
      bG ≫ r.hom := by
    apply NatTrans.ext
    funext X
    exact (l.hom.naturality ((NatTrans.op (ιNatTrans φ.op)).app X)).symm
  have hab : (whiskerLeft t f.hom ≫ aH) ≫ bH = (aG ≫ bG) ≫ r.hom := by
    rw [ha, Category.assoc, hb, ← Category.assoc]
  have hc := (sheafificationAdjunction (J (op m)).toGrothendieck
    AddCommGrpCat.{w}).counit.naturality r
  change A.map r.hom ≫ _ = _ ≫ r at hc
  change A.map (whiskerLeft t f.hom) ≫ (A.map aH ≫ (A.map bH ≫ _)) =
    A.map aG ≫ (A.map bG ≫ (_ ≫ r))
  rw [← hc]
  simpa only [Functor.map_comp, Category.assoc] using
    congrArg (fun k => A.map k ≫
      (sheafificationAdjunction (J (op m)).toGrothendieck AddCommGrpCat.{w}).counit.app
        ((fiberRestrict F J AddCommGrpCat.{w} m).obj
          ((fiberAbelianLowerShriek F J n).obj H))) hab

/-- Naturality of the specified abelian direct-sum comparison, with its actual coproduct map. -/
theorem fiberAbelianLowerShriek_componentBiproductHom_naturality (n m : SimplexCategory)
    [HasWeakSheafify (topology F J) AddCommGrpCat.{w}]
    [HasWeakSheafify (J (op n)).toGrothendieck AddCommGrpCat.{w}]
    [HasWeakSheafify (J (op m)).toGrothendieck AddCommGrpCat.{w}]
    [∀ P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w},
      (ι F (op n)).op.HasLeftKanExtension P]
    [HasColimitsOfShape (Discrete (n ⟶ m))
      (Sheaf ((J (op m)).toGrothendieck) AddCommGrpCat.{w})]
    {G H : Sheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w}} (f : G ⟶ H) :
    Limits.Sigma.map (fun φ : n ⟶ m =>
      ((F.map φ.op).toFunctor.sheafPullbackCocontinuous AddCommGrpCat.{w}
        (J (op m)).toGrothendieck (J (op n)).toGrothendieck).map f) ≫
      fiberAbelianLowerShriek_componentBiproductHom F J n m H =
    fiberAbelianLowerShriek_componentBiproductHom F J n m G ≫
      (fiberRestrict F J AddCommGrpCat.{w} m).map ((fiberAbelianLowerShriek F J n).map f) := by
  apply Sigma.hom_ext
  intro φ
  simpa only [fiberAbelianLowerShriek_componentBiproductHom, Category.assoc,
    Sigma.ι_desc_assoc, Sigma.ι_desc, Sigma.ι_map_assoc] using
    fiberAbelianLowerShriek_component_naturality F J φ f

set_option backward.isDefEq.respectTransparency false in
/-- The component formula as a natural isomorphism. Its forward map is precisely
`fiberAbelianLowerShriek_componentBiproductHom`; only its specified inverse uses D1. -/
def fiberAbelianLowerShriek_componentBiproductIso (n m : SimplexCategory)
    [HasWeakSheafify (topology F J) AddCommGrpCat.{w}]
    [HasWeakSheafify (J (op n)).toGrothendieck AddCommGrpCat.{w}]
    [HasWeakSheafify (J (op m)).toGrothendieck AddCommGrpCat.{w}]
    [∀ P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w},
      (ι F (op n)).op.HasLeftKanExtension P]
    [HasColimitsOfShape (Discrete (n ⟶ m))
      (Sheaf ((J (op m)).toGrothendieck) AddCommGrpCat.{w})] :
    Functor.pi' (fun φ : n ⟶ m =>
      (F.map φ.op).toFunctor.sheafPullbackCocontinuous AddCommGrpCat.{w}
        (J (op m)).toGrothendieck (J (op n)).toGrothendieck) ⋙ Sigma.functor (n ⟶ m) ≅
      fiberAbelianLowerShriek F J n ⋙ fiberRestrict F J AddCommGrpCat.{w} m :=
  NatIso.ofComponents (fun G =>
    @asIso _ _ _ _ (fiberAbelianLowerShriek_componentBiproductHom F J n m G)
      (fiberAbelianLowerShriek_componentBiproductHom_isIso F J n m G))
    (fun f => fiberAbelianLowerShriek_componentBiproductHom_naturality F J n m f)

/-- The natural component formula retains the prescribed canonical forward map. -/
theorem fiberAbelianLowerShriek_componentBiproductIso_hom_app (n m : SimplexCategory)
    [HasWeakSheafify (topology F J) AddCommGrpCat.{w}]
    [HasWeakSheafify (J (op n)).toGrothendieck AddCommGrpCat.{w}]
    [HasWeakSheafify (J (op m)).toGrothendieck AddCommGrpCat.{w}]
    [∀ P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w},
      (ι F (op n)).op.HasLeftKanExtension P]
    [HasColimitsOfShape (Discrete (n ⟶ m))
      (Sheaf ((J (op m)).toGrothendieck) AddCommGrpCat.{w})]
    (G : Sheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w}) :
    (fiberAbelianLowerShriek_componentBiproductIso F J n m).hom.app G =
      fiberAbelianLowerShriek_componentBiproductHom F J n m G := rfl

/-- Fiber restrictions jointly detect monomorphisms, since every total-site object
belongs to a fiber. -/
theorem mono_of_fiberRestrict_map_mono
    {G H : Sheaf (topology F J) AddCommGrpCat.{w}} (f : G ⟶ H)
    (hf : ∀ m, Mono ((fiberRestrict F J AddCommGrpCat.{w} m).map f)) : Mono f := by
  constructor
  intro Z g h e
  apply (sheafToPresheaf (topology F J) AddCommGrpCat.{w}).map_injective
  apply NatTrans.ext
  funext X
  haveI := hf X.unop.base.unop
  have he : (fiberRestrict F J AddCommGrpCat.{w} X.unop.base.unop).map g =
      (fiberRestrict F J AddCommGrpCat.{w} X.unop.base.unop).map h := by
    apply (cancel_mono ((fiberRestrict F J AddCommGrpCat.{w} X.unop.base.unop).map f)).mp
    simpa only [← Functor.map_comp] using
      congrArg (fun k => (fiberRestrict F J AddCommGrpCat.{w} X.unop.base.unop).map k) e
  exact congrArg (fun k => k.hom.app (op X.unop.fiber)) he

set_option backward.isDefEq.respectTransparency false in
/-- Abelian fiber lower shriek is exact: on each fiber it is a finite direct sum
of inverse images. The sheafification and Kan hypotheses are retained explicitly. -/
theorem fiberAbelianLowerShriek_exact (n : SimplexCategory)
    [HasSheafify (topology F J) AddCommGrpCat.{w}]
    [∀ P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w},
      (ι F (op n)).op.HasLeftKanExtension P]
    [∀ m, HasSheafify (J m).toGrothendieck AddCommGrpCat.{w}] :
    exactFunctor
      (Sheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w})
      (Sheaf (topology F J) AddCommGrpCat.{w})
      (fiberAbelianLowerShriek F J n) :=
  by
    let L := fiberAbelianLowerShriek F J n
    let adj := fiberAbelianLowerShriek_adjunction F J n
    letI : L.IsLeftAdjoint := adj.isLeftAdjoint
    letI : L.PreservesMonomorphisms := ⟨fun {G H} f _ => by
      apply mono_of_fiberRestrict_map_mono F J
      intro m
      let T (φ : n ⟶ m) :=
        (F.map φ.op).toFunctor.sheafPullbackCocontinuous AddCommGrpCat.{w}
          (J (op m)).toGrothendieck (J (op n)).toGrothendieck
      haveI (φ : n ⟶ m) : PreservesFiniteLimits (T φ) := by
        dsimp [T, Functor.sheafPullbackCocontinuous]
        infer_instance
      letI : HasFiniteBiproducts (Sheaf (J (op m)).toGrothendieck AddCommGrpCat.{w}) :=
        Abelian.hasFiniteBiproducts
      let s := Limits.Sigma.map (f := fun φ : n ⟶ m => (T φ).obj G)
        (g := fun φ : n ⟶ m => (T φ).obj H) (fun φ => (T φ).map f)
      haveI : Mono s := by dsimp [s]; infer_instance
      have eq : fiberAbelianLowerShriek_componentBiproductHom F J n m G ≫
          (fiberRestrict F J AddCommGrpCat.{w} m).map (L.map f) =
          s ≫ fiberAbelianLowerShriek_componentBiproductHom F J n m H := by
        apply Sigma.hom_ext
        intro φ
        simpa only [s, L, T, fiberAbelianLowerShriek_componentBiproductHom,
          Category.assoc, Sigma.ι_desc_assoc, Sigma.ι_desc, Sigma.ι_map_assoc] using
          (fiberAbelianLowerShriek_component_naturality F J φ f).symm
      haveI : Mono (fiberAbelianLowerShriek_componentBiproductHom F J n m G ≫
          (fiberRestrict F J AddCommGrpCat.{w} m).map (L.map f)) := by
        rw [eq]
        infer_instance
      exact (mono_comp_iff_of_isIso
        (fiberAbelianLowerShriek_componentBiproductHom F J n m G)
        ((fiberRestrict F J AddCommGrpCat.{w} m).map (L.map f))).mp (by
          rw [eq]
          infer_instance)⟩
    letI : L.PreservesHomology :=
      Functor.preservesHomology_of_preservesMonos_and_cokernels L
    change PreservesFiniteLimits L ∧ PreservesFiniteColimits L
    exact ⟨Functor.preservesFiniteLimits_of_preservesHomology L, inferInstance⟩

end CategoryTheory.Grothendieck
