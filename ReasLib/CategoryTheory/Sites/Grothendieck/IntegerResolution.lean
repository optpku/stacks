module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Sites.Abelian
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Integer
public import ReasLib.CategoryTheory.Sites.Grothendieck.LowerShriek

/-!
# Alternating-face complex of `g_{n!} ℤ` on a fiberwise simplicial site

The simplicial abelian sheaf `n ↦ g_{n!} ℤ` on the total Grothendieck
construction of a fiberwise simplicial site, its augmentation to the constant
integer sheaf, and its associated alternating-face chain complex.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Functor AlgebraicTopology
open HomologicalComplex
open scoped Simplicial

noncomputable section

universe u v w

namespace CategoryTheory.Grothendieck

variable (F : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (F.obj n))
variable [IsFiberwiseSite F J]
variable [∀ n, (ι F (op n)).IsContinuous (J (op n)).toGrothendieck (topology F J)]
variable [∀ n, (ι F (op n)).IsCocontinuous (J (op n)).toGrothendieck (topology F J)]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [HasWeakSheafify (topology F J) (Type w)]
variable [∀ n, HasSheafify (J n).toGrothendieck (Type w)]
variable [∀ n, ∀ P : (F.obj n)ᵒᵖ ⥤ Type w, (ι F n).op.HasPointwiseRightKanExtension P]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w, (ι F (op n)).op.HasLeftKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ Type w),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck AddCommGrpCat.{w}]
variable [HasWeakSheafify (topology F J) AddCommGrpCat.{w}]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w},
    (ι F (op n)).op.HasLeftKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w}),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]

/-- The constant sheaf with value `ULift ℤ` on the degree-`n` fiber. -/
abbrev fiberConstantInteger (n : SimplexCategory) :
    Sheaf ((J (op n)).toGrothendieck) AddCommGrpCat.{w} :=
  constantIntegerSheaf (J (op n)).toGrothendieck

/-- Unfolding `fiberConstantInteger` recovers `constantIntegerSheaf` on the fiber topology. -/
theorem fiberConstantInteger_eq (n : SimplexCategory) :
    fiberConstantInteger F J n = constantIntegerSheaf (J (op n)).toGrothendieck :=
  rfl

/-- Identification of the pullback of a constant integer presheaf along `u_φ` with
the constant integer sheaf on the target fiber. -/
def fiberFace_constCompIso {n m : SimplexCategory} (φ : n ⟶ m) :
    (presheafToSheaf ((J (op m)).toGrothendieck) AddCommGrpCat.{w}).obj
      ((F.map φ.op).toFunctor.op ⋙
        ((Functor.const ((F.obj (op n))ᵒᵖ)).obj (AddCommGrpCat.of (ULift.{w} ℤ)))) ≅
    fiberConstantInteger F J m :=
  (presheafToSheaf ((J (op m)).toGrothendieck) AddCommGrpCat.{w}).mapIso
    ((constCompWhiskeringLeftIso (F.obj (op m))ᵒᵖ (F.map φ.op).toFunctor.op).app
      (AddCommGrpCat.of (ULift.{w} ℤ)))

/-- The sheafification unit induces a map from the sheafified pulled-back constant
presheaf to the cocontinuous pullback of the constant integer sheaf. -/
def fiberFace_unitWhisker {n m : SimplexCategory} (φ : n ⟶ m) :
    (presheafToSheaf ((J (op m)).toGrothendieck) AddCommGrpCat.{w}).obj
      ((F.map φ.op).toFunctor.op ⋙
        ((Functor.const ((F.obj (op n))ᵒᵖ)).obj (AddCommGrpCat.of (ULift.{w} ℤ)))) ⟶
    ((F.map φ.op).toFunctor.sheafPullbackCocontinuous AddCommGrpCat.{w}
      (J (op m)).toGrothendieck (J (op n)).toGrothendieck).obj
      (fiberConstantInteger F J n) :=
  (presheafToSheaf ((J (op m)).toGrothendieck) AddCommGrpCat.{w}).map
    (whiskerLeft (F.map φ.op).toFunctor.op
      ((sheafificationAdjunction (J (op n)).toGrothendieck AddCommGrpCat.{w}).unit.app
        ((Functor.const ((F.obj (op n))ᵒᵖ)).obj (AddCommGrpCat.of (ULift.{w} ℤ)))))

/-- The comparison `ℤ_m ⟶ f_φ⁻¹ ℤ_n` of constant integer sheaves along a fiberwise
simplex operator. -/
def fiberFacePullback_constantInteger_inv {n m : SimplexCategory} (φ : n ⟶ m) :
    fiberConstantInteger F J m ⟶
      ((F.map φ.op).toFunctor.sheafPullbackCocontinuous AddCommGrpCat.{w}
        (J (op m)).toGrothendieck (J (op n)).toGrothendieck).obj
        (fiberConstantInteger F J n) :=
  (fiberFace_constCompIso F J φ).inv ≫ fiberFace_unitWhisker F J φ

/-- The comparison `ℤ_n ⟶ g_n⁻¹ ℤ` of constant integer sheaves along `ι F (op n)`. -/
def fiberInclusion_constantInteger_hom (n : SimplexCategory) :
    fiberConstantInteger F J n ⟶
      (fiberRestrict F J AddCommGrpCat.{w} n).obj
        (constantIntegerSheaf (topology F J)) :=
  ((sheafificationAdjunction (J (op n)).toGrothendieck AddCommGrpCat.{w}).homEquiv
      ((Functor.const _).obj (AddCommGrpCat.of (ULift.{w} ℤ)))
      ((fiberRestrict F J AddCommGrpCat.{w} n).obj
        (constantIntegerSheaf (topology F J)))).symm
    ((constCompWhiskeringLeftIso (F.obj (op n))ᵒᵖ (ι F (op n)).op).inv.app
      (AddCommGrpCat.of (ULift.{w} ℤ)) ≫
      whiskerLeft (ι F (op n)).op
        ((sheafificationAdjunction (topology F J) AddCommGrpCat.{w}).unit.app
          ((Functor.const _).obj (AddCommGrpCat.of (ULift.{w} ℤ)))))

/-- The structure map `g_{m!} ℤ ⟶ g_{n!} ℤ` induced by a fiberwise simplex operator. -/
def fiberLowerShriekConstant_map {n m : SimplexCategory} (φ : n ⟶ m) :
    (fiberAbelianLowerShriek F J m).obj (fiberConstantInteger F J m) ⟶
      (fiberAbelianLowerShriek F J n).obj (fiberConstantInteger F J n) :=
  ((fiberAbelianLowerShriek_adjunction F J m).homEquiv
      (fiberConstantInteger F J m)
      ((fiberAbelianLowerShriek F J n).obj (fiberConstantInteger F J n))).symm
    ((fiberFacePullback_constantInteger_inv F J φ) ≫
      fiberAbelianLowerShriek_component F J φ (fiberConstantInteger F J n))

section

omit [∀ n, (ι F (op n)).IsCocontinuous (J (op n)).toGrothendieck (topology F J)]
  [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
  [HasWeakSheafify (topology F J) (Type w)]
  [∀ n, HasSheafify (J n).toGrothendieck (Type w)]
  [∀ n, ∀ P : (F.obj n)ᵒᵖ ⥤ Type w, (ι F n).op.HasPointwiseRightKanExtension P]
  [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w, (ι F (op n)).op.HasLeftKanExtension P]
  [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ Type w),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]
  [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w}),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]

set_option backward.isDefEq.respectTransparency false in
/-- The two adjunctions transpose a structure map to restriction along the canonical
Grothendieck arrow. -/
theorem fiberLowerShriekConstant_map_transpose {n m : SimplexCategory} (φ : n ⟶ m) :
    (sheafificationAdjunction (J (op m)).toGrothendieck AddCommGrpCat.{w}).homEquiv
      ((Functor.const _).obj (AddCommGrpCat.of (ULift.{w} ℤ))) _
      ((fiberAbelianLowerShriek_adjunction F J m).homEquiv (fiberConstantInteger F J m) _
        (fiberLowerShriekConstant_map F J φ)) =
    (constCompWhiskeringLeftIso (F.obj (op m))ᵒᵖ (F.map φ.op).toFunctor.op).inv.app
      (AddCommGrpCat.of (ULift.{w} ℤ)) ≫
      whiskerLeft (F.map φ.op).toFunctor.op
        ((sheafificationAdjunction (J (op n)).toGrothendieck AddCommGrpCat.{w}).unit.app
          ((Functor.const _).obj (AddCommGrpCat.of (ULift.{w} ℤ))) ≫
          ((fiberAbelianLowerShriek_adjunction F J n).unit.app
            (fiberConstantInteger F J n)).hom) ≫
      whiskerRight (NatTrans.op (ιNatTrans φ.op))
        (((fiberAbelianLowerShriek F J n).obj (fiberConstantInteger F J n)).obj) := by
  unfold fiberLowerShriekConstant_map
  erw [Equiv.apply_symm_apply]
  apply ((sheafificationAdjunction (J (op m)).toGrothendieck AddCommGrpCat.{w}).homEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply]
  simp only [fiberFacePullback_constantInteger_inv, fiberFace_constCompIso,
    fiberFace_unitWhisker, fiberAbelianLowerShriek_component, Functor.mapIso_inv,
    Adjunction.homEquiv_counit, Functor.map_comp, whiskerLeft_comp, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The transposed structure map commutes with postcomposition. -/
theorem fiberLowerShriekConstant_map_transpose_comp {n m : SimplexCategory}
    (φ : n ⟶ m) {H : Sheaf (topology F J) AddCommGrpCat.{w}}
    (h : (fiberAbelianLowerShriek F J n).obj (fiberConstantInteger F J n) ⟶ H) :
    (sheafificationAdjunction (J (op m)).toGrothendieck AddCommGrpCat.{w}).homEquiv
      ((Functor.const _).obj (AddCommGrpCat.of (ULift.{w} ℤ))) _
      ((fiberAbelianLowerShriek_adjunction F J m).homEquiv (fiberConstantInteger F J m) _
        (fiberLowerShriekConstant_map F J φ ≫ h)) =
    (constCompWhiskeringLeftIso (F.obj (op m))ᵒᵖ (F.map φ.op).toFunctor.op).inv.app
      (AddCommGrpCat.of (ULift.{w} ℤ)) ≫
      whiskerLeft (F.map φ.op).toFunctor.op
        ((sheafificationAdjunction (J (op n)).toGrothendieck AddCommGrpCat.{w}).homEquiv
          ((Functor.const _).obj (AddCommGrpCat.of (ULift.{w} ℤ))) _
          ((fiberAbelianLowerShriek_adjunction F J n).homEquiv (fiberConstantInteger F J n) _ h)) ≫
      whiskerRight (NatTrans.op (ιNatTrans φ.op)) H.obj := by
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right,
    fiberLowerShriekConstant_map_transpose]
  simp only [Adjunction.homEquiv_unit]
  apply NatTrans.ext
  funext X
  let e := (sheafificationAdjunction (J (op n)).toGrothendieck AddCommGrpCat.{w}).unit.app
    ((Functor.const _).obj (AddCommGrpCat.of (ULift.{w} ℤ))) ≫
    ((fiberAbelianLowerShriek_adjunction F J n).unit.app (fiberConstantInteger F J n)).hom
  change (e.app ((F.map φ.op).toFunctor.op.obj X) ≫
      ((fiberAbelianLowerShriek F J n).obj (fiberConstantInteger F J n)).obj.map
        ((NatTrans.op (ιNatTrans φ.op)).app X)) ≫ h.hom.app ((ι F (op m)).op.obj X) =
    (e.app ((F.map φ.op).toFunctor.op.obj X) ≫
      h.hom.app (((F.map φ.op).toFunctor ⋙ ι F (op n)).op.obj X)) ≫
        H.obj.map ((NatTrans.op (ιNatTrans φ.op)).app X)
  simpa only [Category.assoc] using congrArg
    (fun k => e.app ((F.map φ.op).toFunctor.op.obj X) ≫ k)
    (h.hom.naturality ((NatTrans.op (ιNatTrans φ.op)).app X))

end

set_option backward.isDefEq.respectTransparency false in
/-- Identity simplex operators induce identity structure maps on the fiberwise site. -/
theorem fiberLowerShriekConstant_map_id (n : SimplexCategory) :
    fiberLowerShriekConstant_map F J (𝟙 n) =
      𝟙 ((fiberAbelianLowerShriek F J n).obj (fiberConstantInteger F J n)) :=
  by
  apply ((fiberAbelianLowerShriek_adjunction F J n).homEquiv (fiberConstantInteger F J n) _).injective
  apply ((sheafificationAdjunction (J (op n)).toGrothendieck AddCommGrpCat.{w}).homEquiv _ _).injective
  erw [fiberLowerShriekConstant_map_transpose F J (𝟙 n), Adjunction.homEquiv_id]
  let e := (sheafificationAdjunction (J (op n)).toGrothendieck AddCommGrpCat.{w}).unit.app
    ((Functor.const _).obj (AddCommGrpCat.of (ULift.{w} ℤ))) ≫
    ((fiberAbelianLowerShriek_adjunction F J n).unit.app (fiberConstantInteger F J n)).hom
  change _ = e
  apply NatTrans.ext
  funext X
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    constCompWhiskeringLeftIso_inv_app_app, Category.id_comp]
  change e.app ((F.map (𝟙 n).op).toFunctor.op.obj X) ≫ (((fiberAbelianLowerShriek F J n).obj
    (fiberConstantInteger F J n)).obj).map
      ((ιNatTrans (F := F) (𝟙 (op n))).app X.unop).op = e.app X
  have hc : (ιNatTrans (F := F) (𝟙 (op n))).app X.unop =
      (ι F (op n)).map (eqToHom (by simp)) := by
    apply Grothendieck.ext _ _ (by simp)
    simp [ιNatTrans, ι]
  rw [hc]
  have he := (e.naturality (eqToHom (by simp) :
    X.unop ⟶ (F.map (𝟙 (op n))).toFunctor.obj X.unop).op).symm
  change e.app ((F.map (𝟙 n).op).toFunctor.op.obj X) ≫
    ((fiberAbelianLowerShriek F J n).obj (fiberConstantInteger F J n)).obj.map
      ((ι F (op n)).map (eqToHom (by simp))).op = 𝟙 _ ≫ e.app X at he
  exact he.trans (Category.id_comp _)

set_option backward.isDefEq.respectTransparency false in
/-- Structure maps of `n ↦ g_{n!} ℤ` are functorial in fiberwise simplex operators. -/
theorem fiberLowerShriekConstant_map_comp {l n m : SimplexCategory}
    (ψ : l ⟶ n) (φ : n ⟶ m) :
    fiberLowerShriekConstant_map F J (ψ ≫ φ) =
      fiberLowerShriekConstant_map F J φ ≫ fiberLowerShriekConstant_map F J ψ :=
  by
  apply ((fiberAbelianLowerShriek_adjunction F J m).homEquiv (fiberConstantInteger F J m) _).injective
  apply ((sheafificationAdjunction (J (op m)).toGrothendieck AddCommGrpCat.{w}).homEquiv _ _).injective
  erw [fiberLowerShriekConstant_map_transpose F J (ψ ≫ φ),
    fiberLowerShriekConstant_map_transpose_comp F J φ (fiberLowerShriekConstant_map F J ψ),
    fiberLowerShriekConstant_map_transpose F J ψ]
  apply NatTrans.ext
  funext X
  let T := (fiberAbelianLowerShriek F J l).obj (fiberConstantInteger F J l)
  let e := (sheafificationAdjunction (J (op l)).toGrothendieck AddCommGrpCat.{w}).unit.app
    ((Functor.const _).obj (AddCommGrpCat.of (ULift.{w} ℤ))) ≫
    ((fiberAbelianLowerShriek_adjunction F J l).unit.app (fiberConstantInteger F J l)).hom
  let a := (ιNatTrans (F := F) φ.op).app X.unop
  let b := (ιNatTrans (F := F) ψ.op).app ((F.map φ.op).toFunctor.obj X.unop)
  let c := (ιNatTrans (F := F) (ψ ≫ φ).op).app X.unop
  let k : (F.map (ψ ≫ φ).op).toFunctor.obj X.unop ⟶
      (F.map ψ.op).toFunctor.obj ((F.map φ.op).toFunctor.obj X.unop) := eqToHom (by simp)
  change e.app (op ((F.map (ψ ≫ φ).op).toFunctor.obj X.unop)) ≫ T.obj.map c.op =
    (e.app (op ((F.map ψ.op).toFunctor.obj ((F.map φ.op).toFunctor.obj X.unop))) ≫
      T.obj.map b.op) ≫ T.obj.map a.op
  have hc : c ≫ (ι F (op l)).map k = a ≫ b := by
    dsimp only [a, b, c, k]
    apply Grothendieck.ext _ _ (Category.comp_id _)
    simp [ιNatTrans, ι]
  have he := e.naturality k.op
  change 𝟙 _ ≫ e.app (op ((F.map (ψ ≫ φ).op).toFunctor.obj X.unop)) =
    e.app (op ((F.map ψ.op).toFunctor.obj ((F.map φ.op).toFunctor.obj X.unop))) ≫
      T.obj.map ((ι F (op l)).map k).op at he
  have he' := (Category.id_comp _).symm.trans he
  have hm : T.obj.map ((ι F (op l)).map k).op ≫ T.obj.map c.op =
      T.obj.map b.op ≫ T.obj.map a.op := by
    simpa only [op_comp, Functor.map_comp] using
      congrArg (fun q => T.obj.map q.op) hc
  calc
    _ = (e.app _ ≫ T.obj.map ((ι F (op l)).map k).op) ≫ T.obj.map c.op :=
      congrArg (fun q => q ≫ T.obj.map c.op) he'
    _ = e.app _ ≫ (T.obj.map ((ι F (op l)).map k).op ≫ T.obj.map c.op) :=
      Category.assoc _ _ _
    _ = e.app _ ≫ (T.obj.map b.op ≫ T.obj.map a.op) :=
      congrArg (fun q => e.app _ ≫ q) hm
    _ = _ := (Category.assoc _ _ _).symm

/-- Opposite identity operators act as identity maps on the fiberwise site. -/
private theorem fiberLowerShriekConstant_map_id_op (n : SimplexCategoryᵒᵖ) :
    fiberLowerShriekConstant_map F J (𝟙 n.unop) =
      𝟙 ((fiberAbelianLowerShriek F J n.unop).obj (fiberConstantInteger F J n.unop)) :=
  by
  exact fiberLowerShriekConstant_map_id F J n.unop

/-- Opposite composition of simplex operators acts as composition of structure maps
on the fiberwise site. -/
private theorem fiberLowerShriekConstant_map_comp_op {n m p : SimplexCategoryᵒᵖ}
    (f : n ⟶ m) (g : m ⟶ p) :
    fiberLowerShriekConstant_map F J (f ≫ g).unop =
      fiberLowerShriekConstant_map F J f.unop ≫ fiberLowerShriekConstant_map F J g.unop :=
  by
  exact fiberLowerShriekConstant_map_comp F J g.unop f.unop

/-- The simplicial abelian sheaf `n ↦ g_{n!} ℤ` on the total fiberwise site. -/
def fiberLowerShriekConstant :
    SimplicialObject (Sheaf (topology F J) AddCommGrpCat.{w}) where
  obj n := (fiberAbelianLowerShriek F J n.unop).obj (fiberConstantInteger F J n.unop)
  map f := fiberLowerShriekConstant_map F J f.unop
  map_id := by exact fiberLowerShriekConstant_map_id_op F J
  map_comp := by exact fiberLowerShriekConstant_map_comp_op F J

/-- The value of `fiberLowerShriekConstant` at `n` is `g_{n!} ℤ`. -/
theorem fiberLowerShriekConstant_obj (n : SimplexCategory) :
    (fiberLowerShriekConstant F J).obj (op n) =
      (fiberAbelianLowerShriek F J n).obj (fiberConstantInteger F J n) :=
  rfl

/-- The face map `d_i : g_{(n+1)!} ℤ ⟶ g_{n!} ℤ` on the fiberwise site. -/
def fiberFace (n : ℕ) (i : Fin (n + 2)) :
    (fiberLowerShriekConstant F J).obj (op ⦋n + 1⦌) ⟶
      (fiberLowerShriekConstant F J).obj (op ⦋n⦌) :=
  (fiberLowerShriekConstant F J).δ i

/-- The face map `fiberFace i` is the simplicial operator `δ i`. -/
theorem fiberFace_eq (n : ℕ) (i : Fin (n + 2)) :
    fiberFace F J n i = (fiberLowerShriekConstant F J).δ i :=
  rfl

/-- The component of the fiberwise augmentation `g_{n!} ℤ ⟶ ℤ` at a simplex `n`. -/
def fiberAugmented_hom_app (n : SimplexCategoryᵒᵖ) :
    (fiberLowerShriekConstant F J).obj n ⟶ constantIntegerSheaf (topology F J) :=
  ((fiberAbelianLowerShriek_adjunction F J n.unop).homEquiv
      (fiberConstantInteger F J n.unop) (constantIntegerSheaf (topology F J))).symm
    (fiberInclusion_constantInteger_hom F J n.unop)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the degreewise fiberwise augmentation `g_{n!} ℤ ⟶ ℤ`. -/
theorem fiberAugmented_hom_naturality :
    ∀ ⦃n m : SimplexCategoryᵒᵖ⦄ (f : n ⟶ m),
      (fiberLowerShriekConstant F J).map f ≫ fiberAugmented_hom_app F J m =
        fiberAugmented_hom_app F J n ≫
          ((SimplicialObject.const _).obj
            (constantIntegerSheaf (topology F J))).map f :=
  by
  intro n m f
  change fiberLowerShriekConstant_map F J f.unop ≫ fiberAugmented_hom_app F J m =
    fiberAugmented_hom_app F J n ≫ 𝟙 _
  rw [Category.comp_id]
  apply ((fiberAbelianLowerShriek_adjunction F J n.unop).homEquiv _ _).injective
  apply ((sheafificationAdjunction (J n).toGrothendieck AddCommGrpCat.{w}).homEquiv _ _).injective
  erw [fiberLowerShriekConstant_map_transpose_comp]
  simp only [fiberAugmented_hom_app, Equiv.apply_symm_apply,
    fiberInclusion_constantInteger_hom]
  apply NatTrans.ext
  funext X
  let η := (sheafificationAdjunction (topology F J) AddCommGrpCat.{w}).unit.app
    ((Functor.const _).obj (AddCommGrpCat.of (ULift.{w} ℤ)))
  have he := (η.naturality ((NatTrans.op (ιNatTrans f.unop.op)).app X)).symm
  change η.app (((F.map f).toFunctor ⋙ ι F m).op.obj X) ≫
    (constantIntegerSheaf (topology F J)).obj.map ((NatTrans.op (ιNatTrans f)).app X) =
      𝟙 _ ≫ η.app ((ι F n).op.obj X) at he
  exact he.trans (Category.id_comp _)

/-- The natural transformation `n ↦ g_{n!} ℤ ⟶ const ℤ` on the fiberwise site. -/
def fiberAugmented_hom :
    fiberLowerShriekConstant F J ⟶
      (SimplicialObject.const _).obj (constantIntegerSheaf (topology F J)) where
  app := fiberAugmented_hom_app F J
  naturality := fiberAugmented_hom_naturality F J

/-- The augmented simplicial object of `g_{n!} ℤ` over the constant sheaf `ℤ` on the fiberwise site. -/
def fiberAugmented :
    SimplicialObject.Augmented (Sheaf (topology F J) AddCommGrpCat.{w}) where
  left := fiberLowerShriekConstant F J
  right := constantIntegerSheaf (topology F J)
  hom := fiberAugmented_hom F J

variable [HasSheafify (topology F J) AddCommGrpCat.{w}]

/-- The alternating-face chain complex `… → g_{2!} ℤ → g_{1!} ℤ → g_{0!} ℤ` on the fiberwise site. -/
abbrev fiberComplex : ChainComplex (Sheaf (topology F J) AddCommGrpCat.{w}) ℕ :=
  (alternatingFaceMapComplex _).obj
    (SimplicialObject.Augmented.drop.obj (fiberAugmented F J))

/-- Degree `n` of `fiberComplex F J` is the abelian sheaf `g_{n!} ℤ`. -/
theorem fiberComplex_X (n : ℕ) :
    (fiberComplex F J).X n =
      (fiberAbelianLowerShriek F J ⦋n⦌).obj (fiberConstantInteger F J ⦋n⦌) :=
  rfl

/-- Differentials of `fiberComplex F J` are the alternating sums of face maps. -/
theorem fiberComplex_d_eq (n : ℕ) :
    (fiberComplex F J).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • fiberFace F J n i :=
  by
  exact AlternatingFaceMapComplex.obj_d_eq (fiberLowerShriekConstant F J) n

/-- The canonical chain-map augmentation from `fiberComplex F J` to the constant sheaf `ℤ`
concentrated in degree zero. -/
def fiberAugmentation :
    fiberComplex F J ⟶
      (ChainComplex.single₀ _).obj (constantIntegerSheaf (topology F J)) :=
  AlternatingFaceMapComplex.ε.app (fiberAugmented F J)

/-- The degree-zero component of `fiberAugmentation F J` is the simplicial augmentation
at `⦋0⦌`. -/
theorem fiberAugmentation_f_zero :
    (fiberAugmentation F J).f 0 = (fiberAugmented F J).hom.app (op ⦋0⦌) :=
  by
  exact AlternatingFaceMapComplex.ε_app_f_zero (fiberAugmented F J)

end CategoryTheory.Grothendieck

namespace CategoryTheory.Grothendieck

variable (F : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (F.obj n))
variable [IsFiberwiseSite F J]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [HasWeakSheafify (topology F J) (Type w)]
variable [∀ n, HasSheafify (J n).toGrothendieck (Type w)]
variable [HasSheafify (topology F J) (Type w)]
variable [∀ n, ∀ P : (F.obj n)ᵒᵖ ⥤ Type w, (ι F n).op.HasPointwiseRightKanExtension P]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w, (ι F (op n)).op.HasLeftKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ Type w),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck AddCommGrpCat.{w}]
variable [HasWeakSheafify (topology F J) AddCommGrpCat.{w}]
variable [HasSheafify (topology F J) AddCommGrpCat.{w}]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w},
    (ι F (op n)).op.HasLeftKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w}),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]

/-- The canonically augmented alternating-face complex of lower-shriek constant
integer sheaves resolves the constant integer sheaf on the total fiberwise site. -/
instance fiberAugmentation_quasiIso :
    QuasiIso
      (fiberAugmentation F J :
        fiberComplex F J ⟶
          (ChainComplex.single₀ _).obj (constantIntegerSheaf (topology F J))) :=
  sorry

end CategoryTheory.Grothendieck

