module

public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Terminal
public import ReasLib.CategoryTheory.Sites.Family.Simplicial.Cartesian

/-!
# Hypercovering descent equivalence for sheaves

If `K` is a hypercovering of the terminal presheaf, then `a⁻¹ : Sh(C) ⥤ Sh((C / K)_total)`
is fully faithful with essential image the cartesian sheaves, and `a_*` is a quasi-inverse.
The same statement holds for abelian sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open Functor
open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.SemiRepresentableFamily

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluating a presheaf isomorphism commutes with transport along an endpoint square. -/
private theorem descentTransport_naturality
    {C D A : Type*} [Category C] [Category D] [Category A]
    (u : C ⥤ D) (P : Dᵒᵖ ⥤ A) {Q : Cᵒᵖ ⥤ A} (τ : u.op ⋙ P ≅ Q)
    {V W : C} {V' W' : D} (r : W ⟶ V) (r' : W' ⟶ V')
    (eV : u.obj V ≅ V') (eW : u.obj W ≅ W')
    (h : u.map r ≫ eV.hom = eW.hom ≫ r') :
    (Q.map r.op ≫ τ.inv.app (op W) ≫ P.map eW.inv.op =
      τ.inv.app (op V) ≫ P.map eV.inv.op ≫ P.map r'.op) ∧
    (P.map r'.op ≫ P.map eW.hom.op ≫ τ.hom.app (op W) =
      P.map eV.hom.op ≫ τ.hom.app (op V) ≫ Q.map r.op) := by
  have hi : eW.inv ≫ u.map r = r' ≫ eV.inv := by
    apply (cancel_mono eV.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hiP : P.map (u.map r).op ≫ P.map eW.inv.op =
      P.map eV.inv.op ≫ P.map r'.op := by
    rw [← P.map_comp, ← P.map_comp]
    exact congrArg (fun a ↦ P.map a.op) hi
  have hhP : P.map r'.op ≫ P.map eW.hom.op =
      P.map eV.hom.op ≫ P.map (u.map r).op := by
    rw [← P.map_comp, ← P.map_comp]
    exact congrArg (fun a ↦ P.map a.op) h.symm
  constructor
  · calc
      _ = τ.inv.app (op V) ≫ P.map (u.map r).op ≫ P.map eW.inv.op := by
        simpa only [Category.assoc, Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op] using
          congrArg (fun a ↦ a ≫ P.map eW.inv.op) (τ.inv.naturality r.op)
      _ = _ := by
        simpa only [Category.assoc] using congrArg (fun a ↦ τ.inv.app (op V) ≫ a) hiP
  · calc
      _ = P.map eV.hom.op ≫ P.map (u.map r).op ≫ τ.hom.app (op W) := by
        simpa only [Category.assoc] using
          congrArg (fun a ↦ a ≫ τ.hom.app (op W)) hhP
      _ = _ := by
        simpa only [Category.assoc, Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op] using
          congrArg (fun a ↦ P.map eV.hom.op ≫ a) (τ.hom.naturality r.op)

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
variable [h_eq : HasEqualizers C] [h_pb : HasPullbacks C]
include h_eq h_pb
variable (K : HypercoveringOf.Terminal.{w} J)
variable (A : Type (max w u v + 1)) [Category.{max w u v} A]
variable [HasWeakSheafify J A]
variable [HasWeakSheafify (overSiteTotalTopology J K.simplicial) A]
variable [∀ n : SimplexCategoryᵒᵖ,
    HasWeakSheafify (overSitePrecoverage J K.simplicial n).toGrothendieck A]
variable [∀ n : SimplexCategoryᵒᵖ,
    HasWeakSheafify (overSitePrecoverage J K.simplicial n).toGrothendieck
      (Type (max w u v))]
variable [HasWeakSheafify (overSiteTotalTopology J K.simplicial) (Type (max w u v))]
variable [∀ P : (Grothendieck (overSiteDiagram K.simplicial))ᵒᵖ ⥤ A,
    (totalForget K.simplicial).op.HasPointwiseRightKanExtension P]

/-- The adjunction `a⁻¹ ⊣ a_*` presented by the continuous and cocontinuous functor
`j_total`. -/
def sheafLocalizationAdjunction :
    inverseImage J K.simplicial A ⊣ directImage J K.simplicial A :=
  (totalForget K.simplicial).sheafAdjunctionCocontinuous A
    (overSiteTotalTopology J K.simplicial) J

/-- `sheafLocalizationAdjunction` is `sheafAdjunctionCocontinuous` of `j_total`. -/
theorem sheafLocalizationAdjunction_eq :
    sheafLocalizationAdjunction J K A =
      (totalForget K.simplicial).sheafAdjunctionCocontinuous A
        (overSiteTotalTopology J K.simplicial) J :=
  sorry

/-- The functor `a⁻¹` corestricted to cartesian sheaves on `(C / K)_total`. -/
def cartesianFunctor : Sheaf J A ⥤ Cartesian J K.simplicial A :=
  (cartesianProperty J K.simplicial A).lift (inverseImage J K.simplicial A)
    fun F ↦ inverseImage_isCartesian J K.simplicial A F

/-- On objects, `cartesianFunctor` is inverse image along `j_total`. -/
theorem cartesianFunctor_obj (F : Sheaf J A) :
    ((cartesianFunctor J K A).obj F).obj = (inverseImage J K.simplicial A).obj F :=
  sorry

/-- The functor sending a cartesian sheaf on `(C / K)_total` to `a_*` of its underlying
sheaf. -/
def cartesianInverse : Cartesian J K.simplicial A ⥤ Sheaf J A :=
  (cartesianProperty J K.simplicial A).ι ⋙ directImage J K.simplicial A

/-- On objects, `cartesianInverse` is direct image along `j_total`. -/
theorem cartesianInverse_obj (G : Cartesian J K.simplicial A) :
    (cartesianInverse J K A).obj G = (directImage J K.simplicial A).obj G.obj :=
  sorry

/-- A local degree-one lift has concrete summand coordinates in its semi-representable family. -/
private def descentCounitLocalPreimage {U : C}
    (t : (pullback K.zeroMap K.zeroMap).obj (op U)) {V : C} (f : V ⟶ U)
    (hf : Presheaf.imageSieve K.oneMap t f) :
    Σ i : (K.simplicial.obj (op ⦋1⦌)).I, V ⟶ (K.simplicial.obj (op ⦋1⦌)).obj i :=
  (K.simplicial.obj (op ⦋1⦌)).toPresheafObjEquiv (op V)
    (Presheaf.localPreimage K.oneMap t f hf)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The first endpoint of a local matching lift has the coordinates of the
restricted first matching projection. -/
private theorem descentCounitLocalPreimage_fst {U : C}
    (t : (pullback K.zeroMap K.zeroMap).obj (op U)) {V : C} (f : V ⟶ U)
    (hf : Presheaf.imageSieve K.oneMap t f) :
    let q := descentCounitLocalPreimage J K t f hf
    (⟨(K.simplicial.δ 0).f q.1, q.2 ≫ (K.simplicial.δ 0).φ q.1⟩ :
      Σ i : (K.simplicial.obj (op ⦋0⦌)).I, V ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i) =
      (K.simplicial.obj (op ⦋0⦌)).toPresheafObjEquiv (op V)
        (((hypercoveringPresheaf K.simplicial).obj (op ⦋0⦌)).map f.op
          ((pullback.fst K.zeroMap K.zeroMap).app (op U) t)) := by
  let z := Presheaf.localPreimage K.oneMap t f hf
  let E := (K.simplicial.obj (op ⦋1⦌)).toPresheafObjEquiv (op V)
  have hz : (K.simplicial.obj (op ⦋1⦌)).toPresheafObjMk (op V)
      (E z).1 (E z).2 = z := by
    rw [← FormalCoproduct.toPresheafObjEquiv_symm_sigma]
    exact E.symm_apply_apply z
  have h := congrArg ((pullback.fst K.zeroMap K.zeroMap).app (op V))
    (Presheaf.app_localPreimage K.oneMap t f hf)
  have hface : (FormalCoproduct.toPresheaf.map (K.simplicial.δ 0)).app (op V) z =
      ((hypercoveringPresheaf K.simplicial).obj (op ⦋0⦌)).map f.op
        ((pullback.fst K.zeroMap K.zeroMap).app (op U) t) := by
    have hp : K.oneMap ≫ pullback.fst K.zeroMap K.zeroMap =
        FormalCoproduct.toPresheaf.map (K.simplicial.δ 0) :=
      K.augmentedPresheaf.oneMap_fst
    simp only [← NatTrans.comp_app_apply, hp, NatTrans.naturality_apply] at h
    convert h using 1 <;> rfl
  have he := congrArg ((K.simplicial.obj (op ⦋0⦌)).toPresheafObjEquiv (op V)) hface
  rw [← hz, FormalCoproduct.toPresheaf_map_objMk,
    FormalCoproduct.toPresheafObjEquiv_ι] at he
  exact he

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The second endpoint of a local matching lift has the coordinates of the
restricted second matching projection. -/
private theorem descentCounitLocalPreimage_snd {U : C}
    (t : (pullback K.zeroMap K.zeroMap).obj (op U)) {V : C} (f : V ⟶ U)
    (hf : Presheaf.imageSieve K.oneMap t f) :
    let q := descentCounitLocalPreimage J K t f hf
    (⟨(K.simplicial.δ 1).f q.1, q.2 ≫ (K.simplicial.δ 1).φ q.1⟩ :
      Σ i : (K.simplicial.obj (op ⦋0⦌)).I, V ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i) =
      (K.simplicial.obj (op ⦋0⦌)).toPresheafObjEquiv (op V)
        (((hypercoveringPresheaf K.simplicial).obj (op ⦋0⦌)).map f.op
          ((pullback.snd K.zeroMap K.zeroMap).app (op U) t)) := by
  let z := Presheaf.localPreimage K.oneMap t f hf
  let E := (K.simplicial.obj (op ⦋1⦌)).toPresheafObjEquiv (op V)
  have hz : (K.simplicial.obj (op ⦋1⦌)).toPresheafObjMk (op V)
      (E z).1 (E z).2 = z := by
    rw [← FormalCoproduct.toPresheafObjEquiv_symm_sigma]
    exact E.symm_apply_apply z
  have h := congrArg ((pullback.snd K.zeroMap K.zeroMap).app (op V))
    (Presheaf.app_localPreimage K.oneMap t f hf)
  have hface : (FormalCoproduct.toPresheaf.map (K.simplicial.δ 1)).app (op V) z =
      ((hypercoveringPresheaf K.simplicial).obj (op ⦋0⦌)).map f.op
        ((pullback.snd K.zeroMap K.zeroMap).app (op U) t) := by
    have hp : K.oneMap ≫ pullback.snd K.zeroMap K.zeroMap =
        FormalCoproduct.toPresheaf.map (K.simplicial.δ 1) :=
      K.augmentedPresheaf.oneMap_snd
    simp only [← NatTrans.comp_app_apply, hp, NatTrans.naturality_apply] at h
    convert h using 1 <;> rfl
  have he := congrArg ((K.simplicial.obj (op ⦋0⦌)).toPresheafObjEquiv (op V)) hface
  rw [← hz, FormalCoproduct.toPresheaf_map_objMk,
    FormalCoproduct.toPresheafObjEquiv_ι] at he
  exact he

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
omit h_eq h_pb in
/-- Restriction in the presheaf of a family precomposes the arrow in its coordinates. -/
private theorem descentCounitCoordinates_restrict (D : FormalCoproduct.{w} C)
    {U V : C} (f : V ⟶ U) (i : D.I) (g : U ⟶ D.obj i) :
    D.toPresheafObjEquiv (op V)
      ((FormalCoproduct.toPresheaf.obj D).map f.op (D.toPresheafObjMk (op U) i g)) =
        ⟨i, f ≫ g⟩ := by
  have h := congrArg (fun a : ULift.{w} (U ⟶ D.obj i) ⟶
      (FormalCoproduct.toPresheaf.obj D).obj (op V) ↦ a (ULift.up g))
    ((Sigma.ι (fun j : D.I ↦ uliftYoneda.{w}.obj (D.obj j)) i).naturality f.op)
  change D.toPresheafObjMk (op V) i (f ≫ g) =
    (FormalCoproduct.toPresheaf.obj D).map f.op (D.toPresheafObjMk (op U) i g) at h
  rw [← h, FormalCoproduct.toPresheafObjEquiv_ι]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The `δ 0` endpoint of a restricted fixed matching lift is the prescribed
slice object over its first vertex, including the component and structure arrow. -/
private theorem descentCounitLocalPreimage_fst_obj {U : C}
    (x y : Σ i : (K.simplicial.obj (op ⦋0⦌)).I,
      U ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i) :
    let t := (pullbackObjIso K.zeroMap K.zeroMap (op U)).inv
      ((Types.pullbackIsoPullback (K.zeroMap.app (op U)) (K.zeroMap.app (op U))).inv
        ⟨⟨(K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op U) x.1 x.2,
          (K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op U) y.1 y.2⟩,
          @Subsingleton.elim PUnit inferInstance _ _⟩)
    ∀ {V : C} (f : V ⟶ U) (hf : Presheaf.imageSieve K.oneMap t f)
      {W : C} (r : W ⟶ V),
    let q := descentCounitLocalPreimage J K t f hf
    (overMap (K.simplicial.δ 0)).obj ⟨q.1, CategoryTheory.Over.mk (r ≫ q.2)⟩ =
      (⟨x.1, CategoryTheory.Over.mk ((r ≫ f) ≫ x.2)⟩ :
        OverSite (K.simplicial.obj (op ⦋0⦌))) := by
  dsimp only
  intro V f hf W r
  let D := K.simplicial.obj (op ⦋0⦌)
  let t := (pullbackObjIso K.zeroMap K.zeroMap (op U)).inv
    ((Types.pullbackIsoPullback (K.zeroMap.app (op U)) (K.zeroMap.app (op U))).inv
      ⟨⟨D.toPresheafObjMk (op U) x.1 x.2, D.toPresheafObjMk (op U) y.1 y.2⟩,
        @Subsingleton.elim PUnit inferInstance _ _⟩)
  let q := descentCounitLocalPreimage J K t f hf
  have hp : (pullback.fst K.zeroMap K.zeroMap).app (op U) t =
      D.toPresheafObjMk (op U) x.1 x.2 := by
    change (((Types.pullbackIsoPullback (K.zeroMap.app (op U))
      (K.zeroMap.app (op U))).inv ≫ (pullbackObjIso K.zeroMap K.zeroMap (op U)).inv ≫
        (pullback.fst K.zeroMap K.zeroMap).app (op U)) _) = _
    rw [pullbackObjIso_inv_comp_fst, Types.pullbackIsoPullback_inv_fst]
    rfl
  have h := descentCounitLocalPreimage_fst J K t f hf
  change (⟨(K.simplicial.δ 0).f q.1, q.2 ≫ (K.simplicial.δ 0).φ q.1⟩ :
    Σ i : D.I, V ⟶ D.obj i) = _ at h
  rw [hp] at h
  dsimp only [hypercoveringPresheaf, Functor.comp_obj] at h
  erw [descentCounitCoordinates_restrict] at h
  have he := congrArg (fun a : Σ i : D.I, V ⟶ D.obj i ↦
    (⟨a.1, CategoryTheory.Over.mk (r ≫ a.2)⟩ : OverSite D)) h
  change (⟨(K.simplicial.δ 0).f q.1,
    CategoryTheory.Over.mk ((r ≫ q.2) ≫ (K.simplicial.δ 0).φ q.1)⟩ : OverSite D) = _
  simpa only [Category.assoc] using he

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The `δ 1` endpoint of a restricted fixed matching lift is the prescribed
slice object over its second vertex, including the component and structure arrow. -/
private theorem descentCounitLocalPreimage_snd_obj {U : C}
    (x y : Σ i : (K.simplicial.obj (op ⦋0⦌)).I,
      U ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i) :
    let t := (pullbackObjIso K.zeroMap K.zeroMap (op U)).inv
      ((Types.pullbackIsoPullback (K.zeroMap.app (op U)) (K.zeroMap.app (op U))).inv
        ⟨⟨(K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op U) x.1 x.2,
          (K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op U) y.1 y.2⟩,
          @Subsingleton.elim PUnit inferInstance _ _⟩)
    ∀ {V : C} (f : V ⟶ U) (hf : Presheaf.imageSieve K.oneMap t f)
      {W : C} (r : W ⟶ V),
    let q := descentCounitLocalPreimage J K t f hf
    (overMap (K.simplicial.δ 1)).obj ⟨q.1, CategoryTheory.Over.mk (r ≫ q.2)⟩ =
      (⟨y.1, CategoryTheory.Over.mk ((r ≫ f) ≫ y.2)⟩ :
        OverSite (K.simplicial.obj (op ⦋0⦌))) := by
  dsimp only
  intro V f hf W r
  let D := K.simplicial.obj (op ⦋0⦌)
  let t := (pullbackObjIso K.zeroMap K.zeroMap (op U)).inv
    ((Types.pullbackIsoPullback (K.zeroMap.app (op U)) (K.zeroMap.app (op U))).inv
      ⟨⟨D.toPresheafObjMk (op U) x.1 x.2, D.toPresheafObjMk (op U) y.1 y.2⟩,
        @Subsingleton.elim PUnit inferInstance _ _⟩)
  let q := descentCounitLocalPreimage J K t f hf
  have hp : (pullback.snd K.zeroMap K.zeroMap).app (op U) t =
      D.toPresheafObjMk (op U) y.1 y.2 := by
    change (((Types.pullbackIsoPullback (K.zeroMap.app (op U))
      (K.zeroMap.app (op U))).inv ≫ (pullbackObjIso K.zeroMap K.zeroMap (op U)).inv ≫
        (pullback.snd K.zeroMap K.zeroMap).app (op U)) _) = _
    rw [pullbackObjIso_inv_comp_snd, Types.pullbackIsoPullback_inv_snd]
    rfl
  have h := descentCounitLocalPreimage_snd J K t f hf
  change (⟨(K.simplicial.δ 1).f q.1, q.2 ≫ (K.simplicial.δ 1).φ q.1⟩ :
    Σ i : D.I, V ⟶ D.obj i) = _ at h
  rw [hp] at h
  dsimp only [hypercoveringPresheaf, Functor.comp_obj] at h
  erw [descentCounitCoordinates_restrict] at h
  have he := congrArg (fun a : Σ i : D.I, V ⟶ D.obj i ↦
    (⟨a.1, CategoryTheory.Over.mk (r ≫ a.2)⟩ : OverSite D)) h
  change (⟨(K.simplicial.δ 1).f q.1,
    CategoryTheory.Over.mk ((r ≫ q.2) ≫ (K.simplicial.δ 1).φ q.1)⟩ : OverSite D) = _
  simpa only [Category.assoc] using he

/-- Equality of dependent endpoint objects gives their canonical transport isomorphism. -/
private def descentCounitEndpointIso {U : C}
    (x y : Σ i : (K.simplicial.obj (op ⦋0⦌)).I,
      U ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i) :
    let t := (pullbackObjIso K.zeroMap K.zeroMap (op U)).inv
      ((Types.pullbackIsoPullback (K.zeroMap.app (op U)) (K.zeroMap.app (op U))).inv
        ⟨⟨(K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op U) x.1 x.2,
          (K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op U) y.1 y.2⟩,
          @Subsingleton.elim PUnit inferInstance _ _⟩)
    ∀ {V : C} (f : V ⟶ U) (hf : Presheaf.imageSieve K.oneMap t f)
      {W : C} (r : W ⟶ V),
    let q := descentCounitLocalPreimage J K t f hf
    ∀ b : Fin 2,
    (overMap (K.simplicial.δ b)).obj ⟨q.1, CategoryTheory.Over.mk (r ≫ q.2)⟩ ≅
      (⟨(if b = 0 then x else y).1,
        CategoryTheory.Over.mk ((r ≫ f) ≫ (if b = 0 then x else y).2)⟩ :
          OverSite (K.simplicial.obj (op ⦋0⦌))) :=
  fun {V} f hf {W} r b ↦ match b with
  | 0 => eqToIso (descentCounitLocalPreimage_fst_obj J K x y f hf r)
  | 1 => eqToIso (descentCounitLocalPreimage_snd_obj J K x y f hf r)

/-- Restricting a fixed matching lift commutes with its endpoint transport isomorphism. -/
private theorem descentCounitEndpointIso_restrict {U : C}
    (x y : Σ i : (K.simplicial.obj (op ⦋0⦌)).I,
      U ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i) :
    let t := (pullbackObjIso K.zeroMap K.zeroMap (op U)).inv
      ((Types.pullbackIsoPullback (K.zeroMap.app (op U)) (K.zeroMap.app (op U))).inv
        ⟨⟨(K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op U) x.1 x.2,
          (K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op U) y.1 y.2⟩,
          @Subsingleton.elim PUnit inferInstance _ _⟩)
    ∀ {V : C} (f : V ⟶ U) (hf : Presheaf.imageSieve K.oneMap t f)
      {W : C} (r : W ⟶ V),
    let q := descentCounitLocalPreimage J K t f hf
    ∀ (b : Fin 2) {T : C} (s : T ⟶ W),
    let e := if b = 0 then x else y
    let qr : (⟨q.1, CategoryTheory.Over.mk ((s ≫ r) ≫ q.2)⟩ :
        OverSite (K.simplicial.obj (op ⦋1⦌))) ⟶
          ⟨q.1, CategoryTheory.Over.mk (r ≫ q.2)⟩ :=
      Sigma.SigmaHom.mk (CategoryTheory.Over.homMk s (Category.assoc s r q.2).symm)
    let pr : (⟨e.1, CategoryTheory.Over.mk (((s ≫ r) ≫ f) ≫ e.2)⟩ :
        OverSite (K.simplicial.obj (op ⦋0⦌))) ⟶
          ⟨e.1, CategoryTheory.Over.mk ((r ≫ f) ≫ e.2)⟩ :=
      Sigma.SigmaHom.mk (CategoryTheory.Over.homMk s
        ((Category.assoc s (r ≫ f) e.2).symm.trans
          (congrArg (fun a ↦ a ≫ e.2) (Category.assoc s r f).symm)))
    (overMap (K.simplicial.δ b)).map qr ≫ (descentCounitEndpointIso J K x y f hf r b).hom =
      (descentCounitEndpointIso J K x y f hf (s ≫ r) b).hom ≫ pr := by
  dsimp only
  intro V f hf W r b T s
  let D := K.simplicial.obj (op ⦋0⦌)
  let F := SemiRepresentableFamily.forget D
  letI : F.Faithful :=
    { map_injective := by
        rintro ⟨i, A⟩ B ⟨a⟩ ⟨b⟩ h
        congr 1
        exact CategoryTheory.Over.OverMorphism.ext h }
  have he : F.map (descentCounitEndpointIso J K x y f hf r b).hom = 𝟙 W := by
    fin_cases b <;>
      simp [descentCounitEndpointIso, F, D, eqToHom_map] <;> rfl
  have he' : F.map (descentCounitEndpointIso J K x y f hf (s ≫ r) b).hom = 𝟙 T := by
    fin_cases b <;>
      simp [descentCounitEndpointIso, F, D, eqToHom_map] <;> rfl
  apply F.map_injective
  rw [F.map_comp, F.map_comp, he, he']
  exact (Category.comp_id _).trans (Category.id_comp _).symm

omit h_eq h_pb in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem descentOverMapForget_inv {D E : FormalCoproduct.{w} C} (φ : D ⟶ E)
    (q : OverSite D) :
    (GrothendieckTopology.SemiRepresentableLocalization.overMap_forget φ).inv.app q =
      𝟙 ((SemiRepresentableFamily.forget D).obj q) := by
  rcases q with ⟨i, Q⟩
  simp [GrothendieckTopology.SemiRepresentableLocalization.overMap_forget,
    forget_comp_incl, overMap_comp_incl, CategoryTheory.Over.mapForget,
    SemiRepresentableFamily.forget]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Cone projections of a pulled-back sheaf do not depend on a degree-zero representative. -/
private theorem descentZeroProjection_eq (F : Sheaf J A) (U V : C)
    (c : Cone (StructuredArrow.proj (op U) (totalForget K.simplicial).op ⋙
      ((totalForget K.simplicial).op ⋙ F.obj))) (f : V ⟶ U)
    (x y : Σ i : (K.simplicial.obj (op ⦋0⦌)).I,
      V ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i) :
    c.π.app (StructuredArrow.mk (Y := op (⟨op ⦋0⦌, ⟨x.1, CategoryTheory.Over.mk x.2⟩⟩ :
      Grothendieck (overSiteDiagram K.simplicial))) f.op) =
    c.π.app (StructuredArrow.mk (Y := op (⟨op ⦋0⦌, ⟨y.1, CategoryTheory.Over.mk y.2⟩⟩ :
      Grothendieck (overSiteDiagram K.simplicial))) f.op) := by
  let D := K.simplicial.obj (op ⦋0⦌)
  let t := (pullbackObjIso K.zeroMap K.zeroMap (op V)).inv
    ((Types.pullbackIsoPullback (K.zeroMap.app (op V)) (K.zeroMap.app (op V))).inv
      ⟨⟨D.toPresheafObjMk (op V) x.1 x.2,
        D.toPresheafObjMk (op V) y.1 y.2⟩,
        @Subsingleton.elim PUnit inferInstance _ _⟩)
  let S : J.Cover V :=
    ⟨Presheaf.imageSieve K.oneMap t, K.one_locallySurjective.imageSieve_mem t⟩
  apply F.property.hom_ext S
  intro I
  let q := descentCounitLocalPreimage J K t I.f I.hf
  let Q : Grothendieck (overSiteDiagram K.simplicial) :=
    ⟨op ⦋1⦌, ⟨q.1, CategoryTheory.Over.mk (𝟙 I.Y ≫ q.2)⟩⟩
  let B : StructuredArrow (op U) (totalForget K.simplicial).op :=
    StructuredArrow.mk (Y := op Q) (I.f ≫ f).op
  have hh (b : Fin 2) :
      let e := if b = 0 then x else y
      c.π.app (StructuredArrow.mk (Y := op (⟨op ⦋0⦌, ⟨e.1, CategoryTheory.Over.mk e.2⟩⟩ :
        Grothendieck (overSiteDiagram K.simplicial))) f.op) ≫ F.obj.map I.f.op =
      c.π.app B := by
    dsimp only
    let e := if b = 0 then x else y
    let E : Grothendieck (overSiteDiagram K.simplicial) :=
      ⟨op ⦋0⦌, ⟨e.1, CategoryTheory.Over.mk e.2⟩⟩
    let eb := descentCounitEndpointIso J K x y I.f I.hf (𝟙 I.Y) b
    let a₀ : (⟨e.1, CategoryTheory.Over.mk ((𝟙 I.Y ≫ I.f) ≫ e.2)⟩ : OverSite D) ⟶ E.fiber :=
      Sigma.SigmaHom.mk (CategoryTheory.Over.homMk I.f (by simp))
    let a : Q ⟶ E := ⟨(SimplexCategory.δ b).op, eb.hom ≫ a₀⟩
    have he : (SemiRepresentableFamily.forget D).map eb.hom = 𝟙 I.Y := by
      fin_cases b <;> simp [eb, descentCounitEndpointIso, eqToHom_map] <;> rfl
    have ha : (totalForget K.simplicial).map a = I.f := by
      change (GrothendieckTopology.SemiRepresentableLocalization.overMap_forget (K.simplicial.δ b)).inv.app Q.fiber ≫
        (SemiRepresentableFamily.forget D).map (eb.hom ≫ a₀) = I.f
      rw [(SemiRepresentableFamily.forget D).map_comp]
      change (GrothendieckTopology.SemiRepresentableLocalization.overMap_forget
        (K.simplicial.δ b)).inv.app Q.fiber ≫
          ((SemiRepresentableFamily.forget D).map eb.hom ≫ I.f) = I.f
      have hc : (GrothendieckTopology.SemiRepresentableLocalization.overMap_forget
          (K.simplicial.δ b)).inv.app Q.fiber = 𝟙 I.Y :=
        descentOverMapForget_inv (K.simplicial.δ b) Q.fiber
      simp only [hc, he]
      exact (Category.id_comp (𝟙 I.Y ≫ I.f)).trans (Category.id_comp I.f)
    let A₀ : StructuredArrow (op U) (totalForget K.simplicial).op :=
      StructuredArrow.mk (Y := op E) f.op
    let m : A₀ ⟶ B := StructuredArrow.homMk a.op (by
      change f.op ≫ ((totalForget K.simplicial).map a).op = (I.f ≫ f).op
      rw [ha, op_comp])
    have hn := c.π.naturality m
    change 𝟙 c.pt ≫ c.π.app B = c.π.app A₀ ≫
      F.obj.map ((totalForget K.simplicial).map a).op at hn
    simpa only [ha, Category.id_comp] using hn.symm
  exact (hh 0).trans (hh 1).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting a degree-zero object restricts its cone projection. -/
private theorem descentZeroProjection_restrict (F : Sheaf J A) (U V W : C)
    (c : Cone (StructuredArrow.proj (op U) (totalForget K.simplicial).op ⋙
      ((totalForget K.simplicial).op ⋙ F.obj))) (f : V ⟶ U) (g : W ⟶ V)
    (q : Σ i : (K.simplicial.obj (op ⦋0⦌)).I,
      V ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i) :
    c.π.app (StructuredArrow.mk (Y := op (⟨op ⦋0⦌, ⟨q.1, CategoryTheory.Over.mk q.2⟩⟩ :
      Grothendieck (overSiteDiagram K.simplicial))) f.op) ≫ F.obj.map g.op =
    c.π.app (StructuredArrow.mk (Y := op (⟨op ⦋0⦌, ⟨q.1, CategoryTheory.Over.mk (g ≫ q.2)⟩⟩ :
      Grothendieck (overSiteDiagram K.simplicial))) (g ≫ f).op) := by
  let D := K.simplicial.obj (op ⦋0⦌)
  let a₀ : (⟨q.1, CategoryTheory.Over.mk (g ≫ q.2)⟩ : OverSite D) ⟶ ⟨q.1, CategoryTheory.Over.mk q.2⟩ :=
    Sigma.SigmaHom.mk (CategoryTheory.Over.homMk g rfl)
  let a := (Grothendieck.ι (overSiteDiagram K.simplicial) (op ⦋0⦌)).map a₀
  have ha : (totalForget K.simplicial).map a = g := by
    dsimp [a, Grothendieck.ι, totalForget]
    simp only [Functor.map_comp, eqToHom_map, eqToHom_refl, Category.id_comp]
    change (GrothendieckTopology.SemiRepresentableLocalization.overMap_forget
      (K.simplicial.map (𝟙 (op ⦋0⦌)))).inv.app
        ⟨q.1, CategoryTheory.Over.mk (g ≫ q.2)⟩ ≫ g = g
    have hc : (GrothendieckTopology.SemiRepresentableLocalization.overMap_forget
        (K.simplicial.map (𝟙 (op ⦋0⦌)))).inv.app
          ⟨q.1, CategoryTheory.Over.mk (g ≫ q.2)⟩ = 𝟙 W :=
      descentOverMapForget_inv _ _
    exact (congrArg (fun z : W ⟶ W ↦ z ≫ g) hc).trans (Category.id_comp g)
  let A₀ : StructuredArrow (op U) (totalForget K.simplicial).op := StructuredArrow.mk
    (Y := op (⟨op ⦋0⦌, ⟨q.1, CategoryTheory.Over.mk q.2⟩⟩ :
      Grothendieck (overSiteDiagram K.simplicial))) f.op
  let B : StructuredArrow (op U) (totalForget K.simplicial).op := StructuredArrow.mk
    (Y := op (⟨op ⦋0⦌, ⟨q.1, CategoryTheory.Over.mk (g ≫ q.2)⟩⟩ :
      Grothendieck (overSiteDiagram K.simplicial))) (g ≫ f).op
  let m : A₀ ⟶ B := StructuredArrow.homMk a.op (by
    change f.op ≫ ((totalForget K.simplicial).map a).op = (g ≫ f).op
    rw [ha, op_comp])
  have hn := c.π.naturality m
  change 𝟙 _ ≫ _ = _ ≫ F.obj.map ((totalForget K.simplicial).map a).op at hn
  simpa only [ha, Category.id_comp] using hn.symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluated Cartesian transitions and their inverses commute with fixed-lift endpoint
transport and restriction, through the canonical sheafification comparison. -/
private theorem descentCounitEndpointIso_transition
    (G : Cartesian J K.simplicial A) {U : C}
    (x y : Σ i : (K.simplicial.obj (op ⦋0⦌)).I,
      U ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i) :
    let t := (pullbackObjIso K.zeroMap K.zeroMap (op U)).inv
      ((Types.pullbackIsoPullback (K.zeroMap.app (op U)) (K.zeroMap.app (op U))).inv
        ⟨⟨(K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op U) x.1 x.2,
          (K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op U) y.1 y.2⟩,
          @Subsingleton.elim PUnit inferInstance _ _⟩)
    ∀ {V : C} (f : V ⟶ U) (hf : Presheaf.imageSieve K.oneMap t f)
      {W : C} (r : W ⟶ V),
    let q := descentCounitLocalPreimage J K t f hf
    ∀ (b : Fin 2) {T : C} (s : T ⟶ W),
    let e := if b = 0 then x else y
    let qr : (⟨q.1, CategoryTheory.Over.mk ((s ≫ r) ≫ q.2)⟩ :
        OverSite (K.simplicial.obj (op ⦋1⦌))) ⟶
          ⟨q.1, CategoryTheory.Over.mk (r ≫ q.2)⟩ :=
      Sigma.SigmaHom.mk (CategoryTheory.Over.homMk s (Category.assoc s r q.2).symm)
    let pr : (⟨e.1, CategoryTheory.Over.mk (((s ≫ r) ≫ f) ≫ e.2)⟩ :
        OverSite (K.simplicial.obj (op ⦋0⦌))) ⟶
          ⟨e.1, CategoryTheory.Over.mk ((r ≫ f) ≫ e.2)⟩ :=
      Sigma.SigmaHom.mk (CategoryTheory.Over.homMk s
        ((Category.assoc s (r ≫ f) e.2).symm.trans
          (congrArg (fun a ↦ a ≫ e.2) (Category.assoc s r f).symm)))
    let J₀ := (overSitePrecoverage J K.simplicial (op ⦋0⦌)).toGrothendieck
    let J₁ := (overSitePrecoverage J K.simplicial (op ⦋1⦌)).toGrothendieck
    let u := overMap (K.simplicial.δ b)
    let topEq := fun n : SimplexCategory ↦
      (Coverage.toGrothendieck_toPrecoverage (overTopology J
        (K.simplicial.obj (op n))).toCoverage).trans
        ((Coverage.gi _).l_u_eq (overTopology J (K.simplicial.obj (op n))))
    let hcont : u.IsContinuous J₁ J₀ :=
      Eq.mpr (congrArg₂ (fun T₁ T₀ ↦ u.IsContinuous T₁ T₀) (topEq ⦋1⦌) (topEq ⦋0⦌))
        (overMap_isContinuous J (K.simplicial.δ b))
    let G₀ := (Grothendieck.fiberRestrict (overSiteDiagram K.simplicial)
      (overSitePrecoverage J K.simplicial) A ⦋0⦌).obj G.obj
    let G₁ := (Grothendieck.fiberRestrict (overSiteDiagram K.simplicial)
      (overSitePrecoverage J K.simplicial) A ⦋1⦌).obj G.obj
    let c := isoSheafify J₁
      (@Functor.op_comp_isSheaf _ _ _ _ u A _ J₁ J₀ hcont G₀)
    let τ := @asIso _ _ _ _
      (Grothendieck.Sheaf.sheafTransition (overSiteDiagram K.simplicial)
        (overSitePrecoverage J K.simplicial) A (SimplexCategory.δ b) G.obj)
      (G.property.isIso_transition (SimplexCategory.δ b))
    let Q : OverSite (K.simplicial.obj (op ⦋1⦌)) :=
      ⟨q.1, CategoryTheory.Over.mk (r ≫ q.2)⟩
    let Q' : OverSite (K.simplicial.obj (op ⦋1⦌)) :=
      ⟨q.1, CategoryTheory.Over.mk ((s ≫ r) ≫ q.2)⟩
    let eV := descentCounitEndpointIso J K x y f hf r b
    let eW := descentCounitEndpointIso J K x y f hf (s ≫ r) b
    (G₁.obj.map qr.op ≫ τ.inv.hom.app (op Q') ≫ c.inv.app (op Q') ≫
        G₀.obj.map eW.inv.op =
      τ.inv.hom.app (op Q) ≫ c.inv.app (op Q) ≫ G₀.obj.map eV.inv.op ≫
        G₀.obj.map pr.op) ∧
      (G₀.obj.map pr.op ≫ G₀.obj.map eW.hom.op ≫ c.hom.app (op Q') ≫
          τ.hom.hom.app (op Q') =
        G₀.obj.map eV.hom.op ≫ c.hom.app (op Q) ≫ τ.hom.hom.app (op Q) ≫
          G₁.obj.map qr.op) := by
  dsimp only
  intro V f hf W r b T s
  let q := descentCounitLocalPreimage J K _ f hf
  let e := if b = 0 then x else y
  let qr : (⟨q.1, CategoryTheory.Over.mk ((s ≫ r) ≫ q.2)⟩ :
      OverSite (K.simplicial.obj (op ⦋1⦌))) ⟶
        ⟨q.1, CategoryTheory.Over.mk (r ≫ q.2)⟩ :=
    Sigma.SigmaHom.mk (CategoryTheory.Over.homMk s (Category.assoc s r q.2).symm)
  let pr : (⟨e.1, CategoryTheory.Over.mk (((s ≫ r) ≫ f) ≫ e.2)⟩ :
      OverSite (K.simplicial.obj (op ⦋0⦌))) ⟶
        ⟨e.1, CategoryTheory.Over.mk ((r ≫ f) ≫ e.2)⟩ :=
    Sigma.SigmaHom.mk (CategoryTheory.Over.homMk s
      ((Category.assoc s (r ≫ f) e.2).symm.trans
        (congrArg (fun a ↦ a ≫ e.2) (Category.assoc s r f).symm)))
  let J₀ := (overSitePrecoverage J K.simplicial (op ⦋0⦌)).toGrothendieck
  let J₁ := (overSitePrecoverage J K.simplicial (op ⦋1⦌)).toGrothendieck
  let u := overMap (K.simplicial.δ b)
  let topEq := fun n : SimplexCategory ↦
    (Coverage.toGrothendieck_toPrecoverage (overTopology J
      (K.simplicial.obj (op n))).toCoverage).trans
      ((Coverage.gi _).l_u_eq (overTopology J (K.simplicial.obj (op n))))
  let hcont : u.IsContinuous J₁ J₀ :=
    Eq.mpr (congrArg₂ (fun T₁ T₀ ↦ u.IsContinuous T₁ T₀) (topEq ⦋1⦌) (topEq ⦋0⦌))
      (overMap_isContinuous J (K.simplicial.δ b))
  let G₀ := (Grothendieck.fiberRestrict (overSiteDiagram K.simplicial)
    (overSitePrecoverage J K.simplicial) A ⦋0⦌).obj G.obj
  let G₁ := (Grothendieck.fiberRestrict (overSiteDiagram K.simplicial)
    (overSitePrecoverage J K.simplicial) A ⦋1⦌).obj G.obj
  let c := isoSheafify J₁
    (@Functor.op_comp_isSheaf _ _ _ _ u A _ J₁ J₀ hcont G₀)
  let τ := @asIso _ _ _ _
    (Grothendieck.Sheaf.sheafTransition (overSiteDiagram K.simplicial)
      (overSitePrecoverage J K.simplicial) A (SimplexCategory.δ b) G.obj)
    (G.property.isIso_transition (SimplexCategory.δ b))
  let Q : OverSite (K.simplicial.obj (op ⦋1⦌)) :=
    ⟨q.1, CategoryTheory.Over.mk (r ≫ q.2)⟩
  let Q' : OverSite (K.simplicial.obj (op ⦋1⦌)) :=
    ⟨q.1, CategoryTheory.Over.mk ((s ≫ r) ≫ q.2)⟩
  let eV := descentCounitEndpointIso J K x y f hf r b
  let eW := descentCounitEndpointIso J K x y f hf (s ≫ r) b
  have h := descentCounitEndpointIso_restrict J K x y f hf r b s
  have ht := descentTransport_naturality u G₀.obj
    (c ≪≫ (sheafToPresheaf J₁ A).mapIso τ) qr pr eV eW h
  simpa only [Iso.trans_inv, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_inv,
    NatTrans.comp_app, Category.assoc, ObjectProperty.ι_obj, ObjectProperty.ι_map] using ht

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A restricted cone projection can be computed using any degree-zero representative. -/
private theorem descentProjection_restrict_zero (F : Sheaf J A) (U W : C)
    (c : Cone (StructuredArrow.proj (op U) (totalForget K.simplicial).op ⋙
      ((totalForget K.simplicial).op ⋙ F.obj)))
    (Y : StructuredArrow (op U) (totalForget K.simplicial).op)
    (g : W ⟶ (totalForget K.simplicial).obj Y.right.unop)
    (q : Σ i : (K.simplicial.obj (op ⦋0⦌)).I,
      W ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i) :
    c.π.app Y ≫ F.obj.map g.op =
    c.π.app (StructuredArrow.mk (Y := op (⟨op ⦋0⦌, ⟨q.1, CategoryTheory.Over.mk q.2⟩⟩ :
      Grothendieck (overSiteDiagram K.simplicial))) (g ≫ Y.hom.unop).op) := by
  let φ := SimplexCategory.const ⦋0⦌ Y.right.unop.base.unop 0
  let Y₀ := (overMap (K.simplicial.map φ.op)).obj Y.right.unop.fiber
  let E : Grothendieck (overSiteDiagram K.simplicial) := ⟨op ⦋0⦌, Y₀⟩
  let a : Y.right.unop ⟶ E := ⟨φ.op, 𝟙 Y₀⟩
  have ha : (totalForget K.simplicial).map a = 𝟙 _ := by
    change (GrothendieckTopology.SemiRepresentableLocalization.overMap_forget (K.simplicial.map φ.op)).inv.app Y.right.unop.fiber ≫
      (SemiRepresentableFamily.forget (K.simplicial.obj (op ⦋0⦌))).map (𝟙 Y₀) = 𝟙 _
    have hi : (GrothendieckTopology.SemiRepresentableLocalization.overMap_forget
        (K.simplicial.map φ.op)).inv.app Y.right.unop.fiber =
        𝟙 ((totalForget K.simplicial).obj Y.right.unop) :=
      descentOverMapForget_inv _ _
    change (GrothendieckTopology.SemiRepresentableLocalization.overMap_forget
        (K.simplicial.map φ.op)).inv.app Y.right.unop.fiber ≫
        𝟙 ((totalForget K.simplicial).obj Y.right.unop) =
      𝟙 ((totalForget K.simplicial).obj Y.right.unop)
    exact (congrArg (fun z ↦ z ≫ 𝟙 ((totalForget K.simplicial).obj Y.right.unop)) hi).trans
      (Category.id_comp _)
  let A₀ : StructuredArrow (op U) (totalForget K.simplicial).op :=
    StructuredArrow.mk (Y := op E) Y.hom
  let m : A₀ ⟶ Y := StructuredArrow.homMk a.op (by
    change Y.hom ≫ ((totalForget K.simplicial).map a).op = Y.hom
    erw [ha, op_id, Category.comp_id])
  have hn := c.π.naturality m
  change 𝟙 c.pt ≫ c.π.app Y = c.π.app A₀ ≫
    F.obj.map ((totalForget K.simplicial).map a).op at hn
  have hm : F.obj.map ((totalForget K.simplicial).map a).op =
      𝟙 (F.obj.obj ((totalForget K.simplicial).op.obj Y.right)) := by
    exact (congrArg (fun z : (totalForget K.simplicial).obj Y.right.unop ⟶
        (totalForget K.simplicial).obj Y.right.unop ↦ F.obj.map z.op) ha).trans
      (F.obj.map_id (op ((totalForget K.simplicial).obj Y.right.unop)))
  have hp : c.π.app Y = c.π.app A₀ := by
    have hn' : c.π.app Y = c.π.app A₀ ≫
        F.obj.map ((totalForget K.simplicial).map a).op :=
      (Category.id_comp _).symm.trans hn
    exact (hn'.trans (congrArg (fun z ↦ c.π.app A₀ ≫ z) hm)).trans (Category.comp_id _)
  calc
    _ = c.π.app A₀ ≫ F.obj.map g.op :=
      congrArg (fun z : c.pt ⟶ F.obj.obj ((totalForget K.simplicial).op.obj Y.right) ↦
        z ≫ F.obj.map g.op) hp
    _ = _ := (descentZeroProjection_restrict J K A F U _ W c Y.hom.unop g
      ⟨Y₀.1, Y₀.2.hom⟩).trans
        (descentZeroProjection_eq J K A F U W c (g ≫ Y.hom.unop)
          ⟨Y₀.1, g ≫ Y₀.2.hom⟩ q)

/-- Degree-zero local sections of the augmentation extract a family of morphisms from
right-Kan-extension projections. -/
private def descentUnitInvFamily (F : Sheaf J A) (U : C)
    (I : GrothendieckTopology.Cover.Arrow (⟨Presheaf.imageSieve K.zeroMap
      (PUnit.unit : (Presheaf.terminal C).obj (op U)),
      K.zero_locallySurjective.imageSieve_mem _⟩ : J.Cover U)) :
    ((directImage J K.simplicial A).obj ((inverseImage J K.simplicial A).obj F)).obj.obj
        (op U) ⟶ F.obj.obj (op I.Y) :=
  let q := (K.simplicial.obj (op ⦋0⦌)).toPresheafObjEquiv (op I.Y)
    (Presheaf.localPreimage K.zeroMap PUnit.unit I.f I.hf)
  let X : Grothendieck (overSiteDiagram K.simplicial) :=
    ⟨op ⦋0⦌, ⟨q.1, CategoryTheory.Over.mk q.2⟩⟩
  let R := (totalForget K.simplicial).op
  ((RightExtension.mk _ (R.ranCounit.app
    ((inverseImage J K.simplicial A).obj F).obj)).coneAt (op U)).π.app
      (StructuredArrow.mk (Y := op X) I.f.op)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero projection family agrees on every overlap of its covering sieve. -/
private theorem descentUnitInvFamily_compatible (F : Sheaf J A) (U : C) :
    ∀ ⦃I₁ I₂ : GrothendieckTopology.Cover.Arrow (⟨Presheaf.imageSieve K.zeroMap
        (PUnit.unit : (Presheaf.terminal C).obj (op U)),
        K.zero_locallySurjective.imageSieve_mem _⟩ : J.Cover U)⦄ (r : I₁.Relation I₂),
      descentUnitInvFamily J K A F U I₁ ≫ F.obj.map r.g₁.op =
        descentUnitInvFamily J K A F U I₂ ≫ F.obj.map r.g₂.op := by
  intro I₁ I₂ r
  let R := (totalForget K.simplicial).op
  let H := R ⋙ F.obj
  let c := (RightExtension.mk _ (R.ranCounit.app H)).coneAt (op U)
  let q₁ := (K.simplicial.obj (op ⦋0⦌)).toPresheafObjEquiv (op I₁.Y)
    (Presheaf.localPreimage K.zeroMap PUnit.unit I₁.f I₁.hf)
  let q₂ := (K.simplicial.obj (op ⦋0⦌)).toPresheafObjEquiv (op I₂.Y)
    (Presheaf.localPreimage K.zeroMap PUnit.unit I₂.f I₂.hf)
  change c.π.app (StructuredArrow.mk
      (Y := op (⟨op ⦋0⦌, ⟨q₁.1, CategoryTheory.Over.mk q₁.2⟩⟩ :
        Grothendieck (overSiteDiagram K.simplicial))) I₁.f.op) ≫ F.obj.map r.g₁.op =
    c.π.app (StructuredArrow.mk
      (Y := op (⟨op ⦋0⦌, ⟨q₂.1, CategoryTheory.Over.mk q₂.2⟩⟩ :
        Grothendieck (overSiteDiagram K.simplicial))) I₂.f.op) ≫ F.obj.map r.g₂.op
  rw [descentZeroProjection_restrict J K A F U I₁.Y r.Z c I₁.f r.g₁ q₁,
    descentZeroProjection_restrict J K A F U I₂.Y r.Z c I₂.f r.g₂ q₂]
  exact (descentZeroProjection_eq J K A F U r.Z c (r.g₁ ≫ I₁.f)
    ⟨q₁.1, r.g₁ ≫ q₁.2⟩ ⟨q₂.1, r.g₂ ≫ q₂.2⟩).trans
      (congrArg (fun a : r.Z ⟶ U ↦ (show c.pt ⟶ F.obj.obj (op r.Z) from
        c.π.app (StructuredArrow.mk
        (Y := op (⟨op ⦋0⦌, ⟨q₂.1, CategoryTheory.Over.mk (r.g₂ ≫ q₂.2)⟩⟩ :
          Grothendieck (overSiteDiagram K.simplicial))) a.op))) r.w)


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Amalgamating degree-zero projections gives the inverse-unit morphism on a sheaf. -/
private def descentUnitInvApp (F : Sheaf J A) :
    (directImage J K.simplicial A).obj ((inverseImage J K.simplicial A).obj F) ⟶ F :=
  ObjectProperty.homMk
    { app := fun U ↦ F.property.amalgamate
        ⟨Presheaf.imageSieve K.zeroMap (PUnit.unit : (Presheaf.terminal C).obj U),
          K.zero_locallySurjective.imageSieve_mem _⟩
        (descentUnitInvFamily J K A F U.unop)
        (descentUnitInvFamily_compatible J K A F U.unop)
      naturality := by
        intro U V f
        let S : ∀ W : C, J.Cover W := fun W ↦
          ⟨Presheaf.imageSieve K.zeroMap
            (PUnit.unit : (Presheaf.terminal C).obj (op W)),
            K.zero_locallySurjective.imageSieve_mem _⟩
        apply F.property.hom_ext (S V.unop)
        intro I
        -- Terminal restriction leaves the preimage predicate at I.Y unchanged.
        let I' : (S U.unop).Arrow := ⟨I.Y, I.f ≫ f.unop, I.hf⟩
        rw [Category.assoc, Presheaf.IsSheaf.amalgamate_map]
        rw [Category.assoc, ← F.obj.map_comp]
        change _ = _ ≫ F.obj.map I'.f.op
        rw [Presheaf.IsSheaf.amalgamate_map]
        let R := (totalForget K.simplicial).op
        let H := R ⋙ F.obj
        let q := (K.simplicial.obj (op ⦋0⦌)).toPresheafObjEquiv (op I.Y)
          (Presheaf.localPreimage K.zeroMap PUnit.unit I.f I.hf)
        let Z : Grothendieck (overSiteDiagram K.simplicial) :=
          ⟨op ⦋0⦌, ⟨q.1, CategoryTheory.Over.mk q.2⟩⟩
        change (R.ran.obj H).map f ≫
            ((R.ran.obj H).map I.f.op ≫ (R.ranCounit.app H).app (op Z)) =
          (R.ran.obj H).map I'.f.op ≫ (R.ranCounit.app H).app (op Z)
        rw [← Category.assoc, ← (R.ran.obj H).map_comp]
        rfl }

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The gluing inverse of the augmentation adjunction unit is natural in the base sheaf. -/
@[no_expose] def descentUnitInv :
    inverseImage J K.simplicial A ⋙ directImage J K.simplicial A ⟶ 𝟭 (Sheaf J A) where
  app := descentUnitInvApp J K A
  naturality := by
    intro F F' f
    apply Sheaf.hom_ext
    ext U
    let S : J.Cover U.unop :=
      ⟨Presheaf.imageSieve K.zeroMap
        (PUnit.unit : (Presheaf.terminal C).obj U),
        K.zero_locallySurjective.imageSieve_mem _⟩
    apply F'.property.hom_ext S
    intro I
    change (((inverseImage J K.simplicial A ⋙ directImage J K.simplicial A).map f).hom.app U ≫
        F'.property.amalgamate S (descentUnitInvFamily J K A F' U.unop)
          (descentUnitInvFamily_compatible J K A F' U.unop)) ≫ F'.obj.map I.f.op =
      (F.property.amalgamate S (descentUnitInvFamily J K A F U.unop)
          (descentUnitInvFamily_compatible J K A F U.unop) ≫ f.hom.app U) ≫ F'.obj.map I.f.op
    rw [Category.assoc, Presheaf.IsSheaf.amalgamate_map]
    rw [Category.assoc, ← f.hom.naturality I.f.op, ← Category.assoc]
    rw [Presheaf.IsSheaf.amalgamate_map]
    let R := (totalForget K.simplicial).op
    let H := (inverseImage J K.simplicial A).obj F
    let H' := (inverseImage J K.simplicial A).obj F'
    let q := (K.simplicial.obj (op ⦋0⦌)).toPresheafObjEquiv (op I.Y)
      (Presheaf.localPreimage K.zeroMap PUnit.unit I.f I.hf)
    let Z : Grothendieck (overSiteDiagram K.simplicial) :=
      ⟨op ⦋0⦌, ⟨q.1, CategoryTheory.Over.mk q.2⟩⟩
    change (R.ran.map ((inverseImage J K.simplicial A).map f).hom).app U ≫
        ((R.ran.obj H'.obj).map I.f.op ≫ (R.ranCounit.app H'.obj).app (op Z)) =
      ((R.ran.obj H.obj).map I.f.op ≫ (R.ranCounit.app H.obj).app (op Z)) ≫
        f.hom.app (op I.Y)
    rw [← Category.assoc,
      ← (R.ran.map ((inverseImage J K.simplicial A).map f).hom).naturality I.f.op,
      Category.assoc]
    simp only [Category.assoc]
    congr 1
    exact NatTrans.congr_app
      (R.ranCounit.naturality ((inverseImage J K.simplicial A).map f).hom) (op Z)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting the gluing reconstruction of a unit section gives back that section. -/
theorem descentUnit_unitInv_id :
    (sheafLocalizationAdjunction J K A).unit ≫ descentUnitInv J K A = 𝟙 _ := by
  apply NatTrans.ext
  funext F
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  let S : J.Cover U.unop :=
    ⟨Presheaf.imageSieve K.zeroMap
      (PUnit.unit : (Presheaf.terminal C).obj U),
      K.zero_locallySurjective.imageSieve_mem _⟩
  apply F.property.hom_ext S
  intro I
  change (_ ≫ F.property.amalgamate S (descentUnitInvFamily J K A F U.unop)
      (descentUnitInvFamily_compatible J K A F U.unop)) ≫ F.obj.map I.f.op =
    𝟙 _ ≫ F.obj.map I.f.op
  rw [Category.assoc, Presheaf.IsSheaf.amalgamate_map, Category.id_comp]
  rw [show ((sheafLocalizationAdjunction J K A).unit.app F).hom =
      ((totalForget K.simplicial).op.ranAdjunction A).unit.app F.obj from
    (totalForget K.simplicial).sheafAdjunctionCocontinuous_unit_app_hom A
      (overSiteTotalTopology J K.simplicial) J F]
  let R := (totalForget K.simplicial).op
  let q := (K.simplicial.obj (op ⦋0⦌)).toPresheafObjEquiv (op I.Y)
    (Presheaf.localPreimage K.zeroMap PUnit.unit I.f I.hf)
  let Z : Grothendieck (overSiteDiagram K.simplicial) :=
    ⟨op ⦋0⦌, ⟨q.1, CategoryTheory.Over.mk q.2⟩⟩
  change ((R.ranAdjunction A).unit.app F.obj).app U ≫
      ((R.ran.obj (R ⋙ F.obj)).map I.f.op ≫
        (R.ranCounit.app (R ⋙ F.obj)).app (op Z)) = F.obj.map I.f.op
  have hn : ((R.ranAdjunction A).unit.app F.obj).app U ≫
      (R.ran.obj (R ⋙ F.obj)).map I.f.op =
      F.obj.map I.f.op ≫ ((R.ranAdjunction A).unit.app F.obj).app (op I.Y) :=
    (((R.ranAdjunction A).unit.app F.obj).naturality I.f.op).symm
  calc
    _ = F.obj.map I.f.op ≫
        (((R.ranAdjunction A).unit.app F.obj).app (op I.Y) ≫
          (R.ranCounit.app (R ⋙ F.obj)).app (op Z)) := by
      simpa only [Category.assoc] using
        congrArg (fun a ↦ a ≫ (R.ranCounit.app (R ⋙ F.obj)).app (op Z)) hn
    _ = _ := by
      have ht : ((R.ranAdjunction A).unit.app F.obj).app (op I.Y) ≫
          (R.ranCounit.app (R ⋙ F.obj)).app (op Z) = 𝟙 (F.obj.obj (op I.Y)) :=
        R.ranCounit_app_app_ranAdjunction_unit_app_app F.obj (op Z)
      simpa only [Category.comp_id] using congrArg (fun a ↦ F.obj.map I.f.op ≫ a) ht

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The gluing reconstruction is also a right inverse on the right Kan extension. -/
theorem descentUnitInv_unit_id :
    descentUnitInv J K A ≫ (sheafLocalizationAdjunction J K A).unit = 𝟙 _ := by
  apply NatTrans.ext
  funext F
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  let R := (totalForget K.simplicial).op
  let H := R ⋙ F.obj
  let c := (RightExtension.mk _ (R.ranCounit.app H)).coneAt U
  let β := (descentUnitInvApp J K A F).hom
  change β.app U ≫ ((sheafLocalizationAdjunction J K A).unit.app F).hom.app U = 𝟙 _
  rw [show ((sheafLocalizationAdjunction J K A).unit.app F).hom =
      ((totalForget K.simplicial).op.ranAdjunction A).unit.app F.obj from
    (totalForget K.simplicial).sheafAdjunctionCocontinuous_unit_app_hom A
      (overSiteTotalTopology J K.simplicial) J F]
  apply (R.isPointwiseRightKanExtensionRanCounit H U).hom_ext
  intro Y
  change (β.app U ≫ ((R.ranAdjunction A).unit.app F.obj).app U) ≫ c.π.app Y =
    𝟙 _ ≫ c.π.app Y
  have hp : ((R.ranAdjunction A).unit.app F.obj).app U ≫ c.π.app Y =
      F.obj.map Y.hom := by
    change ((R.ranAdjunction A).unit.app F.obj).app U ≫
      ((R.ran.obj H).map Y.hom ≫ (R.ranCounit.app H).app Y.right) = _
    have hn : ((R.ranAdjunction A).unit.app F.obj).app U ≫ (R.ran.obj H).map Y.hom =
        F.obj.map Y.hom ≫ ((R.ranAdjunction A).unit.app F.obj).app (R.obj Y.right) :=
      (((R.ranAdjunction A).unit.app F.obj).naturality Y.hom).symm
    have ht : ((R.ranAdjunction A).unit.app F.obj).app (R.obj Y.right) ≫
        (R.ranCounit.app H).app Y.right = 𝟙 (F.obj.obj (R.obj Y.right)) :=
      R.ranCounit_app_app_ranAdjunction_unit_app_app F.obj Y.right
    calc
      _ = F.obj.map Y.hom ≫
          (((R.ranAdjunction A).unit.app F.obj).app (R.obj Y.right) ≫
            (R.ranCounit.app H).app Y.right) := by
        simpa only [Category.assoc] using
          congrArg (fun a ↦ a ≫ (R.ranCounit.app H).app Y.right) hn
      _ = _ := by rw [ht, Category.comp_id]
  rw [Category.assoc, hp, Category.id_comp]
  have hb : β.app U ≫ F.obj.map Y.hom = (R.ran.obj H).map Y.hom ≫ β.app (R.obj Y.right) :=
    (β.naturality Y.hom).symm
  rw [hb]
  let S : J.Cover (R.obj Y.right).unop :=
    ⟨Presheaf.imageSieve K.zeroMap PUnit.unit, K.zero_locallySurjective.imageSieve_mem _⟩
  apply F.property.hom_ext S
  intro I
  change ((R.ran.obj H).map Y.hom ≫ F.property.amalgamate S
      (descentUnitInvFamily J K A F (R.obj Y.right).unop)
      (descentUnitInvFamily_compatible J K A F (R.obj Y.right).unop)) ≫
      F.obj.map I.f.op = _
  rw [Category.assoc, Presheaf.IsSheaf.amalgamate_map]
  let q := (K.simplicial.obj (op ⦋0⦌)).toPresheafObjEquiv (op I.Y)
    (Presheaf.localPreimage K.zeroMap PUnit.unit I.f I.hf)
  let Q : Grothendieck (overSiteDiagram K.simplicial) := ⟨op ⦋0⦌, ⟨q.1, CategoryTheory.Over.mk q.2⟩⟩
  change (R.ran.obj H).map Y.hom ≫
      ((R.ran.obj H).map I.f.op ≫ (R.ranCounit.app H).app (op Q)) =
    c.π.app Y ≫ F.obj.map I.f.op
  calc
    _ = c.π.app (StructuredArrow.mk (Y := op Q) (I.f ≫ Y.hom.unop).op) := by
      change _ = (R.ran.obj H).map (I.f ≫ Y.hom.unop).op ≫
        (R.ranCounit.app H).app (op Q)
      rw [← Category.assoc, ← (R.ran.obj H).map_comp]
      rfl
    _ = _ := (descentProjection_restrict_zero J K A F U.unop I.Y c Y I.f q).symm

/-- The gluing inverse and the augmentation unit satisfy both inverse identities. -/
theorem descentUnitInv_spec :
    (sheafLocalizationAdjunction J K A).unit ≫ descentUnitInv J K A = 𝟙 _ ∧
      descentUnitInv J K A ≫ (sheafLocalizationAdjunction J K A).unit = 𝟙 _ :=
  ⟨descentUnit_unitInv_id J K A, descentUnitInv_unit_id J K A⟩

/-- Local degree-one lifts transfer a Cartesian section to a family over a target vertex. -/
private def descentCounitInvFamily (G : Cartesian J K.simplicial A)
    (X : Grothendieck (overSiteDiagram K.simplicial))
    (Y : StructuredArrow (op ((totalForget K.simplicial).obj X))
      (totalForget K.simplicial).op) :
    let X₀ := (overMap (K.simplicial.map
      (SimplexCategory.const ⦋0⦌ X.base.unop 0).op)).obj X.fiber
    let Y₀ := (overMap (K.simplicial.map
      (SimplexCategory.const ⦋0⦌ Y.right.unop.base.unop 0).op)).obj Y.right.unop.fiber
    let x : Σ i : (K.simplicial.obj (op ⦋0⦌)).I,
        Y₀.2.left ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i :=
      ⟨X₀.1, Y.hom.unop ≫ X₀.2.hom⟩
    let y : Σ i : (K.simplicial.obj (op ⦋0⦌)).I,
        Y₀.2.left ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i := ⟨Y₀.1, Y₀.2.hom⟩
    let t := (pullbackObjIso K.zeroMap K.zeroMap (op Y₀.2.left)).inv
      ((Types.pullbackIsoPullback (K.zeroMap.app (op Y₀.2.left))
        (K.zeroMap.app (op Y₀.2.left))).inv
          ⟨⟨(K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op Y₀.2.left) x.1 x.2,
            (K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op Y₀.2.left) y.1 y.2⟩,
              @Subsingleton.elim PUnit inferInstance _ _⟩)
    let S : (J.over ((K.simplicial.obj (op ⦋0⦌)).obj Y₀.1)).Cover Y₀.2 :=
      ⟨(Sieve.overEquiv Y₀.2).symm (Presheaf.imageSieve K.oneMap t),
        J.overEquiv_symm_mem_over Y₀.2 _ (K.one_locallySurjective.imageSieve_mem t)⟩
    let G₀ := (Grothendieck.fiberRestrict (overSiteDiagram K.simplicial)
      (overSitePrecoverage J K.simplicial) A ⦋0⦌).obj G.obj
    let P := (overIncl (K.simplicial.obj (op ⦋0⦌)) Y₀.1).op ⋙ G₀.obj
    ∀ I : S.Arrow, G.obj.obj.obj (op X) ⟶ P.obj (op I.Y) :=
    let X₀ := (overMap (K.simplicial.map
      (SimplexCategory.const ⦋0⦌ X.base.unop 0).op)).obj X.fiber
    let Y₀ := (overMap (K.simplicial.map
      (SimplexCategory.const ⦋0⦌ Y.right.unop.base.unop 0).op)).obj Y.right.unop.fiber
    let x : Σ i : (K.simplicial.obj (op ⦋0⦌)).I,
        Y₀.2.left ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i :=
      ⟨X₀.1, Y.hom.unop ≫ X₀.2.hom⟩
    let y : Σ i : (K.simplicial.obj (op ⦋0⦌)).I,
        Y₀.2.left ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i := ⟨Y₀.1, Y₀.2.hom⟩
    let t := (pullbackObjIso K.zeroMap K.zeroMap (op Y₀.2.left)).inv
      ((Types.pullbackIsoPullback (K.zeroMap.app (op Y₀.2.left))
        (K.zeroMap.app (op Y₀.2.left))).inv
          ⟨⟨(K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op Y₀.2.left) x.1 x.2,
            (K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op Y₀.2.left) y.1 y.2⟩,
              @Subsingleton.elim PUnit inferInstance _ _⟩)
    let S : (J.over ((K.simplicial.obj (op ⦋0⦌)).obj Y₀.1)).Cover Y₀.2 :=
      ⟨(Sieve.overEquiv Y₀.2).symm (Presheaf.imageSieve K.oneMap t),
        J.overEquiv_symm_mem_over Y₀.2 _ (K.one_locallySurjective.imageSieve_mem t)⟩
    let G₀ := (Grothendieck.fiberRestrict (overSiteDiagram K.simplicial)
      (overSitePrecoverage J K.simplicial) A ⦋0⦌).obj G.obj
    let P := (overIncl (K.simplicial.obj (op ⦋0⦌)) Y₀.1).op ⋙ G₀.obj
    fun I ↦
    let rawIso := fun {m n : SimplexCategory} (φ : m ⟶ n) ↦
      let Jm := (overSitePrecoverage J K.simplicial (op m)).toGrothendieck
      let Jn := (overSitePrecoverage J K.simplicial (op n)).toGrothendieck
      let u := overMap (K.simplicial.map φ.op)
      let topEq := fun k : SimplexCategory ↦
        (Coverage.toGrothendieck_toPrecoverage
          (overTopology J (K.simplicial.obj (op k))).toCoverage).trans
            ((Coverage.gi _).l_u_eq (overTopology J (K.simplicial.obj (op k))))
      let hcont : u.IsContinuous Jn Jm :=
        Eq.mpr (congrArg₂ (fun Tn Tm ↦ u.IsContinuous Tn Tm) (topEq n) (topEq m))
          (overMap_isContinuous J (K.simplicial.map φ.op))
      let Gm := (Grothendieck.fiberRestrict (overSiteDiagram K.simplicial)
        (overSitePrecoverage J K.simplicial) A m).obj G.obj
      let c := isoSheafify Jn
        (@Functor.op_comp_isSheaf _ _ _ _ u A _ Jn Jm hcont Gm)
      let τ := @asIso _ _ _ _
        (Grothendieck.Sheaf.sheafTransition (overSiteDiagram K.simplicial)
          (overSitePrecoverage J K.simplicial) A φ G.obj) (G.property.isIso_transition φ)
      c ≪≫ (sheafToPresheaf Jn A).mapIso τ
    let q := descentCounitLocalPreimage J K t I.f.left I.hf
    let Q : OverSite (K.simplicial.obj (op ⦋1⦌)) :=
      ⟨q.1, CategoryTheory.Over.mk (𝟙 I.Y.left ≫ q.2)⟩
    let e₀ := descentCounitEndpointIso J K x y I.f.left I.hf (𝟙 I.Y.left) 0
    let e₁ := descentCounitEndpointIso J K x y I.f.left I.hf (𝟙 I.Y.left) 1
    let a : (⟨x.1, CategoryTheory.Over.mk
        ((𝟙 I.Y.left ≫ I.f.left) ≫ x.2)⟩ :
          OverSite (K.simplicial.obj (op ⦋0⦌))) ⟶ X₀ :=
      Sigma.SigmaHom.mk (CategoryTheory.Over.homMk (I.f.left ≫ Y.hom.unop)
        ((Category.assoc I.f.left Y.hom.unop X₀.2.hom).trans
          (congrArg (fun b ↦ b ≫ x.2) (Category.id_comp I.f.left).symm)))
    let eY := (overIncl (K.simplicial.obj (op ⦋0⦌)) Y₀.1).mapIso
      (CategoryTheory.Over.isoMk (f := CategoryTheory.Over.mk
        ((𝟙 I.Y.left ≫ I.f.left) ≫ y.2)) (g := I.Y) (Iso.refl I.Y.left)
          ((Category.id_comp I.Y.hom).trans ((CategoryTheory.Over.w I.f).symm.trans
            (congrArg (fun b ↦ b ≫ y.2) (Category.id_comp I.f.left).symm))))
    (rawIso (SimplexCategory.const ⦋0⦌ X.base.unop 0)).inv.app (op X.fiber) ≫
      G₀.obj.map a.op ≫ G₀.obj.map e₀.hom.op ≫
      (rawIso (SimplexCategory.δ 0)).hom.app (op Q) ≫
      (rawIso (SimplexCategory.δ 1)).inv.app (op Q) ≫
      G₀.obj.map e₁.inv.op ≫ G₀.obj.map eY.inv.op

/-- Local Cartesian transfer maps agree on all overlaps of the matching-map cover. -/
private theorem descentCounitInvFamily_compatible (G : Cartesian J K.simplicial A)
    (X : Grothendieck (overSiteDiagram K.simplicial))
    (Y : StructuredArrow (op ((totalForget K.simplicial).obj X))
      (totalForget K.simplicial).op) :
    let X₀ := (overMap (K.simplicial.map
      (SimplexCategory.const ⦋0⦌ X.base.unop 0).op)).obj X.fiber
    let Y₀ := (overMap (K.simplicial.map
      (SimplexCategory.const ⦋0⦌ Y.right.unop.base.unop 0).op)).obj Y.right.unop.fiber
    let x : Σ i : (K.simplicial.obj (op ⦋0⦌)).I,
        Y₀.2.left ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i :=
      ⟨X₀.1, Y.hom.unop ≫ X₀.2.hom⟩
    let y : Σ i : (K.simplicial.obj (op ⦋0⦌)).I,
        Y₀.2.left ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i := ⟨Y₀.1, Y₀.2.hom⟩
    let t := (pullbackObjIso K.zeroMap K.zeroMap (op Y₀.2.left)).inv
      ((Types.pullbackIsoPullback (K.zeroMap.app (op Y₀.2.left))
        (K.zeroMap.app (op Y₀.2.left))).inv
          ⟨⟨(K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op Y₀.2.left) x.1 x.2,
            (K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op Y₀.2.left) y.1 y.2⟩,
              @Subsingleton.elim PUnit inferInstance _ _⟩)
    let S : (J.over ((K.simplicial.obj (op ⦋0⦌)).obj Y₀.1)).Cover Y₀.2 :=
      ⟨(Sieve.overEquiv Y₀.2).symm (Presheaf.imageSieve K.oneMap t),
        J.overEquiv_symm_mem_over Y₀.2 _ (K.one_locallySurjective.imageSieve_mem t)⟩
    let G₀ := (Grothendieck.fiberRestrict (overSiteDiagram K.simplicial)
      (overSitePrecoverage J K.simplicial) A ⦋0⦌).obj G.obj
    let P := (overIncl (K.simplicial.obj (op ⦋0⦌)) Y₀.1).op ⋙ G₀.obj
    ∀ ⦃I₁ I₂ : S.Arrow⦄ (r : I₁.Relation I₂),
      descentCounitInvFamily J K A G X Y I₁ ≫ P.map r.g₁.op =
        descentCounitInvFamily J K A G X Y I₂ ≫ P.map r.g₂.op := sorry

/-- Amalgamating local transfer maps supplies a cone over the right-Kan-extension diagram. -/
private def descentCounitCone (G : Cartesian J K.simplicial A)
    (X : Grothendieck (overSiteDiagram K.simplicial)) :
    Cone (StructuredArrow.proj (op ((totalForget K.simplicial).obj X))
      (totalForget K.simplicial).op ⋙ G.obj.obj) where
  pt := G.obj.obj.obj (op X)
  π :=
    { app := fun Y ↦
        let X₀ := (overMap (K.simplicial.map
          (SimplexCategory.const ⦋0⦌ X.base.unop 0).op)).obj X.fiber
        let Y₀ := (overMap (K.simplicial.map
          (SimplexCategory.const ⦋0⦌ Y.right.unop.base.unop 0).op)).obj Y.right.unop.fiber
        let x : Σ i : (K.simplicial.obj (op ⦋0⦌)).I,
            Y₀.2.left ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i :=
          ⟨X₀.1, Y.hom.unop ≫ X₀.2.hom⟩
        let y : Σ i : (K.simplicial.obj (op ⦋0⦌)).I,
            Y₀.2.left ⟶ (K.simplicial.obj (op ⦋0⦌)).obj i := ⟨Y₀.1, Y₀.2.hom⟩
        let t := (pullbackObjIso K.zeroMap K.zeroMap (op Y₀.2.left)).inv
          ((Types.pullbackIsoPullback (K.zeroMap.app (op Y₀.2.left))
            (K.zeroMap.app (op Y₀.2.left))).inv
              ⟨⟨(K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op Y₀.2.left) x.1 x.2,
                (K.simplicial.obj (op ⦋0⦌)).toPresheafObjMk (op Y₀.2.left) y.1 y.2⟩,
                  @Subsingleton.elim PUnit inferInstance _ _⟩)
        let S : (J.over ((K.simplicial.obj (op ⦋0⦌)).obj Y₀.1)).Cover Y₀.2 :=
          ⟨(Sieve.overEquiv Y₀.2).symm (Presheaf.imageSieve K.oneMap t),
            J.overEquiv_symm_mem_over Y₀.2 _ (K.one_locallySurjective.imageSieve_mem t)⟩
        let G₀ := (Grothendieck.fiberRestrict (overSiteDiagram K.simplicial)
          (overSitePrecoverage J K.simplicial) A ⦋0⦌).obj G.obj
        let P := (overIncl (K.simplicial.obj (op ⦋0⦌)) Y₀.1).op ⋙ G₀.obj
        let rawIso := fun {m n : SimplexCategory} (φ : m ⟶ n) ↦
          let Jm := (overSitePrecoverage J K.simplicial (op m)).toGrothendieck
          let Jn := (overSitePrecoverage J K.simplicial (op n)).toGrothendieck
          let u := overMap (K.simplicial.map φ.op)
          let topEq := fun k : SimplexCategory ↦
            (Coverage.toGrothendieck_toPrecoverage
              (overTopology J (K.simplicial.obj (op k))).toCoverage).trans
                ((Coverage.gi _).l_u_eq (overTopology J (K.simplicial.obj (op k))))
          let hcont : u.IsContinuous Jn Jm :=
            Eq.mpr (congrArg₂ (fun Tn Tm ↦ u.IsContinuous Tn Tm) (topEq n) (topEq m))
              (overMap_isContinuous J (K.simplicial.map φ.op))
          let Gm := (Grothendieck.fiberRestrict (overSiteDiagram K.simplicial)
            (overSitePrecoverage J K.simplicial) A m).obj G.obj
          let c := isoSheafify Jn
            (@Functor.op_comp_isSheaf _ _ _ _ u A _ Jn Jm hcont Gm)
          let τ := @asIso _ _ _ _
            (Grothendieck.Sheaf.sheafTransition (overSiteDiagram K.simplicial)
              (overSitePrecoverage J K.simplicial) A φ G.obj) (G.property.isIso_transition φ)
          c ≪≫ (sheafToPresheaf Jn A).mapIso τ
        let topEq := (Coverage.toGrothendieck_toPrecoverage
          (overTopology J (K.simplicial.obj (op ⦋0⦌))).toCoverage).trans
            ((Coverage.gi _).l_u_eq (overTopology J (K.simplicial.obj (op ⦋0⦌))))
        let hG₀ := Eq.mp (congrArg (fun T ↦ Presheaf.IsSheaf T G₀.obj) topEq) G₀.property
        let hP := @Functor.op_comp_isSheaf _ _ _ _
          (overIncl (K.simplicial.obj (op ⦋0⦌)) Y₀.1) A _
          (J.over ((K.simplicial.obj (op ⦋0⦌)).obj Y₀.1))
          (overTopology J (K.simplicial.obj (op ⦋0⦌)))
          (Sigma.incl_isContinuous (fun i ↦ J.over ((K.simplicial.obj (op ⦋0⦌)).obj i)) Y₀.1)
          ⟨G₀.obj, hG₀⟩
        hP.amalgamate S (descentCounitInvFamily J K A G X Y)
            (descentCounitInvFamily_compatible J K A G X Y) ≫
          (rawIso (SimplexCategory.const ⦋0⦌ Y.right.unop.base.unop 0)).hom.app
            (op Y.right.unop.fiber)
      naturality := sorry }

/-- The actual pointwise right-Kan-extension limit reconstructs the inverse-counit component. -/
private def descentCounitInvApp (G : Cartesian J K.simplicial A) :
    G.obj ⟶ (inverseImage J K.simplicial A).obj ((directImage J K.simplicial A).obj G.obj) :=
  ObjectProperty.homMk
    { app := fun X ↦
        ((totalForget K.simplicial).op.isPointwiseRightKanExtensionRanCounit G.obj.obj
          (op ((totalForget K.simplicial).obj X.unop))).lift
            (descentCounitCone J K A G X.unop)
      naturality := sorry }

/-- Cartesian reconstruction is a natural inverse to the augmentation counit. -/
@[no_expose] def descentCounitInv :
    (cartesianProperty J K.simplicial A).ι ⟶
      cartesianInverse J K A ⋙ inverseImage J K.simplicial A where
  app := descentCounitInvApp J K A
  naturality := sorry

/-- Cartesian reconstruction and the canonical counit satisfy both inverse identities. -/
theorem descentCounitInv_spec :
    whiskerLeft (cartesianProperty J K.simplicial A).ι
        (sheafLocalizationAdjunction J K A).counit ≫ descentCounitInv J K A = 𝟙 _ ∧
      descentCounitInv J K A ≫ whiskerLeft (cartesianProperty J K.simplicial A).ι
        (sheafLocalizationAdjunction J K A).counit = 𝟙 _ := sorry

/-- The preimage of a morphism under augmentation inverse image is the unit,
followed by direct image of that morphism and the explicit gluing inverse of the unit. -/
def inverseImage_preimage {X Y : Sheaf J A}
    (f : (inverseImage J K.simplicial A).obj X ⟶ (inverseImage J K.simplicial A).obj Y) :
    X ⟶ Y :=
  (sheafLocalizationAdjunction J K A).unit.app X ≫
    (directImage J K.simplicial A).map f ≫ (descentUnitInv J K A).app Y

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The explicit morphism preimage is inverse to the morphism action of augmentation pullback. -/
theorem inverseImage_preimage_spec :
    (∀ {X Y : Sheaf J A}
      (f : (inverseImage J K.simplicial A).obj X ⟶ (inverseImage J K.simplicial A).obj Y),
      (inverseImage J K.simplicial A).map (inverseImage_preimage J K A f) = f) ∧
      (∀ {X Y : Sheaf J A} (f : X ⟶ Y),
        inverseImage_preimage J K A ((inverseImage J K.simplicial A).map f) = f) := by
  let L := inverseImage J K.simplicial A
  let R := directImage J K.simplicial A
  let adj : L ⊣ R := sheafLocalizationAdjunction J K A
  have hinv (F) : L.map ((descentUnitInv J K A).app F) = adj.counit.app (L.obj F) := by
    have h := NatTrans.congr_app (descentUnitInv_spec J K A).2 F
    change (descentUnitInv J K A).app F ≫ adj.unit.app F = 𝟙 _ at h
    calc
      L.map ((descentUnitInv J K A).app F) =
          L.map ((descentUnitInv J K A).app F) ≫
            (L.map (adj.unit.app F) ≫ adj.counit.app (L.obj F)) := by
        erw [adj.left_triangle_components, Category.comp_id]
      _ = adj.counit.app (L.obj F) := by
        rw [← Category.assoc, ← L.map_comp, h, L.map_id, Category.id_comp]
  constructor
  · intro F F' f
    change L.map (adj.unit.app F ≫ R.map f ≫ (descentUnitInv J K A).app F') = f
    rw [L.map_comp, L.map_comp, hinv]
    change L.map (adj.unit.app F) ≫ L.map (R.map f) ≫
      adj.counit.app (L.obj F') = f
    have hn := adj.counit.naturality f
    change L.map (R.map f) ≫ adj.counit.app (L.obj F') =
      adj.counit.app (L.obj F) ≫ f at hn
    erw [hn, ← Category.assoc, adj.left_triangle_components,
      Category.id_comp]
  · intro F F' f
    have h := NatTrans.congr_app (descentUnitInv_spec J K A).1 F'
    change adj.unit.app F' ≫ (descentUnitInv J K A).app F' = 𝟙 _ at h
    change adj.unit.app F ≫ R.map (L.map f) ≫ (descentUnitInv J K A).app F' = f
    have hn := adj.unit.naturality f
    change f ≫ adj.unit.app F' = adj.unit.app F ≫ R.map (L.map f) at hn
    erw [← Category.assoc, ← hn, Category.assoc, h, Category.comp_id]

/-- Inverse image `a⁻¹` along a hypercovering is full. -/
instance inverseImage_full : (inverseImage J K.simplicial A).Full := by
  refine ⟨fun f ↦ ⟨inverseImage_preimage J K A f, (inverseImage_preimage_spec J K A).1 f⟩⟩

/-- Inverse image `a⁻¹` along a hypercovering is faithful. -/
instance inverseImage_faithful : (inverseImage J K.simplicial A).Faithful := by
  refine ⟨fun {F F'} f g h ↦ ?_⟩
  have he := congrArg (inverseImage_preimage J K A) h
  simpa only [(inverseImage_preimage_spec J K A).2] using he

/-- Inverse image `a⁻¹` along a hypercovering is fully faithful. -/
def inverseImage_fullyFaithful : (inverseImage J K.simplicial A).FullyFaithful :=
  { preimage := inverseImage_preimage J K A
    map_preimage := (inverseImage_preimage_spec J K A).1
    preimage_map := (inverseImage_preimage_spec J K A).2 }

/-- The unit of `a⁻¹ ⊣ a_*` is an isomorphism. -/
theorem unit_app_isIso (F : Sheaf J A) :
    IsIso ((sheafLocalizationAdjunction J K A).unit.app F) :=
  ⟨⟨(descentUnitInv J K A).app F,
    NatTrans.congr_app (descentUnitInv_spec J K A).1 F,
    NatTrans.congr_app (descentUnitInv_spec J K A).2 F⟩⟩

/-- The counit of `a⁻¹ ⊣ a_*` is an isomorphism precisely on cartesian sheaves. -/
theorem counit_app_isIso_iff_isCartesian
    (G : Sheaf (overSiteTotalTopology J K.simplicial) A) :
    IsIso ((sheafLocalizationAdjunction J K A).counit.app G) ↔
      IsCartesian J K.simplicial A G :=
  sorry

/-- The counit of `a⁻¹ ⊣ a_*` is an isomorphism on a cartesian sheaf. -/
theorem counit_app_isIso_of_isCartesian
    (G : Sheaf (overSiteTotalTopology J K.simplicial) A)
    (h : IsCartesian J K.simplicial A G) :
    IsIso ((sheafLocalizationAdjunction J K A).counit.app G) :=
  ⟨⟨(descentCounitInv J K A).app ⟨G, h⟩,
    NatTrans.congr_app (descentCounitInv_spec J K A).1 ⟨G, h⟩,
    NatTrans.congr_app (descentCounitInv_spec J K A).2 ⟨G, h⟩⟩⟩

/-- A sheaf on `(C / K)_total` lies in the essential image of `a⁻¹` if and only if it is
cartesian. -/
theorem mem_essImage_iff_isCartesian
    (G : Sheaf (overSiteTotalTopology J K.simplicial) A) :
    (inverseImage J K.simplicial A).essImage G ↔ IsCartesian J K.simplicial A G :=
  sorry

/-- The descent unit isomorphism has the actual adjunction unit as forward map and
its gluing reconstruction as inverse map. -/
def cartesianUnitIso :
    𝟭 (Sheaf J A) ≅ cartesianFunctor J K A ⋙ cartesianInverse J K A :=
  { hom := (sheafLocalizationAdjunction J K A).unit
    inv := descentUnitInv J K A
    hom_inv_id := (descentUnitInv_spec J K A).1
    inv_hom_id := (descentUnitInv_spec J K A).2 }

/-- The forward component of the descent unit isomorphism is the canonical adjunction unit. -/
theorem cartesianUnitIso_hom_app (F : Sheaf J A) :
    (cartesianUnitIso J K A).hom.app F = (sheafLocalizationAdjunction J K A).unit.app F :=
  sorry

/-- The descent counit isomorphism has the actual adjunction counit as forward map
and Cartesian reconstruction as inverse map. -/
def cartesianCounitIso :
    cartesianInverse J K A ⋙ cartesianFunctor J K A ≅ 𝟭 (Cartesian J K.simplicial A) :=
  NatIso.ofComponents
    (fun G ↦ (cartesianProperty J K.simplicial A).isoMk
      { hom := (sheafLocalizationAdjunction J K A).counit.app G.obj
        inv := (descentCounitInv J K A).app G
        hom_inv_id := NatTrans.congr_app (descentCounitInv_spec J K A).1 G
        inv_hom_id := NatTrans.congr_app (descentCounitInv_spec J K A).2 G })
    (fun {G H} f ↦ ObjectProperty.hom_ext (cartesianProperty J K.simplicial A)
      ((sheafLocalizationAdjunction J K A).counit.naturality f.hom))

/-- The forward component of the descent counit isomorphism is the canonical adjunction counit. -/
theorem cartesianCounitIso_hom_app_hom (G : Cartesian J K.simplicial A) :
    ((cartesianCounitIso J K A).hom.app G).hom =
      (sheafLocalizationAdjunction J K A).counit.app G.obj := sorry

/-- If `K` is a hypercovering of the terminal presheaf, then `a⁻¹` implements an equivalence
between sheaves on `C` and cartesian sheaves on `(C / K)_total`, with quasi-inverse `a_*`. -/
def cartesianEquivalence : Sheaf J A ≌ Cartesian J K.simplicial A :=
  Equivalence.mk (cartesianFunctor J K A) (cartesianInverse J K A)
    (cartesianUnitIso J K A) (cartesianCounitIso J K A)

/-- The forward functor of `cartesianEquivalence` is `a⁻¹` corestricted to cartesian sheaves. -/
theorem cartesianEquivalence_functor :
    (cartesianEquivalence J K A).functor = cartesianFunctor J K A :=
  sorry

/-- The inverse functor of `cartesianEquivalence` is `a_*` on cartesian sheaves. -/
theorem cartesianEquivalence_inverse :
    (cartesianEquivalence J K A).inverse = cartesianInverse J K A :=
  sorry

end CategoryTheory.SemiRepresentableFamily
