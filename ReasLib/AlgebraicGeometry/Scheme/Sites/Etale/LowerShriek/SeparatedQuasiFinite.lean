module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import ReasLib.CategoryTheory.Sites.Point.MorphismOfSites
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk.Coproduct
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.InverseImageStalk
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Separated

/-!
# Stalk comparison for étale lower shriek versus fibrewise coproducts

If `f : X ⟶ Y` is separated and locally quasi-finite, the stalk of `f_! F` at a
geometric point `ȳ` compares with the coproduct of the stalks of `F` at
same-field geometric points of `X` over `ȳ`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits Opposite
open CategoryTheory.GrothendieckTopology.Point
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.GeometricPoint
open AlgebraicGeometry.Scheme.Hom
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f] [LocallyQuasiFinite f]
  [LocallyOfFiniteType f]
variable (ybar : GeometricPoint Y)

/-- The lift of a same-field geometric point of `X` over `ȳ` to the chosen
geometric fibre `ȳ ×_Y X`. -/
def Over.toFiber (x : Fiber f ybar) :
    Spec (.of ybar.K) ⟶ pullback ybar.hom f :=
  pullback.lift (𝟙 _) x.lift (by simpa using x.fac.symm)

/-- The structure map of `Over.toFiber` to `Spec ybar.K` is the identity. -/
theorem Over.toFiber_fst (x : Fiber f ybar) :
    Over.toFiber f ybar x ≫ pullback.fst ybar.hom f = 𝟙 _ :=
  pullback.lift_fst _ _ _

/-- The structure map of `Over.toFiber` to `X` recovers `x.lift`. -/
theorem Over.toFiber_snd (x : Fiber f ybar) :
    Over.toFiber f ybar x ≫ pullback.snd ybar.hom f = x.lift :=
  pullback.lift_snd _ _ _

/-- The geometric point of the fibre `ȳ ×_Y X` associated to a same-field
geometric point of `X` over `ȳ`. -/
def Over.toFiberPoint (x : Fiber f ybar) :
    GeometricPoint (pullback ybar.hom f) :=
  @GeometricPoint.of (pullback ybar.hom f) ybar.K inferInstance ybar.isAlgClosed
    (Over.toFiber f ybar x)

/-- The scheme morphism of `Over.toFiberPoint` is `Over.toFiber`. -/
theorem Over.toFiberPoint_hom (x : Fiber f ybar) :
    (Over.toFiberPoint f ybar x).hom = Over.toFiber f ybar x :=
  rfl

/-- The identity-object fibre point of `Over.toFiberPoint`. -/
def Over.toFiberLift (x : Fiber f ybar) :
    (toSmallEtalePoint (Over.toFiberPoint f ybar x)).fiber.obj
      (globalEtale (pullback ybar.hom f)) :=
  CategoryTheory.Over.homMk (Over.toFiber f ybar x)
    (by
      change Over.toFiber f ybar x ≫ 𝟙 _ = Over.toFiber f ybar x
      exact Category.comp_id _)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Forget the fibre factor of a lift of `toFiberPoint` to `U ×_X X_ȳ`. -/
def comapFiberToOverFiber (x : Fiber f ybar) (U : X.Etale)
    (v : (toSmallEtalePoint (Over.toFiberPoint f ybar x)).fiber.obj
      ((smallEtalePullback (pullback.snd ybar.hom f)).obj U)) :
    (toSmallEtalePoint x.point).fiber.obj U :=
  CategoryTheory.Over.homMk
    (v.left ≫ pullback.fst U.hom (pullback.snd ybar.hom f))
    (by
      change (v.left ≫ pullback.fst U.hom (pullback.snd ybar.hom f)) ≫ U.hom =
        x.lift
      have hv : v.left ≫ pullback.snd U.hom (pullback.snd ybar.hom f) =
          Over.toFiber f ybar x := CategoryTheory.Over.w v
      rw [Category.assoc, pullback.condition, ← Category.assoc, hv]
      exact pullback.lift_snd _ _ _)

/-- The category of elements of the comapped fibre functor is initially small. -/
theorem initiallySmall_comap_toFiberPoint (x : Fiber f ybar) :
    InitiallySmall.{u}
      ((smallEtalePullback (pullback.snd ybar.hom f) ⋙
          (toSmallEtalePoint (Over.toFiberPoint f ybar x)).fiber).Elements) :=
  smallEtalePullback_fiber_initiallySmall (pullback.snd ybar.hom f)
    ybar.K (Over.toFiber f ybar x)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Pair a pointed neighbourhood of `x` with its specified lift to the fibre.
This is the inverse of forgetting the fibre factor. -/
def comapFiberFromOverFiber (x : Fiber f ybar) (U : X.Etale)
    (v : (toSmallEtalePoint x.point).fiber.obj U) :
    (toSmallEtalePoint (Over.toFiberPoint f ybar x)).fiber.obj
      ((smallEtalePullback (pullback.snd ybar.hom f)).obj U) :=
  CategoryTheory.Over.homMk
    (pullback.lift v.left (Over.toFiber f ybar x)
      ((CategoryTheory.Over.w v).trans (pullback.lift_snd _ _ _).symm))
    (pullback.lift_snd _ _ _)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The pointed-neighbourhood comparison is the slice-adjunction bijection.
Both maps are explicit pullback maps. -/
def comapFiberToOverFiberIso (x : Fiber f ybar) :
    smallEtalePullback (pullback.snd ybar.hom f) ⋙
        (toSmallEtalePoint (Over.toFiberPoint f ybar x)).fiber ≅
      (toSmallEtalePoint x.point).fiber where
  hom :=
    { app := fun U ↦ ↾fun v ↦ comapFiberToOverFiber f ybar x U v
      naturality := by
        intro U V g
        ext v
        apply CategoryTheory.Over.OverMorphism.ext
        change (v.left ≫ ((smallEtalePullback (pullback.snd ybar.hom f)).map g).left) ≫
            pullback.fst V.hom (pullback.snd ybar.hom f) =
          (v.left ≫ pullback.fst U.hom (pullback.snd ybar.hom f)) ≫ g.left
        simp [MorphismProperty.Over.pullback_map_left, comapFiberToOverFiber,
          Category.assoc] }
  inv :=
    { app := fun U ↦ ↾fun v ↦ comapFiberFromOverFiber f ybar x U v
      naturality := by
        intro U V g
        ext v
        apply CategoryTheory.Over.OverMorphism.ext
        change pullback.lift (v.left ≫ g.left) (Over.toFiber f ybar x) _ =
          pullback.lift v.left (Over.toFiber f ybar x) _ ≫
            ((smallEtalePullback (pullback.snd ybar.hom f)).map g).left
        apply pullback.hom_ext <;>
          simp [MorphismProperty.Over.pullback_map_left, Category.assoc] }
  hom_inv_id := by
    ext U v
    apply CategoryTheory.Over.OverMorphism.ext
    change pullback.lift
      (v.left ≫ pullback.fst U.hom (pullback.snd ybar.hom f))
      (Over.toFiber f ybar x) _ = v.left
    apply pullback.hom_ext
    · simp only [pullback.lift_fst]
    · exact (pullback.lift_snd _ _ _).trans (CategoryTheory.Over.w v).symm
  inv_hom_id := by
    ext U v
    apply CategoryTheory.Over.OverMorphism.ext
    exact pullback.lift_fst _ _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The stalk comparison induced by the explicit pointed-neighbourhood
bijection, including its reverse map. -/
def comapStalkToStalkIso (x : Fiber f ybar)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    ((toSmallEtalePoint (Over.toFiberPoint f ybar x)).comapOfMorphismOfSites
          (smallEtalePullback (pullback.snd ybar.hom f))
          (h_small := initiallySmall_comap_toFiberPoint f ybar x)).sheafFiber.obj F ≅
      (toSmallEtalePoint x.point).sheafFiber.obj F := by
  let p : X.smallEtaleTopology.Point :=
    (toSmallEtalePoint (Over.toFiberPoint f ybar x)).comapOfMorphismOfSites
    (smallEtalePullback (pullback.snd ybar.hom f))
    (h_small := initiallySmall_comap_toFiberPoint f ybar x)
  let q := toSmallEtalePoint x.point
  let a : q ⟶ p := ⟨(comapFiberToOverFiberIso f ybar x).hom⟩
  let b : p ⟶ q := ⟨(comapFiberToOverFiberIso f ybar x).inv⟩
  have hab : b ≫ a = 𝟙 p := by
    apply GrothendieckTopology.Point.Hom.ext
    exact (comapFiberToOverFiberIso f ybar x).hom_inv_id
  have hba : a ≫ b = 𝟙 q := by
    apply GrothendieckTopology.Point.Hom.ext
    exact (comapFiberToOverFiberIso f ybar x).inv_hom_id
  exact
    { hom := a.sheafFiber.app F
      inv := b.sheafFiber.app F
      hom_inv_id := by
        exact congrArg (fun t ↦ t.app F)
          ((Hom.sheafFiber_comp (A := AddCommGrpCat.{u}) b a).symm.trans
            (by rw [hab, Hom.sheafFiber_id]))
      inv_hom_id := by
        exact congrArg (fun t ↦ t.app F)
          ((Hom.sheafFiber_comp (A := AddCommGrpCat.{u}) a b).symm.trans
            (by rw [hba, Hom.sheafFiber_id])) }

/-- Comparison of abelian étale stalks along the comap of `toFiberPoint` with the
stalk of `F` at `x̄`. -/
def comapStalkToStalk (x : Fiber f ybar)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    ((toSmallEtalePoint (Over.toFiberPoint f ybar x)).comapOfMorphismOfSites
          (smallEtalePullback (pullback.snd ybar.hom f))
          (h_small := initiallySmall_comap_toFiberPoint f ybar x)).sheafFiber.obj F ⟶
      (toSmallEtalePoint x.point).sheafFiber.obj F :=
  (comapStalkToStalkIso f ybar x F).hom

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The explicit comap transport sends each neighbourhood germ to the same
section at the lift obtained by forgetting the fibre factor. -/
theorem comapStalkToStalk_toPresheafFiber (x : Fiber f ybar)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : X.Etale)
    (v : (toSmallEtalePoint (Over.toFiberPoint f ybar x)).fiber.obj
      ((smallEtalePullback (pullback.snd ybar.hom f)).obj U)) :
    ((toSmallEtalePoint (Over.toFiberPoint f ybar x)).comapOfMorphismOfSites
        (smallEtalePullback (pullback.snd ybar.hom f))
        (h_small := initiallySmall_comap_toFiberPoint f ybar x)).toPresheafFiber U v F.obj ≫
      comapStalkToStalk f ybar x F =
        (toSmallEtalePoint x.point).toPresheafFiber U
          (comapFiberToOverFiber f ybar x U v) F.obj := by
  simp only [comapStalkToStalk, comapStalkToStalkIso,
    Hom.sheafFiber, Functor.whiskerLeft_app, Hom.presheafFiber_app,
    toPresheafFiber_presheafFiberDesc]
  rfl

/-- Inverse-image identification of the stalk of `F|_{X_ȳ}` at `toFiberPoint`
with the stalk of `F` at `x̄`. -/
def pullbackStalkToStalk (x : Fiber f ybar)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (toSmallEtalePoint (Over.toFiberPoint f ybar x)).sheafFiber.obj
        (abelianPullbackAlong (pullback.snd ybar.hom f) F) ⟶
      (toSmallEtalePoint x.point).sheafFiber.obj F :=
  ((toSmallEtalePoint (Over.toFiberPoint f ybar x)).sheafFiberComapIsoOfMorphismOfSites
        (smallEtalePullback (pullback.snd ybar.hom f)) AddCommGrpCat.{u}
        (h_small := initiallySmall_comap_toFiberPoint f ybar x)).inv.app F ≫
    comapStalkToStalk f ybar x F

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Inverse-image stalk transport with its explicit reverse map. -/
def pullbackStalkToStalkIso (x : Fiber f ybar)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (toSmallEtalePoint (Over.toFiberPoint f ybar x)).sheafFiber.obj
        (abelianPullbackAlong (pullback.snd ybar.hom f) F) ≅
      (toSmallEtalePoint x.point).sheafFiber.obj F :=
  ((toSmallEtalePoint (Over.toFiberPoint f ybar x)).sheafFiberComapIsoOfMorphismOfSites
        (smallEtalePullback (pullback.snd ybar.hom f)) AddCommGrpCat.{u}
        (h_small := initiallySmall_comap_toFiberPoint f ybar x)).symm.app F ≪≫
    comapStalkToStalkIso f ybar x F

/-- The existing transport is the forward map of the explicit stalk iso. -/
theorem pullbackStalkToStalk_eq_hom (x : Fiber f ybar)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    pullbackStalkToStalk f ybar x F = (pullbackStalkToStalkIso f ybar x F).hom := rfl

instance isIso_pullbackStalkToStalk (x : Fiber f ybar)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    IsIso (pullbackStalkToStalk f ybar x F) := by
  rw [pullbackStalkToStalk_eq_hom]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The inverse-image stalk transport sends the pullback unit to the original
neighbourhood germ. This fixes the transport used in every component below. -/
theorem pullbackStalkToStalk_unit_germ (x : Fiber f ybar)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : X.Etale)
    (v : (toSmallEtalePoint (Over.toFiberPoint f ybar x)).fiber.obj
      ((smallEtalePullback (pullback.snd ybar.hom f)).obj U)) :
    (((smallEtalePullback (pullback.snd ybar.hom f)).sheafAdjunctionContinuous
      AddCommGrpCat.{u} X.smallEtaleTopology
      (pullback ybar.hom f).smallEtaleTopology).unit.app F).hom.app (op U) ≫
      (toSmallEtalePoint (Over.toFiberPoint f ybar x)).toPresheafFiber
        ((smallEtalePullback (pullback.snd ybar.hom f)).obj U) v
        (abelianPullbackAlong (pullback.snd ybar.hom f) F).obj ≫
      pullbackStalkToStalk f ybar x F =
    (toSmallEtalePoint x.point).toPresheafFiber U
      (comapFiberToOverFiber f ybar x U v) F.obj := by
  let p := toSmallEtalePoint (Over.toFiberPoint f ybar x)
  let q := p.comapOfMorphismOfSites (J := X.smallEtaleTopology)
    (smallEtalePullback (pullback.snd ybar.hom f))
    (h_small := initiallySmall_comap_toFiberPoint f ybar x)
  let a := (smallEtalePullback (pullback.snd ybar.hom f)).sheafAdjunctionContinuous
    AddCommGrpCat.{u} X.smallEtaleTopology (pullback ybar.hom f).smallEtaleTopology
  let G := abelianPullbackAlong (pullback.snd ybar.hom f) F
  let e := p.sheafFiberComapIsoOfMorphismOfSites (J := X.smallEtaleTopology)
    (smallEtalePullback (pullback.snd ybar.hom f)) AddCommGrpCat.{u}
    (h_small := initiallySmall_comap_toFiberPoint f ybar x)
  have h := unit_conjugateEquiv_symm q.skyscraperSheafAdjunction
    (a.comp p.skyscraperSheafAdjunction) (𝟙 _) F
  change q.skyscraperSheafAdjunction.unit.app F ≫ 𝟙 _ =
    (a.comp p.skyscraperSheafAdjunction).unit.app F ≫
      (p.skyscraperSheafFunctor ⋙
        (smallEtalePullback (pullback.snd ybar.hom f)).sheafPushforwardContinuous
          AddCommGrpCat.{u} X.smallEtaleTopology
          (pullback ybar.hom f).smallEtaleTopology).map (e.inv.app F) at h
  rw [Category.comp_id, Adjunction.comp_unit_app] at h
  have h' := congrArg (fun k => k.hom.app (op U) ≫ Pi.π _ v) h
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc] at h'
  change (q.skyscraperSheafAdjunction.unit.app F).hom.app (op U) ≫ Pi.π _ v =
    (a.unit.app F).hom.app (op U) ≫
      (p.skyscraperSheafAdjunction.unit.app G).hom.app
        (op ((smallEtalePullback (pullback.snd ybar.hom f)).obj U)) ≫
      (p.skyscraperPresheafFunctor.map (e.inv.app F)).app
        (op ((smallEtalePullback (pullback.snd ybar.hom f)).obj U)) ≫ Pi.π _ v at h'
  have hπ : (p.skyscraperPresheafFunctor.map (e.inv.app F)).app
      (op ((smallEtalePullback (pullback.snd ybar.hom f)).obj U)) ≫ Pi.π _ v =
      Pi.π _ v ≫ e.inv.app F :=
    Pi.map_π (fun _ : p.fiber.obj
      ((smallEtalePullback (pullback.snd ybar.hom f)).obj U) ↦ e.inv.app F) v
  erw [hπ] at h'
  have hq : (q.skyscraperSheafAdjunction.unit.app F).hom.app (op U) ≫ Pi.π _ v =
      q.toPresheafFiber U v F.obj :=
    (q.skyscraperPresheafHomEquiv_app_π (𝟙 (q.presheafFiber.obj F.obj)) U v).trans
      (Category.comp_id _)
  have hp : (p.skyscraperSheafAdjunction.unit.app G).hom.app
      (op ((smallEtalePullback (pullback.snd ybar.hom f)).obj U)) ≫ Pi.π _ v =
      p.toPresheafFiber ((smallEtalePullback (pullback.snd ybar.hom f)).obj U) v G.obj :=
    (p.skyscraperPresheafHomEquiv_app_π (𝟙 (p.presheafFiber.obj G.obj)) _ v).trans
      (Category.comp_id _)
  rw [hq] at h'
  have hp' := congrArg (fun k ↦ (a.unit.app F).hom.app (op U) ≫ k ≫ e.inv.app F) hp
  simp only [Category.assoc] at hp'
  have hg := h'.trans hp'
  have hh := congrArg (fun k ↦ k ≫ comapStalkToStalk f ybar x F) hg
  simp only [Category.assoc] at hh
  exact hh.symm.trans (comapStalkToStalk_toPresheafFiber f ybar x F U v)

/-- Germ of a compactly supported global section of `F|_{X_ȳ}` at the lift of
`x̄` to the geometric fibre. -/
def compactSupportToPullbackStalk (x : Fiber f ybar)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    AddCommGrpCat.of
        (globalSectionsCompactSupportSubgroup (geometricFiberOverField f ybar)
          (abelianPullbackAlong (pullback.snd ybar.hom f) F)) ⟶
      (toSmallEtalePoint (Over.toFiberPoint f ybar x)).sheafFiber.obj
        (abelianPullbackAlong (pullback.snd ybar.hom f) F) :=
  AddCommGrpCat.ofHom
    { toFun := fun σ ↦
        (toSmallEtalePoint (Over.toFiberPoint f ybar x)).toPresheafFiber
          (globalEtale (pullback ybar.hom f)) (Over.toFiberLift f ybar x)
          (abelianPullbackAlong (pullback.snd ybar.hom f) F).obj σ.1
      map_zero' := by exact map_zero _
      map_add' := by intro σ τ; exact map_add _ σ.val τ.val }

/-- Fibrewise germ `H^0_c(X_ȳ, F|_{X_ȳ}) ⟶ F_x̄`. -/
def compactSupportGerm (x : Fiber f ybar)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    AddCommGrpCat.of
        (globalSectionsCompactSupportSubgroup (geometricFiberOverField f ybar)
          (abelianPullbackAlong (pullback.snd ybar.hom f) F)) ⟶
      (toSmallEtalePoint x.point).sheafFiber.obj F :=
  compactSupportToPullbackStalk f ybar x F ≫ pullbackStalkToStalk f ybar x F

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction to the geometric fibre has the original section germ at the
paired lift. This is the component computation for the fixed pullback transport. -/
theorem compactSupportGerm_of_section
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (v : (toSmallEtalePoint ybar).fiber.obj V) (σ : compactSupportSections f F V)
    (x : Fiber f ybar) :
    compactSupportGerm f ybar x F
        ⟨etaleAbelianPushforwardSectionToGeometricFiberSections f ybar F V v σ.val,
          hasCompactSupport_etaleAbelianPushforwardSectionToGeometricFiberSections
            f ybar F V v σ⟩ =
      (toSmallEtalePoint x.point).toPresheafFiber ((smallEtalePullback f).obj V)
        (supportBaseLift f ybar v x) F.obj σ.val := by
  let p := toSmallEtalePoint (Over.toFiberPoint f ybar x)
  let G := abelianPullbackAlong (pullback.snd ybar.hom f) F
  suffices hm : etaleAbelianPushforwardSectionToGeometricFiberSections f ybar F V v ≫
      p.toPresheafFiber (globalEtale (pullback ybar.hom f)) (Over.toFiberLift f ybar x)
        G.obj ≫ pullbackStalkToStalk f ybar x F =
      (toSmallEtalePoint x.point).toPresheafFiber ((smallEtalePullback f).obj V)
        (supportBaseLift f ybar v x) F.obj by
    exact ConcreteCategory.congr_hom hm σ.val
  unfold etaleAbelianPushforwardSectionToGeometricFiberSections
  simp only [Category.assoc]
  erw [p.toPresheafFiber_w_assoc]
  erw [pullbackStalkToStalk_unit_germ]
  congr 1
  apply CategoryTheory.Over.OverMorphism.ext
  change (Over.toFiber f ybar x ≫
    pullback.lift
      (pullback.lift (pullback.fst ybar.hom f ≫ v.left)
        (pullback.snd ybar.hom f) _)
      (𝟙 _) _) ≫
      pullback.fst ((smallEtalePullback f).obj V).hom (pullback.snd ybar.hom f) =
    pullback.lift v.left x.lift _
  rw [Category.assoc, pullback.lift_fst]
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst]
    rw [← Category.assoc, Over.toFiber_fst, Category.id_comp]
  · simp only [Category.assoc, pullback.lift_snd, Over.toFiber_snd]

/-- The residue-field map of the geometric-fibre projection is an isomorphism,
since its finite residue-field extensions are over an algebraically closed field. -/
instance isIso_geometricFiber_residueFieldMap [LocallyQuasiFinite f]
    (z : (pullback ybar.hom f : Scheme.{u})) :
    IsIso ((pullback.fst ybar.hom f).residueFieldMap z) := by
  let p := pullback.fst ybar.hom f
  let x := p z
  letI : IsAlgClosed ybar.K := ybar.isAlgClosed
  letI : IsAlgClosed ((Spec (.of ybar.K)).residueField x) :=
    IsAlgClosed.of_ringEquiv ybar.K _
      (x.asIdeal.algEquivResidueFieldOfField.toRingEquiv.trans
        (Spec.residueFieldIso (.of ybar.K) x).commRingCatIsoToRingEquiv.symm)
  have hq : (p.residueFieldMap z).hom.QuasiFinite := by
    apply RingHom.QuasiFinite.of_comp
      (g := ((Spec (.of ybar.K)).residue x).hom)
    rw [← CommRingCat.hom_comp, residue_residueFieldMap]
    exact (RingHom.QuasiFinite.of_finite
      (RingHom.Finite.of_surjective _ ((pullback ybar.hom f).residue_surjective z))).comp
        (p.quasiFiniteAt z)
  letI := (p.residueFieldMap z).hom.toAlgebra
  haveI : Algebra.QuasiFinite ((Spec (.of ybar.K)).residueField x)
      ((pullback ybar.hom f).residueField z) := hq
  haveI : Module.Finite ((Spec (.of ybar.K)).residueField x)
      ((pullback ybar.hom f).residueField z) := .of_quasiFinite
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

/-- The structure morphism of the spectrum of a field induces an isomorphism
from the residue field of any point to the field. -/
instance isIso_specField_algebraMap (x : Spec (.of ybar.K)) :
    IsIso
      (CommRingCat.ofHom
        (algebraMap ybar.K (x.asIdeal.ResidueField : Type u))) := by
  exact x.asIdeal.algEquivResidueFieldOfField.toRingEquiv.toCommRingCatIso.isIso_hom

/-- Identify a residue field of `Spec ybar.K` with `ybar.K`. -/
def specResidueToField (x : Spec (.of ybar.K)) :
    (Spec (.of ybar.K)).residueField x ⟶ .of ybar.K :=
  (Spec.residueFieldIso (.of ybar.K) x).hom ≫
    CategoryTheory.inv
      (CommRingCat.ofHom (algebraMap ybar.K (x.asIdeal.ResidueField : Type u)))

/-- Residue-field map from a point of the geometric fibre to `ybar.K`. -/
def fiberResidueHom (z : (pullback ybar.hom f : Scheme.{u})) :
    (pullback ybar.hom f).residueField z ⟶ .of ybar.K :=
  CategoryTheory.inv ((pullback.fst ybar.hom f).residueFieldMap z) ≫
    specResidueToField ybar (pullback.fst ybar.hom f z)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The residue identification on the spectrum of a field recovers its
identity morphism. -/
theorem specResidueToField_fromSpecResidueField (x : Spec (.of ybar.K)) :
    Spec.map (specResidueToField ybar x) ≫
        (Spec (.of ybar.K)).fromSpecResidueField x = 𝟙 _ := by
  rw [← Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
  rw [← Spec.map_comp, ← Spec.map_comp]
  simp [specResidueToField]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
omit [IsSeparated f] [LocallyOfFiniteType f] in
/-- The residue lift of a fibre point is a section of the field projection. -/
theorem fiberResidueHom_fromSpecResidueField_fst
    (z : (pullback ybar.hom f : Scheme.{u})) :
    Spec.map (fiberResidueHom f ybar z) ≫
        (pullback ybar.hom f).fromSpecResidueField z ≫
        pullback.fst ybar.hom f = 𝟙 _ := by
  rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Spec.map_comp_assoc]
  simp only [fiberResidueHom, IsIso.hom_inv_id_assoc]
  exact specResidueToField_fromSpecResidueField ybar _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The same-field geometric point of `X` over `ȳ` determined by a scheme point
of the geometric fibre. -/
def overOfFiberPoint (z : (pullback ybar.hom f : Scheme.{u})) : Fiber f ybar where
  lift :=
    Spec.map (fiberResidueHom f ybar z) ≫
      (pullback ybar.hom f).fromSpecResidueField z ≫ pullback.snd ybar.hom f
  fac := by
    calc
      _ = (Spec.map (fiberResidueHom f ybar z) ≫
          (pullback ybar.hom f).fromSpecResidueField z ≫
          pullback.fst ybar.hom f) ≫ ybar.hom := by
        simp only [Category.assoc, pullback.condition]
      _ = ybar.hom := by
        rw [fiberResidueHom_fromSpecResidueField_fst, Category.id_comp]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
omit [IsSeparated f] [LocallyOfFiniteType f] in
/-- The associated lift to the fibre is the specified residue-field lift. -/
theorem overOfFiberPoint_toFiber (z : (pullback ybar.hom f : Scheme.{u})) :
    Over.toFiber f ybar (overOfFiberPoint f ybar z) =
      Spec.map (fiberResidueHom f ybar z) ≫
        (pullback ybar.hom f).fromSpecResidueField z := by
  apply pullback.hom_ext
  · rw [show Over.toFiber f ybar (overOfFiberPoint f ybar z) ≫
        pullback.fst ybar.hom f = 𝟙 _ from pullback.lift_fst _ _ _,
      Category.assoc, fiberResidueHom_fromSpecResidueField_fst]
  · rw [show Over.toFiber f ybar (overOfFiberPoint f ybar z) ≫
        pullback.snd ybar.hom f = (overOfFiberPoint f ybar z).lift from
          pullback.lift_snd _ _ _]
    exact (Category.assoc _ _ _).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
omit [IsSeparated f] [LocallyOfFiniteType f] in
/-- The fibre point indexing a residue lift is the original scheme point. -/
theorem overOfFiberPoint_toFiber_apply
    (z : (pullback ybar.hom f : Scheme.{u})) :
    Over.toFiber f ybar (overOfFiberPoint f ybar z) default = z := by
  rw [overOfFiberPoint_toFiber, Scheme.Hom.comp_apply]
  exact Scheme.fromSpecResidueField_apply _ _

omit [IsSeparated f] [LocallyOfFiniteType f] in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Lifts over the field spectrum are determined by their underlying fibre
point, since the projection induces isomorphisms on residue fields. -/
theorem geometricFiberLift_ext
    (l m : Spec (.of ybar.K) ⟶ pullback ybar.hom f)
    (hl : l ≫ pullback.fst ybar.hom f = 𝟙 _)
    (hm : m ≫ pullback.fst ybar.hom f = 𝟙 _)
    (he : l default = m default) : l = m := by
  let T := pullback ybar.hom f
  let S := Spec (.of ybar.K)
  let p : T ⟶ S := pullback.fst ybar.hom f
  have he' : l (IsLocalRing.closedPoint ybar.K) = m (IsLocalRing.closedPoint ybar.K) := by
    simpa only [Subsingleton.elim (IsLocalRing.closedPoint ybar.K)
      (default : Spec (.of ybar.K))] using he
  obtain ⟨e, h⟩ := Scheme.SpecToEquivOfField_eq_iff.mp
    (congrArg (S.SpecToEquivOfField ybar.K) (hl.trans hm.symm))
  have hcomp : p.residueFieldMap (l (IsLocalRing.closedPoint ybar.K)) ≫
      T.descResidueField (Scheme.stalkClosedPointTo l) =
      (S.residueFieldCongr (congrArg p he')).hom ≫
        p.residueFieldMap (m (IsLocalRing.closedPoint ybar.K)) ≫
          T.descResidueField (Scheme.stalkClosedPointTo m) := by
    simpa only [Scheme.SpecToEquivOfField, Equiv.coe_fn_mk,
      Scheme.descResidueField_stalkClosedPointTo_comp] using h
  rw [← p.residueFieldMap_congr'_assoc he'] at hcomp
  apply (T.SpecToEquivOfField ybar.K).injective
  rw [Scheme.SpecToEquivOfField_eq_iff]
  exact ⟨he', (cancel_epi (p.residueFieldMap (l (IsLocalRing.closedPoint ybar.K)))).mp hcomp⟩

omit [IsSeparated f] [LocallyOfFiniteType f] in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The residue lift of the underlying point of a same-field lift recovers
that lift, including its field embedding. -/
theorem overOfFiberPoint_toFiberPoint (x : Fiber f ybar) :
    overOfFiberPoint f ybar (Over.toFiber f ybar x default) = x := by
  have hlift : Over.toFiber f ybar
      (overOfFiberPoint f ybar (Over.toFiber f ybar x default)) = Over.toFiber f ybar x :=
    geometricFiberLift_ext f ybar _ _ (pullback.lift_fst _ _ _)
      (pullback.lift_fst _ _ _) (overOfFiberPoint_toFiber_apply f ybar _)
  have hx : (overOfFiberPoint f ybar (Over.toFiber f ybar x default)).lift = x.lift := by
    have h := congrArg (fun k ↦ k ≫ pullback.snd ybar.hom f) hlift
    simpa only [Over.toFiber, pullback.lift_snd] using h
  have hExt (a b : Fiber f ybar) (h : a.lift = b.lift) : a = b := by
    cases a
    cases b
    cases h
    rfl
  exact hExt _ _ hx

/-- The canonical indexing equivalence between points of the geometric fibre
and same-field geometric lifts. Both directions are given by residue lifts
and pullback projections. -/
def geometricFiberPointEquiv :
    (pullback ybar.hom f : Scheme.{u}) ≃ Fiber f ybar where
  toFun := overOfFiberPoint f ybar
  invFun := fun x ↦ Over.toFiber f ybar x default
  left_inv := overOfFiberPoint_toFiber_apply f ybar
  right_inv := overOfFiberPoint_toFiberPoint f ybar

/-- The geometric fibre is locally quasi-finite over `Spec ybar.K`. -/
instance locallyQuasiFinite_geometricFiberOverField_hom [LocallyQuasiFinite f] :
    LocallyQuasiFinite (geometricFiberOverField f ybar).hom :=
  MorphismProperty.pullback_fst ybar.hom f inferInstance

/-- Reduced support of a compactly supported fibre section, as a closed
subscheme of `X_ȳ`. -/
def fiberCompactSupportSectionStructure
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup (geometricFiberOverField f ybar)
      (abelianPullbackAlong (pullback.snd ybar.hom f) F)) :
    Scheme.ClosedSubschemeStructure
      (abelianSheafSectionSupport
        (abelianPullbackAlong (pullback.snd ybar.hom f) F)
        (globalEtale (pullback ybar.hom f)) σ.1) :=
  Scheme.ClosedSubschemeStructure.reduced _

/-- The reduced support of a compactly supported fibre section is locally
quasi-finite over `Spec ybar.K`. -/
theorem locallyQuasiFinite_fiberCompactSupportSectionStructure
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup (geometricFiberOverField f ybar)
      (abelianPullbackAlong (pullback.snd ybar.hom f) F)) :
    LocallyQuasiFinite
      ((fiberCompactSupportSectionStructure f ybar F σ).ι ≫
        (geometricFiberOverField f ybar).hom) := by
  change LocallyQuasiFinite
    ((Scheme.IdealSheafData.vanishingIdeal
        (abelianSheafSectionSupport
          (abelianPullbackAlong (pullback.snd ybar.hom f) F)
          (globalEtale (pullback ybar.hom f)) σ.1)).subschemeι ≫
      pullback.fst ybar.hom f)
  exact MorphismProperty.comp_mem (@LocallyQuasiFinite) _ _ inferInstance
    (MorphismProperty.pullback_fst ybar.hom f inferInstance)

/-- The reduced support of a compactly supported fibre section is quasicompact
over `Spec ybar.K`. -/
theorem quasiCompact_fiberCompactSupportSectionStructure
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup (geometricFiberOverField f ybar)
      (abelianPullbackAlong (pullback.snd ybar.hom f) F)) :
    QuasiCompact
      ((fiberCompactSupportSectionStructure f ybar F σ).ι ≫
        (geometricFiberOverField f ybar).hom) := by
  haveI : IsProper
      ((fiberCompactSupportSectionStructure f ybar F σ).ι ≫
        (geometricFiberOverField f ybar).hom) := σ.property
  infer_instance

/-- The geometric fibre `ȳ ×_Y X` is discrete, as `f` is locally quasi-finite. -/
instance discreteTopology_geometricFiber [LocallyQuasiFinite f] :
    DiscreteTopology (pullback ybar.hom f : Scheme.{u}) := by
  letI : LocallyQuasiFinite (pullback.fst ybar.hom f) :=
    MorphismProperty.pullback_fst ybar.hom f inferInstance
  letI : IsLocallyArtinian (pullback ybar.hom f) :=
    IsLocallyArtinian.of_locallyQuasiFinite (pullback.fst ybar.hom f)
  infer_instance

/-- Finite set of points of the reduced support of a compactly supported fibre
section, lying over the unique point of `Spec ybar.K`. -/
def compactSupportSupportFinset
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup (geometricFiberOverField f ybar)
      (abelianPullbackAlong (pullback.snd ybar.hom f) F)) :
    Finset (fiberCompactSupportSectionStructure f ybar F σ).subscheme :=
  (@Scheme.Hom.finite_preimage_singleton _ _
      ((fiberCompactSupportSectionStructure f ybar F σ).ι ≫
        (geometricFiberOverField f ybar).hom)
      (locallyQuasiFinite_fiberCompactSupportSectionStructure f ybar F σ)
      (quasiCompact_fiberCompactSupportSectionStructure f ybar F σ) default).toFinset

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The support finset contains every point of the reduced support: the
base is the spectrum of a field, with a single underlying point. -/
theorem mem_compactSupportSupportFinset
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup (geometricFiberOverField f ybar)
      (abelianPullbackAlong (pullback.snd ybar.hom f) F))
    (z : (fiberCompactSupportSectionStructure f ybar F σ).subscheme) :
    z ∈ compactSupportSupportFinset f ybar F σ := by
  simp only [compactSupportSupportFinset, Set.Finite.mem_toFinset,
    Set.mem_preimage, Set.mem_singleton_iff]
  exact Subsingleton.elim _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The finite support viewed in the geometric fibre, independently of its
chosen reduced closed-subscheme representation. -/
def compactSupportPointFinset
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup (geometricFiberOverField f ybar)
      (abelianPullbackAlong (pullback.snd ybar.hom f) F)) :
    Finset (pullback ybar.hom f : Scheme.{u}) := by
  classical
  exact (compactSupportSupportFinset f ybar F σ).image
    (fiberCompactSupportSectionStructure f ybar F σ).ι

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Membership in the ambient support finset is actual section-support
membership. -/
theorem mem_compactSupportPointFinset
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup (geometricFiberOverField f ybar)
      (abelianPullbackAlong (pullback.snd ybar.hom f) F))
    (z : (pullback ybar.hom f : Scheme.{u})) :
    z ∈ compactSupportPointFinset f ybar F σ ↔
      z ∈ abelianSheafSectionSupport
        (abelianPullbackAlong (pullback.snd ybar.hom f) F)
        (globalEtale (pullback ybar.hom f)) σ.val := by
  classical
  have hr : Set.range (fiberCompactSupportSectionStructure f ybar F σ).ι =
      abelianSheafSectionSupport
        (abelianPullbackAlong (pullback.snd ybar.hom f) F)
        (globalEtale (pullback ybar.hom f)) σ.val :=
    Scheme.IdealSheafData.range_vanishingIdeal_subschemeι _
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    exact hr.le ⟨w, rfl⟩
  · intro hz
    obtain ⟨w, rfl⟩ := hr.ge hz
    exact Finset.mem_image.mpr ⟨w, mem_compactSupportSupportFinset f ybar F σ w, rfl⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A compact-support germ at a point outside the section support vanishes. -/
theorem compactSupportGerm_eq_zero_of_not_mem
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup (geometricFiberOverField f ybar)
      (abelianPullbackAlong (pullback.snd ybar.hom f) F))
    (z : (pullback ybar.hom f : Scheme.{u}))
    (hz : z ∉ compactSupportPointFinset f ybar F σ) :
    compactSupportGerm f ybar (overOfFiberPoint f ybar z) F σ = 0 := by
  have hn := (not_congr (mem_compactSupportPointFinset f ybar F σ z)).mp hz
  have hv : z ∈ largestVanishingOpen
      (abelianPullbackAlong (pullback.snd ybar.hom f) F)
      (globalEtale (pullback ybar.hom f)) σ.val := not_not.mp hn
  have hg := (FiniteSupport.pointGerm_eq_zero_iff_mem_largestVanishingOpen
    (Over.toFiberPoint f ybar (overOfFiberPoint f ybar z))
    (abelianPullbackAlong (pullback.snd ybar.hom f) F)
    (globalEtale (pullback ybar.hom f))
    (Over.toFiberLift f ybar (overOfFiberPoint f ybar z)) σ.val).mpr
    (by
      change Over.toFiber f ybar (overOfFiberPoint f ybar z) default ∈ _
      rw [overOfFiberPoint_toFiber_apply]
      exact hv)
  change pullbackStalkToStalk f ybar (overOfFiberPoint f ybar z) F
    (compactSupportToPullbackStalk f ybar (overOfFiberPoint f ybar z) F σ) = 0
  change compactSupportToPullbackStalk f ybar (overOfFiberPoint f ybar z) F σ = 0 at hg
  rw [hg]
  exact map_zero _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Compactly supported fibre sections are determined by their actual germs.
Only the residue lift of each underlying fibre point is needed. -/
theorem compactSupportGerm_ext
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (σ τ : globalSectionsCompactSupportSubgroup (geometricFiberOverField f ybar)
      (abelianPullbackAlong (pullback.snd ybar.hom f) F))
    (h : ∀ z : (pullback ybar.hom f : Scheme.{u}),
      compactSupportGerm f ybar (overOfFiberPoint f ybar z) F σ =
        compactSupportGerm f ybar (overOfFiberPoint f ybar z) F τ) : σ = τ := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  let G := abelianPullbackAlong (pullback.snd ybar.hom f) F
  let U := globalEtale (pullback ybar.hom f)
  have hall (z : (pullback ybar.hom f : Scheme.{u})) :
      z ∈ largestVanishingOpen G U (σ.val - τ.val) := by
    let x := overOfFiberPoint f ybar z
    have hσ := (ConcreteCategory.bijective_of_isIso
      (pullbackStalkToStalk f ybar x F)).injective (h z)
    have hz : (toSmallEtalePoint (Over.toFiberPoint f ybar x)).toPresheafFiber
        U (Over.toFiberLift f ybar x) G.obj (σ.val - τ.val) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hσ
    have hv := (FiniteSupport.pointGerm_eq_zero_iff_mem_largestVanishingOpen
      (Over.toFiberPoint f ybar x) G U (Over.toFiberLift f ybar x)
      (σ.val - τ.val)).mp hz
    change Over.toFiber f ybar x default ∈ largestVanishingOpen G U (σ.val - τ.val) at hv
    dsimp only [x] at hv
    rw [overOfFiberPoint_toFiber_apply] at hv
    exact hv
  have hz : G.obj.map (𝟙 U).op (σ.val - τ.val) = 0 :=
    (restrict_eq_zero_iff_image_subset G U (σ.val - τ.val)
      (largestVanishingOpen G U (σ.val - τ.val))
      (largestVanishingOpen_spec G U (σ.val - τ.val))
      (le_largestVanishingOpen G U (σ.val - τ.val)) (𝟙 U)).mpr
        (fun z _ ↦ hall z)
  rw [op_id, G.obj.map_id] at hz
  exact hz

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The underlying germ sum, before packaging its additive laws. -/
def compactSupportGermSum
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup (geometricFiberOverField f ybar)
      (abelianPullbackAlong (pullback.snd ybar.hom f) F)) :
    (abelianStalkCoproduct f ybar).obj F :=
  ∑ z ∈ (compactSupportSupportFinset f ybar F σ).attach,
    Sigma.ι (fun x : Fiber f ybar ↦
      (toSmallEtalePoint x.point).sheafFiber.obj F)
      (overOfFiberPoint f ybar
        ((fiberCompactSupportSectionStructure f ybar F σ).ι z.val))
      (compactSupportGerm f ybar
        (overOfFiberPoint f ybar
          ((fiberCompactSupportSectionStructure f ybar F σ).ι z.val)) F σ)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Reindex the reduced-support sum by its image in the geometric fibre. -/
theorem compactSupportGermSum_eq_sum
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup (geometricFiberOverField f ybar)
      (abelianPullbackAlong (pullback.snd ybar.hom f) F)) :
    compactSupportGermSum f ybar F σ =
      ∑ z ∈ compactSupportPointFinset f ybar F σ,
        Sigma.ι (fun x : Fiber f ybar ↦
          (toSmallEtalePoint x.point).sheafFiber.obj F)
          (overOfFiberPoint f ybar z)
          (compactSupportGerm f ybar (overOfFiberPoint f ybar z) F σ) := by
  classical
  dsimp only [compactSupportGermSum]
  rw [compactSupportPointFinset, Finset.sum_image]
  · convert Finset.sum_attach (compactSupportSupportFinset f ybar F σ)
      (fun z : (fiberCompactSupportSectionStructure f ybar F σ).subscheme ↦
        Sigma.ι (fun x : Fiber f ybar ↦
          (toSmallEtalePoint x.point).sheafFiber.obj F)
          (overOfFiberPoint f ybar ((fiberCompactSupportSectionStructure f ybar F σ).ι z))
          (compactSupportGerm f ybar
            (overOfFiberPoint f ybar ((fiberCompactSupportSectionStructure f ybar F σ).ι z)) F σ)) using 1 <;> rfl
  · intro a ha b hb hab
    exact (fiberCompactSupportSectionStructure f ybar F σ).ι.isClosedEmbedding.injective hab

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The germ sum can be evaluated on any finite set containing the support.
Extra terms vanish because they are germs off the actual section support. -/
theorem compactSupportGermSum_eq_sum_of_subset
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup (geometricFiberOverField f ybar)
      (abelianPullbackAlong (pullback.snd ybar.hom f) F))
    (T : Finset (pullback ybar.hom f : Scheme.{u}))
    (hT : compactSupportPointFinset f ybar F σ ⊆ T) :
    compactSupportGermSum f ybar F σ =
      ∑ z ∈ T, Sigma.ι (fun x : Fiber f ybar ↦
        (toSmallEtalePoint x.point).sheafFiber.obj F)
        (overOfFiberPoint f ybar z)
        (compactSupportGerm f ybar (overOfFiberPoint f ybar z) F σ) := by
  rw [compactSupportGermSum_eq_sum]
  exact Finset.sum_subset hT (by
    intro z hz hn
    rw [compactSupportGerm_eq_zero_of_not_mem f ybar F σ z hn]
    exact map_zero _)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Additivity of the germ sum is computed on a common finite support. -/
theorem compactSupportGermSum_add
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (σ τ : globalSectionsCompactSupportSubgroup (geometricFiberOverField f ybar)
      (abelianPullbackAlong (pullback.snd ybar.hom f) F)) :
    compactSupportGermSum f ybar F (σ + τ) =
      compactSupportGermSum f ybar F σ + compactSupportGermSum f ybar F τ := by
  classical
  let T := compactSupportPointFinset f ybar F σ ∪ compactSupportPointFinset f ybar F τ
  have hsum : compactSupportPointFinset f ybar F (σ + τ) ⊆ T := by
    intro z hz
    have hs := abelianSheafSectionSupport_add_subset
      (abelianPullbackAlong (pullback.snd ybar.hom f) F)
      (globalEtale (pullback ybar.hom f)) σ.val τ.val
      ((mem_compactSupportPointFinset f ybar F (σ + τ) z).mp hz)
    rcases hs with hs | hs
    · exact Finset.mem_union_left _ ((mem_compactSupportPointFinset f ybar F σ z).mpr hs)
    · exact Finset.mem_union_right _ ((mem_compactSupportPointFinset f ybar F τ z).mpr hs)
  rw [compactSupportGermSum_eq_sum_of_subset f ybar F (σ + τ) T hsum,
    compactSupportGermSum_eq_sum_of_subset f ybar F σ T Finset.subset_union_left,
    compactSupportGermSum_eq_sum_of_subset f ybar F τ T Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  rw [map_add, map_add]

/-- The map sending a compactly supported fibre section to the finite sum of its
germs at geometric points of `X` over `ȳ`. -/
def compactSupportToCoproduct
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    AddCommGrpCat.of
        (globalSectionsCompactSupportSubgroup (geometricFiberOverField f ybar)
          (abelianPullbackAlong (pullback.snd ybar.hom f) F)) ⟶
      (abelianStalkCoproduct f ybar).obj F :=
  AddCommGrpCat.ofHom
    { toFun := compactSupportGermSum f ybar F
      map_zero' := by
        apply Finset.sum_eq_zero
        intro z hz
        exact map_zero (((Sigma.ι (fun x : Fiber f ybar ↦
          (toSmallEtalePoint x.point).sheafFiber.obj F)
          (overOfFiberPoint f ybar
            ((fiberCompactSupportSectionStructure f ybar F 0).ι z.1))).hom).comp
          (compactSupportGerm f ybar
            (overOfFiberPoint f ybar
              ((fiberCompactSupportSectionStructure f ybar F 0).ι z.1)) F).hom)
      map_add' := compactSupportGermSum_add f ybar F }

/-- The forward comparison on a compactly supported section is the finite
sum of its germs, indexed by the reduced support. -/
theorem compactSupportToCoproduct_apply
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup (geometricFiberOverField f ybar)
      (abelianPullbackAlong (pullback.snd ybar.hom f) F)) :
    compactSupportToCoproduct f ybar F σ =
      ∑ z ∈ (compactSupportSupportFinset f ybar F σ).attach,
        Sigma.ι (fun x : Fiber f ybar ↦
          (toSmallEtalePoint x.point).sheafFiber.obj F)
          (overOfFiberPoint f ybar
            ((fiberCompactSupportSectionStructure f ybar F σ).ι z.1))
          (compactSupportGerm f ybar
            (overOfFiberPoint f ybar
              ((fiberCompactSupportSectionStructure f ybar F σ).ι z.1)) F σ) := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Extract one coproduct component, using zero on all other summands. -/
def compactSupportCoproductProjection
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (x : Fiber f ybar) :
    (abelianStalkCoproduct f ybar).obj F ⟶
      (toSmallEtalePoint x.point).sheafFiber.obj F := by
  classical
  exact Sigma.desc fun w ↦ if h : w = x then
    eqToHom (congrArg (fun t : Fiber f ybar ↦
      (toSmallEtalePoint t.point).sheafFiber.obj F) h) else 0

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The projection is the identity on its named summand. -/
theorem compactSupportCoproductProjection_ι_self
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (x : Fiber f ybar) :
    Sigma.ι (fun w : Fiber f ybar ↦
        (toSmallEtalePoint w.point).sheafFiber.obj F) x ≫
      compactSupportCoproductProjection f ybar F x = 𝟙 _ := by
  classical
  simp [compactSupportCoproductProjection]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Other summands contribute zero to the named projection. -/
theorem compactSupportCoproductProjection_ι_of_ne
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (x w : Fiber f ybar)
    (hw : w ≠ x) :
    Sigma.ι (fun w : Fiber f ybar ↦
        (toSmallEtalePoint w.point).sheafFiber.obj F) w ≫
      compactSupportCoproductProjection f ybar F x = 0 := by
  classical
  simp [compactSupportCoproductProjection, hw]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Distinct fibre points have distinct specified same-field residue lifts. -/
theorem overOfFiberPoint_injective : Function.Injective (overOfFiberPoint f ybar) := by
  intro z w h
  have hp := congrArg (fun x ↦ Over.toFiber f ybar x default) h
  simpa only [overOfFiberPoint_toFiber_apply] using hp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Projecting the finite germ sum recovers the actual germ at that fibre
point, including points outside the support. -/
theorem compactSupportToCoproduct_projection
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup (geometricFiberOverField f ybar)
      (abelianPullbackAlong (pullback.snd ybar.hom f) F))
    (z : (pullback ybar.hom f : Scheme.{u})) :
    compactSupportCoproductProjection f ybar F (overOfFiberPoint f ybar z)
        (compactSupportToCoproduct f ybar F σ) =
      compactSupportGerm f ybar (overOfFiberPoint f ybar z) F σ := by
  classical
  change compactSupportCoproductProjection f ybar F (overOfFiberPoint f ybar z)
    (compactSupportGermSum f ybar F σ) = _
  rw [compactSupportGermSum_eq_sum, map_sum]
  have hterm (w : (pullback ybar.hom f : Scheme.{u})) :
      compactSupportCoproductProjection f ybar F (overOfFiberPoint f ybar z)
          (Sigma.ι (fun x : Fiber f ybar ↦
            (toSmallEtalePoint x.point).sheafFiber.obj F)
            (overOfFiberPoint f ybar w)
            (compactSupportGerm f ybar (overOfFiberPoint f ybar w) F σ)) =
        if w = z then compactSupportGerm f ybar (overOfFiberPoint f ybar z) F σ else 0 := by
    by_cases hw : w = z
    · subst w
      rw [if_pos rfl]
      convert ConcreteCategory.congr_hom
          (compactSupportCoproductProjection_ι_self f ybar F (overOfFiberPoint f ybar z))
          (compactSupportGerm f ybar (overOfFiberPoint f ybar z) F σ) using 1 <;> rfl
    · rw [if_neg hw]
      convert ConcreteCategory.congr_hom
          (compactSupportCoproductProjection_ι_of_ne f ybar F
            (overOfFiberPoint f ybar z) (overOfFiberPoint f ybar w)
            (fun he ↦ hw (overOfFiberPoint_injective f ybar he)))
          (compactSupportGerm f ybar (overOfFiberPoint f ybar w) F σ) using 1 <;> rfl
  simp_rw [hterm]
  by_cases hz : z ∈ compactSupportPointFinset f ybar F σ
  · simp [hz]
  · simp [hz, compactSupportGerm_eq_zero_of_not_mem f ybar F σ z hz]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency false in
/-- Morphism form of the component formula for the compact-support comparison. -/
theorem compactSupportToCoproduct_comp_projection
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (z : (pullback ybar.hom f : Scheme.{u})) :
    compactSupportToCoproduct f ybar F ≫
        compactSupportCoproductProjection f ybar F (overOfFiberPoint f ybar z) =
      compactSupportGerm f ybar (overOfFiberPoint f ybar z) F := by
  apply AddCommGrpCat.ext
  intro σ
  exact compactSupportToCoproduct_projection f ybar F σ z

/-- Restrict the zero extension of a supported section to the geometric
fibre. The intervening stalk germ uses the given pointed base neighbourhood. -/
def sectionsToCompactFiber
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : FiniteSupport.Admissible f V) :
    FiniteSupport.sections f F A ⟶
      AddCommGrpCat.of
        (globalSectionsCompactSupportSubgroup (geometricFiberOverField f ybar)
          (abelianPullbackAlong (pullback.snd ybar.hom f) F)) :=
  sectionsToCompactSupport f F A ≫
    (toSmallEtalePoint ybar).toPresheafFiber V v ((etaleLowerShriek f).obj F).obj ≫
    etaleLowerShriekStalkToCompactSupport f ybar F

set_option backward.isDefEq.respectTransparency false in
/-- The fibre restriction is the actual pullback of the zero-extended section. -/
theorem sectionsToCompactFiber_apply
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : FiniteSupport.Admissible f V)
    (σ : FiniteSupport.sections f F A) :
    sectionsToCompactFiber f ybar F v A σ =
      ⟨etaleAbelianPushforwardSectionToGeometricFiberSections f ybar F V v
          (sectionsToCompactSupport f F A σ).val,
        hasCompactSupport_etaleAbelianPushforwardSectionToGeometricFiberSections
          f ybar F V v (sectionsToCompactSupport f F A σ)⟩ := by
  apply Subtype.ext
  exact etaleLowerShriekStalkToCompactSupport_apply f ybar F V v
    (sectionsToCompactSupport f F A σ)

set_option backward.isDefEq.respectTransparency false in
/-- On the finite support fibre, zero extension preserves the specified
ambient section germ. -/
theorem sectionsToCompactFiber_germ
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : FiniteSupport.Admissible f V)
    (σ : FiniteSupport.sections f F A)
    (x : {x // x ∈ supportGermPoints f ybar v A}) :
    compactSupportGerm f ybar x.val F (sectionsToCompactFiber f ybar F v A σ) =
      (toSmallEtalePoint x.val.point).toPresheafFiber
        (supportGermEtale f A) (supportGermLift f ybar v A x) F.obj σ.val := by
  rw [sectionsToCompactFiber_apply, compactSupportGerm_of_section]
  let j : supportGermEtale f A ⟶ (smallEtalePullback f).obj V :=
    MorphismProperty.Over.homMk A.ambient.ι rfl
  have hw := (toSmallEtalePoint x.val.point).toPresheafFiber_w_apply j
    (supportGermLift f ybar v A x) F.obj (sectionsToCompactSupport f F A σ).val
  rw [supportGermLift_map_inclusion] at hw
  have hr : F.obj.map j.op (sectionsToCompactSupport f F A σ).val = σ.val :=
    sectionsToCompactSupport_restrict f F A σ
  exact hw.symm.trans (congrArg
    ((toSmallEtalePoint x.val.point).toPresheafFiber
      (supportGermEtale f A) (supportGermLift f ybar v A x) F.obj) hr)

set_option backward.isDefEq.respectTransparency false in
/-- Outside the finite support fibre, the zero-extended section has zero germ. -/
theorem sectionsToCompactFiber_germ_eq_zero
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : FiniteSupport.Admissible f V)
    (σ : FiniteSupport.sections f F A) (x : Fiber f ybar)
    (hx : x ∉ supportGermPoints f ybar v A) :
    compactSupportGerm f ybar x F (sectionsToCompactFiber f ybar F v A σ) = 0 := by
  rw [sectionsToCompactFiber_apply, compactSupportGerm_of_section]
  apply (FiniteSupport.pointGerm_eq_zero_iff_mem_largestVanishingOpen x.point F
    ((smallEtalePullback f).obj V) (supportBaseLift f ybar v x)
    (sectionsToCompactSupport f F A σ).val).mpr
  apply not_not.mp
  intro h
  exact hx ((mem_supportGermPoints_iff f ybar v A x).mpr
    (sectionsToCompactSupport_support_subset f F A σ h))

set_option backward.isDefEq.respectTransparency false in
/-- Vanishing of a component germ detects absence from the actual support. -/
theorem compactSupportGerm_eq_zero_iff_not_mem
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (σ : globalSectionsCompactSupportSubgroup (geometricFiberOverField f ybar)
      (abelianPullbackAlong (pullback.snd ybar.hom f) F))
    (z : (pullback ybar.hom f : Scheme.{u})) :
    compactSupportGerm f ybar (overOfFiberPoint f ybar z) F σ = 0 ↔
      z ∉ compactSupportPointFinset f ybar F σ := by
  constructor
  · intro h
    have hg : compactSupportToPullbackStalk f ybar (overOfFiberPoint f ybar z) F σ = 0 :=
      (ConcreteCategory.bijective_of_isIso
        (pullbackStalkToStalk f ybar (overOfFiberPoint f ybar z) F)).injective
        (h.trans (map_zero _).symm)
    have hv := (FiniteSupport.pointGerm_eq_zero_iff_mem_largestVanishingOpen
      (Over.toFiberPoint f ybar (overOfFiberPoint f ybar z))
      (abelianPullbackAlong (pullback.snd ybar.hom f) F)
      (globalEtale (pullback ybar.hom f))
      (Over.toFiberLift f ybar (overOfFiberPoint f ybar z)) σ.val).mp hg
    change Over.toFiber f ybar (overOfFiberPoint f ybar z) default ∈ _ at hv
    rw [overOfFiberPoint_toFiber_apply] at hv
    intro hz
    exact ((mem_compactSupportPointFinset f ybar F σ z).mp hz) hv
  · exact compactSupportGerm_eq_zero_of_not_mem f ybar F σ z

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The compact-support germ sum of a zero extension is exactly the finite
support germ sum, including vanishing off the prescribed support fibre. -/
theorem compactSupportToCoproduct_sectionsToCompactFiber
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (A : FiniteSupport.Admissible f V)
    (σ : FiniteSupport.sections f F A) :
    compactSupportToCoproduct f ybar F (sectionsToCompactFiber f ybar F v A σ) =
      supportToCoproduct f ybar F v A σ := by
  classical
  let S := supportGermPoints f ybar v A
  let κ := sectionsToCompactFiber f ybar F v A σ
  let T := S.image (fun x ↦ Over.toFiber f ybar x default)
  have hT : compactSupportPointFinset f ybar F κ ⊆ T := by
    intro z hz
    have hx : overOfFiberPoint f ybar z ∈ S := by
      by_contra hn
      have hg := sectionsToCompactFiber_germ_eq_zero f ybar F v A σ
        (overOfFiberPoint f ybar z) hn
      exact ((compactSupportGerm_eq_zero_iff_not_mem f ybar F κ z).mp hg) hz
    exact Finset.mem_image.mpr ⟨overOfFiberPoint f ybar z, hx,
      overOfFiberPoint_toFiber_apply f ybar z⟩
  change compactSupportGermSum f ybar F κ = _
  rw [compactSupportGermSum_eq_sum_of_subset f ybar F κ T hT]
  rw [Finset.sum_image]
  · calc
      _ = ∑ x ∈ S, Sigma.ι (fun x : Fiber f ybar ↦
            (toSmallEtalePoint x.point).sheafFiber.obj F) x
            (compactSupportGerm f ybar x F κ) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [overOfFiberPoint_toFiberPoint]
      _ = ∑ x ∈ S.attach, Sigma.ι (fun x : Fiber f ybar ↦
            (toSmallEtalePoint x.point).sheafFiber.obj F) x.val
            (compactSupportGerm f ybar x.val F κ) :=
        (Finset.sum_attach S (fun x : Fiber f ybar ↦
          Sigma.ι (fun x : Fiber f ybar ↦
            (toSmallEtalePoint x.point).sheafFiber.obj F) x
            (compactSupportGerm f ybar x F κ))).symm
      _ = supportToCoproduct f ybar F v A σ := by
        refine (Finset.sum_congr rfl ?_).trans
          (supportToCoproduct_sum_germs f ybar F v A σ).symm
        intro x hx
        exact congrArg (Sigma.ι (fun x : Fiber f ybar ↦
          (toSmallEtalePoint x.point).sheafFiber.obj F) x.val)
          (sectionsToCompactFiber_germ f ybar F v A σ x)
  · intro a ha b hb h
    exact (geometricFiberPointEquiv f ybar).symm.injective h

/-- The germ sum is injective: a compactly supported section is determined
by the components just computed. -/
theorem compactSupportToCoproduct_injective
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    Function.Injective (compactSupportToCoproduct f ybar F) := by
  intro σ τ h
  apply compactSupportGerm_ext f ybar F σ τ
  intro z
  have hp := congrArg
    (compactSupportCoproductProjection f ybar F (overOfFiberPoint f ybar z)) h
  rw [compactSupportToCoproduct_projection, compactSupportToCoproduct_projection] at hp
  exact hp

/-- Transport a finite-support presheaf stalk to compactly supported fibre
sections by its canonical zero-extension comparison. -/
def finiteSupportStalkToCompactSupport
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (toSmallEtalePoint ybar).presheafFiber.obj ((lowerShriekPresheaf f).obj F) ⟶
      AddCommGrpCat.of
        (globalSectionsCompactSupportSubgroup (geometricFiberOverField f ybar)
          (abelianPullbackAlong (pullback.snd ybar.hom f) F)) :=
  (toSmallEtalePoint ybar).presheafFiber.map ((lowerShriekPresheafComparison f).app F) ≫
    etaleLowerShriekStalkToCompactSupport f ybar F

set_option backward.isDefEq.respectTransparency false in
/-- The compact-support and finite-support comparisons agree on every
supported neighbourhood germ. -/
theorem finiteSupportStalkToCompactSupport_comp_comparison
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    finiteSupportStalkToCompactSupport f ybar F ≫ compactSupportToCoproduct f ybar F =
      (lowerShriekPresheafStalkComparison f ybar).app F := by
  apply FiniteSupport.presheafFiber_hom_ext_supported f ybar F
  intro V v A
  apply ConcreteCategory.hom_ext
  intro σ
  have hg := ConcreteCategory.congr_hom
    ((toSmallEtalePoint ybar).toPresheafFiber_presheafFiberDesc
      (fun V v ↦ lowerShriekPresheafToCoproduct f ybar F v)
      (fun _ _ g v ↦ lowerShriekPresheafToCoproduct_naturality f ybar F g v) V v)
    (colimit.ι (FiniteSupport.diagram f F V) A σ)
  change (lowerShriekPresheafStalkComparison f ybar).app F
    ((toSmallEtalePoint ybar).toPresheafFiber V v ((lowerShriekPresheaf f).obj F)
      (colimit.ι (FiniteSupport.diagram f F V) A σ)) =
    lowerShriekPresheafToCoproduct f ybar F v
      (colimit.ι (FiniteSupport.diagram f F V) A σ) at hg
  have hc := ConcreteCategory.congr_hom
    (lowerShriekPresheafToCoproduct_coprojection f ybar F v A) σ
  change lowerShriekPresheafToCoproduct f ybar F v
    (colimit.ι (FiniteSupport.diagram f F V) A σ) = supportToCoproduct f ybar F v A σ at hc
  have hg' := hg.trans hc
  change compactSupportToCoproduct f ybar F
    (etaleLowerShriekStalkToCompactSupport f ybar F
      ((toSmallEtalePoint ybar).presheafFiber.map ((lowerShriekPresheafComparison f).app F)
        ((toSmallEtalePoint ybar).toPresheafFiber V v ((lowerShriekPresheaf f).obj F)
          (colimit.ι (FiniteSupport.diagram f F V) A σ)))) = _
  rw [toPresheafFiber_naturality_apply]
  rw [lowerShriekPresheafComparison_app]
  erw [lowerShriekPresheafComparisonApp_apply]
  exact (compactSupportToCoproduct_sectionsToCompactFiber f ybar F v A σ).trans hg'.symm

set_option backward.isDefEq.respectTransparency false in
/-- The representative germ formula agrees with
`lowerShriekPresheafStalkComparison_germ` for the identical finite-support term. -/
theorem compactSupportToCoproduct_finiteSupport_germ
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {V : Y.Etale}
    (v : (toSmallEtalePoint ybar).fiber.obj V) (t : FiniteSupportTerm f F V) :
    compactSupportToCoproduct f ybar F
        (finiteSupportStalkToCompactSupport f ybar F
          ((toSmallEtalePoint ybar).toPresheafFiber V v ((lowerShriekPresheaf f).obj F)
            (FiniteSupport.ofTerm f F V t))) =
      supportToCoproduct f ybar F v (FiniteSupport.Admissible.ofTerm f t)
        ⟨t.sec, t.mem_sectionsSupportedIn⟩ := by
  exact (ConcreteCategory.congr_hom
    (finiteSupportStalkToCompactSupport_comp_comparison f ybar F) _).trans
      (lowerShriekPresheafStalkComparison_germ f ybar F v t)

set_option backward.isDefEq.respectTransparency false in
/-- Surjectivity follows from the explicit finite-support stalk inverse: its
single-support representatives extend by zero, and their finite sums have
exactly the prescribed component germs. -/
theorem compactSupportToCoproduct_surjective
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    Function.Surjective (compactSupportToCoproduct f ybar F) := by
  intro a
  refine ⟨finiteSupportStalkToCompactSupport f ybar F
    ((lowerShriekPresheafStalkIso f ybar).inv.app F a), ?_⟩
  have h := ConcreteCategory.congr_hom
    (finiteSupportStalkToCompactSupport_comp_comparison f ybar F)
    ((lowerShriekPresheafStalkIso f ybar).inv.app F a)
  exact h.trans (ConcreteCategory.congr_hom
    ((lowerShriekPresheafStalkIso f ybar).app F).inv_hom_id a)

/-- The germ-sum comparison `H^0_c(X_ȳ, F|_{X_ȳ}) ⟶ ⊕ F_x̄` is an isomorphism,
since `X_ȳ` is discrete with residue fields equal to `k`. -/
instance compactSupportToCoproduct_isIso
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    IsIso (compactSupportToCoproduct f ybar F) := by
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨compactSupportToCoproduct_injective f ybar F,
      compactSupportToCoproduct_surjective f ybar F⟩

/-- The germ-sum comparison as a bundled isomorphism `H^0_c(X_ȳ, F|_{X_ȳ}) ≅ ⊕ F_x̄`. -/
def compactSupportToCoproductIso
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    AddCommGrpCat.of
        (globalSectionsCompactSupportSubgroup (geometricFiberOverField f ybar)
          (abelianPullbackAlong (pullback.snd ybar.hom f) F)) ≅
      (abelianStalkCoproduct f ybar).obj F :=
  @asIso _ _ _ _ (compactSupportToCoproduct f ybar F)
    (compactSupportToCoproduct_isIso f ybar F)

set_option backward.isDefEq.respectTransparency false in
/-- The unique inverse of the germ sum is the existing explicit finite-support
stalk inverse followed by zero extension to the geometric fibre. -/
theorem compactSupportToCoproductIso_inv
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (compactSupportToCoproductIso f ybar F).inv =
      (lowerShriekPresheafStalkIso f ybar).inv.app F ≫
        finiteSupportStalkToCompactSupport f ybar F := by
  apply (cancel_mono (compactSupportToCoproduct f ybar F)).mp
  change (compactSupportToCoproductIso f ybar F).inv ≫
      (compactSupportToCoproductIso f ybar F).hom = _
  rw [Iso.inv_hom_id, Category.assoc,
    finiteSupportStalkToCompactSupport_comp_comparison]
  exact ((lowerShriekPresheafStalkIso f ybar).app F).inv_hom_id.symm

/-- Canonical forward comparison `(f_! F)_ȳ ⟶ ⊕_{f(x̄)=ȳ} F_x̄`, as a natural
transformation in `F`. -/
def etaleLowerShriekStalkComparison :
    etaleLowerShriek f ⋙ (toSmallEtalePoint ybar).sheafFiber ⟶
      abelianStalkCoproduct f ybar where
  app F :=
    etaleLowerShriekStalkToCompactSupport f ybar F ≫
      (compactSupportToCoproductIso f ybar F).hom
  naturality := sorry

/-- Evaluating the forward comparison at an abelian étale sheaf. -/
theorem etaleLowerShriekStalkComparison_app
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleLowerShriekStalkComparison f ybar).app F =
      etaleLowerShriekStalkToCompactSupport f ybar F ≫
        (compactSupportToCoproductIso f ybar F).hom :=
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On a pointed neighbourhood representative, the separated stalk comparison
is the germ sum of the section restricted to the geometric fibre. -/
theorem etaleLowerShriekStalkComparison_apply
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : Y.Etale)
    (v : (toSmallEtalePoint ybar).fiber.obj U) (σ : compactSupportSections f F U) :
    (etaleLowerShriekStalkComparison f ybar).app F
        ((toSmallEtalePoint ybar).toPresheafFiber U v
          ((etaleLowerShriek f).obj F).obj σ) =
      compactSupportToCoproduct f ybar F
        ⟨etaleAbelianPushforwardSectionToGeometricFiberSections f ybar F U v σ.val,
          hasCompactSupport_etaleAbelianPushforwardSectionToGeometricFiberSections
            f ybar F U v σ⟩ := by
  change compactSupportToCoproduct f ybar F
    (etaleLowerShriekStalkToCompactSupport f ybar F _) = _
  congr 1
  apply Subtype.ext
  exact etaleLowerShriekStalkToCompactSupport_apply f ybar F U v σ

/-- The coproduct leg `F_x̄ ⟶ (f_! F)_ȳ` obtained from the coproduct inclusion,
the inverse germ-sum comparison, and the inverse compact-support comparison. -/
def etaleLowerShriekStalkι
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (x : Fiber f ybar) :
    (toSmallEtalePoint x.point).sheafFiber.obj F ⟶
      (toSmallEtalePoint ybar).sheafFiber.obj ((etaleLowerShriek f).obj F) :=
  Sigma.ι (fun x : Fiber f ybar ↦
      (toSmallEtalePoint x.point).sheafFiber.obj F) x ≫
    (compactSupportToCoproductIso f ybar F).inv ≫
      (@asIso _ _ _ _ (etaleLowerShriekStalkToCompactSupport f ybar F)
        (etaleLowerShriekStalkToCompactSupport_isIso f ybar F)).inv

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of a summand to compact support is the inverse germ-sum map
on that coproduct summand. -/
theorem etaleLowerShriekStalkι_comp_compactSupport
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (x : Fiber f ybar) :
    etaleLowerShriekStalkι f ybar F x ≫
        etaleLowerShriekStalkToCompactSupport f ybar F =
      Sigma.ι (fun x : Fiber f ybar ↦
        (toSmallEtalePoint x.point).sheafFiber.obj F) x ≫
        (compactSupportToCoproductIso f ybar F).inv := by
  let e := @asIso _ _ _ _ (etaleLowerShriekStalkToCompactSupport f ybar F)
    (etaleLowerShriekStalkToCompactSupport_isIso f ybar F)
  change _ ≫ (compactSupportToCoproductIso f ybar F).inv ≫ e.inv ≫ e.hom = _
  simp only [e.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- A lower-shriek stalk summand is the finite-support singleton summand
followed by the canonical zero-extension comparison on presheaf stalks. -/
theorem etaleLowerShriekStalkι_finiteSupport
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (x : Fiber f ybar) :
    etaleLowerShriekStalkι f ybar F x =
      stalkToLowerShriekPresheafFiber f ybar F x ≫
        (toSmallEtalePoint ybar).presheafFiber.map
          ((lowerShriekPresheafComparison f).app F) := by
  letI := etaleLowerShriekStalkToCompactSupport_isIso f ybar F
  apply (cancel_mono (etaleLowerShriekStalkToCompactSupport f ybar F)).mp
  rw [etaleLowerShriekStalkι_comp_compactSupport, compactSupportToCoproductIso_inv,
    ← Category.assoc]
  change (Sigma.ι (fun x : Fiber f ybar ↦
      (toSmallEtalePoint x.point).sheafFiber.obj F) x ≫
        (lowerShriekPresheafStalkComparisonInv f ybar).app F) ≫
          finiteSupportStalkToCompactSupport f ybar F = _
  rw [lowerShriekPresheafStalkComparisonInv_ι]
  simp only [finiteSupportStalkToCompactSupport, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- On a section germ, a summand is represented by the zero extension of the
constructed finite singleton chart, on its specified pointed neighbourhood. -/
theorem etaleLowerShriekStalkι_germ
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (x : Fiber f ybar)
    (U : X.Etale) (u : (toSmallEtalePoint x.point).fiber.obj U)
    (s : F.obj.obj (op U)) :
    etaleLowerShriekStalkι f ybar F x
        ((toSmallEtalePoint x.point).toPresheafFiber U u F.obj s) =
      (toSmallEtalePoint ybar).toPresheafFiber
        (inverseBaseEtale f ybar x U u) (inverseBaseLift f ybar x U u)
        ((etaleLowerShriek f).obj F).obj
        (sectionsToCompactSupport f F
          (FiniteSupport.Admissible.ofTerm f (inverseSupportTerm f ybar F x U u s))
          ⟨(inverseSupportTerm f ybar F x U u s).sec,
            (inverseSupportTerm f ybar F x U u s).mem_sectionsSupportedIn⟩) := by
  rw [etaleLowerShriekStalkι_finiteSupport]
  change (toSmallEtalePoint ybar).presheafFiber.map
    ((lowerShriekPresheafComparison f).app F)
    (stalkToLowerShriekPresheafFiber f ybar F x _) = _
  rw [stalkToLowerShriekPresheafFiber_germ, toPresheafFiber_naturality_apply,
    lowerShriekPresheafComparison_app, FiniteSupport.ofTerm_eq]
  erw [lowerShriekPresheafComparisonApp_apply]
  rfl

/-- The canonical inverse comparison `⊕_{f(x̄)=ȳ} F_x̄ ⟶ (f_! F)_ȳ`. -/
def etaleLowerShriekStalkComparisonInv :
    abelianStalkCoproduct f ybar ⟶
      etaleLowerShriek f ⋙ (toSmallEtalePoint ybar).sheafFiber where
  app F :=
    Sigma.desc fun x : Fiber f ybar ↦ etaleLowerShriekStalkι f ybar F x
  naturality := sorry

/-- Evaluating the inverse comparison at an abelian étale sheaf. -/
theorem etaleLowerShriekStalkComparisonInv_app
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleLowerShriekStalkComparisonInv f ybar).app F =
      Sigma.desc fun x : Fiber f ybar ↦ etaleLowerShriekStalkι f ybar F x :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The coproduct leg followed by the forward stalk comparison recovers the
coproduct inclusion of `F_x̄`. -/
theorem etaleLowerShriekStalkι_comp_iso
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (x : Fiber f ybar) :
    etaleLowerShriekStalkι f ybar F x ≫
      (etaleLowerShriekStalkComparison f ybar).app F =
      Sigma.ι (fun x : Fiber f ybar ↦
        (toSmallEtalePoint x.point).sheafFiber.obj F) x :=
  by
    let e := @asIso _ _ _ _ (etaleLowerShriekStalkToCompactSupport f ybar F)
      (etaleLowerShriekStalkToCompactSupport_isIso f ybar F)
    change _ ≫ (compactSupportToCoproductIso f ybar F).inv ≫ e.inv ≫ e.hom ≫
      (compactSupportToCoproductIso f ybar F).hom = _
    rw [e.inv_hom_id_assoc, Iso.inv_hom_id]
    simp

set_option backward.isDefEq.respectTransparency false in
/-- A summand has its specified germ after restriction to compact support. -/
theorem etaleLowerShriekStalkι_compactSupport_germ_self
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (z : (pullback ybar.hom f : Scheme.{u})) :
    etaleLowerShriekStalkι f ybar F (overOfFiberPoint f ybar z) ≫
        etaleLowerShriekStalkToCompactSupport f ybar F ≫
        compactSupportGerm f ybar (overOfFiberPoint f ybar z) F = 𝟙 _ := by
  rw [← compactSupportToCoproduct_comp_projection]
  have hi : etaleLowerShriekStalkι f ybar F (overOfFiberPoint f ybar z) ≫
      etaleLowerShriekStalkToCompactSupport f ybar F ≫ compactSupportToCoproduct f ybar F =
    Sigma.ι (fun x : Fiber f ybar ↦
      (toSmallEtalePoint x.point).sheafFiber.obj F) (overOfFiberPoint f ybar z) :=
    etaleLowerShriekStalkι_comp_iso f ybar F (overOfFiberPoint f ybar z)
  rw [← Category.assoc] at hi
  rw [← Category.assoc, ← Category.assoc, hi]
  exact compactSupportCoproductProjection_ι_self f ybar F _

set_option backward.isDefEq.respectTransparency false in
/-- A summand has zero germ at every other fibre point. -/
theorem etaleLowerShriekStalkι_compactSupport_germ_of_ne
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (z w : (pullback ybar.hom f : Scheme.{u})) (hzw : z ≠ w) :
    etaleLowerShriekStalkι f ybar F (overOfFiberPoint f ybar z) ≫
        etaleLowerShriekStalkToCompactSupport f ybar F ≫
        compactSupportGerm f ybar (overOfFiberPoint f ybar w) F = 0 := by
  rw [← compactSupportToCoproduct_comp_projection]
  have hi : etaleLowerShriekStalkι f ybar F (overOfFiberPoint f ybar z) ≫
      etaleLowerShriekStalkToCompactSupport f ybar F ≫ compactSupportToCoproduct f ybar F =
    Sigma.ι (fun x : Fiber f ybar ↦
      (toSmallEtalePoint x.point).sheafFiber.obj F) (overOfFiberPoint f ybar z) :=
    etaleLowerShriekStalkι_comp_iso f ybar F (overOfFiberPoint f ybar z)
  rw [← Category.assoc] at hi
  rw [← Category.assoc, ← Category.assoc, hi]
  exact compactSupportCoproductProjection_ι_of_ne f ybar F _ _
    (fun he ↦ hzw (overOfFiberPoint_injective f ybar he))

section StalkIso

set_option backward.isDefEq.respectTransparency false in
/-- Let `f : X ⟶ Y` be a morphism of schemes which is
separated and locally quasi-finite. Then for `F` in `Ab(X_étale)` and a
geometric point `ȳ : Spec k ⟶ Y` we have `(f_! F)_ȳ = ⊕_{f(x̄)=ȳ} F_x̄`
functorially in `F`. -/
def etaleLowerShriekStalkIso :
    etaleLowerShriek f ⋙ (toSmallEtalePoint ybar).sheafFiber ≅
      abelianStalkCoproduct f ybar where
  hom := etaleLowerShriekStalkComparison f ybar
  inv := etaleLowerShriekStalkComparisonInv f ybar
  hom_inv_id := by
    apply NatTrans.ext
    funext F
    simp only [NatTrans.comp_app, NatTrans.id_app]
    have h_inv :
        (etaleLowerShriekStalkComparisonInv f ybar).app F =
          (compactSupportToCoproductIso f ybar F).inv ≫
            (@asIso _ _ _ _ (etaleLowerShriekStalkToCompactSupport f ybar F)
              (etaleLowerShriekStalkToCompactSupport_isIso f ybar F)).inv := by
      change (Sigma.desc fun x : Fiber f ybar ↦ etaleLowerShriekStalkι f ybar F x) =
        (compactSupportToCoproductIso f ybar F).inv ≫
          (@asIso _ _ _ _ (etaleLowerShriekStalkToCompactSupport f ybar F)
            (etaleLowerShriekStalkToCompactSupport_isIso f ybar F)).inv
      apply Sigma.hom_ext
      intro x
      simp [etaleLowerShriekStalkι, Category.assoc]
    rw [h_inv, etaleLowerShriekStalkComparison_app]
    simp
  inv_hom_id := by
    apply NatTrans.ext
    funext F
    simp only [NatTrans.comp_app, NatTrans.id_app]
    apply Sigma.hom_ext
    intro x
    simp only [etaleLowerShriekStalkComparisonInv_app]
    have hdesc :
        Sigma.ι (fun x : Fiber f ybar ↦
          (toSmallEtalePoint x.point).sheafFiber.obj F) x ≫
            Sigma.desc (fun x : Fiber f ybar ↦ etaleLowerShriekStalkι f ybar F x) =
          etaleLowerShriekStalkι f ybar F x :=
      Sigma.ι_desc _ _
    rw [← Category.assoc, hdesc, etaleLowerShriekStalkι_comp_iso]
    simpa only [abelianStalkCoproduct_obj] using
      (Category.comp_id
        (Sigma.ι (fun x : Fiber f ybar ↦
          (toSmallEtalePoint x.point).sheafFiber.obj F) x)).symm

/-- The stalk of direct image with proper support at an abelian étale sheaf
is isomorphic to the coproduct of its stalks over the geometric fibre. -/
def etaleLowerShriekStalkIso_app
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (toSmallEtalePoint ybar).sheafFiber.obj ((etaleLowerShriek f).obj F) ≅
      (abelianStalkCoproduct f ybar).obj F :=
  (etaleLowerShriekStalkIso f ybar).app F

/-- The forward map of `etaleLowerShriekStalkIso` is the compact-support germ
comparison. -/
theorem etaleLowerShriekStalkIso_hom :
    (etaleLowerShriekStalkIso f ybar).hom =
      etaleLowerShriekStalkComparison f ybar :=
  rfl

/-- The inverse map of `etaleLowerShriekStalkIso` is the coproduct of the stalk
legs `etaleLowerShriekStalkι`. -/
theorem etaleLowerShriekStalkIso_inv :
    (etaleLowerShriekStalkIso f ybar).inv =
      etaleLowerShriekStalkComparisonInv f ybar :=
  rfl

end StalkIso

/-- Étale lower shriek along a separated locally quasi-finite morphism preserves
finite limits. -/
instance etaleLowerShriek_preservesFiniteLimits :
    PreservesFiniteLimits (etaleLowerShriek f) :=
  sorry

/-- Étale lower shriek along a separated locally quasi-finite morphism preserves
finite colimits. -/
instance etaleLowerShriek_preservesFiniteColimits :
    PreservesFiniteColimits (etaleLowerShriek f) :=
  sorry

/-- Let `f : X ⟶ Y` be a morphism of schemes which is
separated and locally quasi-finite. Then the functor `f_!` is exact. -/
theorem etaleLowerShriek_exact :
    exactFunctor (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
      (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) (etaleLowerShriek f) :=
  sorry

end AlgebraicGeometry.Scheme.Etale

end
