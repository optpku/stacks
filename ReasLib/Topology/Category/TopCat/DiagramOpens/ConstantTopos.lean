module

public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Pullback
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.Topology.Category.TopCat.DiagramOpens.Constant

/-!
# The morphism of topoi from a constant simplicial space

For a topological space `X` viewed as a constant simplicial space, the degree-forgetting
functor `U ↦ U` from `X_{•,Zar}` to `X_Zar` is continuous and cocontinuous, and induces a
morphism of topoi `g : Sh(X_{•,Zar}) ⟶ Sh(X)` together with a left adjoint `g_!` of `g⁻¹`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite TopologicalSpace TopCat
open scoped Simplicial CategoryTheory.MorphismOfTopoiIn

noncomputable section

universe u

namespace CategoryTheory.SimplicialObject

variable (X : TopCat.{u})

section MorphismOfTopoi

variable [HasSheafify (zariskiTopology (constSpace X)) (Type u)]
variable [∀ F : (zariskiSite (constSpace X))ᵒᵖ ⥤ Type u,
    (constProjection X).op.HasPointwiseRightKanExtension F]

/-- The degree-forgetting functor `X_{•,Zar} ⟶ X_Zar`, `U ↦ U`, is continuous and
cocontinuous and defines a morphism of topoi `g : Sh(X_{•,Zar}) ⟶ Sh(X)`. -/
def constMorphism :
    MorphismOfTopoiIn (Opens.grothendieckTopology X) (zariskiTopology (constSpace X)) :=
  (constProjection X).morphismOfTopoiInOfCocontinuous
    (zariskiTopology (constSpace X)) (Opens.grothendieckTopology X)

/-- The canonical comparison from the topos inverse image of `constMorphism` to continuous
precomposition along `constProjection`. -/
def constMorphism_inverseImage_iso
    [HasWeakSheafify (zariskiTopology (constSpace X)) (Type u)]
    [HasWeakSheafify (Opens.grothendieckTopology X) (Type u)] :
    (constMorphism X)⁻¹ ≅
      (constProjection X).sheafPushforwardContinuous (Type u)
        (zariskiTopology (constSpace X)) (Opens.grothendieckTopology X) :=
  CocontinuousPullback.comparisonIso (constProjection X)
    (zariskiTopology (constSpace X)) (Opens.grothendieckTopology X)

/-- Degree-`n` restriction of the continuous inverse image along `constProjection` is the
identity on sheaves on `X`. -/
def inverseImage_const_app (n : SimplexCategory)
    (F : Sheaf (Opens.grothendieckTopology X) (Type u)) :
    ((toCosimplicial X (Type u)).obj
        (((constProjection X).sheafPushforwardContinuous (Type u)
          (zariskiTopology (constSpace X)) (Opens.grothendieckTopology X)).obj F)).obj n ≅ F :=
  (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology X) (Type u)).preimageIso
    (isoWhiskerRight ((NatIso.op (fiber_comp_constProjection X (op n))).symm) F.obj ≪≫
      F.obj.leftUnitor)

/-- Continuous precomposition with the degree-forgetting projection gives the constant
cosimplicial sheaf. -/
def inverseImage_const (F : Sheaf (Opens.grothendieckTopology X) (Type u)) :
    (toCosimplicial X (Type u)).obj
        (((constProjection X).sheafPushforwardContinuous (Type u)
          (zariskiTopology (constSpace X)) (Opens.grothendieckTopology X)).obj F) ≅
      (CosimplicialObject.const (Sheaf (Opens.grothendieckTopology X) (Type u))).obj F where
  hom :=
    { app := fun n ↦ (inverseImage_const_app X n F).hom
      naturality := by
        intro n m f
        apply Sheaf.hom_ext
        apply NatTrans.ext
        funext U
        change F.obj.map (𝟙 _) ≫ (F.obj.map (𝟙 _) ≫ 𝟙 _) =
          (F.obj.map (𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _
        simp }
  inv :=
    { app := fun n ↦ (inverseImage_const_app X n F).inv
      naturality := by
        intro n m f
        apply Sheaf.hom_ext
        apply NatTrans.ext
        funext U
        change 𝟙 _ ≫ (𝟙 _ ≫ F.obj.map (𝟙 _)) =
          (𝟙 _ ≫ F.obj.map (𝟙 _)) ≫ F.obj.map (𝟙 _)
        simp }
  hom_inv_id := by
    apply NatTrans.ext
    funext n
    exact (inverseImage_const_app X n F).hom_inv_id
  inv_hom_id := by
    apply NatTrans.ext
    funext n
    exact (inverseImage_const_app X n F).inv_hom_id

/-- The geometric inverse image of the constant-space morphism gives the constant
cosimplicial sheaf. -/
def constMorphism_inverseImage_const
    [HasWeakSheafify (zariskiTopology (constSpace X)) (Type u)]
    [HasWeakSheafify (Opens.grothendieckTopology X) (Type u)]
    (F : Sheaf (Opens.grothendieckTopology X) (Type u)) :
    (toCosimplicial X (Type u)).obj ((constMorphism X)⁻¹.obj F) ≅
      (CosimplicialObject.const (Sheaf (Opens.grothendieckTopology X) (Type u))).obj F :=
  (toCosimplicial X (Type u)).mapIso ((constMorphism_inverseImage_iso X).app F) ≪≫
    inverseImage_const X F

section LowerShriek

variable [HasWeakSheafify (Opens.grothendieckTopology X) (Type u)]
variable [∀ F : (zariskiSite (constSpace X))ᵒᵖ ⥤ Type u,
    (constProjection X).op.HasLeftKanExtension F]

/-- The left adjoint `g_!` of `g⁻¹`, given by sheafified left Kan extension along
`constProjection`. -/
def constLowerShriek :
    Sheaf (zariskiTopology (constSpace X)) (Type u) ⥤
      Sheaf (Opens.grothendieckTopology X) (Type u) :=
  (constProjection X).sheafPullback (Type u) (zariskiTopology (constSpace X))
    (Opens.grothendieckTopology X)

/-- `g_!` is left adjoint to continuous inverse image along `constProjection`. -/
def constLowerShriekAdjunction :
    constLowerShriek X ⊣
      (constProjection X).sheafPushforwardContinuous (Type u)
        (zariskiTopology (constSpace X)) (Opens.grothendieckTopology X) :=
  (constProjection X).sheafAdjunctionContinuous (Type u) (zariskiTopology (constSpace X))
    (Opens.grothendieckTopology X)

/-- The lower-shriek functor is left adjoint to the geometric inverse image of the
constant-space morphism of topoi. -/
def constLowerShriekToposAdjunction
    [HasWeakSheafify (zariskiTopology (constSpace X)) (Type u)] :
    constLowerShriek X ⊣ (constMorphism X)⁻¹ :=
  Adjunction.ofNatIsoRight (constLowerShriekAdjunction X)
    (constMorphism_inverseImage_iso X).symm

/-- The canonical comparison `F ⟶ g⁻¹ F_0` induced by the unique maps to `⦋0⦌`. -/
def toInverseImageComponentZero
    (F : Sheaf (zariskiTopology (constSpace X)) (Type u)) :
    F ⟶
      ((constProjection X).sheafPushforwardContinuous (Type u)
        (zariskiTopology (constSpace X)) (Opens.grothendieckTopology X)).obj
        ((sheafComponent (constSpace X) 0 (Type u)).obj F) :=
  ObjectProperty.homMk
    { app := fun U ↦
        let V := U.unop
        F.obj.map
          (Quiver.Hom.op
            (@DiagramOpens.homMk _ _ (constSpace X)
              (DiagramOpens.ofOpens (constSpace X) (op ⦋0⦌) V.opens) V
              (SimplexCategory.const V.base.unop ⦋0⦌ 0).op fun x hx ↦ hx))
      naturality := by
        intro U V f
        change F.obj.map f ≫ F.obj.map _ = F.obj.map _ ≫ F.obj.map _
        rw [← F.obj.map_comp, ← F.obj.map_comp]
        congr 1 }

/-- The lower-shriek functor of the degree-forgetting projection is degree-zero restriction. -/
def lowerShriekIsoComponentZero
    (F : Sheaf (zariskiTopology (constSpace X)) (Type u)) :
    (constLowerShriek X).obj F ≅ (sheafComponent (constSpace X) 0 (Type u)).obj F where
  hom :=
    ((constLowerShriekAdjunction X).homEquiv F
        ((sheafComponent (constSpace X) 0 (Type u)).obj F)).symm
      (toInverseImageComponentZero X F)
  inv :=
    (sheafComponent (constSpace X) 0 (Type u)).map
        ((constLowerShriekAdjunction X).unit.app F) ≫
      (inverseImage_const_app X ⦋0⦌ ((constLowerShriek X).obj F)).hom
  hom_inv_id := by
    let adj := constLowerShriekAdjunction X
    let G := (constLowerShriek X).obj F
    let η := adj.unit.app F
    apply (adj.homEquiv F G).injective
    rw [adj.homEquiv_naturality_right]
    rw [Equiv.apply_symm_apply, adj.homEquiv_id]
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    let V := U.unop
    let p : DiagramOpens.ofOpens (constSpace X) (op ⦋0⦌) V.opens ⟶ V :=
      DiagramOpens.homMk (SimplexCategory.const V.base.unop ⦋0⦌ 0).op (fun _ h ↦ h)
    have h := η.hom.naturality p.op
    change F.obj.map p.op ≫ η.hom.app _ = η.hom.app U ≫ G.obj.map (𝟙 _) at h
    change F.obj.map p.op ≫ (η.hom.app _ ≫ (G.obj.map (𝟙 _) ≫ 𝟙 _)) = η.hom.app U
    erw [G.obj.map_id, Category.id_comp, Category.comp_id]
    erw [G.obj.map_id, Category.comp_id] at h
    exact h
  inv_hom_id := by
    let adj := constLowerShriekAdjunction X
    let G := (constLowerShriek X).obj F
    let η := adj.unit.app F
    let e := (adj.homEquiv F ((sheafComponent (constSpace X) 0 (Type u)).obj F)).symm
      (toInverseImageComponentZero X F)
    have h := (adj.homEquiv F ((sheafComponent (constSpace X) 0 (Type u)).obj F)).apply_symm_apply
      (toInverseImageComponentZero X F)
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    let V := DiagramOpens.ofOpens (constSpace X) (op ⦋0⦌) U.unop
    have h0 := congrArg (fun k => k.hom.app (op V)) h
    change η.hom.app (op V) ≫ e.hom.app U = F.obj.map _ at h0
    have hp : (@DiagramOpens.homMk _ _ (constSpace X) V V
        (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (fun _ hx ↦ hx)) = 𝟙 V := by
      apply DiagramOpens.Hom.ext
      change (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌)
      simp
    rw [hp] at h0
    change η.hom.app (op V) ≫ e.hom.app U = F.obj.map (𝟙 _) at h0
    rw [F.obj.map_id] at h0
    change (η.hom.app (op V) ≫ (G.obj.map (𝟙 _) ≫ 𝟙 _)) ≫ e.hom.app U = 𝟙 _
    erw [G.obj.map_id, Category.id_comp, Category.comp_id]
    exact h0

end LowerShriek

/-- The canonical comparison from `g_* F` to the degree-zero component `F_0`. -/
def pushforwardι (F : Sheaf (zariskiTopology (constSpace X)) (Type u)) :
    (constMorphism X).pushforward.obj F ⟶ ((toCosimplicial X (Type u)).obj F) ^⦋0⦌ :=
  (inverseImage_const X ((constMorphism X).pushforward.obj F)).inv.app ⦋0⦌ ≫
    ((toCosimplicial X (Type u)).map
      (((constProjection X).sheafAdjunctionCocontinuous (Type u)
          (zariskiTopology (constSpace X)) (Opens.grothendieckTopology X)).counit.app F)).app ⦋0⦌

/-- The two coface maps `F_0 ⇉ F_1` coequalize `pushforwardι F`. -/
theorem pushforwardFork_condition (F : Sheaf (zariskiTopology (constSpace X)) (Type u)) :
    pushforwardι X F ≫ ((toCosimplicial X (Type u)).obj F).δ (0 : Fin 2) =
      pushforwardι X F ≫ ((toCosimplicial X (Type u)).obj F).δ (1 : Fin 2) := by
  let α := (inverseImage_const X ((constMorphism X).pushforward.obj F)).inv ≫
    (toCosimplicial X (Type u)).map
      (((constProjection X).sheafAdjunctionCocontinuous (Type u)
        (zariskiTopology (constSpace X)) (Opens.grothendieckTopology X)).counit.app F)
  have h (i : Fin 2) :
      pushforwardι X F ≫ ((toCosimplicial X (Type u)).obj F).δ i = α.app ⦋1⦌ := by
    have hi := α.naturality (SimplexCategory.δ i)
    change 𝟙 _ ≫ α.app ⦋1⦌ =
      α.app ⦋0⦌ ≫ ((toCosimplicial X (Type u)).obj F).δ i at hi
    rw [Category.id_comp] at hi
    exact hi.symm
  exact (h 0).trans (h 1).symm

/-- The fork presenting `g_* F` as a candidate equalizer of `F_0 ⇉ F_1`. -/
def pushforwardFork (F : Sheaf (zariskiTopology (constSpace X)) (Type u)) :
    Fork (((toCosimplicial X (Type u)).obj F).δ (0 : Fin 2))
      (((toCosimplicial X (Type u)).obj F).δ (1 : Fin 2)) :=
  Fork.ofι (pushforwardι X F) (pushforwardFork_condition X F)

/-- The mediating morphism from a test cone into `g_* F`, obtained by adjunction from
the degree-zero comparison of the test cone. -/
def pushforwardForkLift (F : Sheaf (zariskiTopology (constSpace X)) (Type u))
    (s : Fork (((toCosimplicial X (Type u)).obj F).δ (0 : Fin 2))
      (((toCosimplicial X (Type u)).obj F).δ (1 : Fin 2))) :
    s.pt ⟶ (constMorphism X).pushforward.obj F :=
  ((constProjection X).sheafAdjunctionCocontinuous (Type u)
      (zariskiTopology (constSpace X)) (Opens.grothendieckTopology X)).homEquiv
    s.pt F
    (ObjectProperty.homMk
      { app := fun U ↦
          let V := U.unop
          (Fork.ι s).hom.app (op V.opens) ≫
            F.obj.map
              (Quiver.Hom.op
                (@DiagramOpens.homMk _ _ (constSpace X) V
                  (DiagramOpens.ofOpens (constSpace X) (op ⦋0⦌) V.opens)
                  (SimplexCategory.const ⦋0⦌ V.base.unop 0).op fun x hx ↦ hx))
        naturality := sorry })

/-- The direct image along the degree-forgetting projection is the equalizer of the two
degree-zero coface maps. -/
def pushforwardFork_isLimit (F : Sheaf (zariskiTopology (constSpace X)) (Type u)) :
    IsLimit (pushforwardFork X F) :=
  Fork.IsLimit.mk (pushforwardFork X F) (pushforwardForkLift X F) sorry sorry

end MorphismOfTopoi

end CategoryTheory.SimplicialObject
