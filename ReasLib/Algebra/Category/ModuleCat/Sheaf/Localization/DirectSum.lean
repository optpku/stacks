module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization

/-!
# Extension of module sheaves from a slice by direct sums

Extension from a slice is the sheafification of the presheaf whose sections
are sums indexed by arrows into the localizing object.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v w z

namespace SheafOfModules.Localization

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

set_option backward.isDefEq.respectTransparency false in
/-- Extension of a module sheaf on the slice to a presheaf, with sections at
an object given by the direct sum over arrows into the localizing object. -/
def lowerShriekPresheafDirectSum (R : Sheaf J RingCat.{w}) (U : C)
    [UnivLE.{v, z}] :
    SheafOfModules.{z} (R.over U) ⥤ PresheafOfModules.{z} R.obj where
  obj G :=
    { obj V := ∐ fun arrow : V.unop ⟶ U ↦ G.val.obj (op (Over.mk arrow))
      map {V W} restriction := Limits.Sigma.desc fun arrow ↦
        G.val.map (Over.homMk
          (U := Over.mk (restriction.unop ≫ arrow)) (V := Over.mk arrow)
          restriction.unop (by rfl)).op ≫
          (ModuleCat.restrictScalars (R.obj.map restriction).hom).map
            (Limits.Sigma.ι (C := ModuleCat.{z} (R.obj.obj W))
              (fun lift : W.unop ⟶ U ↦ G.val.obj (op (Over.mk lift)))
              (restriction.unop ≫ arrow))
      map_id := by
        intro V
        apply Limits.Sigma.hom_ext
        intro arrow
        simp only [Limits.Sigma.ι_desc]
        ext x
        let S : (V.unop ⟶ U) → ModuleCat.{z} (R.obj.obj V) :=
          fun lift ↦ G.val.obj (op (Over.mk lift))
        have h (a : V.unop ⟶ U) (e : a = arrow)
            (q : Over.mk a ⟶ Over.mk arrow) (hq : q.left = 𝟙 V.unop) :
            (Limits.Sigma.ι S a) (G.val.map q.op x) =
              (Limits.Sigma.ι S arrow) x := by
          subst a
          have eq : q = 𝟙 _ := by ext; exact hq
          subst q
          change (Limits.Sigma.ι S arrow) (G.val.map (𝟙 _) x) = _
          rw [G.val.map_id]
          rfl
        exact h ((𝟙 V).unop ≫ arrow) (by simp)
          (Over.homMk (𝟙 V).unop (by rfl)) rfl
      map_comp := by
        intro V W T f g
        apply Limits.Sigma.hom_ext
        intro arrow
        simp only [Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc]
        ext x
        let S (V : Cᵒᵖ) : (V.unop ⟶ U) → ModuleCat.{z} (R.obj.obj V) :=
          fun lift ↦ G.val.obj (op (Over.mk lift))
        let qf : Over.mk (f.unop ≫ arrow) ⟶ Over.mk arrow :=
          Over.homMk f.unop (by rfl)
        let qg : Over.mk (g.unop ≫ f.unop ≫ arrow) ⟶ Over.mk (f.unop ≫ arrow) :=
          Over.homMk g.unop (by rfl)
        have h (a : T.unop ⟶ U) (e : a = g.unop ≫ f.unop ≫ arrow)
            (q : Over.mk a ⟶ Over.mk arrow) (hq : q.left = g.unop ≫ f.unop) :
            (Limits.Sigma.ι (S T) a) (G.val.map q.op x) =
              (Limits.Sigma.ι (S T) (g.unop ≫ f.unop ≫ arrow))
                (G.val.map qg.op (G.val.map qf.op x)) := by
          subst a
          have eq : q = qg ≫ qf := by ext; exact hq
          subst q
          change (Limits.Sigma.ι (S T) (g.unop ≫ f.unop ≫ arrow))
            (G.val.map (qf.op ≫ qg.op) x) = _
          rw [G.val.map_comp_apply]
        change (Limits.Sigma.ι (S T) ((f ≫ g).unop ≫ arrow))
          (G.val.map (X := op (Over.mk arrow)) _ x) =
          (Limits.Sigma.desc (f := S W)
            (P := (ModuleCat.restrictScalars (R.obj.map g).hom).obj (∐ S T)) _)
            ((Limits.Sigma.ι (S W) (f.unop ≫ arrow)) (G.val.map qf.op x))
        rw [← ModuleCat.comp_apply, Limits.Sigma.ι_desc]
        exact h ((f ≫ g).unop ≫ arrow) (by simp only [unop_comp, Category.assoc])
          (Over.homMk (f ≫ g).unop (by rfl)) rfl
      }
  map {G H} morphism :=
    { app V := Limits.Sigma.desc (C := ModuleCat.{z} (R.obj.obj V))
        (f := fun arrow : V.unop ⟶ U ↦
          (G.val.obj (op (Over.mk arrow)) : ModuleCat.{z} (R.obj.obj V)))
        fun arrow ↦
        morphism.val.app (op (Over.mk arrow)) ≫
          Limits.Sigma.ι (C := ModuleCat.{z} (R.obj.obj V))
            (fun lift : V.unop ⟶ U ↦
              (H.val.obj (op (Over.mk lift)) : ModuleCat.{z} (R.obj.obj V))) arrow
      naturality := by
        intro V W restriction
        apply Limits.Sigma.hom_ext
        intro arrow
        simp only [Category.assoc, Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc]
        ext x
        let S (M : SheafOfModules.{z} (R.over U)) (V : Cᵒᵖ) :
            (V.unop ⟶ U) → ModuleCat.{z} (R.obj.obj V) :=
          fun lift ↦ M.val.obj (op (Over.mk lift))
        let q : op (Over.mk arrow) ⟶ op (Over.mk (restriction.unop ≫ arrow)) :=
          (Over.homMk restriction.unop (by rfl)).op
        change (Limits.Sigma.desc (f := S G W) _)
          ((Limits.Sigma.ι (S G W) (restriction.unop ≫ arrow))
            (G.val.map q x)) =
          (Limits.Sigma.ι (S H W) (restriction.unop ≫ arrow))
            (H.val.map q (morphism.val.app (op (Over.mk arrow)) x))
        rw [← ModuleCat.comp_apply, Limits.Sigma.ι_desc]
        change (Limits.Sigma.ι (S H W) (restriction.unop ≫ arrow))
          (morphism.val.app (op (Over.mk (restriction.unop ≫ arrow)))
            (G.val.map q x)) = _
        rw [PresheafOfModules.naturality_apply] }
  map_id := by
    intro G
    ext V arrow
    simp [Over.homMk]
  map_comp := by
    intro G H K f g
    ext V arrow
    simp [Over.homMk, Category.assoc]

/-- Extension from the slice is obtained by sheafifying the arrow-indexed
direct-sum presheaf. -/
def lowerShriekDirectSum (R : Sheaf J RingCat.{w}) (U : C)
    [UnivLE.{v, z}] [HasWeakSheafify J AddCommGrpCat.{z}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{z}] :
    SheafOfModules.{z} (R.over U) ⥤ SheafOfModules.{z} R :=
  lowerShriekPresheafDirectSum R U ⋙
    PresheafOfModules.sheafification (𝟙 R.obj)

set_option backward.isDefEq.respectTransparency false in
/-- The sheafified direct-sum extension is left adjoint to restriction to the
slice; its Hom correspondence is evaluation on the summands and restriction
along the slice arrows. -/
def lowerShriekDirectSumAdjunction (R : Sheaf J RingCat.{w}) (U : C)
    [UnivLE.{v, z}] [HasWeakSheafify J AddCommGrpCat.{z}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{z}] :
    lowerShriekDirectSum R U ⊣ SheafOfModules.overFunctor R U :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun G F ↦
        { toFun := fun morphism ↦
            { val :=
                { app V := ModuleCat.ofHom
                    { toFun := fun element ↦
                        (PresheafOfModules.sheafificationHomEquiv
                          (𝟙 R.obj) morphism).app (op V.unop.left)
                          (Limits.Sigma.ι
                            (C := ModuleCat.{z} (R.obj.obj (op V.unop.left)))
                            (fun arrow : V.unop.left ⟶ U ↦
                              G.val.obj (op (Over.mk arrow))) V.unop.hom element)
                      map_add' := by
                        intro x y
                        rw [map_add, map_add]
                      map_smul' := by
                        intro r x
                        rw [map_smul, map_smul]
                        rfl }
                  naturality := by
                    intro V W f
                    ext x
                    let S (V : Cᵒᵖ) : (V.unop ⟶ U) → ModuleCat.{z} (R.obj.obj V) :=
                      fun arrow ↦ G.val.obj (op (Over.mk arrow))
                    let e := PresheafOfModules.sheafificationHomEquiv (𝟙 R.obj) morphism
                    change e.app (op W.unop.left)
                      ((Limits.Sigma.ι (S (op W.unop.left)) W.unop.hom)
                        (G.val.map f x)) =
                      F.val.map f.unop.left.op
                        (e.app (op V.unop.left)
                          ((Limits.Sigma.ι (S (op V.unop.left)) V.unop.hom) x))
                    calc
                      _ = e.app (op W.unop.left)
                          (((lowerShriekPresheafDirectSum R U).obj G).map f.unop.left.op
                            ((Limits.Sigma.ι (S (op V.unop.left)) V.unop.hom) x)) := by
                        apply congrArg (fun y ↦ e.app (op W.unop.left) y)
                        change _ = (Limits.Sigma.desc
                          (C := ModuleCat.{z} (R.obj.obj (op V.unop.left)))
                          (f := S (op V.unop.left))
                          (P := (ModuleCat.restrictScalars
                            (R.obj.map f.unop.left.op).hom).obj (∐ S (op W.unop.left))) _)
                          ((Limits.Sigma.ι (S (op V.unop.left)) V.unop.hom) x)
                        rw [← ModuleCat.comp_apply, Limits.Sigma.ι_desc]
                        have h (a : W.unop.left ⟶ U) (ha : a = W.unop.hom)
                            (q : Over.mk a ⟶ V.unop) (hq : q.left = f.unop.left) :
                            (Limits.Sigma.ι (S (op W.unop.left)) a) (G.val.map q.op x) =
                              (Limits.Sigma.ι (S (op W.unop.left)) W.unop.hom)
                                (G.val.map f x) := by
                          subst a
                          have eq : q = f.unop := by ext; exact hq
                          subst q
                          rfl
                        exact (h (f.unop.left ≫ V.unop.hom) (Over.w f.unop)
                          (Over.homMk f.unop.left (by rfl)) rfl).symm
                      _ = _ := PresheafOfModules.naturality_apply e f.unop.left.op _ } }
          invFun := fun morphism ↦
            (PresheafOfModules.sheafificationHomEquiv (𝟙 R.obj)).symm
              { app V := by
                  exact Limits.Sigma.desc (C := ModuleCat.{z} (R.obj.obj V))
                    (f := fun arrow : V.unop ⟶ U ↦
                      (G.val.obj (op (Over.mk arrow)) : ModuleCat.{z} (R.obj.obj V)))
                    fun arrow ↦ morphism.val.app (op (Over.mk arrow))
                naturality := by
                  intro V W restriction
                  dsimp only [lowerShriekPresheafDirectSum]
                  apply Limits.Sigma.hom_ext
                  intro arrow
                  simp only [Category.assoc, Limits.Sigma.ι_desc_assoc]
                  ext x
                  let S : (W.unop ⟶ U) → ModuleCat.{z} (R.obj.obj W) :=
                    fun lift ↦ G.val.obj (op (Over.mk lift))
                  let q : op (Over.mk arrow) ⟶
                      op (Over.mk (restriction.unop ≫ arrow)) :=
                    (Over.homMk restriction.unop (by rfl)).op
                  change (Limits.Sigma.desc (f := S) _)
                    ((Limits.Sigma.ι S (restriction.unop ≫ arrow)) (G.val.map q x)) =
                    F.val.map restriction (morphism.val.app (op (Over.mk arrow)) x)
                  rw [← ModuleCat.comp_apply, Limits.Sigma.ι_desc]
                  exact PresheafOfModules.naturality_apply morphism.val q x }
          left_inv := by
            intro morphism
            apply (PresheafOfModules.sheafificationHomEquiv
              (𝟙 R.obj)).injective
            rw [Equiv.apply_symm_apply]
            apply PresheafOfModules.hom_ext
            intro V
            apply Limits.Sigma.hom_ext
            intro arrow
            rw [Limits.Sigma.ι_desc]
            rfl
          right_inv := by
            intro morphism
            ext V x
            change ((PresheafOfModules.sheafificationHomEquiv (𝟙 R.obj)
              (P := (lowerShriekPresheafDirectSum R U).obj G) (F := F))
              ((PresheafOfModules.sheafificationHomEquiv (𝟙 R.obj)
                (P := (lowerShriekPresheafDirectSum R U).obj G) (F := F)).symm _)).app
                (op V.unop.left)
                ((Limits.Sigma.ι
                  (C := ModuleCat.{z} (R.obj.obj (op V.unop.left)))
                  (fun arrow : V.unop.left ⟶ U ↦ G.val.obj (op (Over.mk arrow)))
                  V.unop.hom) x) = morphism.val.app V x
            rw [Equiv.apply_symm_apply]
            change (Limits.Sigma.desc
              (C := ModuleCat.{z} (R.obj.obj (op V.unop.left)))
              (f := fun arrow : V.unop.left ⟶ U ↦ G.val.obj (op (Over.mk arrow)))
              (P := ((PresheafOfModules.restrictScalars (𝟙 R.obj)).obj F.val).obj
                (op V.unop.left)) _)
              ((Limits.Sigma.ι (C := ModuleCat.{z} (R.obj.obj (op V.unop.left)))
                (fun arrow : V.unop.left ⟶ U ↦ G.val.obj (op (Over.mk arrow)))
                V.unop.hom) x) = morphism.val.app V x
            rw [← ModuleCat.comp_apply, Limits.Sigma.ι_desc]
            rfl }
      homEquiv_naturality_left_symm := by
        intro G' G F f g
        simp only [Equiv.coe_fn_symm_mk]
        change (PresheafOfModules.sheafificationHomEquiv (𝟙 R.obj)
          (P := (lowerShriekPresheafDirectSum R U).obj G') (F := F)).symm _ =
          (PresheafOfModules.sheafification (𝟙 R.obj)).map
            ((lowerShriekPresheafDirectSum R U).map f) ≫
              (PresheafOfModules.sheafificationHomEquiv (𝟙 R.obj)
                (P := (lowerShriekPresheafDirectSum R U).obj G) (F := F)).symm _
        apply (PresheafOfModules.sheafificationHomEquiv (𝟙 R.obj)
          (P := (lowerShriekPresheafDirectSum R U).obj G') (F := F)).injective
        rw [Equiv.apply_symm_apply,
          ← PresheafOfModules.sheafificationAdjunction_homEquiv_apply,
          Adjunction.homEquiv_naturality_left,
          PresheafOfModules.sheafificationAdjunction_homEquiv_apply,
          Equiv.apply_symm_apply]
        apply PresheafOfModules.hom_ext
        intro V
        apply Limits.Sigma.hom_ext
        intro arrow
        dsimp only [lowerShriekPresheafDirectSum]
        simp only [PresheafOfModules.comp_app, Category.assoc,
          Limits.Sigma.ι_desc, Limits.Sigma.ι_desc_assoc]
        rfl
      homEquiv_naturality_right := by
        intro G F F' f g
        ext V x
        exact congrArg (fun k : (lowerShriekPresheafDirectSum R U).obj G ⟶
            (PresheafOfModules.restrictScalars (𝟙 R.obj)).obj F'.val ↦
          k.app (op V.unop.left)
          ((Limits.Sigma.ι
            (C := ModuleCat.{z} (R.obj.obj (op V.unop.left)))
            (fun arrow : V.unop.left ⟶ U ↦ G.val.obj (op (Over.mk arrow)))
            V.unop.hom) x))
          ((PresheafOfModules.sheafificationAdjunction
            (𝟙 R.obj)).homEquiv_naturality_right f g) }

/-- The explicit arrow-indexed direct-sum model computes the canonical
extension-by-zero construction.  This comparison is the unique isomorphism
of left adjoints, so it carries the actual maps and inverse supplied by the
adjunction uniqueness theorem. -/
noncomputable def lowerShriekDirectSumIso (R : Sheaf J RingCat.{w}) (U : C)
    [UnivLE.{v, z}] [HasWeakSheafify J AddCommGrpCat.{z}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{z}]
    [presheafRestrictionIsRightAdjoint :
      ((PresheafOfModules.pushforward (restrictionRingHom R U).hom) :
      PresheafOfModules.{z} R.obj ⥤
        PresheafOfModules.{z} (R.over U).obj).IsRightAdjoint] :
    lowerShriekDirectSum R U ≅ lowerShriekSheafification R U :=
  Adjunction.leftAdjointUniq
    (lowerShriekDirectSumAdjunction R U)
    (lowerShriekSheafificationAdj R U)

/-- Evaluation of extension identifies it with the sheafification of the
arrow-indexed direct-sum presheaf. -/
theorem lowerShriekDirectSum_obj (R : Sheaf J RingCat.{w}) (U : C)
    [UnivLE.{v, z}] [HasWeakSheafify J AddCommGrpCat.{z}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{z}]
    (G : SheafOfModules.{z} (R.over U)) :
    (lowerShriekDirectSum R U).obj G =
      (PresheafOfModules.sheafification (𝟙 R.obj)).obj
        ((lowerShriekPresheafDirectSum R U).obj G) := rfl

end SheafOfModules.Localization
