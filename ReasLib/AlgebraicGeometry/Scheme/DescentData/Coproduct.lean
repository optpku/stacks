module

public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Limits
public import ReasLib.AlgebraicGeometry.Scheme.DescentData

/-!
# Descent data and coproduct morphisms

This module compares descent data for a small family of scheme morphisms with descent data for
the morphism from the coproduct of their sources.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe u v

namespace AlgebraicGeometry.Scheme.DescentData

/-- Iterated pullback preserves the projection to the original scheme. -/
@[reassoc] theorem coproduct_pullbackComp_hom_fst {Z Y B : Scheme} (g : Z ⟶ Y)
    (a : Y ⟶ B) (V : Over B) :
    ((Over.pullbackComp g a).hom.app V).left ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      pullback.fst V.hom (g ≫ a) := by
  have h := congrArg (fun k => k.left) (conjugateEquiv_counit
    (Over.mapPullbackAdj (g ≫ a))
    ((Over.mapPullbackAdj g).comp (Over.mapPullbackAdj a))
    (Over.mapComp g a).inv V)
  simpa [Over.pullbackComp, conjugateIsoEquiv, Adjunction.comp_counit_app] using h
/-- The inverse iterated-pullback comparison preserves the original projection. -/
@[reassoc] theorem coproduct_pullbackComp_inv_fst {Z Y B : Scheme} (g : Z ⟶ Y)
    (a : Y ⟶ B) (V : Over B) :
    ((Over.pullbackComp g a).inv.app V).left ≫ pullback.fst V.hom (g ≫ a) =
      pullback.fst _ _ ≫ pullback.fst V.hom a := by
  rw [← coproduct_pullbackComp_hom_fst g a V]
  simp only [← Category.assoc, ← Over.comp_left, ← NatTrans.comp_app,
    Iso.inv_hom_id, NatTrans.id_app, Over.id_left, Category.id_comp]
/-- Pulling back a slice morphism commutes with projection to its target scheme. -/
@[reassoc] theorem coproduct_pullHom_fst {Z Y A B : Scheme}
    {V : Over A} {W : Over B} {a : Y ⟶ A} {b : Y ⟶ B}
    (φ : (Over.pullback a).obj V ⟶ (Over.pullback b).obj W) (g : Z ⟶ Y) :
    (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := overPseudofunctor)
      φ g (g ≫ a) (g ≫ b)).left ≫ pullback.fst W.hom (g ≫ b) =
    ((Over.pullbackComp g a).hom.app V).left ≫
      pullback.fst (pullback.snd V.hom a) g ≫ φ.left ≫ pullback.fst W.hom b := by
  simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom,
    Pseudofunctor.mapComp'_eq_mapComp]
  change ((Over.pullbackComp g a).hom.app V).left ≫
    ((Over.pullback g).map φ).left ≫ ((Over.pullbackComp g b).inv.app W).left ≫ _ = _
  rw [coproduct_pullbackComp_inv_fst]
  simp [Over.pullback_map_left, Category.assoc]
/-- The same underlying source map gives the same target map before and after base change. -/
theorem coproduct_pullHom_section {T Z Y A B : Scheme}
    {V : Over A} {W : Over B} {a : Y ⟶ A} {b : Y ⟶ B}
    (φ : (Over.pullback a).obj V ⟶ (Over.pullback b).obj W) (g : Z ⟶ Y)
    (ga : Z ⟶ A) (gb : Z ⟶ B) (hga : g ≫ a = ga) (hgb : g ≫ b = gb)
    (l : T ⟶ pullback V.hom a) (n : T ⟶ pullback V.hom ga)
    (hbase : n ≫ pullback.snd V.hom ga ≫ g = l ≫ pullback.snd V.hom a)
    (hfst : n ≫ pullback.fst V.hom ga = l ≫ pullback.fst V.hom a) :
    n ≫ (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := overPseudofunctor)
      φ g ga gb hga hgb).left ≫ pullback.fst W.hom gb =
    l ≫ φ.left ≫ pullback.fst W.hom b := by
  subst ga gb
  let e : pullback V.hom (g ≫ a) ⟶ pullback (pullback.snd V.hom a) g :=
    ((Over.pullbackComp g a).hom.app V).left
  have he : e ≫ pullback.fst (pullback.snd V.hom a) g ≫ pullback.fst V.hom a =
      pullback.fst V.hom (g ≫ a) := coproduct_pullbackComp_hom_fst g a V
  have heq : n ≫ e ≫ pullback.fst (pullback.snd V.hom a) g = l := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, he] using hfst
    · have hw := Over.w ((Over.pullbackComp g a).hom.app V)
      change e ≫ pullback.snd (pullback.snd V.hom a) g =
        pullback.snd V.hom (g ≫ a) at hw
      simpa only [Category.assoc, pullback.condition, reassoc_of% hw] using hbase
  have h := congrArg (n ≫ ·) (coproduct_pullHom_fst φ g)
  change n ≫ _ = n ≫ e ≫ pullback.fst (pullback.snd V.hom a) g ≫
    φ.left ≫ pullback.fst W.hom b at h
  exact h.trans (by
    have h' := congrArg (· ≫ φ.left ≫ pullback.fst W.hom b) heq
    simpa only [Category.assoc] using h')

variable {I : Type v} [Small.{u} I] {S : Scheme.{u}}
variable (X : I → Scheme.{u}) (f : ∀ i, X i ⟶ S)

/-- The coproduct family regarded as a family indexed by `PUnit`. -/
abbrev coproductFamily : PUnit.{1} → Scheme.{u} :=
  fun _ ↦ ∐ X

/-- The family indexed by `PUnit` whose sole map is `Sigma.desc f`. -/
abbrev coproductArrow : ∀ p : PUnit.{1}, coproductFamily X p ⟶ S :=
  fun _ ↦ Sigma.desc f

/-- The coproduct injection triangles used to restrict descent data along the family. -/
theorem coproductInjection_fac (i : I) :
    Sigma.ι X i ≫ coproductArrow X f PUnit.unit = f i ≫ 𝟙 S := by
  simp only [coproductArrow, Sigma.ι_desc, Category.comp_id]

/-- Restriction along all coproduct injections, from descent data for `Sigma.desc f` to descent
data for the original family. -/
noncomputable def restrictCoproduct :
    DescentData (coproductFamily X) (coproductArrow X f) ⥤ DescentData X f :=
  Pseudofunctor.DescentData.pullFunctor overPseudofunctor
    (coproductInjection_fac X f)

/-- The object over `∐ X` obtained by taking the coproduct of the component objects of a descent
datum. -/
noncomputable def assembledObject (D : DescentData X f) : Over (∐ X) :=
  Over.mk (Sigma.desc fun i ↦ (D.obj i).hom ≫ Sigma.ι X i)

/-- The coproduct of the underlying component maps of a morphism of descent data. -/
noncomputable def assembledMapLeft {D E : DescentData X f} (ψ : D ⟶ E) :
    (∐ fun i ↦ (D.obj i).left) ⟶ ∐ fun i ↦ (E.obj i).left :=
  CategoryTheory.Limits.Sigma.map fun i ↦ (ψ.hom i).left

/-- The componentwise coproduct map respects the structure maps of assembled objects. -/
theorem assembledObjectMap_fac {D E : DescentData X f} (ψ : D ⟶ E) :
    assembledMapLeft X f ψ ≫ (assembledObject X f E).hom =
      (assembledObject X f D).hom := by
  apply Sigma.hom_ext
  intro i
  simp only [assembledMapLeft, assembledObject, Over.mk_left, Over.mk_hom,
    Sigma.ι_map_assoc, Sigma.ι_desc, Category.assoc]
  rw [← Category.assoc, Over.w]

/-- A componentwise morphism of descent data induces a morphism between their assembled objects
over `∐ X`. -/
noncomputable def assembledObjectMap {D E : DescentData X f} (ψ : D ⟶ E) :
    assembledObject X f D ⟶ assembledObject X f E :=
  Over.homMk (assembledMapLeft X f ψ) (assembledObjectMap_fac X f ψ)

/-- The assembled object map induced by an identity morphism is the identity. -/
theorem assembledObjectMap_id (D : DescentData X f) :
    assembledObjectMap X f (𝟙 D) = 𝟙 (assembledObject X f D) := by
  apply Over.OverMorphism.ext
  exact Sigma.map_id

/-- Assembled object maps preserve composition. -/
theorem assembledObjectMap_comp {D E F : DescentData X f} (ψ : D ⟶ E) (χ : E ⟶ F) :
    assembledObjectMap X f (ψ ≫ χ) =
      assembledObjectMap X f ψ ≫ assembledObjectMap X f χ := by
  apply Over.OverMorphism.ext
  exact (Sigma.map_comp_map (fun i ↦ (ψ.hom i).left) (fun i ↦ (χ.hom i).left)).symm

/-- The cover used to define the assembled comparison map: first select a component of the
assembled source object, then a component of the target coproduct. -/
noncomputable def assembledHomCover (D : DescentData X f) {Y : Scheme.{u}}
    (a b : Y ⟶ ∐ X) :
    Scheme.OpenCover (pullback (assembledObject X f D).hom a) :=
  let sourceCover :=
    (AlgebraicGeometry.sigmaOpenCover (fun i ↦ (D.obj i).left)).pullback₁
      (pullback.fst (assembledObject X f D).hom a)
  sourceCover.bind fun i ↦
    (AlgebraicGeometry.sigmaOpenCover X).pullback₁
      (sourceCover.f i ≫ pullback.snd (assembledObject X f D).hom a ≫ b)

/-- The map from a member of `assembledHomCover` to its selected source component. -/
noncomputable def assembledHomCoverToSourceComponent (D : DescentData X f)
    {Y : Scheme.{u}} (a b : Y ⟶ ∐ X) (ij : (assembledHomCover X f D a b).I₀) :
    (assembledHomCover X f D a b).X ij ⟶ (D.obj ij.1).left :=
  let componentCover := AlgebraicGeometry.sigmaOpenCover (fun i ↦ (D.obj i).left)
  let sourceCover :=
    componentCover.pullback₁
      (pullback.fst (assembledObject X f D).hom a)
  let targetCover :=
    (AlgebraicGeometry.sigmaOpenCover X).pullback₁
      (sourceCover.f ij.1 ≫ pullback.snd (assembledObject X f D).hom a ≫ b)
  targetCover.f ij.2 ≫ AlgebraicGeometry.Scheme.Cover.pullbackHom componentCover
    (pullback.fst (assembledObject X f D).hom a) ij.1

/-- The map from a member of `assembledHomCover` to the selected target component `X j`. -/
noncomputable def assembledHomCoverToTargetBase (D : DescentData X f)
    {Y : Scheme.{u}} (a b : Y ⟶ ∐ X) (ij : (assembledHomCover X f D a b).I₀) :
    (assembledHomCover X f D a b).X ij ⟶ X ij.2 :=
  let sourceCover :=
    (AlgebraicGeometry.sigmaOpenCover (fun i ↦ (D.obj i).left)).pullback₁
      (pullback.fst (assembledObject X f D).hom a)
  let componentCover := AlgebraicGeometry.sigmaOpenCover X
  let targetCover :=
    componentCover.pullback₁
      (sourceCover.f ij.1 ≫ pullback.snd (assembledObject X f D).hom a ≫ b)
  (AlgebraicGeometry.Scheme.Cover.pullbackHom componentCover
    (sourceCover.f ij.1 ≫ pullback.snd (assembledObject X f D).hom a ≫ b) ij.2 :
      targetCover.X ij.2 ⟶ X ij.2)

/-- The map from a member of `assembledHomCover` to the common test scheme. -/
noncomputable def assembledHomCoverToBase (D : DescentData X f)
    {Y : Scheme.{u}} (a b : Y ⟶ ∐ X) (ij : (assembledHomCover X f D a b).I₀) :
    (assembledHomCover X f D a b).X ij ⟶ Y :=
  (assembledHomCover X f D a b).f ij ≫
    pullback.snd (assembledObject X f D).hom a

/-- The selected source-component map recovers the projection to the assembled object. -/
theorem assembledHomCover_sourceComponent_fac (D : DescentData X f) {Y : Scheme.{u}}
    (a b : Y ⟶ ∐ X) (ij : (assembledHomCover X f D a b).I₀) :
    assembledHomCoverToSourceComponent X f D a b ij ≫
        Sigma.ι (fun i ↦ (D.obj i).left) ij.1 =
      (assembledHomCover X f D a b).f ij ≫
        pullback.fst (assembledObject X f D).hom a := by
  let C := AlgebraicGeometry.sigmaOpenCover (fun i ↦ (D.obj i).left)
  let U := C.pullback₁ (pullback.fst (assembledObject X f D).hom a)
  let V := (AlgebraicGeometry.sigmaOpenCover X).pullback₁
    (U.f ij.1 ≫ pullback.snd (assembledObject X f D).hom a ≫ b)
  change (V.f ij.2 ≫ C.pullbackHom _ ij.1) ≫ C.f ij.1 =
    (V.f ij.2 ≫ U.f ij.1) ≫ pullback.fst (assembledObject X f D).hom a
  erw [Category.assoc, C.pullbackHom_map, Category.assoc]

/-- The selected source-component map lies over the map to `X i`. -/
theorem assembledHomCover_source_fac (D : DescentData X f) {Y : Scheme.{u}}
    (a b : Y ⟶ ∐ X) (ij : (assembledHomCover X f D a b).I₀) :
    assembledHomCoverToSourceComponent X f D a b ij ≫ (D.obj ij.1).hom ≫
        Sigma.ι X ij.1 = assembledHomCoverToBase X f D a b ij ≫ a := by
  calc
    _ = (assembledHomCoverToSourceComponent X f D a b ij ≫
        Sigma.ι (fun i ↦ (D.obj i).left) ij.1) ≫ (assembledObject X f D).hom := by
      simp [assembledObject, Category.assoc]
    _ = (assembledHomCover X f D a b).f ij ≫
        pullback.fst (assembledObject X f D).hom a ≫ (assembledObject X f D).hom := by
      rw [assembledHomCover_sourceComponent_fac, Category.assoc]
    _ = assembledHomCoverToBase X f D a b ij ≫ a := by
      rw [pullback.condition]
      rfl

/-- The selected target-base map is the component of the map to the target coproduct. -/
theorem assembledHomCover_target_fac (D : DescentData X f) {Y : Scheme.{u}}
    (a b : Y ⟶ ∐ X) (ij : (assembledHomCover X f D a b).I₀) :
    assembledHomCoverToTargetBase X f D a b ij ≫ Sigma.ι X ij.2 =
      assembledHomCoverToBase X f D a b ij ≫ b := by
  let C := AlgebraicGeometry.sigmaOpenCover (fun i ↦ (D.obj i).left)
  let U := C.pullback₁ (pullback.fst (assembledObject X f D).hom a)
  let T := AlgebraicGeometry.sigmaOpenCover X
  change T.pullbackHom (U.f ij.1 ≫ pullback.snd (assembledObject X f D).hom a ≫ b) ij.2 ≫
    T.f ij.2 = _
  rw [T.pullbackHom_map]
  rfl

/-- The selected source-component map, viewed as a map to `X i`. -/
noncomputable def assembledHomCoverToSourceBase (D : DescentData X f)
    {Y : Scheme.{u}} (a b : Y ⟶ ∐ X) (ij : (assembledHomCover X f D a b).I₀) :
    (assembledHomCover X f D a b).X ij ⟶ X ij.1 :=
  assembledHomCoverToSourceComponent X f D a b ij ≫ (D.obj ij.1).hom

/-- Both selected component maps lie over the same map to `S`, on the source side. -/
theorem assembledHomCoverToSourceBase_fac (D : DescentData X f)
    {Y : Scheme.{u}} (q : Y ⟶ S) (a b : Y ⟶ ∐ X)
    (ha : a ≫ Sigma.desc f = q) (ij : (assembledHomCover X f D a b).I₀) :
    assembledHomCoverToSourceBase X f D a b ij ≫ f ij.1 =
      assembledHomCoverToBase X f D a b ij ≫ q := by
  calc
    assembledHomCoverToSourceBase X f D a b ij ≫ f ij.1 =
        (assembledHomCoverToSourceComponent X f D a b ij ≫
          (D.obj ij.1).hom ≫ Sigma.ι X ij.1) ≫ Sigma.desc f := by
      simp [assembledHomCoverToSourceBase, Category.assoc]
    _ = assembledHomCoverToBase X f D a b ij ≫ q := by
      rw [assembledHomCover_source_fac, Category.assoc, ha]

/-- Both selected component maps lie over the same map to `S`, on the target side. -/
theorem assembledHomCoverToTargetBase_fac (D : DescentData X f)
    {Y : Scheme.{u}} (q : Y ⟶ S) (a b : Y ⟶ ∐ X)
    (hb : b ≫ Sigma.desc f = q) (ij : (assembledHomCover X f D a b).I₀) :
    assembledHomCoverToTargetBase X f D a b ij ≫ f ij.2 =
      assembledHomCoverToBase X f D a b ij ≫ q := by
  calc
    assembledHomCoverToTargetBase X f D a b ij ≫ f ij.2 =
        (assembledHomCoverToTargetBase X f D a b ij ≫ Sigma.ι X ij.2) ≫
          Sigma.desc f := by simp [Category.assoc]
    _ = assembledHomCoverToBase X f D a b ij ≫ q := by
      rw [assembledHomCover_target_fac, Category.assoc, hb]

/-- The canonical section from a member of `assembledHomCover` to the pullback of its selected
source component. -/
noncomputable def assembledHomLocalSourceLift (D : DescentData X f)
    {Y : Scheme.{u}} (a b : Y ⟶ ∐ X) (ij : (assembledHomCover X f D a b).I₀) :
    (assembledHomCover X f D a b).X ij ⟶
      pullback (D.obj ij.1).hom (assembledHomCoverToSourceBase X f D a b ij) :=
  pullback.lift (assembledHomCoverToSourceComponent X f D a b ij) (𝟙 _)
    (Category.id_comp _).symm

/-- On a member of `assembledHomCover`, apply the original pairwise descent comparison and
project to the selected target component. -/
noncomputable def assembledHomLocalToTargetComponent (D : DescentData X f)
    {Y : Scheme.{u}} (q : Y ⟶ S) (a b : Y ⟶ ∐ X)
    (ha : a ≫ Sigma.desc f = q) (hb : b ≫ Sigma.desc f = q)
    (ij : (assembledHomCover X f D a b).I₀) :
    (assembledHomCover X f D a b).X ij ⟶ (D.obj ij.2).left :=
  assembledHomLocalSourceLift X f D a b ij ≫
    (D.hom (assembledHomCoverToBase X f D a b ij ≫ q)
      (assembledHomCoverToSourceBase X f D a b ij)
      (assembledHomCoverToTargetBase X f D a b ij)
      (assembledHomCoverToSourceBase_fac X f D q a b ha ij)
      (assembledHomCoverToTargetBase_fac X f D q a b hb ij)).left ≫
    pullback.fst (D.obj ij.2).hom (assembledHomCoverToTargetBase X f D a b ij)

/-- The local comparison lands over the target map to the coproduct. -/
theorem assembledHomLocalToTargetComponent_fac (D : DescentData X f)
    {Y : Scheme.{u}} (q : Y ⟶ S) (a b : Y ⟶ ∐ X)
    (ha : a ≫ Sigma.desc f = q) (hb : b ≫ Sigma.desc f = q)
    (ij : (assembledHomCover X f D a b).I₀) :
    assembledHomLocalToTargetComponent X f D q a b ha hb ij ≫
        Sigma.ι (fun i ↦ (D.obj i).left) ij.2 ≫ (assembledObject X f D).hom =
      assembledHomCoverToBase X f D a b ij ≫ b := by
  have h := Over.w (D.hom (assembledHomCoverToBase X f D a b ij ≫ q)
    (assembledHomCoverToSourceBase X f D a b ij)
    (assembledHomCoverToTargetBase X f D a b ij)
    (assembledHomCoverToSourceBase_fac X f D q a b ha ij)
    (assembledHomCoverToTargetBase_fac X f D q a b hb ij))
  change _ ≫ pullback.snd _ _ = pullback.snd _ _ at h
  simp only [Quiver.Hom.toLoc, Quiver.Hom.unop_op] at h
  simp only [assembledHomLocalToTargetComponent, assembledObject, Over.mk_hom,
    Category.assoc, Sigma.ι_desc]
  rw [pullback.condition_assoc]
  erw [reassoc_of% h]
  simp only [assembledHomLocalSourceLift, pullback.lift_snd_assoc, Category.id_comp]
  exact assembledHomCover_target_fac X f D a b ij

/-- The local comparison map between the two pullbacks of the assembled object. -/
noncomputable def assembledHomLocal (D : DescentData X f)
    {Y : Scheme.{u}} (q : Y ⟶ S) (a b : Y ⟶ ∐ X)
    (ha : a ≫ Sigma.desc f = q) (hb : b ≫ Sigma.desc f = q)
    (ij : (assembledHomCover X f D a b).I₀) :
    (assembledHomCover X f D a b).X ij ⟶ pullback (assembledObject X f D).hom b :=
  pullback.lift
    (assembledHomLocalToTargetComponent X f D q a b ha hb ij ≫
      Sigma.ι (fun i ↦ (D.obj i).left) ij.2)
    (assembledHomCoverToBase X f D a b ij)
    (assembledHomLocalToTargetComponent_fac X f D q a b ha hb ij)

/-- The local comparison maps agree on overlaps of `assembledHomCover`. -/
theorem assembledHomLocal_compat (D : DescentData X f)
    {Y : Scheme.{u}} (q : Y ⟶ S) (a b : Y ⟶ ∐ X)
    (ha : a ≫ Sigma.desc f = q) (hb : b ≫ Sigma.desc f = q) :
    ∀ ij kl,
      pullback.fst ((assembledHomCover X f D a b).f ij)
          ((assembledHomCover X f D a b).f kl) ≫
        assembledHomLocal X f D q a b ha hb ij =
      pullback.snd ((assembledHomCover X f D a b).f ij)
          ((assembledHomCover X f D a b).f kl) ≫
        assembledHomLocal X f D q a b ha hb kl := by
  classical
  intro ij kl
  by_cases hi : ij.1 = kl.1
  · by_cases hj : ij.2 = kl.2
    · have h : ij = kl := Sigma.ext hi (heq_of_eq hj)
      subst kl
      have h : pullback.fst ((assembledHomCover X f D a b).f ij)
          ((assembledHomCover X f D a b).f ij) = pullback.snd _ _ :=
        (cancel_mono ((assembledHomCover X f D a b).f ij)).mp pullback.condition
      rw [h]
    · have h :
          (pullback.fst ((assembledHomCover X f D a b).f ij)
            ((assembledHomCover X f D a b).f kl) ≫
              assembledHomCoverToTargetBase X f D a b ij) ≫ Sigma.ι X ij.2 =
          (pullback.snd ((assembledHomCover X f D a b).f ij)
            ((assembledHomCover X f D a b).f kl) ≫
              assembledHomCoverToTargetBase X f D a b kl) ≫ Sigma.ι X kl.2 := by
        simp only [Category.assoc, assembledHomCover_target_fac,
          assembledHomCoverToBase]
        simp only [← Category.assoc, pullback.condition]
      letI := AlgebraicGeometry.isEmpty_of_commSq_sigmaι_of_ne (g := X) (CommSq.mk h) hj
      exact (AlgebraicGeometry.isInitialOfIsEmpty).hom_ext _ _
  · have h :
        (pullback.fst ((assembledHomCover X f D a b).f ij)
          ((assembledHomCover X f D a b).f kl) ≫
            assembledHomCoverToSourceComponent X f D a b ij) ≫
              Sigma.ι (fun i ↦ (D.obj i).left) ij.1 =
        (pullback.snd ((assembledHomCover X f D a b).f ij)
          ((assembledHomCover X f D a b).f kl) ≫
            assembledHomCoverToSourceComponent X f D a b kl) ≫
              Sigma.ι (fun i ↦ (D.obj i).left) kl.1 := by
      simp only [Category.assoc, assembledHomCover_sourceComponent_fac]
      simp only [← Category.assoc, pullback.condition]
    letI := AlgebraicGeometry.isEmpty_of_commSq_sigmaι_of_ne
      (g := fun i : I ↦ (D.obj i).left) (CommSq.mk h) hi
    exact (AlgebraicGeometry.isInitialOfIsEmpty).hom_ext _ _

/-- The underlying assembled comparison morphism, obtained by gluing the original pairwise
comparison maps over all pairs of coproduct components. -/
noncomputable def assembledHomLeft (D : DescentData X f)
    {Y : Scheme.{u}} (q : Y ⟶ S) (a b : Y ⟶ ∐ X)
    (ha : a ≫ Sigma.desc f = q) (hb : b ≫ Sigma.desc f = q) :
    pullback (assembledObject X f D).hom a ⟶ pullback (assembledObject X f D).hom b :=
  AlgebraicGeometry.Scheme.Cover.glueMorphisms (assembledHomCover X f D a b)
    (assembledHomLocal X f D q a b ha hb)
    (assembledHomLocal_compat X f D q a b ha hb)

/-- The assembled comparison morphism is a morphism over the common test scheme. -/
theorem assembledHomLeft_fac (D : DescentData X f)
    {Y : Scheme.{u}} (q : Y ⟶ S) (a b : Y ⟶ ∐ X)
    (ha : a ≫ Sigma.desc f = q) (hb : b ≫ Sigma.desc f = q) :
    assembledHomLeft X f D q a b ha hb ≫ pullback.snd (assembledObject X f D).hom b =
      pullback.snd (assembledObject X f D).hom a := by
  apply (assembledHomCover X f D a b).hom_ext
  intro ij
  simp only [assembledHomLeft, Scheme.Cover.ι_glueMorphisms_assoc,
    assembledHomLocal, pullback.lift_snd, assembledHomCoverToBase, Category.assoc]

/-- The descent comparison between two pullbacks of an assembled object. -/
noncomputable def assembledHom (D : DescentData X f)
    {Y : Scheme.{u}} (q : Y ⟶ S) (a b : Y ⟶ ∐ X)
    (ha : a ≫ Sigma.desc f = q) (hb : b ≫ Sigma.desc f = q) :
    (overPseudofunctor.map a.op.toLoc).toFunctor.obj (assembledObject X f D) ⟶
      (overPseudofunctor.map b.op.toLoc).toFunctor.obj (assembledObject X f D) :=
  Over.homMk (assembledHomLeft X f D q a b ha hb)
    (assembledHomLeft_fac X f D q a b ha hb)

/-- On any test scheme, the assembled comparison is computed by the selected pair of
component descent maps. -/
theorem assembledHomLeft_section (D : DescentData X f) {Y Z : Scheme.{u}}
    (q : Y ⟶ S) (a b : Y ⟶ ∐ X) (ha : a ≫ Sigma.desc f = q)
    (hb : b ≫ Sigma.desc f = q) {i j : I}
    (l : Z ⟶ pullback (assembledObject X f D).hom a)
    (q' : Z ⟶ S) (a' : Z ⟶ X i) (b' : Z ⟶ X j)
    (ha' : a' ≫ f i = q') (hb' : b' ≫ f j = q')
    (hq : l ≫ pullback.snd (assembledObject X f D).hom a ≫ q = q')
    (s : Z ⟶ (D.obj i).left) (hs : s ≫ (D.obj i).hom = a')
    (hsl : s ≫ Sigma.ι (fun k ↦ (D.obj k).left) i =
      l ≫ pullback.fst (assembledObject X f D).hom a)
    (hbl : b' ≫ Sigma.ι X j = l ≫ pullback.snd (assembledObject X f D).hom a ≫ b) :
    l ≫ assembledHomLeft X f D q a b ha hb ≫ pullback.fst (assembledObject X f D).hom b =
      pullback.lift s (𝟙 Z) (by simpa using hs) ≫
        (D.hom q' a' b' ha' hb').left ≫ pullback.fst (D.obj j).hom b' ≫
          Sigma.ι (fun k ↦ (D.obj k).left) j := by
  let C := AlgebraicGeometry.sigmaOpenCover (fun k ↦ (D.obj k).left)
  let U := C.pullback₁ (pullback.fst (assembledObject X f D).hom a)
  let p : Z ⟶ U.X i := pullback.lift l s hsl.symm
  have hp : p ≫ U.f i = l := pullback.lift_fst _ _ _
  let k : Z ⟶ (assembledHomCover X f D a b).X ⟨i, j⟩ :=
    pullback.lift p b' (by
      change p ≫ U.f i ≫ pullback.snd _ _ ≫ b = b' ≫ Sigma.ι X j
      rw [← Category.assoc p, hp]
      exact hbl.symm)
  have hkl : k ≫ (assembledHomCover X f D a b).f ⟨i, j⟩ = l := by
    change k ≫ pullback.fst _ _ ≫ pullback.fst _ _ = l
    simp only [k, pullback.lift_fst_assoc]
    exact hp
  have hks : k ≫ assembledHomCoverToSourceComponent X f D a b ⟨i, j⟩ = s := by
    change k ≫ pullback.fst _ _ ≫ pullback.snd _ _ = s
    simp only [k, pullback.lift_fst_assoc]
    exact pullback.lift_snd _ _ _
  have hkt : k ≫ assembledHomCoverToTargetBase X f D a b ⟨i, j⟩ = b' := by
    exact pullback.lift_snd _ _ _
  have hkg : k ≫ assembledHomCoverToBase X f D a b ⟨i, j⟩ =
      l ≫ pullback.snd (assembledObject X f D).hom a := by
    simpa only [assembledHomCoverToBase, ← Category.assoc] using
      congrArg (· ≫ pullback.snd (assembledObject X f D).hom a) hkl
  have hka : k ≫ assembledHomCoverToSourceBase X f D a b ⟨i, j⟩ = a' := by
    simpa only [assembledHomCoverToSourceBase, ← Category.assoc, hks] using hs
  let n : Z ⟶ pullback (D.obj i).hom a' := pullback.lift s (𝟙 Z) (by simpa using hs)
  let m : Z ⟶ pullback (D.obj i).hom
      (assembledHomCoverToSourceBase X f D a b ⟨i, j⟩) :=
    k ≫ assembledHomLocalSourceLift X f D a b ⟨i, j⟩
  have hbase : n ≫ pullback.snd (D.obj i).hom a' ≫ k =
      m ≫ pullback.snd (D.obj i).hom
        (assembledHomCoverToSourceBase X f D a b ⟨i, j⟩) := by
    simp only [n, m, Category.assoc, pullback.lift_snd_assoc, Category.id_comp,
      assembledHomLocalSourceLift, pullback.lift_snd, Category.comp_id]
  have hfst : n ≫ pullback.fst (D.obj i).hom a' =
      m ≫ pullback.fst (D.obj i).hom
        (assembledHomCoverToSourceBase X f D a b ⟨i, j⟩) := by
    simpa only [n, m, Category.assoc, pullback.lift_fst, assembledHomLocalSourceLift,
      pullback.lift_fst] using hks.symm
  have h := coproduct_pullHom_section
    (D.hom (assembledHomCoverToBase X f D a b ⟨i, j⟩ ≫ q)
      (assembledHomCoverToSourceBase X f D a b ⟨i, j⟩)
      (assembledHomCoverToTargetBase X f D a b ⟨i, j⟩)
      (assembledHomCoverToSourceBase_fac X f D q a b ha ⟨i, j⟩)
      (assembledHomCoverToTargetBase_fac X f D q a b hb ⟨i, j⟩))
    k a' b' hka hkt m n hbase hfst
  rw [D.pullHom_hom k (assembledHomCoverToBase X f D a b ⟨i, j⟩ ≫ q) q'
    (by rw [← Category.assoc, hkg]; exact hq)
    (assembledHomCoverToSourceBase X f D a b ⟨i, j⟩)
    (assembledHomCoverToTargetBase X f D a b ⟨i, j⟩)
    (assembledHomCoverToSourceBase_fac X f D q a b ha ⟨i, j⟩)
    (assembledHomCoverToTargetBase_fac X f D q a b hb ⟨i, j⟩) a' b' hka hkt] at h
  rw [← hkl, Category.assoc, assembledHomLeft, Scheme.Cover.ι_glueMorphisms_assoc]
  simpa only [assembledHomLocal, pullback.lift_fst, assembledHomLocalToTargetComponent,
    Category.assoc, n, m, Quiver.Hom.toLoc, Quiver.Hom.unop_op] using congrArg (· ≫ Sigma.ι (fun k ↦ (D.obj k).left) j) h.symm
/-- The assembled comparison maps commute with further pullback. -/
theorem assembledHom_pull_source_fac
    {Y' Y : Scheme.{u}} (g : Y' ⟶ Y) (q : Y ⟶ S) (q' : Y' ⟶ S)
    (hq : g ≫ q = q') (a : Y ⟶ ∐ X) (ha : a ≫ Sigma.desc f = q)
    (ga : Y' ⟶ ∐ X)
    (hga : g ≫ a = ga) : ga ≫ Sigma.desc f = q' := by
  rw [← hga, Category.assoc, ha, hq]

/-- The assembled comparison maps commute with further pullback. -/
theorem assembledHom_pull (D : DescentData X f)
    {Y' Y : Scheme.{u}} (g : Y' ⟶ Y) (q : Y ⟶ S) (q' : Y' ⟶ S)
    (hq : g ≫ q = q') (a b : Y ⟶ ∐ X) (ha : a ≫ Sigma.desc f = q)
    (hb : b ≫ Sigma.desc f = q) (ga gb : Y' ⟶ ∐ X)
    (hga : g ≫ a = ga) (hgb : g ≫ b = gb) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := overPseudofunctor)
        (assembledHom X f D q a b ha hb) g ga gb =
      assembledHom X f D q' ga gb
        (assembledHom_pull_source_fac X f g q q' hq a ha ga hga)
        (assembledHom_pull_source_fac X f g q q' hq b hb gb hgb) := by
  let hgaS := assembledHom_pull_source_fac X f g q q' hq a ha ga hga
  let hgbS := assembledHom_pull_source_fac X f g q q' hq b hb gb hgb
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · apply (assembledHomCover X f D ga gb).hom_ext
    intro ij
    let l : (assembledHomCover X f D ga gb).X ij ⟶
        pullback (assembledObject X f D).hom ga := (assembledHomCover X f D ga gb).f ij
    let G := assembledHomCoverToBase X f D ga gb ij
    let s := assembledHomCoverToSourceComponent X f D ga gb ij
    let A := assembledHomCoverToSourceBase X f D ga gb ij
    let B := assembledHomCoverToTargetBase X f D ga gb ij
    let p : (assembledHomCover X f D ga gb).X ij ⟶
        pullback (assembledObject X f D).hom a :=
      pullback.lift (l ≫ pullback.fst _ _) (G ≫ g) (by
        change l ≫ pullback.fst _ _ ≫ (assembledObject X f D).hom = (G ≫ g) ≫ a
        rw [pullback.condition, Category.assoc, hga]
        rfl)
    have hp := coproduct_pullHom_section (assembledHom X f D q a b ha hb) g ga gb
      hga hgb p l
      (by simp only [Quiver.Hom.toLoc, Quiver.Hom.unop_op, p, pullback.lift_snd]; rfl)
      (by simp only [Quiver.Hom.toLoc, Quiver.Hom.unop_op, p, pullback.lift_fst])
    have hqZ : p ≫ pullback.snd (assembledObject X f D).hom a ≫ q = G ≫ q' := by
      simp only [p, pullback.lift_snd_assoc, Category.assoc, hq]
    have hsZ : s ≫ Sigma.ι (fun k ↦ (D.obj k).left) ij.1 =
        p ≫ pullback.fst (assembledObject X f D).hom a := by
      simpa only [p, pullback.lift_fst] using assembledHomCover_sourceComponent_fac X f D ga gb ij
    have hbZ : B ≫ Sigma.ι X ij.2 =
        p ≫ pullback.snd (assembledObject X f D).hom a ≫ b := by
      simpa only [p, pullback.lift_snd_assoc, Category.assoc, hgb] using
        assembledHomCover_target_fac X f D ga gb ij
    have hs := assembledHomLeft_section X f D q a b ha hb p (G ≫ q') A B
      (assembledHomCoverToSourceBase_fac X f D q' ga gb hgaS ij)
      (assembledHomCoverToTargetBase_fac X f D q' ga gb hgbS ij)
      hqZ s rfl hsZ hbZ
    change l ≫ (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := overPseudofunctor)
      (assembledHom X f D q a b ha hb) g ga gb hga hgb).left ≫
        pullback.fst (assembledObject X f D).hom gb =
      l ≫ assembledHomLeft X f D q' ga gb hgaS hgbS ≫ pullback.fst _ _
    refine hp.trans (hs.trans ?_)
    dsimp only [l]
    rw [assembledHomLeft, Scheme.Cover.ι_glueMorphisms_assoc]
    simp only [assembledHomLocal, pullback.lift_fst, assembledHomLocalToTargetComponent,
      assembledHomLocalSourceLift]
    rfl
  · have hw := Over.w (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := overPseudofunctor)
      (assembledHom X f D q a b ha hb) g ga gb hga hgb)
    change _ ≫ pullback.snd _ _ = pullback.snd _ _ at hw
    exact hw.trans (assembledHomLeft_fac X f D q' ga gb hgaS hgbS).symm

/-- A comparison along equal maps to one component preserves the object projection. -/
theorem hom_left_fst_of_eq (D : DescentData X f) {Y Z : Scheme.{u}} (q : Y ⟶ S)
    {i : I} (a b : Y ⟶ X i) (ha : a ≫ f i = q) (hb : b ≫ f i = q)
    (hab : a = b) (l : Z ⟶ pullback (D.obj i).hom a) :
    l ≫ (D.hom q a b ha hb).left ≫ pullback.fst (D.obj i).hom b =
      l ≫ pullback.fst (D.obj i).hom a := by
  subst b
  rw [D.hom_self q a ha]
  change l ≫ 𝟙 (pullback (D.obj i).hom a) ≫ pullback.fst (D.obj i).hom a = _
  simp only [Category.id_comp]

/-- The assembled comparison for two equal component maps is the identity. -/
theorem assembledHom_self (D : DescentData X f) {Y : Scheme.{u}}
    (q : Y ⟶ S) (a : Y ⟶ ∐ X) (ha : a ≫ Sigma.desc f = q) :
    assembledHom X f D q a a ha ha = 𝟙 _ := by
  apply Over.OverMorphism.ext
  change assembledHomLeft X f D q a a ha ha = 𝟙 _
  apply (assembledHomCover X f D a a).hom_ext
  intro ij
  rw [assembledHomLeft, Scheme.Cover.ι_glueMorphisms]
  rcases ij with ⟨i, j⟩
  have h : assembledHomCoverToSourceBase X f D a a ⟨i, j⟩ ≫ Sigma.ι X i =
      assembledHomCoverToTargetBase X f D a a ⟨i, j⟩ ≫ Sigma.ι X j :=
    (assembledHomCover_source_fac X f D a a ⟨i, j⟩).trans
      (assembledHomCover_target_fac X f D a a ⟨i, j⟩).symm
  classical
  by_cases hij : i = j
  · subst j
    have heq : assembledHomCoverToSourceBase X f D a a ⟨i, i⟩ =
        assembledHomCoverToTargetBase X f D a a ⟨i, i⟩ :=
      (cancel_mono (Sigma.ι X i)).mp h
    apply pullback.hom_ext
    · simp only [assembledHomLocal, pullback.lift_fst,
        assembledHomLocalToTargetComponent]
      rw [hom_left_fst_of_eq X f D _ _ _ _ _ heq]
      simp only [assembledHomLocalSourceLift, pullback.lift_fst, Category.comp_id]
      exact assembledHomCover_sourceComponent_fac X f D a a ⟨i, i⟩
    · simp only [assembledHomLocal, pullback.lift_snd,
        Category.comp_id, assembledHomCoverToBase]
  · letI := AlgebraicGeometry.isEmpty_of_commSq_sigmaι_of_ne (g := X) (CommSq.mk h) hij
    exact (AlgebraicGeometry.isInitialOfIsEmpty).hom_ext _ _

/-- The assembled comparison maps satisfy the cocycle law. -/
theorem assembledHom_comp (D : DescentData X f) {Y : Scheme.{u}}
    (q : Y ⟶ S) (a b c : Y ⟶ ∐ X) (ha : a ≫ Sigma.desc f = q)
    (hb : b ≫ Sigma.desc f = q) (hc : c ≫ Sigma.desc f = q) :
    assembledHom X f D q a b ha hb ≫ assembledHom X f D q b c hb hc =
      assembledHom X f D q a c ha hc := sorry

/-- Assemble a family-indexed descent datum by taking the coproduct of its component objects and
gluing the pairwise comparison morphisms on coproduct summands. -/
noncomputable def assembleCoproductObj (D : DescentData X f) :
    DescentData (coproductFamily X) (coproductArrow X f) where
  obj _ := assembledObject X f D
  hom _ q _ _ a b ha hb := assembledHom X f D q a b ha hb
  pullHom_hom _ _ g q q' hq _ _ a b ha hb ga gb hga hgb :=
    assembledHom_pull X f D g q q' hq a b ha hb ga gb hga hgb
  hom_self _ q _ a ha := assembledHom_self X f D q a ha
  hom_comp _ q _ _ _ a b c ha hb hc := assembledHom_comp X f D q a b c ha hb hc

/-- Componentwise coproduct maps commute with the assembled descent comparisons. -/
theorem assembledHom_naturality {D E : DescentData X f} (ψ : D ⟶ E)
    {Y : Scheme.{u}} (q : Y ⟶ S) (a b : Y ⟶ ∐ X)
    (ha : a ≫ Sigma.desc f = q) (hb : b ≫ Sigma.desc f = q) :
    (overPseudofunctor.map a.op.toLoc).toFunctor.map (assembledObjectMap X f ψ) ≫
        assembledHom X f E q a b ha hb =
      assembledHom X f D q a b ha hb ≫
        (overPseudofunctor.map b.op.toLoc).toFunctor.map (assembledObjectMap X f ψ) := sorry

/-- Assemble a morphism of family-indexed descent data componentwise on coproducts. -/
noncomputable def assembleCoproductMap {D E : DescentData X f} (ψ : D ⟶ E) :
    assembleCoproductObj X f D ⟶ assembleCoproductObj X f E where
  hom _ := assembledObjectMap X f ψ
  comm _ q _ _ a b ha hb := assembledHom_naturality X f ψ q a b ha hb

/-- Assembly carries an identity morphism to an identity morphism. -/
theorem assembleCoproductMap_id (D : DescentData X f) :
    assembleCoproductMap X f (𝟙 D) = 𝟙 (assembleCoproductObj X f D) := by
  apply Pseudofunctor.DescentData.hom_ext
  intro p
  exact assembledObjectMap_id X f D

/-- Assembly carries composition to composition. -/
theorem assembleCoproductMap_comp {D E F : DescentData X f} (ψ : D ⟶ E) (χ : E ⟶ F) :
    assembleCoproductMap X f (ψ ≫ χ) =
      assembleCoproductMap X f ψ ≫ assembleCoproductMap X f χ := by
  apply Pseudofunctor.DescentData.hom_ext
  intro p
  exact assembledObjectMap_comp X f ψ χ

/-- Assemble family-indexed descent data into descent data for the coproduct morphism by taking
coproducts of component objects and morphisms and gluing the overlap comparisons. -/
noncomputable def assembleCoproduct :
    DescentData X f ⥤ DescentData (coproductFamily X) (coproductArrow X f) where
  obj D := assembleCoproductObj X f D
  map ψ := assembleCoproductMap X f ψ
  map_id D := assembleCoproductMap_id X f D
  map_comp ψ χ := assembleCoproductMap_comp X f ψ χ

/-- The sole component of an assembled descent datum is the coproduct of the original component
objects, mapped to `∐ X` by the coproduct of their structure maps. -/
theorem assembleCoproduct_obj (D : DescentData X f) (p : PUnit.{1}) :
    ((assembleCoproduct X f).obj D).obj p = assembledObject X f D := rfl

/-- On underlying schemes, assembly sends a morphism to the coproduct of its component maps. -/
theorem assembleCoproduct_map_left {D E : DescentData X f} (ψ : D ⟶ E) (p : PUnit.{1}) :
    (((assembleCoproduct X f).map ψ).hom p).left = assembledMapLeft X f ψ := rfl

/-- The canonical map from one component to the corresponding pullback of the assembled object. -/
noncomputable def unitComponentLeft (D : DescentData X f) (i : I) :
    (D.obj i).left ⟶ pullback (assembledObject X f D).hom (Sigma.ι X i) :=
  pullback.lift (Sigma.ι (fun j ↦ (D.obj j).left) i) (D.obj i).hom
    (Sigma.ι_desc (fun j ↦ (D.obj j).hom ≫ Sigma.ι X j) i)

/-- The canonical component map to the restriction of the assembled object lies over `X i`. -/
theorem unitComponentLeft_fac (D : DescentData X f) (i : I) :
    unitComponentLeft X f D i ≫ pullback.snd (assembledObject X f D).hom (Sigma.ι X i) =
      (D.obj i).hom := by
  exact pullback.lift_snd _ _ _

/-- The canonical component map from a descent datum to the restriction of its assembly. -/
noncomputable def unitComponentMap (D : DescentData X f) (i : I) :
    D.obj i ⟶ ((restrictCoproduct X f).obj ((assembleCoproduct X f).obj D)).obj i :=
  Over.homMk (unitComponentLeft X f D i) (unitComponentLeft_fac X f D i)

/-- The canonical component maps commute with every pairwise descent comparison. -/
theorem unitComponent_comm (D : DescentData X f) {Y : Scheme.{u}} (q : Y ⟶ S)
    {i j : I} (a : Y ⟶ X i) (b : Y ⟶ X j) (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    (overPseudofunctor.map a.op.toLoc).toFunctor.map (unitComponentMap X f D i) ≫
        (((restrictCoproduct X f).obj ((assembleCoproduct X f).obj D)).hom q a b ha hb) =
      D.hom q a b ha hb ≫
        (overPseudofunctor.map b.op.toLoc).toFunctor.map (unitComponentMap X f D j) := sorry

/-- The canonical morphism from a family descent datum to the restriction of its assembled
descent datum. -/
noncomputable def unitComponent (D : DescentData X f) :
    D ⟶ (assembleCoproduct X f ⋙ restrictCoproduct X f).obj D where
  hom i := unitComponentMap X f D i
  comm _ q _ _ a b ha hb := unitComponent_comm X f D q a b ha hb

/-- The cover used to define the inverse of a unit component, obtained by pulling back the
coproduct cover of the assembled object. -/
noncomputable def unitInverseCover (D : DescentData X f) (i : I) :
    Scheme.OpenCover (pullback (assembledObject X f D).hom (Sigma.ι X i)) :=
  (AlgebraicGeometry.sigmaOpenCover (fun j ↦ (D.obj j).left)).pullback₁
    (pullback.fst (assembledObject X f D).hom (Sigma.ι X i))

/-- The map from a member of `unitInverseCover` to its selected component object. -/
noncomputable def unitInverseCoverToSourceComponent (D : DescentData X f) (i j : I) :
    (unitInverseCover X f D i).X j ⟶ (D.obj j).left :=
  (AlgebraicGeometry.sigmaOpenCover (fun k ↦ (D.obj k).left)).pullbackHom
    (pullback.fst (assembledObject X f D).hom (Sigma.ι X i)) j

/-- The map from a member of `unitInverseCover` to the fixed target component. -/
noncomputable def unitInverseCoverToTargetBase (D : DescentData X f) (i j : I) :
    (unitInverseCover X f D i).X j ⟶ X i :=
  (unitInverseCover X f D i).f j ≫
    pullback.snd (assembledObject X f D).hom (Sigma.ι X i)

/-- The map from a member of `unitInverseCover` to the selected source component. -/
noncomputable def unitInverseCoverToSourceBase (D : DescentData X f) (i j : I) :
    (unitInverseCover X f D i).X j ⟶ X j :=
  unitInverseCoverToSourceComponent X f D i j ≫ (D.obj j).hom

/-- The source and target maps on a member of `unitInverseCover` have the same composite to
`S`. -/
theorem unitInverseCover_source_fac (D : DescentData X f) (i j : I) :
    unitInverseCoverToSourceBase X f D i j ≫ f j =
      unitInverseCoverToTargetBase X f D i j ≫ f i := by
  let C := AlgebraicGeometry.sigmaOpenCover (fun k ↦ (D.obj k).left)
  let U := unitInverseCover X f D i
  have h : unitInverseCoverToSourceBase X f D i j ≫ Sigma.ι X j =
      unitInverseCoverToTargetBase X f D i j ≫ Sigma.ι X i := by
    change (C.pullbackHom _ j ≫ (D.obj j).hom) ≫ Sigma.ι X j =
      (U.f j ≫ pullback.snd _ _) ≫ Sigma.ι X i
    erw [Category.assoc, ← Sigma.ι_desc (fun k ↦ (D.obj k).hom ≫ Sigma.ι X k) j,
      ← Category.assoc, C.pullbackHom_map]
    convert! congrArg (U.f j ≫ ·) (pullback.condition (f := (assembledObject X f D).hom)
        (g := Sigma.ι X i)) using 1 <;> simp only [Category.assoc]
  simpa only [Category.assoc, Sigma.ι_desc] using congrArg (· ≫ Sigma.desc f) h

/-- The canonical lift of a member of `unitInverseCover` to the pullback of its selected source
component. -/
noncomputable def unitInverseLocalSourceLift (D : DescentData X f) (i j : I) :
    (unitInverseCover X f D i).X j ⟶
      pullback (D.obj j).hom (unitInverseCoverToSourceBase X f D i j) :=
  pullback.lift (unitInverseCoverToSourceComponent X f D i j) (𝟙 _)
    (Category.id_comp _).symm

/-- The local inverse to the unit component, obtained from the original descent comparison. -/
noncomputable def unitInverseLocal (D : DescentData X f) (i j : I) :
    (unitInverseCover X f D i).X j ⟶ (D.obj i).left :=
  unitInverseLocalSourceLift X f D i j ≫
    (D.hom (unitInverseCoverToTargetBase X f D i j ≫ f i)
      (unitInverseCoverToSourceBase X f D i j)
      (unitInverseCoverToTargetBase X f D i j)
      (unitInverseCover_source_fac X f D i j) rfl).left ≫
    pullback.fst (D.obj i).hom (unitInverseCoverToTargetBase X f D i j)

/-- The local inverses to a unit component agree on overlaps. -/
theorem unitInverseLocal_compat (D : DescentData X f) (i : I) :
    ∀ j k,
      pullback.fst ((unitInverseCover X f D i).f j)
          ((unitInverseCover X f D i).f k) ≫ unitInverseLocal X f D i j =
      pullback.snd ((unitInverseCover X f D i).f j)
          ((unitInverseCover X f D i).f k) ≫ unitInverseLocal X f D i k := by
  classical
  intro j k
  by_cases hjk : j = k
  · subst k
    have h : pullback.fst ((unitInverseCover X f D i).f j)
        ((unitInverseCover X f D i).f j) = pullback.snd _ _ :=
      (cancel_mono ((unitInverseCover X f D i).f j)).mp pullback.condition
    rw [h]
  · have h :
        (pullback.fst ((unitInverseCover X f D i).f j)
          ((unitInverseCover X f D i).f k) ≫
            unitInverseCoverToSourceComponent X f D i j) ≫
              Sigma.ι (fun j ↦ (D.obj j).left) j =
        (pullback.snd ((unitInverseCover X f D i).f j)
          ((unitInverseCover X f D i).f k) ≫
            unitInverseCoverToSourceComponent X f D i k) ≫
              Sigma.ι (fun j ↦ (D.obj j).left) k := by
      dsimp [unitInverseCoverToSourceComponent, Scheme.Cover.pullbackHom]
      simp only [Category.assoc, ← pullback.condition]
      convert! congrArg (fun m ↦ m ≫ pullback.fst (assembledObject X f D).hom (Sigma.ι X i))
          (pullback.condition (f := (unitInverseCover X f D i).f j)
            (g := (unitInverseCover X f D i).f k)) using 1 <;> simp only [Category.assoc]
    letI := AlgebraicGeometry.isEmpty_of_commSq_sigmaι_of_ne
      (g := fun j : I ↦ (D.obj j).left) (CommSq.mk h) hjk
    exact (AlgebraicGeometry.isInitialOfIsEmpty).hom_ext _ _

/-- The explicit underlying inverse to a unit component, obtained by gluing its local descent
maps. -/
noncomputable def unitInverseLeft (D : DescentData X f) (i : I) :
    pullback (assembledObject X f D).hom (Sigma.ι X i) ⟶ (D.obj i).left :=
  (unitInverseCover X f D i).glueMorphisms
    (unitInverseLocal X f D i) (unitInverseLocal_compat X f D i)

/-- The underlying inverse to a unit component lies over `X i`. -/
theorem unitInverseLeft_fac (D : DescentData X f) (i : I) :
    unitInverseLeft X f D i ≫ (D.obj i).hom =
      pullback.snd (assembledObject X f D).hom (Sigma.ι X i) := by
  apply (unitInverseCover X f D i).hom_ext
  intro j
  rw [unitInverseLeft, Scheme.Cover.ι_glueMorphisms_assoc]
  have h := Over.w (D.hom (unitInverseCoverToTargetBase X f D i j ≫ f i)
    (unitInverseCoverToSourceBase X f D i j)
    (unitInverseCoverToTargetBase X f D i j)
    (unitInverseCover_source_fac X f D i j) rfl)
  change _ ≫ pullback.snd _ _ = pullback.snd _ _ at h
  simp only [Quiver.Hom.toLoc, Quiver.Hom.unop_op] at h
  simp only [unitInverseLocal, Category.assoc]
  rw [pullback.condition]
  erw [reassoc_of% h]
  simp only [unitInverseLocalSourceLift, pullback.lift_snd_assoc, Category.id_comp]
  rfl

/-- The explicit inverse of the unit component over `X i`. -/
noncomputable def unitInverseMap (D : DescentData X f) (i : I) :
    ((restrictCoproduct X f).obj ((assembleCoproduct X f).obj D)).obj i ⟶ D.obj i :=
  Over.homMk (unitInverseLeft X f D i) (unitInverseLeft_fac X f D i)

/-- On a unit-inverse chart, both base maps have the same image in the coproduct. -/
theorem unitInverseCover_base_fac (D : DescentData X f) (i j : I) :
    unitInverseCoverToSourceBase X f D i j ≫ Sigma.ι X j =
      unitInverseCoverToTargetBase X f D i j ≫ Sigma.ι X i := by
  let C := AlgebraicGeometry.sigmaOpenCover (fun k ↦ (D.obj k).left)
  let U := unitInverseCover X f D i
  change (C.pullbackHom _ j ≫ (D.obj j).hom) ≫ Sigma.ι X j =
    (U.f j ≫ pullback.snd _ _) ≫ Sigma.ι X i
  erw [Category.assoc, ← Sigma.ι_desc (fun k ↦ (D.obj k).hom ≫ Sigma.ι X k) j,
    ← Category.assoc, C.pullbackHom_map]
  convert! congrArg (U.f j ≫ ·) (pullback.condition (f := (assembledObject X f D).hom)
      (g := Sigma.ι X i)) using 1 <;> simp only [Category.assoc]

/-- The local unit inverse recovers the source point in the coproduct of component objects. -/
theorem unitInverseLocal_ι (D : DescentData X f) (i j : I) :
    unitInverseLocal X f D i j ≫ Sigma.ι (fun k ↦ (D.obj k).left) i =
      unitInverseCoverToSourceComponent X f D i j ≫
        Sigma.ι (fun k ↦ (D.obj k).left) j := by
  classical
  by_cases hji : j = i
  · subst j
    have h : unitInverseCoverToSourceBase X f D i i =
        unitInverseCoverToTargetBase X f D i i :=
      (cancel_mono (Sigma.ι X i)).mp (unitInverseCover_base_fac X f D i i)
    unfold unitInverseLocal
    rw [hom_left_fst_of_eq X f D _ _ _ _ _ h]
    simp only [unitInverseLocalSourceLift, pullback.lift_fst]
  · letI := AlgebraicGeometry.isEmpty_of_commSq_sigmaι_of_ne
      (g := X) (CommSq.mk (unitInverseCover_base_fac X f D i j)) hji
    exact (AlgebraicGeometry.isInitialOfIsEmpty).hom_ext _ _

/-- The glued unit inverse recovers the projection to the coproduct of component objects. -/
theorem unitInverseLeft_ι (D : DescentData X f) (i : I) :
    unitInverseLeft X f D i ≫ Sigma.ι (fun j ↦ (D.obj j).left) i =
      pullback.fst (assembledObject X f D).hom (Sigma.ι X i) := by
  apply (unitInverseCover X f D i).hom_ext
  intro j
  rw [unitInverseLeft, Scheme.Cover.ι_glueMorphisms_assoc, unitInverseLocal_ι]
  exact (AlgebraicGeometry.sigmaOpenCover (fun k ↦ (D.obj k).left)).pullbackHom_map
    (pullback.fst (assembledObject X f D).hom (Sigma.ι X i)) j

/-- The explicit component maps are inverse on the original component object. -/
theorem unitComponentMap_hom_inv_id (D : DescentData X f) (i : I) :
    unitComponentMap X f D i ≫ unitInverseMap X f D i = 𝟙 _ := by
  apply Over.OverMorphism.ext
  change unitComponentLeft X f D i ≫ unitInverseLeft X f D i = 𝟙 _
  apply (cancel_mono (Sigma.ι (fun j ↦ (D.obj j).left) i)).mp
  rw [Category.assoc, unitInverseLeft_ι]
  simp only [unitComponentLeft, pullback.lift_fst, Category.id_comp]

/-- The explicit component maps are inverse on the restricted assembled object. -/
theorem unitComponentMap_inv_hom_id (D : DescentData X f) (i : I) :
    unitInverseMap X f D i ≫ unitComponentMap X f D i = 𝟙 _ := by
  apply Over.OverMorphism.ext
  change unitInverseLeft X f D i ≫ unitComponentLeft X f D i = 𝟙 _
  apply pullback.hom_ext
  · simp only [Category.assoc, unitComponentLeft, pullback.lift_fst,
      unitInverseLeft_ι, Category.id_comp]
  · simp only [Category.assoc, unitComponentLeft, pullback.lift_snd,
      unitInverseLeft_fac, Category.id_comp]

/-- The inverse unit component maps commute with every pairwise descent comparison. -/
theorem unitInverse_comm (D : DescentData X f) {Y : Scheme.{u}} (q : Y ⟶ S)
    {i j : I} (a : Y ⟶ X i) (b : Y ⟶ X j) (ha : a ≫ f i = q) (hb : b ≫ f j = q) :
    (overPseudofunctor.map a.op.toLoc).toFunctor.map (unitInverseMap X f D i) ≫
        D.hom q a b ha hb =
      (((restrictCoproduct X f).obj ((assembleCoproduct X f).obj D)).hom q a b ha hb) ≫
        (overPseudofunctor.map b.op.toLoc).toFunctor.map (unitInverseMap X f D j) := by
  let A : Over (X i) ⥤ Over Y := Over.pullback a
  let B : Over (X j) ⥤ Over Y := Over.pullback b
  let R := (restrictCoproduct X f).obj ((assembleCoproduct X f).obj D)
  let cᵢ := unitComponentMap X f D i
  let cⱼ := unitComponentMap X f D j
  let dᵢ := unitInverseMap X f D i
  let dⱼ := unitInverseMap X f D j
  let H : A.obj (D.obj i) ⟶ B.obj (D.obj j) := D.hom q a b ha hb
  let K : A.obj (R.obj i) ⟶ B.obj (R.obj j) := R.hom q a b ha hb
  have h : A.map cᵢ ≫ K = H ≫ B.map cⱼ := unitComponent_comm X f D q a b ha hb
  change A.map dᵢ ≫ H = K ≫ B.map dⱼ
  calc
    A.map dᵢ ≫ H = A.map dᵢ ≫ H ≫ B.map cⱼ ≫ B.map dⱼ := by
      rw [← B.map_comp, unitComponentMap_hom_inv_id, B.map_id, Category.comp_id]
    _ = A.map dᵢ ≫ (A.map cᵢ ≫ K) ≫ B.map dⱼ := by
      simpa only [Category.assoc] using
        congrArg (fun k ↦ A.map dᵢ ≫ k ≫ B.map dⱼ) h.symm
    _ = K ≫ B.map dⱼ := by
      simp only [← Category.assoc]
      rw [← A.map_comp, unitComponentMap_inv_hom_id, A.map_id, Category.id_comp]

/-- The explicit inverse of the unit component on family descent data. -/
noncomputable def unitComponentInv (D : DescentData X f) :
    (assembleCoproduct X f ⋙ restrictCoproduct X f).obj D ⟶ D where
  hom i := unitInverseMap X f D i
  comm _ q _ _ a b ha hb := unitInverse_comm X f D q a b ha hb

/-- The unit component followed by its explicit inverse is the identity. -/
theorem unitComponent_hom_inv_id (D : DescentData X f) :
    unitComponent X f D ≫ unitComponentInv X f D = 𝟙 D := by
  apply Pseudofunctor.DescentData.hom_ext
  intro i
  exact unitComponentMap_hom_inv_id X f D i

/-- The explicit inverse followed by the unit component is the identity. -/
theorem unitComponent_inv_hom_id (D : DescentData X f) :
    unitComponentInv X f D ≫ unitComponent X f D =
      𝟙 ((assembleCoproduct X f ⋙ restrictCoproduct X f).obj D) := by
  apply Pseudofunctor.DescentData.hom_ext
  intro i
  exact unitComponentMap_inv_hom_id X f D i

/-- The unit component as an isomorphism with an explicitly constructed inverse. -/
noncomputable def unitComponentIso (D : DescentData X f) :
    D ≅ (assembleCoproduct X f ⋙ restrictCoproduct X f).obj D where
  hom := unitComponent X f D
  inv := unitComponentInv X f D
  hom_inv_id := unitComponent_hom_inv_id X f D
  inv_hom_id := unitComponent_inv_hom_id X f D

/-- The componentwise coproduct-pullback comparison is an isomorphism. -/
instance unitComponent_isIso (D : DescentData X f) : IsIso (unitComponent X f D) :=
  (unitComponentIso X f D).isIso_hom

/-- The unit components are natural in family descent data. -/
theorem unitComponent_naturality {D E : DescentData X f} (ψ : D ⟶ E) :
    ψ ≫ unitComponent X f E = unitComponent X f D ≫
      (assembleCoproduct X f ⋙ restrictCoproduct X f).map ψ := by
  apply Pseudofunctor.DescentData.hom_ext
  intro i
  apply Over.OverMorphism.ext
  change (ψ.hom i).left ≫ unitComponentLeft X f E i =
    unitComponentLeft X f D i ≫
      ((Over.pullback (Sigma.ι X i)).map (assembledObjectMap X f ψ)).left
  apply pullback.hom_ext
  · simp [unitComponentLeft, Over.pullback_map_left, assembledObjectMap,
      assembledMapLeft, Category.assoc]
  · simp [unitComponentLeft, Over.pullback_map_left, Category.assoc]

/-- The canonical unit comparing a family descent datum with the restriction of its assembly. -/
noncomputable def coproductUnitIso :
    𝟭 (DescentData X f) ≅ assembleCoproduct X f ⋙ restrictCoproduct X f :=
  NatIso.ofComponents (unitComponentIso X f)
    (unitComponent_naturality X f)

/-- The coproduct of the pullback projections from all restricted components to the original
object over `∐ X`. -/
noncomputable def counitComponentLeftUnit
    (E : DescentData (coproductFamily X) (coproductArrow X f)) :
    (assembledObject X f ((restrictCoproduct X f).obj E)).left ⟶
      (E.obj PUnit.unit).left :=
  Sigma.desc fun i ↦ pullback.fst (E.obj PUnit.unit).hom (Sigma.ι X i)

/-- The coproduct of the pullback projections respects the structure map to `∐ X`. -/
theorem counitComponentLeftUnit_fac
    (E : DescentData (coproductFamily X) (coproductArrow X f)) :
    counitComponentLeftUnit X f E ≫ (E.obj PUnit.unit).hom =
      (assembledObject X f ((restrictCoproduct X f).obj E)).hom := by
  apply Sigma.hom_ext
  intro i
  simp only [counitComponentLeftUnit, assembledObject, Over.mk_hom,
    Sigma.ι_desc_assoc, Sigma.ι_desc]
  exact pullback.condition (f := (E.obj PUnit.unit).hom) (g := Sigma.ι X i)

/-- The component over the sole index of the counit from assembled restrictions to the original
descent datum. -/
noncomputable def counitComponentMapUnit
    (E : DescentData (coproductFamily X) (coproductArrow X f)) :
    ((assembleCoproduct X f).obj ((restrictCoproduct X f).obj E)).obj PUnit.unit ⟶
      E.obj PUnit.unit :=
  Over.homMk (counitComponentLeftUnit X f E) (counitComponentLeftUnit_fac X f E)

/-- The component of the counit at an arbitrary element of the singleton index type. -/
noncomputable def counitComponentMap
    (E : DescentData (coproductFamily X) (coproductArrow X f)) (p : PUnit.{1}) :
    ((restrictCoproduct X f ⋙ assembleCoproduct X f).obj E).obj p ⟶ E.obj p :=
  match p with
  | .unit => counitComponentMapUnit X f E

/-- The counit component maps commute with the descent comparison for the coproduct morphism. -/
theorem counitComponent_comm
    (E : DescentData (coproductFamily X) (coproductArrow X f)) {Y : Scheme.{u}}
    (q : Y ⟶ S) {p₁ p₂ : PUnit.{1}} (a : Y ⟶ coproductFamily X p₁)
    (b : Y ⟶ coproductFamily X p₂) (ha : a ≫ coproductArrow X f p₁ = q)
    (hb : b ≫ coproductArrow X f p₂ = q) :
    (overPseudofunctor.map a.op.toLoc).toFunctor.map (counitComponentMap X f E p₁) ≫
        E.hom q a b ha hb =
      ((assembleCoproduct X f).obj ((restrictCoproduct X f).obj E)).hom q a b ha hb ≫
        (overPseudofunctor.map b.op.toLoc).toFunctor.map
          (counitComponentMap X f E p₂) := by
  cases p₁
  cases p₂
  apply Over.OverMorphism.ext
  change ((Over.pullback a).map (counitComponentMapUnit X f E)).left ≫
      (E.hom q a b ha hb).left =
    assembledHomLeft X f ((restrictCoproduct X f).obj E) q a b ha hb ≫
      ((Over.pullback b).map (counitComponentMapUnit X f E)).left
  apply pullback.hom_ext
  · let D := (restrictCoproduct X f).obj E
    apply (assembledHomCover X f D a b).hom_ext
    intro ij
    let g := assembledHomCoverToBase X f D a b ij
    let s := assembledHomCoverToSourceBase X f D a b ij
    let t := assembledHomCoverToTargetBase X f D a b ij
    let V : Over (∐ X) := E.obj PUnit.unit
    have hc (d : Y ⟶ ∐ X) :
        ((Over.pullback d).map (counitComponentMapUnit X f E)).left ≫
          pullback.fst V.hom d =
        pullback.fst (assembledObject X f D).hom d ≫ counitComponentLeftUnit X f E := by
      exact pullback.lift_fst _ _ _
    have hs : s ≫ Sigma.ι X ij.1 = g ≫ a :=
      assembledHomCover_source_fac X f D a b ij
    have ht : t ≫ Sigma.ι X ij.2 = g ≫ b :=
      assembledHomCover_target_fac X f D a b ij
    let n : (assembledHomCover X f D a b).X ij ⟶
        pullback V.hom (s ≫ Sigma.ι X ij.1) := assembledHomLocalSourceLift X f D a b ij ≫
      ((Over.pullbackComp s (Sigma.ι X ij.1)).inv.app V).left
    let l : (assembledHomCover X f D a b).X ij ⟶ pullback V.hom a :=
      (assembledHomCover X f D a b).f ij ≫
      ((Over.pullback a).map (counitComponentMapUnit X f E)).left
    have hD : (D.hom (g ≫ q) s t
        (assembledHomCoverToSourceBase_fac X f D q a b ha ij)
        (assembledHomCoverToTargetBase_fac X f D q a b hb ij)).left =
      ((Over.pullbackComp s (Sigma.ι X ij.1)).inv.app V).left ≫
        (E.hom (g ≫ q) (s ≫ Sigma.ι X ij.1) (t ≫ Sigma.ι X ij.2)
          (by rw [hs, Category.assoc]; exact congrArg (g ≫ ·) ha)
          (by rw [ht, Category.assoc]; exact congrArg (g ≫ ·) hb)).left ≫
        ((Over.pullbackComp t (Sigma.ι X ij.2)).hom.app V).left := by
      have hsi : s ≫ f ij.1 = g ≫ q :=
        assembledHomCoverToSourceBase_fac X f D q a b ha ij
      have htj : t ≫ f ij.2 = g ≫ q :=
        assembledHomCoverToTargetBase_fac X f D q a b hb ij
      have hp := Pseudofunctor.DescentData.pullFunctorObjHom_eq
        (w := coproductInjection_fac X f) E (s ≫ f ij.1) s t (g ≫ q)
        (s ≫ Sigma.ι X ij.1) (t ≫ Sigma.ι X ij.2)
        rfl (htj.trans hsi.symm) (by simpa using hsi) rfl rfl
      exact congrArg (fun m => m.left) hp
    have hn : n ≫ pullback.snd V.hom (s ≫ Sigma.ι X ij.1) = 𝟙 _ := by
      have hw := Over.w ((Over.pullbackComp s (Sigma.ι X ij.1)).inv.app V)
      change _ ≫ pullback.snd V.hom (s ≫ Sigma.ι X ij.1) =
        pullback.snd (pullback.snd V.hom (Sigma.ι X ij.1)) s at hw
      dsimp only [n]
      erw [Category.assoc, hw]
      exact pullback.lift_snd _ _ _
    have hl : l ≫ pullback.snd V.hom a = g := by
      dsimp only [l]
      erw [Category.assoc, Over.w]
      rfl
    have hfst : n ≫ pullback.fst V.hom (s ≫ Sigma.ι X ij.1) =
        l ≫ pullback.fst V.hom a := by
      let e : pullback (pullback.snd V.hom (Sigma.ι X ij.1)) s ⟶
          pullback V.hom (s ≫ Sigma.ι X ij.1) :=
        ((Over.pullbackComp s (Sigma.ι X ij.1)).inv.app V).left
      have he : e ≫ pullback.fst V.hom (s ≫ Sigma.ι X ij.1) =
          pullback.fst (pullback.snd V.hom (Sigma.ι X ij.1)) s ≫
            pullback.fst V.hom (Sigma.ι X ij.1) :=
        coproduct_pullbackComp_inv_fst s (Sigma.ι X ij.1) V
      change (assembledHomLocalSourceLift X f D a b ij ≫ e) ≫ _ = _
      rw [Category.assoc, he]
      change (assembledHomLocalSourceLift X f D a b ij ≫
        pullback.fst (D.obj ij.1).hom s) ≫ pullback.fst V.hom (Sigma.ι X ij.1) = _
      rw [assembledHomLocalSourceLift, pullback.lift_fst]
      calc
        _ = (assembledHomCoverToSourceComponent X f D a b ij ≫
            Sigma.ι (fun i ↦ (D.obj i).left) ij.1) ≫
              counitComponentLeftUnit X f E := by
          simp [counitComponentLeftUnit, D, restrictCoproduct,
            Pseudofunctor.DescentData.pullFunctor, V]
        _ = _ := by
          rw [assembledHomCover_sourceComponent_fac]
          change ((assembledHomCover X f D a b).f ij ≫
            pullback.fst (assembledObject X f D).hom a) ≫
              counitComponentLeftUnit X f E = l ≫ pullback.fst V.hom a
          dsimp only [l]
          rw [Category.assoc, Category.assoc, hc]
    have h := coproduct_pullHom_section (E.hom q a b ha hb) g
      (s ≫ Sigma.ι X ij.1) (t ≫ Sigma.ι X ij.2)
      hs.symm ht.symm l n
      (by
        change n ≫ pullback.snd V.hom (s ≫ Sigma.ι X ij.1) ≫ g =
          l ≫ pullback.snd V.hom a
        rw [← Category.assoc, hn, Category.id_comp]
        exact hl.symm) hfst
    have hp := E.pullHom_hom g q (g ≫ q) rfl a b ha hb
      (s ≫ Sigma.ι X ij.1) (t ≫ Sigma.ι X ij.2) hs.symm ht.symm
    have hp' := congrArg (fun m => n ≫ m.left ≫
      pullback.fst V.hom (t ≫ Sigma.ι X ij.2)) hp
    have hsec := hp'.symm.trans h
    change l ≫ (E.hom q a b ha hb).left ≫ pullback.fst V.hom b =
      (assembledHomCover X f D a b).f ij ≫ assembledHomLeft X f D q a b ha hb ≫
        ((Over.pullback b).map (counitComponentMapUnit X f E)).left ≫ pullback.fst V.hom b
    rw [hc]
    rw [← Category.assoc ((assembledHomCover X f D a b).f ij),
      assembledHomLeft, Scheme.Cover.ι_glueMorphisms]
    simp only [assembledHomLocal, pullback.lift_fst_assoc]
    change l ≫ (E.hom q a b ha hb).left ≫ pullback.fst V.hom b =
      (assembledHomLocalSourceLift X f D a b ij ≫
        (D.hom (g ≫ q) s t
          (assembledHomCoverToSourceBase_fac X f D q a b ha ij)
          (assembledHomCoverToTargetBase_fac X f D q a b hb ij)).left ≫
          pullback.fst (D.obj ij.2).hom t ≫
          Sigma.ι (fun i ↦ (D.obj i).left) ij.2) ≫ counitComponentLeftUnit X f E
    have hι : Sigma.ι (fun i ↦ (D.obj i).left) ij.2 ≫ counitComponentLeftUnit X f E =
        pullback.fst V.hom (Sigma.ι X ij.2) := by
      exact Sigma.ι_desc _ _
    simp only [Category.assoc, hι]
    rw [hD]
    have hproj : ((Over.pullbackComp t (Sigma.ι X ij.2)).hom.app V).left ≫
        pullback.fst (D.obj ij.2).hom t ≫ pullback.fst V.hom (Sigma.ι X ij.2) =
        pullback.fst V.hom (t ≫ Sigma.ι X ij.2) :=
      coproduct_pullbackComp_hom_fst t (Sigma.ι X ij.2) V
    simp only [Category.assoc, hproj]
    simpa only [Category.assoc, n, Quiver.Hom.toLoc, Quiver.Hom.unop_op] using hsec.symm
  · have hw := Over.w (E.hom q a b ha hb)
    change _ ≫ pullback.snd _ _ = pullback.snd _ _ at hw
    erw [Category.assoc, hw, Over.w, Category.assoc, Over.w]
    exact (assembledHomLeft_fac X f ((restrictCoproduct X f).obj E) q a b ha hb).symm

/-- The canonical counit from the assembly of all restrictions to the original coproduct descent
datum. -/
noncomputable def counitComponent
    (E : DescentData (coproductFamily X) (coproductArrow X f)) :
    (restrictCoproduct X f ⋙ assembleCoproduct X f).obj E ⟶ E where
  hom p := counitComponentMap X f E p
  comm _ q _ _ a b ha hb := counitComponent_comm X f E q a b ha hb

/-- The pullback of the coproduct cover along the structure map of a coproduct descent datum. -/
noncomputable def counitInverseCover
    (E : DescentData (coproductFamily X) (coproductArrow X f)) :
    Scheme.OpenCover (E.obj PUnit.unit).left :=
  (AlgebraicGeometry.sigmaOpenCover X).pullback₁ (E.obj PUnit.unit).hom

/-- The map from a member of `counitInverseCover` to the corresponding summand of the assembled
restrictions. -/
noncomputable def counitInverseLocal
    (E : DescentData (coproductFamily X) (coproductArrow X f)) (i : I) :
    (counitInverseCover X f E).X i ⟶
      (assembledObject X f ((restrictCoproduct X f).obj E)).left :=
  Sigma.ι (fun j ↦ (((restrictCoproduct X f).obj E).obj j).left) i

/-- The local maps into the coproduct of restrictions agree on overlaps. -/
theorem counitInverseLocal_compat
    (E : DescentData (coproductFamily X) (coproductArrow X f)) :
    ∀ i j,
      pullback.fst ((counitInverseCover X f E).f i)
          ((counitInverseCover X f E).f j) ≫ counitInverseLocal X f E i =
      pullback.snd ((counitInverseCover X f E).f i)
          ((counitInverseCover X f E).f j) ≫ counitInverseLocal X f E j := by
  classical
  intro i j
  by_cases hij : i = j
  · subst j
    have h : pullback.fst ((counitInverseCover X f E).f i)
        ((counitInverseCover X f E).f i) = pullback.snd _ _ :=
      (cancel_mono ((counitInverseCover X f E).f i)).mp pullback.condition
    rw [h]
  · have h :
        (pullback.fst ((counitInverseCover X f E).f i)
          ((counitInverseCover X f E).f j) ≫
            pullback.snd (E.obj PUnit.unit).hom (Sigma.ι X i)) ≫ Sigma.ι X i =
        (pullback.snd ((counitInverseCover X f E).f i)
          ((counitInverseCover X f E).f j) ≫
            pullback.snd (E.obj PUnit.unit).hom (Sigma.ι X j)) ≫ Sigma.ι X j := by
      simp only [Category.assoc, ← pullback.condition]
      convert! congrArg (fun m ↦ m ≫ (E.obj PUnit.unit).hom)
          (pullback.condition (f := (counitInverseCover X f E).f i)
            (g := (counitInverseCover X f E).f j)) using 1 <;> simp only [Category.assoc]
    letI := AlgebraicGeometry.isEmpty_of_commSq_sigmaι_of_ne (g := X) (CommSq.mk h) hij
    exact (AlgebraicGeometry.isInitialOfIsEmpty).hom_ext _ _

/-- The explicit underlying inverse to the counit over the singleton index. -/
noncomputable def counitInverseLeftUnit
    (E : DescentData (coproductFamily X) (coproductArrow X f)) :
    (E.obj PUnit.unit).left ⟶
      (assembledObject X f ((restrictCoproduct X f).obj E)).left :=
  (counitInverseCover X f E).glueMorphisms
    (counitInverseLocal X f E) (counitInverseLocal_compat X f E)

/-- The underlying inverse to the counit lies over `∐ X`. -/
theorem counitInverseLeftUnit_fac
    (E : DescentData (coproductFamily X) (coproductArrow X f)) :
    counitInverseLeftUnit X f E ≫
        (assembledObject X f ((restrictCoproduct X f).obj E)).hom =
      (E.obj PUnit.unit).hom := by
  apply (counitInverseCover X f E).hom_ext
  intro i
  simp only [counitInverseLeftUnit, Scheme.Cover.ι_glueMorphisms_assoc,
    counitInverseLocal, assembledObject, Over.mk_hom, Sigma.ι_desc]
  exact (pullback.condition (f := (E.obj PUnit.unit).hom) (g := Sigma.ι X i)).symm

/-- The explicit inverse to the counit over the singleton index. -/
noncomputable def counitInverseMapUnit
    (E : DescentData (coproductFamily X) (coproductArrow X f)) :
    E.obj PUnit.unit ⟶
      ((assembleCoproduct X f).obj ((restrictCoproduct X f).obj E)).obj PUnit.unit :=
  Over.homMk (counitInverseLeftUnit X f E) (counitInverseLeftUnit_fac X f E)

/-- The explicit inverse to a counit component at an arbitrary singleton index. -/
noncomputable def counitInverseMap
    (E : DescentData (coproductFamily X) (coproductArrow X f)) (p : PUnit.{1}) :
    E.obj p ⟶ ((restrictCoproduct X f ⋙ assembleCoproduct X f).obj E).obj p :=
  match p with
  | .unit => counitInverseMapUnit X f E

/-- The explicit maps over the coproduct are inverse on assembled restrictions. -/
theorem counitComponentMapUnit_hom_inv_id
    (E : DescentData (coproductFamily X) (coproductArrow X f)) :
    counitComponentMapUnit X f E ≫ counitInverseMapUnit X f E = 𝟙 _ := by
  apply Over.OverMorphism.ext
  change counitComponentLeftUnit X f E ≫ counitInverseLeftUnit X f E = 𝟙 _
  apply Sigma.hom_ext
  intro i
  rw [← Category.assoc, counitComponentLeftUnit, Sigma.ι_desc]
  change (counitInverseCover X f E).f i ≫ counitInverseLeftUnit X f E =
    counitInverseLocal X f E i ≫ 𝟙 _
  simp only [Category.comp_id, counitInverseLeftUnit, Scheme.Cover.ι_glueMorphisms]

/-- The explicit maps over the coproduct are inverse on the original object. -/
theorem counitComponentMapUnit_inv_hom_id
    (E : DescentData (coproductFamily X) (coproductArrow X f)) :
    counitInverseMapUnit X f E ≫ counitComponentMapUnit X f E = 𝟙 _ := by
  apply Over.OverMorphism.ext
  change counitInverseLeftUnit X f E ≫ counitComponentLeftUnit X f E = 𝟙 _
  apply (counitInverseCover X f E).hom_ext
  intro i
  rw [counitInverseLeftUnit, Scheme.Cover.ι_glueMorphisms_assoc]
  change Sigma.ι (fun j ↦ (((restrictCoproduct X f).obj E).obj j).left) i ≫
    counitComponentLeftUnit X f E = pullback.fst (E.obj PUnit.unit).hom (Sigma.ι X i) ≫ 𝟙 _
  simp only [counitComponentLeftUnit, Sigma.ι_desc, Category.comp_id]

/-- The inverse counit component maps commute with the descent comparison for the coproduct
morphism. -/
theorem counitInverse_comm
    (E : DescentData (coproductFamily X) (coproductArrow X f)) {Y : Scheme.{u}}
    (q : Y ⟶ S) {p₁ p₂ : PUnit.{1}} (a : Y ⟶ coproductFamily X p₁)
    (b : Y ⟶ coproductFamily X p₂) (ha : a ≫ coproductArrow X f p₁ = q)
    (hb : b ≫ coproductArrow X f p₂ = q) :
    (overPseudofunctor.map a.op.toLoc).toFunctor.map (counitInverseMap X f E p₁) ≫
        ((assembleCoproduct X f).obj ((restrictCoproduct X f).obj E)).hom q a b ha hb =
      E.hom q a b ha hb ≫
        (overPseudofunctor.map b.op.toLoc).toFunctor.map
          (counitInverseMap X f E p₂) := by
  cases p₁
  cases p₂
  let A : Over (∐ X) ⥤ Over Y := Over.pullback a
  let B : Over (∐ X) ⥤ Over Y := Over.pullback b
  let V : Over (∐ X) :=
    ((assembleCoproduct X f).obj ((restrictCoproduct X f).obj E)).obj PUnit.unit
  let W : Over (∐ X) := E.obj PUnit.unit
  let c : V ⟶ W := counitComponentMapUnit X f E
  let d : W ⟶ V := counitInverseMapUnit X f E
  let H : A.obj V ⟶ B.obj V :=
    ((assembleCoproduct X f).obj ((restrictCoproduct X f).obj E)).hom q a b ha hb
  let K : A.obj W ⟶ B.obj W := E.hom q a b ha hb
  have h : A.map c ≫ K = H ≫ B.map c := counitComponent_comm X f E q a b ha hb
  change A.map d ≫ H = K ≫ B.map d
  calc
    A.map d ≫ H = A.map d ≫ H ≫ B.map c ≫ B.map d := by
      rw [← B.map_comp, counitComponentMapUnit_hom_inv_id, B.map_id, Category.comp_id]
    _ = A.map d ≫ (A.map c ≫ K) ≫ B.map d := by
      simpa only [Category.assoc] using
        congrArg (fun k ↦ A.map d ≫ k ≫ B.map d) h.symm
    _ = K ≫ B.map d := by
      simp only [← Category.assoc]
      rw [← A.map_comp,
        counitComponentMapUnit_inv_hom_id, A.map_id, Category.id_comp]

/-- The explicit inverse of the counit component on coproduct descent data. -/
noncomputable def counitComponentInv
    (E : DescentData (coproductFamily X) (coproductArrow X f)) :
    E ⟶ (restrictCoproduct X f ⋙ assembleCoproduct X f).obj E where
  hom p := counitInverseMap X f E p
  comm _ q _ _ a b ha hb := counitInverse_comm X f E q a b ha hb

/-- The counit component followed by its explicit inverse is the identity. -/
theorem counitComponent_hom_inv_id
    (E : DescentData (coproductFamily X) (coproductArrow X f)) :
    counitComponent X f E ≫ counitComponentInv X f E =
      𝟙 ((restrictCoproduct X f ⋙ assembleCoproduct X f).obj E) := by
  apply Pseudofunctor.DescentData.hom_ext
  intro p
  cases p
  exact counitComponentMapUnit_hom_inv_id X f E

/-- The explicit inverse followed by the counit component is the identity. -/
theorem counitComponent_inv_hom_id
    (E : DescentData (coproductFamily X) (coproductArrow X f)) :
    counitComponentInv X f E ≫ counitComponent X f E = 𝟙 E := by
  apply Pseudofunctor.DescentData.hom_ext
  intro p
  cases p
  exact counitComponentMapUnit_inv_hom_id X f E

/-- The counit component as an isomorphism with an explicitly constructed inverse. -/
noncomputable def counitComponentIso
    (E : DescentData (coproductFamily X) (coproductArrow X f)) :
    (restrictCoproduct X f ⋙ assembleCoproduct X f).obj E ≅ E where
  hom := counitComponent X f E
  inv := counitComponentInv X f E
  hom_inv_id := counitComponent_hom_inv_id X f E
  inv_hom_id := counitComponent_inv_hom_id X f E

/-- The coproduct of the component pullback projections is an isomorphism of descent data. -/
instance counitComponent_isIso
    (E : DescentData (coproductFamily X) (coproductArrow X f)) :
    IsIso (counitComponent X f E) := (counitComponentIso X f E).isIso_hom

/-- The counit components are natural in descent data for the coproduct morphism. -/
theorem counitComponent_naturality
    {D E : DescentData (coproductFamily X) (coproductArrow X f)} (ψ : D ⟶ E) :
    (restrictCoproduct X f ⋙ assembleCoproduct X f).map ψ ≫ counitComponent X f E =
      counitComponent X f D ≫ ψ := by
  apply Pseudofunctor.DescentData.hom_ext
  intro p
  cases p
  apply Over.OverMorphism.ext
  change assembledMapLeft X f ((restrictCoproduct X f).map ψ) ≫
      counitComponentLeftUnit X f E = counitComponentLeftUnit X f D ≫
        (ψ.hom PUnit.unit).left
  apply Sigma.hom_ext
  intro i
  simp [assembledMapLeft, counitComponentLeftUnit, restrictCoproduct,
    Pseudofunctor.DescentData.pullFunctor, overPseudofunctor,
    Over.pullback_map_left, Category.assoc]

/-- The canonical counit comparing the assembly of all restrictions with a descent datum for the
coproduct morphism. -/
noncomputable def coproductCounitIso :
    restrictCoproduct X f ⋙ assembleCoproduct X f ≅
      𝟭 (DescentData (coproductFamily X) (coproductArrow X f)) :=
  NatIso.ofComponents (counitComponentIso X f)
    (counitComponent_naturality X f)

/-- The unit and counit satisfy the triangle identity on assembled descent data. -/
theorem coproductTriangle (D : DescentData X f) :
    (assembleCoproduct X f).map ((coproductUnitIso X f).hom.app D) ≫
        (coproductCounitIso X f).hom.app ((assembleCoproduct X f).obj D) =
      𝟙 ((assembleCoproduct X f).obj D) := by
  apply Pseudofunctor.DescentData.hom_ext
  intro p
  cases p
  apply Over.OverMorphism.ext
  change assembledMapLeft X f (unitComponent X f D) ≫
      counitComponentLeftUnit X f ((assembleCoproduct X f).obj D) = 𝟙 _
  apply Sigma.hom_ext
  intro i
  simp only [assembledMapLeft, Sigma.ι_map_assoc, counitComponentLeftUnit, Sigma.ι_desc]
  change unitComponentLeft X f D i ≫
    pullback.fst (assembledObject X f D).hom (Sigma.ι X i) = Sigma.ι (fun j ↦ (D.obj j).left) i ≫ 𝟙 _
  simp only [unitComponentLeft, pullback.lift_fst, Category.comp_id]

/-- The canonical equivalence between descent data for a family of scheme morphisms and descent
data for the induced coproduct morphism. -/
noncomputable def coproductEquivalence :
    DescentData X f ≌ DescentData (coproductFamily X) (coproductArrow X f) where
  functor := assembleCoproduct X f
  inverse := restrictCoproduct X f
  unitIso := coproductUnitIso X f
  counitIso := coproductCounitIso X f
  functor_unitIso_comp D := coproductTriangle X f D

/-- Restriction along the coproduct injections is an equivalence of categories. -/
instance instIsEquivalenceRestrictCoproduct : (restrictCoproduct X f).IsEquivalence :=
  (coproductEquivalence X f).isEquivalence_inverse

/-- Restriction of a coproduct descent datum at `i` is pullback along `Sigma.ι X i`. -/
theorem restrictCoproduct_obj
    (E : DescentData (coproductFamily X) (coproductArrow X f)) (i : I) :
    ((restrictCoproduct X f).obj E).obj i =
      (overPseudofunctor.map (Sigma.ι X i).op.toLoc).toFunctor.obj (E.obj PUnit.unit) := by
  rfl

/-- Under `coproductEquivalence`, the sole component object is the coproduct of the component
schemes, with its induced map to `∐ X`. -/
theorem coproductEquivalence_obj (D : DescentData X f) (p : PUnit.{1}) :
    ((coproductEquivalence X f).functor.obj D).obj p =
      Over.mk (Sigma.desc fun i ↦ (D.obj i).hom ≫ Sigma.ι X i) := by
  rfl

/-- The map assembled by `coproductEquivalence` is characterized on every coproduct injection by
the corresponding component map. -/
theorem coproductEquivalence_map_ι {D E : DescentData X f} (ψ : D ⟶ E) (i : I) :
    Sigma.ι (fun j ↦ (D.obj j).left) i ≫
        ((((coproductEquivalence X f).functor.map ψ).hom PUnit.unit).left) =
      (ψ.hom i).left ≫ Sigma.ι (fun j ↦ (E.obj j).left) i := by
  exact Sigma.ι_map (fun j ↦ (ψ.hom j).left) i

/-- Restricting the assembled comparison to the `(i,j)` member of its component cover recovers
the original pairwise descent comparison, transported through the canonical pullbacks. -/
theorem coproductEquivalence_hom_ι (D : DescentData X f) {Y : Scheme.{u}}
    (q : Y ⟶ S) (a b : Y ⟶ ∐ X) (ha : a ≫ Sigma.desc f = q)
    (hb : b ≫ Sigma.desc f = q) (ij : (assembledHomCover X f D a b).I₀) :
    (assembledHomCover X f D a b).f ij ≫ assembledHomLeft X f D q a b ha hb =
      assembledHomLocal X f D q a b ha hb ij := by
  exact (assembledHomCover X f D a b).ι_glueMorphisms _ _ ij

end DescentData
end Scheme
end AlgebraicGeometry
