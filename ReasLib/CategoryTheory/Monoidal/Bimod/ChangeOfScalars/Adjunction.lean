module

public import ReasLib.CategoryTheory.Monoidal.Bimod.ChangeOfScalars
import Mathlib.Tactic.CrossRefAttribute

/-!
# Adjunctions for change of scalars of module objects

Extension of scalars for right modules is left adjoint to restriction of scalars.  More
generally, a monoidal adjunction transports this construction across the ambient categories:
a morphism `F(A) ⟶ B` determines base change from `A`-modules to `B`-modules, whose right
adjoint is monoidal transport by `G` followed by restriction along the adjoint mate
`A ⟶ G(B)`.
-/

@[expose] public section

open CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj

noncomputable section

universe uC vC uD vD

namespace CategoryTheory.Bimod

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
section BackwardProofsBimod

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
/-- Every carrier map between right modules respects the trivial left action. -/
theorem rightModule_left_act_hom {A : Mon C} (M N : RightModule A)
    (h : M.X ⟶ N.X) : M.actLeft ≫ h = ((Mon.trivial C).X ◁ h) ≫ N.actLeft := by
  have hM := M.one_actLeft
  have hN := N.one_actLeft
  change (𝟙 (𝟙_ C) ▷ M.X) ≫ M.actLeft = (λ_ M.X).hom at hM
  change (𝟙 (𝟙_ C) ▷ N.X) ≫ N.actLeft = (λ_ N.X).hom at hN
  simp only [id_whiskerRight, Category.id_comp] at hM hN
  rw [hM, hN]
  exact (leftUnitor_naturality h).symm

/-- Inserting the target unit into a balanced map intertwines the source action. -/
theorem extendRestrictRight_unit_actRight {A B : Mon C} (f : A ⟶ B) (M : RightModule A) {Q : C}
    (q : M.X ⊗ B.X ⟶ Q)
    (hq : (M.actRight ▷ B.X) ≫ q =
      (α_ M.X A.X B.X).hom ≫ (M.X ◁ f.rightExtensionBimod.actLeft) ≫ q) :
    M.actRight ≫ (ρ_ M.X).inv ≫ (M.X ◁ η[B.X]) ≫ q = (M.X ◁ f.hom) ≫ q := by
  erw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, hq,
    associator_naturality_right_assoc]
  dsimp only [Mon.Hom.rightExtensionBimod]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  slice_lhs 4 5 => rw [← MonoidalCategory.whiskerLeft_comp, MonObj.mul_one]
  rw [← associator_naturality_middle_assoc, ← rightUnitor_inv_naturality_assoc]
  monoidal

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
variable {A B : Mon C}

/-- The extended action recovers the quotient map from the target-unit insertion. -/
theorem extendRestrictRight_unit_tensor_actRight (f : A ⟶ B) (M : RightModule A) :
    (((ρ_ M.X).inv ≫ (M.X ◁ η[B.X]) ≫
        coequalizer.π (M.actRight ▷ B.X)
          ((α_ M.X A.X B.X).hom ≫ (M.X ◁ f.rightExtensionBimod.actLeft))) ▷ B.X) ≫
        ((extendRight f).obj M).actRight = coequalizer.π (M.actRight ▷ B.X)
        ((α_ M.X A.X B.X).hom ≫ (M.X ◁ f.rightExtensionBimod.actLeft)) := by
  simp only [comp_whiskerRight, Category.assoc]
  erw [_root_.Bimod.TensorBimod.π_tensor_id_actRight M f.rightExtensionBimod]
  change (ρ_ M.X).inv ▷ B.X ≫ (M.X ◁ η[B.X]) ▷ B.X ≫
    (α_ M.X B.X B.X).hom ≫ (M.X ◁ μ[B.X]) ≫ coequalizer.π _ _ = _
  rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    MonObj.one_mul]
  monoidal

/-- Transpose a morphism out of an extended right module to a morphism into the restricted
module.  On carriers this inserts the unit of the target monoid before the balanced quotient. -/
noncomputable def extendRestrictRightHomForward (f : A ⟶ B)
    (M : RightModule A) (N : RightModule B)
    (g : (extendRight f).obj M ⟶ N) :
    M ⟶ (restrictRight (Mon.trivial C) f).obj N where
  hom := (ρ_ M.X).inv ≫ (M.X ◁ η[B.X]) ≫ coequalizer.π _ _ ≫ g.hom
  left_act_hom := by
    exact rightModule_left_act_hom _ _ _
  right_act_hom := by
    let q := coequalizer.π (M.actRight ▷ B.X)
      ((α_ M.X A.X B.X).hom ≫ (M.X ◁ f.rightExtensionBimod.actLeft))
    let j : M.X ⟶ ((extendRight f).obj M).X :=
      (ρ_ M.X).inv ≫ (M.X ◁ η[B.X]) ≫ q
    have hj : M.actRight ≫ j = (M.X ◁ f.hom) ≫ q := by
      apply extendRestrictRight_unit_actRight f M q
      simpa only [Category.assoc] using coequalizer.condition
        (M.actRight ▷ B.X)
        ((α_ M.X A.X B.X).hom ≫ (M.X ◁ f.rightExtensionBimod.actLeft))
    have hq : (j ▷ B.X) ≫ ((extendRight f).obj M).actRight = q :=
      extendRestrictRight_unit_tensor_actRight f M
    have h : M.actRight ≫ (j ≫ g.hom) =
        ((j ≫ g.hom) ▷ A.X) ≫ (N.X ◁ f.hom) ≫ N.actRight := by
      calc
        M.actRight ≫ (j ≫ g.hom) = (M.X ◁ f.hom) ≫ q ≫ g.hom := by
          rw [← Category.assoc, hj, Category.assoc]
        _ = (M.X ◁ f.hom) ≫ (j ▷ B.X) ≫
            ((extendRight f).obj M).actRight ≫ g.hom := by rw [reassoc_of% hq]
        _ = (j ▷ A.X) ≫ (((extendRight f).obj M).X ◁ f.hom) ≫
            ((extendRight f).obj M).actRight ≫ g.hom := by
          rw [whisker_exchange_assoc]
        _ = (j ▷ A.X) ≫ (g.hom ▷ A.X) ≫ (N.X ◁ f.hom) ≫ N.actRight := by
          erw [g.right_act_hom, whisker_exchange_assoc]
        _ = ((j ≫ g.hom) ▷ A.X) ≫ (N.X ◁ f.hom) ≫ N.actRight := by
          simp only [comp_whiskerRight, Category.assoc]
    simpa only [j, q, restrictRight, restrictRightObj, Mon.Hom.rightExtensionBimod,
      Category.assoc] using h

/-- Transpose a morphism into a restricted right module to a morphism out of extension of
scalars.  The carrier map is induced by the balanced coequalizer. -/
noncomputable def extendRestrictRightHomBackward (f : A ⟶ B)
    (M : RightModule A) (N : RightModule B)
    (g : M ⟶ (restrictRight (Mon.trivial C) f).obj N) :
    (extendRight f).obj M ⟶ N where
  hom := coequalizer.desc ((g.hom ▷ B.X) ≫ N.actRight) (by
    dsimp only [restrictRight, restrictRightObj] at g
    simp only [Category.assoc]
    change (M.actRight ▷ B.X) ≫ (g.hom ▷ B.X) ≫ N.actRight =
      (α_ M.X A.X B.X).hom ≫ (M.X ◁ ((f.hom ▷ B.X) ≫ μ[B.X])) ≫
        (g.hom ▷ B.X) ≫ N.actRight
    rw [← comp_whiskerRight_assoc, g.right_act_hom]
    change (((g.hom ▷ A.X) ≫ (N.X ◁ f.hom) ≫ N.actRight) ▷ B.X) ≫
        N.actRight = _
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [whisker_exchange_assoc, whisker_exchange_assoc,
      ← associator_naturality_left_assoc, N.right_assoc,
      ← associator_naturality_middle_assoc, Iso.hom_inv_id_assoc])
  left_act_hom := by
    exact rightModule_left_act_hom _ _ _
  right_act_hom := by
    dsimp only [restrictRight, restrictRightObj] at g
    refine (cancel_epi ((MonoidalCategory.tensorRight B.X).map
      (coequalizer.π (M.actRight ▷ B.X)
        ((α_ M.X A.X B.X).hom ≫ (M.X ◁ f.rightExtensionBimod.actLeft))))).1 ?_
    dsimp
    erw [reassoc_of% (_root_.Bimod.TensorBimod.π_tensor_id_actRight M f.rightExtensionBimod),
      coequalizer.π_desc,
      ← comp_whiskerRight_assoc, coequalizer.π_desc]
    change (α_ M.X B.X B.X).hom ≫ (M.X ◁ μ[B.X]) ≫ (g.hom ▷ B.X) ≫
      N.actRight = (((g.hom ▷ B.X) ≫ N.actRight) ▷ B.X) ≫ N.actRight
    simp only [comp_whiskerRight, Category.assoc]
    erw [whisker_exchange_assoc, N.right_assoc,
      ← associator_naturality_left_assoc, Iso.hom_inv_id_assoc]

/-- The canonical extension-restriction Hom equivalence for right modules over monoid
objects. -/
@[stacks 0FSA "right module extension-restriction Hom equivalence"]
noncomputable def extendRestrictRightHomEquiv (f : A ⟶ B)
    (M : RightModule A) (N : RightModule B) :
    ((extendRight f).obj M ⟶ N) ≃
      (M ⟶ (restrictRight (Mon.trivial C) f).obj N) where
  toFun := extendRestrictRightHomForward f M N
  invFun := extendRestrictRightHomBackward f M N
  left_inv := by
    intro g
    apply Bimod.hom_ext
    apply coequalizer.hom_ext
    dsimp only [extendRestrictRightHomForward, extendRestrictRightHomBackward]
    rw [coequalizer.π_desc]
    simp only [comp_whiskerRight, Category.assoc]
    erw [← g.right_act_hom]
    simpa only [comp_whiskerRight, Mon.Hom.rightExtensionBimod, Category.assoc] using
      congrArg (fun t ↦ t ≫ g.hom) (extendRestrictRight_unit_tensor_actRight f M)

  right_inv := by
    intro g
    dsimp only [restrictRight, restrictRightObj] at g
    apply Bimod.hom_ext
    dsimp only [extendRestrictRightHomForward, extendRestrictRightHomBackward]
    erw [coequalizer.π_desc, whisker_exchange_assoc, N.actRight_one,
      ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id]
    simp

/-- The natural Hom equivalences defining extension-restriction adjunction for right
modules. -/
noncomputable def extendRestrictRightCoreHomEquiv (f : A ⟶ B) :
    Adjunction.CoreHomEquiv (extendRight f) (restrictRight (Mon.trivial C) f) where
  homEquiv := extendRestrictRightHomEquiv f
  homEquiv_naturality_left_symm := by
    intro M' M N h g
    apply Bimod.hom_ext
    change (extendRestrictRightHomBackward f M' N (h ≫ g)).hom =
      ((extendRight f).map h).hom ≫ (extendRestrictRightHomBackward f M N g).hom
    apply coequalizer.hom_ext
    dsimp only [extendRestrictRightHomBackward, extendRight, tensorRight,
      _root_.Bimod.whiskerRight]
    rw [coequalizer.π_desc, coequalizer.π_colimMap_desc]
    simp only [_root_.Bimod.comp_hom', comp_whiskerRight,
      Mon.Hom.rightExtensionBimod, Category.assoc]

  homEquiv_naturality_right := by
    intro M N N' g h
    apply Bimod.hom_ext
    change _ ≫ _ ≫ _ ≫ (g.hom ≫ h.hom) = (_ ≫ _ ≫ _ ≫ g.hom) ≫ h.hom
    simp only [Category.assoc]

/-- Extension of scalars is left adjoint to restriction of scalars for right modules over
monoid objects. -/
@[stacks 0FSA "right module extension-restriction adjunction"]
noncomputable def extendRestrictRightAdjunction (f : A ⟶ B) :
    extendRight f ⊣ restrictRight (Mon.trivial C) f :=
  Adjunction.mkOfHomEquiv (extendRestrictRightCoreHomEquiv f)

/-- The Hom equivalence of the extension-restriction adjunction is the explicit balanced
tensor transpose. -/
theorem extendRestrictRightAdjunction_homEquiv (f : A ⟶ B)
    (M : RightModule A) (N : RightModule B) :
    (extendRestrictRightAdjunction f).homEquiv M N =
      extendRestrictRightHomEquiv f M N := by
  exact congrFun (congrFun
    (Adjunction.mkOfHomEquiv_homEquiv (extendRestrictRightCoreHomEquiv f)) M) N

end BackwardProofsBimod

end CategoryTheory.Bimod

namespace CategoryTheory.Adjunction

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
section BackwardProofsAdjunction

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
variable {D : Type uD} [Category.{vD} D] [MonoidalCategory D]
variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
variable [F.Monoidal] [G.LaxMonoidal] [adj.IsMonoidal]

/-- The right adjoint to monoidal transport of right `A`-modules.  It applies `G` and then
restricts scalars along the unit `A ⟶ G(F(A))` of the induced adjunction on monoids. -/
@[stacks 0FRU "right adjoint to monoidal transport of modules"]
noncomputable def mapRightModulePushforward (A : Mon C) :
    Bimod.RightModule (F.mapMon.obj A) ⥤ Bimod.RightModule A :=
  G.mapRightModule (F.mapMon.obj A) ⋙
    Bimod.restrictRight (Mon.trivial C) (adj.mapMon.unit.app A)

/-- Transpose a morphism of transported right modules across the ambient monoidal
adjunction. -/
noncomputable def mapRightModuleHomForward (A : Mon C)
    (M : Bimod.RightModule A) (N : Bimod.RightModule (F.mapMon.obj A))
    (g : (F.mapRightModule A).obj M ⟶ N) :
    M ⟶ (adj.mapRightModulePushforward A).obj N where
  hom := adj.homEquiv M.X N.X g.hom
  left_act_hom := by
    exact Bimod.rightModule_left_act_hom M ((adj.mapRightModulePushforward A).obj N)
      (adj.homEquiv M.X N.X g.hom)
  right_act_hom := by
    have hu : (adj.mapMon.unit.app A).hom = adj.unit.app A.X := by
      change 𝟙 _ ≫ adj.unit.app A.X ≫ 𝟙 _ = _
      simp
    have hg : F.map M.actRight ≫ g.hom =
        Functor.OplaxMonoidal.δ F M.X A.X ≫ (g.hom ▷ F.obj A.X) ≫ N.actRight := by
      rw [← cancel_epi (Functor.LaxMonoidal.μ F M.X A.X), Functor.Monoidal.μ_δ_assoc]
      simpa only [Functor.mapRightModule, Functor.comp_obj, Functor.mapBimod,
        Bimod.restrictLeft, Bimod.restrictLeftObj, Functor.mapBimodObj,
        Functor.mapMon, Category.assoc] using g.right_act_hom
    change M.actRight ≫ (adj.homEquiv M.X N.X g.hom) =
      ((adj.homEquiv M.X N.X g.hom) ▷ A.X) ≫
        (G.obj N.X ◁ (adj.mapMon.unit.app A).hom) ≫
        Functor.LaxMonoidal.μ G N.X (F.obj A.X) ≫ G.map N.actRight
    rw [hu, homEquiv_apply, ← adj.unit_naturality_assoc, ← G.map_comp, hg]
    simp only [Functor.map_comp]
    rw [adj.unit_app_tensor_comp_map_δ_assoc]
    simp only [tensorHom_def, comp_whiskerRight, Category.assoc,
      ← Functor.LaxMonoidal.μ_natural_left_assoc, whisker_exchange_assoc]

/-- Transpose a morphism of transported right modules backwards across the ambient monoidal
adjunction. -/
noncomputable def mapRightModuleHomBackward (A : Mon C)
    (M : Bimod.RightModule A) (N : Bimod.RightModule (F.mapMon.obj A))
    (g : M ⟶ (adj.mapRightModulePushforward A).obj N) :
    (F.mapRightModule A).obj M ⟶ N where
  hom := (adj.homEquiv M.X N.X).symm g.hom
  left_act_hom := by
    exact Bimod.rightModule_left_act_hom ((F.mapRightModule A).obj M) N
      ((adj.homEquiv M.X N.X).symm g.hom)
  right_act_hom := by
    have hu : (adj.mapMon.unit.app A).hom = adj.unit.app A.X := by
      change 𝟙 _ ≫ adj.unit.app A.X ≫ 𝟙 _ = _
      simp
    change (Functor.LaxMonoidal.μ F M.X A.X ≫ F.map M.actRight) ≫
        ((adj.homEquiv M.X N.X).symm g.hom) =
      (((adj.homEquiv M.X N.X).symm g.hom) ▷ F.obj A.X) ≫ N.actRight
    rw [Category.assoc]
    erw [homEquiv_symm_apply, ← F.map_comp_assoc, g.right_act_hom]
    change Functor.LaxMonoidal.μ F M.X A.X ≫
        F.map ((g.hom ▷ A.X) ≫ (G.obj N.X ◁ (adj.mapMon.unit.app A).hom) ≫
          Functor.LaxMonoidal.μ G N.X (F.obj A.X) ≫ G.map N.actRight) ≫
        adj.counit.app N.X = _
    rw [hu]
    simp only [Functor.map_comp, Category.assoc]
    erw [← Functor.LaxMonoidal.μ_natural_left_assoc,
      ← Functor.LaxMonoidal.μ_natural_right_assoc, adj.counit_naturality,
      adj.map_μ_comp_counit_app_tensor_assoc]
    erw [Functor.Monoidal.μ_δ_assoc]
    simp only [tensorHom_def, comp_whiskerRight, Category.assoc]
    erw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      adj.left_triangle_components]
    simp

/-- The Hom equivalence lifting a monoidal adjunction to right modules over a fixed source
monoid. -/
@[stacks 0FRU "monoidal transport of right modules Hom equivalence"]
noncomputable def mapRightModuleHomEquiv (A : Mon C)
    (M : Bimod.RightModule A) (N : Bimod.RightModule (F.mapMon.obj A)) :
    ((F.mapRightModule A).obj M ⟶ N) ≃
      (M ⟶ (adj.mapRightModulePushforward A).obj N) where
  toFun := adj.mapRightModuleHomForward A M N
  invFun := adj.mapRightModuleHomBackward A M N
  left_inv := by
    intro g
    apply Bimod.hom_ext
    exact (adj.homEquiv M.X N.X).symm_apply_apply g.hom
  right_inv := by
    intro g
    apply Bimod.hom_ext
    exact (adj.homEquiv M.X N.X).apply_symm_apply g.hom

/-- The natural Hom equivalences lifting a monoidal adjunction to right modules over a fixed
source monoid. -/
noncomputable def mapRightModuleCoreHomEquiv (A : Mon C) :
    Adjunction.CoreHomEquiv (F.mapRightModule A) (adj.mapRightModulePushforward A) where
  homEquiv := adj.mapRightModuleHomEquiv A
  homEquiv_naturality_left_symm := by
    intro M' M N h g
    apply Bimod.hom_ext
    exact adj.homEquiv_naturality_left_symm h.hom g.hom
  homEquiv_naturality_right := by
    intro M N N' g h
    apply Bimod.hom_ext
    exact adj.homEquiv_naturality_right g.hom h.hom

/-- Monoidal transport of right modules is left adjoint to transport by the right adjoint
followed by restriction along the monoid-level unit. -/
@[stacks 0FRU "monoidal transport of right modules adjunction"]
noncomputable def mapRightModuleAdjunction (A : Mon C) :
    F.mapRightModule A ⊣ adj.mapRightModulePushforward A :=
  Adjunction.mkOfHomEquiv (adj.mapRightModuleCoreHomEquiv A)

/-- The adjoint mate of a target monoid morphism `F(A) ⟶ B`. -/
@[stacks 0FRU "adjoint mate of the coefficient morphism"]
noncomputable def rightModuleMate {A : Mon C} {B : Mon D}
    (f : F.mapMon.obj A ⟶ B) : A ⟶ G.mapMon.obj B :=
  adj.mapMon.homEquiv A B f

/-- The direct right adjoint to right-module base change along `f : F(A) ⟶ B`: transport
by `G`, then restrict scalars along the mate `A ⟶ G(B)`. -/
@[stacks 0FRU "right module pushforward along a coefficient morphism"]
noncomputable def baseChangeRightPushforward {A : Mon C} {B : Mon D}
    (f : F.mapMon.obj A ⟶ B) :
    Bimod.RightModule B ⥤ Bimod.RightModule A :=
  G.mapRightModule B ⋙
    Bimod.restrictRight (Mon.trivial C) (adj.rightModuleMate f)

/-- The compositional right adjoint to base change, before identifying its two successive
scalar restrictions with restriction along the mate. -/
noncomputable def baseChangeRightCompPushforward {A : Mon C} {B : Mon D}
    (f : F.mapMon.obj A ⟶ B) :
    Bimod.RightModule B ⥤ Bimod.RightModule A :=
  Bimod.restrictRight (Mon.trivial D) f ⋙ adj.mapRightModulePushforward A

/-- Successive restriction after monoidal transport is canonically isomorphic to direct
restriction along the adjoint mate of the coefficient morphism. -/
@[stacks 0FRU "mate comparison for right module pushforward"]
noncomputable def baseChangeRightPushforwardIso {A : Mon C} {B : Mon D}
    (f : F.mapMon.obj A ⟶ B) :
    adj.baseChangeRightCompPushforward f ≅ adj.baseChangeRightPushforward f :=
  NatIso.ofComponents
    (fun N ↦ Bimod.isoOfIso (Iso.refl (G.obj N.X))
      (Bimod.rightModule_left_act_hom
        ((adj.baseChangeRightCompPushforward f).obj N)
        ((adj.baseChangeRightPushforward f).obj N) (𝟙 _))
      (by
        have hm : (adj.rightModuleMate f).hom = adj.unit.app A.X ≫ G.map f.hom := by
          unfold rightModuleMate
          rw [homEquiv_apply]
          change (𝟙 _ ≫ adj.unit.app A.X ≫ 𝟙 _) ≫ G.map f.hom = _
          simp
        change ((G.obj N.X ◁ (adj.mapMon.unit.app A).hom) ≫
            Functor.LaxMonoidal.μ G N.X (F.obj A.X) ≫
            G.map ((N.X ◁ f.hom) ≫ N.actRight)) ≫ 𝟙 _ =
          (𝟙 _ ▷ A.X) ≫ (G.obj N.X ◁ (adj.rightModuleMate f).hom) ≫
            Functor.LaxMonoidal.μ G N.X B.X ≫ G.map N.actRight
        have hu : (adj.mapMon.unit.app A).hom = adj.unit.app A.X := by
          change 𝟙 _ ≫ adj.unit.app A.X ≫ 𝟙 _ = _
          simp
        rw [hm, hu]
        simp only [Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
          Category.comp_id, id_whiskerRight, Category.id_comp]
        erw [Functor.LaxMonoidal.μ_natural_right_assoc]))
    (by
      intro N N' g
      apply Bimod.hom_ext
      change G.map g.hom ≫ 𝟙 _ = 𝟙 _ ≫ G.map g.hom
      simp)

section

variable [HasCoequalizers D]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
variable [∀ X : D, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]

/-- Right-module base change along `f : F(A) ⟶ B` is left adjoint to transport by `G`
followed by restriction along its mate `A ⟶ G(B)`. -/
@[stacks 0FRU "right module base-change adjunction"]
noncomputable def baseChangeRightAdjunction {A : Mon C} {B : Mon D}
    (f : F.mapMon.obj A ⟶ B) :
    F.baseChangeRight A f ⊣ adj.baseChangeRightPushforward f :=
  ((adj.mapRightModuleAdjunction A).comp
    (Bimod.extendRestrictRightAdjunction f)).ofNatIsoRight
      (adj.baseChangeRightPushforwardIso f)

/-- The reusable Hom equivalence for right-module base change along a morphism of transported
monoids. -/
@[stacks 0FRU "right module base-change Hom equivalence"]
noncomputable def baseChangeRightHomEquiv {A : Mon C} {B : Mon D}
    (f : F.mapMon.obj A ⟶ B) (M : Bimod.RightModule A)
    (N : Bimod.RightModule B) :
    ((F.baseChangeRight A f).obj M ⟶ N) ≃
      (M ⟶ (adj.baseChangeRightPushforward f).obj N) :=
  (adj.baseChangeRightAdjunction f).homEquiv M N

end

end BackwardProofsAdjunction

end CategoryTheory.Adjunction

end
