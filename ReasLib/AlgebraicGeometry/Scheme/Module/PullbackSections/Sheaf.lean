module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.PullbackSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.PullbackSections.CechEqualizer
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fpqc.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation.Standard

@[expose] public section

open AlgebraicGeometry CategoryTheory
open Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.PullbackSections

private theorem sectionsMap_comp {X : Scheme.{u}} {F G H : X.Modules}
    (α : F ⟶ G) (β : G ⟶ H) :
    globalSectionsMap (α ≫ β) = globalSectionsMap α ≫ globalSectionsMap β := rfl

private theorem sectionsMap_eqToHom {X : Scheme.{u}} {F G : X.Modules} (e : F = G) :
    globalSectionsMap (eqToHom e) = eqToHom (congrArg globalSections e) := by
  subst G
  rfl

private theorem sectionUnit_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    {F G : Y.Modules} (α : F ⟶ G) :
    globalSectionsMap α ≫ globalSectionsPullback f G =
      globalSectionsPullback f F ≫ globalSectionsMap ((pullback f).map α) := by
  exact congrArg (fun φ ↦ Hom.app φ ⊤)
    ((pullbackPushforwardAdjunction f).unit.naturality α)

private theorem comparison_congr {X T S : Scheme.{u}} (a b : X ⟶ T)
    (g : T ⟶ S) (h : a = b) (F : S.Modules) :
    eqToHom (congrArg (fun k ↦ globalSections ((pullback k).obj ((pullback g).obj F))) h) ≫
        globalSectionsMap ((pullbackComp b g).hom.app F) =
      globalSectionsMap ((pullbackComp a g).hom.app F) ≫
        eqToHom (congrArg (fun k ↦ globalSections ((pullback (k ≫ g)).obj F)) h) := by
  subst b
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem comparison_associativity {W X Y Z : Scheme.{u}}
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (F : Z.Modules) :
    (pullback f).map ((pullbackComp g h).hom.app F) ≫
      (pullbackComp f (g ≫ h)).hom.app F ≫
      eqToHom (congrArg (fun k ↦ (pullback k).obj F) (Category.assoc f g h).symm) =
    (pullbackComp f g).hom.app ((pullback h).obj F) ≫
      (pullbackComp (f ≫ g) h).hom.app F := by
  have hc := congrArg (fun α ↦ α.app F) (pseudofunctor_associativity f g h)
  change (pullbackComp f (g ≫ h)).inv.app F ≫
    (pullback f).map ((pullbackComp g h).inv.app F) ≫ 𝟙 _ ≫
    (pullbackComp f g).hom.app ((pullback h).obj F) ≫
    (pullbackComp (f ≫ g) h).hom.app F =
    eqToHom (congrArg (fun k ↦ (pullback k).obj F) (Category.assoc f g h).symm) at hc
  simp only [Category.id_comp] at hc
  have hcancel {Q : W.Modules}
      (k : (pullback f).obj ((pullback g).obj ((pullback h).obj F)) ⟶ Q) :
      (pullback f).map ((pullbackComp g h).hom.app F) ≫
        (pullback f).map ((pullbackComp g h).inv.app F) ≫ k = k := by
    rw [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
    change (pullback f).map (𝟙 ((pullback g).obj ((pullback h).obj F))) ≫ k = k
    rw [(pullback f).map_id, Category.id_comp]
  rw [← hc]
  simp only [Iso.hom_inv_id_app_assoc, hcancel]

set_option maxHeartbeats 1600000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical composition comparison commutes with every slice restriction. -/
theorem baseChange_naturality {S T : Scheme.{u}} (g : T ⟶ S) (F : S.Modules)
    {A B : Over T} (φ : A ⟶ B) :
    map (S := T) (A := A) (B := B) ((pullback g).obj F) φ ≫
        globalSectionsMap (X := A.left) ((pullbackComp A.hom g).hom.app F) =
      globalSectionsMap (X := B.left) ((pullbackComp B.hom g).hom.app F) ≫
        map (S := S) (A := (Over.map g).obj A) (B := (Over.map g).obj B)
          F ((Over.map g).map φ) := by
  have hc := congrArg (fun α ↦ globalSectionsMap (X := A.left) α)
    (comparison_associativity φ.left B.hom g F)
  simp only [sectionsMap_comp, sectionsMap_eqToHom] at hc
  have H := congrArg (fun k ↦
    globalSectionsPullback φ.left ((pullback B.hom).obj ((pullback g).obj F)) ≫ k ≫
      eqToHom (congrArg (fun k ↦ globalSections ((pullback (k ≫ g)).obj F)) (Over.w φ))) hc
  have Hn := congrArg (fun k ↦ k ≫
    globalSectionsMap (X := A.left) ((pullbackComp φ.left (B.hom ≫ g)).hom.app F) ≫
      eqToHom (congrArg (fun k ↦ globalSections ((pullback k).obj F))
        (Over.w ((Over.map g).map φ))))
    (sectionUnit_naturality φ.left ((pullbackComp B.hom g).hom.app F))
  dsimp only [map, globalSectionsPullbackComp]
  simp only [Category.assoc] at H Hn ⊢
  rw [comparison_congr (φ.left ≫ B.hom) A.hom g (Over.w φ) F, ← H]
  simp only [Over.map_obj_hom, Over.map_map_left, Functor.comp_obj] at Hn ⊢
  simp only [eqToHom_trans] at Hn ⊢
  exact Hn.symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Change of base for actual pullback sections, using only the specified
pullback-composition isomorphisms. -/
def baseChangeIso {S T : Scheme.{u}} (g : T ⟶ S) (F : S.Modules) :
    over T ((pullback g).obj F) ≅ (Over.map g).op ⋙ over S F :=
  NatIso.ofComponents (fun A ↦ {
    hom := globalSectionsMap (X := A.unop.left) ((pullbackComp A.unop.hom g).hom.app F)
    inv := globalSectionsMap (X := A.unop.left) ((pullbackComp A.unop.hom g).inv.app F)
    hom_inv_id := by rw [← sectionsMap_comp, Iso.hom_inv_id_app]; rfl
    inv_hom_id := by rw [← sectionsMap_comp, Iso.inv_hom_id_app]; rfl })
    (fun f ↦ baseChange_naturality g F f.unop)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On an open immersion, actual pullback sections are sections on its image open. -/
def openSectionsIso {X T : Scheme.{u}} (f : X ⟶ T) [IsOpenImmersion f]
    (F : T.Modules) : globalSections ((pullback f).obj F) ≅
      F.presheaf.obj (op (f ''ᵁ ⊤)) where
  hom := ((restrictFunctorIsoPullback f).inv.app F).app ⊤
  inv := ((restrictFunctorIsoPullback f).hom.app F).app ⊤
  hom_inv_id := by
    exact congrArg (fun α ↦ α.app ⊤) (Iso.inv_hom_id_app (restrictFunctorIsoPullback f) F)
  inv_hom_id := by
    exact congrArg (fun α ↦ α.app ⊤) (Iso.hom_inv_id_app (restrictFunctorIsoPullback f) F)

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem openSectionsIso_pullback {X T : Scheme.{u}} (f : X ⟶ T)
    [IsOpenImmersion f] (F : T.Modules) (m : sectionModule F) :
    (openSectionsIso f F).hom ((globalSectionsPullback f F).hom m) =
      F.presheaf.map (homOfLE (show f ''ᵁ ⊤ ≤ ⊤ from le_top)).op m := by
  exact congrArg (fun α ↦ (α.app ⊤).hom m)
    (restrictFunctorIsoPullback_inv_unit_app f F)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction of actual pullback sections becomes ordinary restriction on image opens. -/
theorem openSectionsIso_naturality {X Y T : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ T) (h : X ⟶ T)
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion h]
    (e : f ≫ g = h) (hle : h ''ᵁ ⊤ ≤ g ''ᵁ ⊤) (F : T.Modules)
    (s : globalSections ((pullback g).obj F)) :
    (openSectionsIso h F).hom
        ((map (S := T) F (Over.homMk (U := Over.mk h) (V := Over.mk g) f e)).hom s) =
      F.presheaf.map (homOfLE hle).op ((openSectionsIso g F).hom s) := by
  subst h
  dsimp only [map, globalSectionsPullbackComp, openSectionsIso]
  simp only [eqToHom_refl, Category.comp_id]
  change (((restrictFunctorIsoPullback (f ≫ g)).inv.app F).app ⊤)
      ((((pullbackComp f g).hom.app F).app ⊤)
        ((((pullbackPushforwardAdjunction f).unit.app ((pullback g).obj F)).app ⊤) s)) = _
  have H := restrictFunctorIsoPullback_top_naturality f g (f ≫ g) rfl hle F s
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Hom.id_app, CategoryTheory.id_apply] at H
  exact H

/-- Pullback along an open inclusion, evaluated on the top open, is the
original module evaluated on that open. -/
def openValueIso {T : Scheme.{u}} (F : T.Modules) (W : T.Opens) :
    globalSections ((pullback W.ι).obj F) ≅ F.presheaf.obj (op W) :=
  openSectionsIso W.ι F ≪≫ F.presheaf.mapIso (eqToIso W.ι_image_top).op.symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The open-value comparison carries pullback restriction to raw restriction. -/
theorem openValueIso_naturality {T : Scheme.{u}} (F : T.Modules)
    {V W : T.Opens} (i : V ⟶ W)
    (s : globalSections ((pullback W.ι).obj F)) :
    (openValueIso F V).hom
      ((map F (T.restrictFunctor.map i)).hom s) =
        F.presheaf.map i.op ((openValueIso F W).hom s) := by
  have h := openSectionsIso_naturality (T.homOfLE i.le) W.ι V.ι
    (by simp) (by simpa only [Scheme.Opens.ι_image_top] using i.le) F s
  change F.presheaf.map (eqToHom V.ι_image_top.symm).op
    ((openSectionsIso V.ι F).hom ((map F (T.restrictFunctor.map i)).hom s)) = _
  rw [show (openSectionsIso V.ι F).hom
    ((map F (T.restrictFunctor.map i)).hom s) = _ from h]
  have hm : F.presheaf.map (homOfLE
      (show V.ι ''ᵁ ⊤ ≤ W.ι ''ᵁ ⊤ from by
        simpa only [Scheme.Opens.ι_image_top] using i.le)).op ≫
      F.presheaf.map (eqToHom V.ι_image_top.symm).op =
    F.presheaf.map (eqToHom W.ι_image_top.symm).op ≫ F.presheaf.map i.op := by
    rw [← F.presheaf.map_comp, ← F.presheaf.map_comp]
    congr 1
  exact ConcreteCategory.congr_hom hm ((openSectionsIso W.ι F).hom s)

/-- Actual pullback sections on all open subschemes form the original
additive presheaf, including its restriction maps. No quasi-coherence is needed. -/
def openRestrictionIso {T : Scheme.{u}} (F : T.Modules) :
    T.restrictFunctor.op ⋙ over T F ≅ F.presheaf :=
  NatIso.ofComponents (fun W ↦ openValueIso F W.unop) (by
    intro V W i
    ext s
    exact openValueIso_naturality F i.unop s)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Compatible pullback sections on an arbitrary open cover glue uniquely on the base.
This assertion does not require quasi-coherence. -/
theorem existsUnique_openCover (T : Scheme.{u}) (F : T.Modules) (cover : T.OpenCover)
    (s : ∀ i, globalSections ((pullback (cover.f i)).obj F))
    (hs : Presieve.Arrows.Compatible (over T F ⋙ CategoryTheory.forget AddCommGrpCat)
      (fun i ↦ Over.homMk (U := Over.mk (cover.f i))
        (V := Over.mk (𝟙 T)) (cover.f i) (by simp)) s) :
    ∃! m : sectionModule F, ∀ i, (globalSectionsPullback (cover.f i) F).hom m = s i := by
  let U (i : cover.I₀) : T.Opens := cover.f i ''ᵁ ⊤
  let sf (i : cover.I₀) : F.presheaf.obj (op (U i)) :=
    (openSectionsIso (cover.f i) F).hom (s i)
  have hc : TopCat.Presheaf.IsCompatible F.presheaf U sf := by
    intro i j
    let V : T.Opens := U i ⊓ U j
    have hi : Set.range V.ι ⊆ Set.range (cover.f i) := by
      rw [Scheme.Opens.range_ι]
      simpa [U] using
        (show (V : Set T) ⊆ (U i : Set T) from inf_le_left)
    have hj : Set.range V.ι ⊆ Set.range (cover.f j) := by
      rw [Scheme.Opens.range_ι]
      simpa [U] using
        (show (V : Set T) ⊆ (U j : Set T) from inf_le_right)
    let fi := IsOpenImmersion.lift (cover.f i) V.ι hi
    let fj := IsOpenImmersion.lift (cover.f j) V.ι hj
    have hfi : fi ≫ cover.f i = V.ι := IsOpenImmersion.lift_fac _ _ _
    have hfj : fj ≫ cover.f j = V.ι := IsOpenImmersion.lift_fac _ _ _
    haveI : IsOpenImmersion fi := IsOpenImmersion.of_comp fi (cover.f i)
    haveI : IsOpenImmersion fj := IsOpenImmersion.of_comp fj (cover.f j)
    have ei : V.ι ''ᵁ ⊤ ≤ cover.f i ''ᵁ ⊤ := by
      rw [Scheme.Opens.ι_image_top]
      exact inf_le_left
    have ej : V.ι ''ᵁ ⊤ ≤ cover.f j ''ᵁ ⊤ := by
      rw [Scheme.Opens.ι_image_top]
      exact inf_le_right
    have he := hs i j (Over.mk V.ι) (Over.homMk fi hfi) (Over.homMk fj hfj)
      (by ext; simpa using hfi.trans hfj.symm)
    have he' := congrArg (openSectionsIso V.ι F).hom he
    change (openSectionsIso V.ι F).hom ((map (S := T) F
      (Over.homMk (U := Over.mk V.ι) (V := Over.mk (cover.f i)) fi hfi)).hom (s i)) =
      (openSectionsIso V.ι F).hom ((map (S := T) F
        (Over.homMk (U := Over.mk V.ι) (V := Over.mk (cover.f j)) fj hfj)).hom (s j)) at he'
    rw [openSectionsIso_naturality fi (cover.f i) V.ι hfi ei,
      openSectionsIso_naturality fj (cover.f j) V.ι hfj ej] at he'
    have he'' := congrArg
      (F.presheaf.map (eqToHom V.ι_image_top.symm).op) he'
    have ri : F.presheaf.map (homOfLE ei).op ≫
        F.presheaf.map (eqToHom V.ι_image_top.symm).op =
          F.presheaf.map (TopologicalSpace.Opens.infLELeft (U i) (U j)).op := by
      rw [← Functor.map_comp]
      exact congrArg (fun k ↦ F.presheaf.map k) (Subsingleton.elim _ _)
    have rj : F.presheaf.map (homOfLE ej).op ≫
        F.presheaf.map (eqToHom V.ι_image_top.symm).op =
          F.presheaf.map (TopologicalSpace.Opens.infLERight (U i) (U j)).op := by
      rw [← Functor.map_comp]
      exact congrArg (fun k ↦ F.presheaf.map k) (Subsingleton.elim _ _)
    simp only [← CategoryTheory.comp_apply, Category.assoc, ri, rj] at he''
    exact he''
  have hcover : (⊤ : T.Opens) ≤ iSup U := by
    simpa only [U, Scheme.Hom.image_top_eq_opensRange, cover.iSup_opensRange] using
      (le_refl (⊤ : T.Opens))
  obtain ⟨m, hm, hu⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat T.toTopCat)
    U ⊤ (fun i ↦ homOfLE le_top) hcover sf hc
  refine ⟨m, ?_, ?_⟩
  · intro i
    apply (ConcreteCategory.isIso_iff_bijective (openSectionsIso (cover.f i) F).hom).mp
      (by infer_instance) |>.1
    rw [openSectionsIso_pullback]
    exact hm i
  · intro n hn
    apply hu n
    intro i
    rw [← openSectionsIso_pullback, hn i]

set_option backward.isDefEq.respectTransparency false in
private theorem identityUnit_inv (T : Scheme.{u}) (F : T.Modules)
    (t : globalSections ((pullback (𝟙 T)).obj F)) :
    (globalSectionsPullback (𝟙 T) F).hom
      ((globalSectionsMap ((pullbackId T).hom.app F)).hom t) = t := by
  let e := globalSectionsMap ((pullbackId T).hom.app F)
  haveI : IsIso e := by
    refine ⟨⟨globalSectionsMap ((pullbackId T).inv.app F), ?_, ?_⟩⟩
    · rw [← sectionsMap_comp, Iso.hom_inv_id_app]; rfl
    · rw [← sectionsMap_comp, Iso.inv_hom_id_app]; rfl
  apply (ConcreteCategory.isIso_iff_bijective e).mp (by infer_instance) |>.1
  exact ConcreteCategory.congr_hom (sectionUnit_id F) (e.hom t)

set_option maxHeartbeats 800000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The pullback-section presheaf satisfies the sheaf condition for an arbitrary
open cover of the identity object. -/
theorem isSheafFor_openCover (T : Scheme.{u}) (F : T.Modules) (cover : T.OpenCover) :
    Presieve.IsSheafFor (over T F ⋙ CategoryTheory.forget AddCommGrpCat)
      (Presieve.ofArrows (fun i ↦ Over.mk (cover.f i)) (fun i ↦
        Over.homMk (V := Over.mk (𝟙 T)) (cover.f i) (by simp))) := by
  rw [Presieve.isSheafFor_arrows_iff]
  intro s hs
  obtain ⟨m, hm, hu⟩ := existsUnique_openCover T F cover s hs
  refine ⟨(globalSectionsPullback (𝟙 T) F).hom m, ?_, ?_⟩
  · intro i
    let π : Over.mk (cover.f i) ⟶ Over.mk (𝟙 T) := Over.homMk (cover.f i) (by simp)
    change (map (S := T) F π).hom ((globalSectionsPullback (𝟙 T) F).hom m) = s i
    calc
      _ = (globalSectionsPullback (cover.f i) F).hom m := map_pullback (S := T) F π m
      _ = s i := hm i
  · intro t ht
    let e := globalSectionsMap ((pullbackId T).hom.app F)
    have he : (globalSectionsPullback (𝟙 T) F).hom (e.hom t) = t := identityUnit_inv T F t
    have hmt : e.hom t = m := hu _ (by
      intro i
      have h := map_pullback (S := T) F (Over.homMk (U := Over.mk (cover.f i))
        (V := Over.mk (𝟙 T)) (cover.f i) (by simp)) (e.hom t)
      change (map (S := T) F (Over.homMk (U := Over.mk (cover.f i))
        (V := Over.mk (𝟙 T)) (cover.f i) (by simp))).hom
          ((globalSectionsPullback (𝟙 T) F).hom (e.hom t)) =
        (globalSectionsPullback (cover.f i) F).hom (e.hom t) at h
      rw [he] at h
      exact h.symm.trans (ht i))
    exact he.symm.trans (congrArg (globalSectionsPullback (𝟙 T) F).hom hmt)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The sheaf condition over a chart can be checked after changing the base to
that chart. No affine hypothesis is used in this comparison. -/
theorem isSheafFor_of_baseChange {S T : Scheme.{u}} (a : T ⟶ S) (F : S.Modules)
    {I : Type*} (U : I → Scheme.{u}) (f : ∀ i, U i ⟶ T)
    (h : Presieve.IsSheafFor
      (over T ((pullback a).obj F) ⋙ CategoryTheory.forget AddCommGrpCat)
      (Presieve.ofArrows (fun i ↦ Over.mk (f i)) (fun i ↦
        Over.homMk (V := Over.mk (𝟙 T)) (f i) (by simp)))) :
    Presieve.IsSheafFor (over S F ⋙ CategoryTheory.forget AddCommGrpCat)
      (Presieve.ofArrows (fun i ↦ Over.mk (f i ≫ a)) (fun i ↦
        Over.homMk (V := Over.mk a) (f i) rfl)) := by
  let Q := over S F ⋙ CategoryTheory.forget AddCommGrpCat
  let π (i : I) : Over.mk (f i) ⟶ Over.mk (𝟙 T) := Over.homMk (f i) (by simp)
  let R : Sieve (Over.mk (𝟙 T)) := Sieve.ofArrows (fun i ↦ Over.mk (f i)) π
  let e : (Over.map a).obj (Over.mk (𝟙 T)) ≅ Over.mk a :=
    Over.isoMk (Iso.refl T) (by simp)
  have hh : Presieve.IsSheafFor ((Over.map a).op ⋙ Q) R.arrows := by
    rw [← Presieve.isSheafFor_iff_generate]
    exact Presieve.isSheafFor_iso
      (Functor.isoWhiskerRight (baseChangeIso a F) (CategoryTheory.forget AddCommGrpCat)) h
  have hh' := (Presieve.isSheafFor_over_map_op_comp_iff a Q R e).mp hh
  dsimp only [R] at hh'
  rw [Sieve.functorPushforward_ofArrows] at hh'
  have hpb := Sieve.pullback_ofArrows_of_iso
    (fun i ↦ (Over.map a).obj (Over.mk (f i)))
    (fun i ↦ (Over.map a).map (π i)) e.symm
  change Sieve.pullback e.inv _ = _ at hpb
  rw [hpb, ← Presieve.isSheafFor_iff_generate] at hh'
  convert! hh' using 1

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem isSheafFor_over_of_baseChange {S : Scheme.{u}} (F : S.Modules)
    (T : Over S) {I : Type*} (U : I → Over S) (f : ∀ i, U i ⟶ T)
    (h : Presieve.IsSheafFor
      (over T.left ((pullback T.hom).obj F) ⋙ CategoryTheory.forget AddCommGrpCat)
      (Presieve.ofArrows (fun i ↦ Over.mk (f i).left) (fun i ↦
        Over.homMk (V := Over.mk (𝟙 T.left)) (f i).left (by simp)))) :
    Presieve.IsSheafFor (over S F ⋙ CategoryTheory.forget AddCommGrpCat)
      (Presieve.ofArrows U f) := by
  obtain ⟨T, a, rfl⟩ := T.mk_surjective
  have hh := isSheafFor_of_baseChange a F (fun i ↦ (U i).left) (fun i ↦ (f i).left) h
  rw [Presieve.isSheafFor_iff_generate] at hh ⊢
  convert! hh using 1
  apply congrArg (fun R : Sieve (Over.mk a) ↦ R.arrows)
  apply (Sieve.overEquiv (Over.mk a)).injective
  simp only [Sieve.overEquiv_ofArrows]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Actual pullback sections form a Zariski sheaf, for every module on every base. -/
theorem isSheaf_zariski (S : Scheme.{u}) (F : S.Modules) :
    Presheaf.IsSheaf (Scheme.zariskiTopology.over S) (over S F) := by
  apply Presheaf.isSheaf_of_isSheaf_comp
    (s := CategoryTheory.forget AddCommGrpCat)
  rw [isSheaf_iff_isSheaf_of_type,
    over_toGrothendieck_eq_toGrothendieck_comap_forget,
    Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange]
  intro T R hR
  obtain ⟨I, U, f, rfl⟩ := R.exists_eq_ofArrows
  rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows] at hR
  let cover : T.left.OpenCover := {
    I₀ := I
    X i := (U i).left
    f i := (f i).left
    mem₀ := hR }
  apply isSheafFor_over_of_baseChange F T U f
  exact isSheafFor_openCover T.left ((pullback T.hom).obj F) cover

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The actual affine Čech equalizer gives the sheaf condition on a standard
fpqc cover of the identity object. The module and all restriction maps are
the given geometric ones. -/
theorem isSheafFor_standardFpqc (T : Scheme.{u}) (F : T.Modules)
    [F.IsQuasicoherent] (cover : StandardFpqcCover T) :
    Presieve.IsSheafFor (over T F ⋙ CategoryTheory.forget AddCommGrpCat)
      (Presieve.ofArrows (CechEqualizer.chart cover) (fun i ↦
        Over.homMk (V := Over.mk (𝟙 T)) (cover.map i)
          (by simp [CechEqualizer.chart]))) := by
  let π (i : Fin cover.n) : CechEqualizer.chart cover i ⟶ Over.mk (𝟙 T) :=
    Over.homMk (cover.map i) (by simp [CechEqualizer.chart])
  rw [Presieve.isSheafFor_arrows_iff]
  intro s hs
  have hs' : CechEqualizer.Compatible cover F s := by
    intro i j
    exact hs i j (CechEqualizer.overlap cover i j)
      (CechEqualizer.first cover i j) (CechEqualizer.second cover i j)
      (by ext; exact CategoryTheory.Limits.pullback.condition)
  obtain ⟨m, hm, _⟩ := CechEqualizer.existsUnique_of_compatible cover F s hs'
  refine ⟨(globalSectionsPullback (𝟙 T) F).hom m, ?_, ?_⟩
  · intro i
    exact (map_pullback (S := T) F (π i) m).trans (congrFun hm i)
  · intro t ht
    let e := globalSectionsMap ((pullbackId T).hom.app F)
    haveI : IsIso e := by
      refine ⟨⟨globalSectionsMap ((pullbackId T).inv.app F), ?_, ?_⟩⟩
      · rw [← sectionsMap_comp, Iso.hom_inv_id_app]; rfl
      · rw [← sectionsMap_comp, Iso.inv_hom_id_app]; rfl
    have he : (globalSectionsPullback (𝟙 T) F).hom (e.hom t) = t := by
      apply (ConcreteCategory.isIso_iff_bijective e).mp (by infer_instance) |>.1
      exact ConcreteCategory.congr_hom (sectionUnit_id F) (e.hom t)
    have hmt : e.hom t = m := by
      apply CechEqualizer.restrict_injective cover F
      ext i
      have h := map_pullback (S := T) F (π i) (e.hom t)
      change (map (S := T) F (π i)).hom ((globalSectionsPullback (𝟙 T) F).hom (e.hom t)) =
        (globalSectionsPullback (cover.map i) F).hom (e.hom t) at h
      rw [he] at h
      exact h.symm.trans ((ht i).trans (congrFun hm i).symm)
    exact he.symm.trans (congrArg (globalSectionsPullback (𝟙 T) F).hom hmt)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Actual pullback sections satisfy the singleton sheaf condition for every
faithfully flat map between affine charts over an arbitrary base. -/
theorem isSheafFor_affineFaithfullyFlat (S : Scheme.{u}) (F : S.Modules)
    [F.IsQuasicoherent] {U V : Over S} (f : V ⟶ U)
    [IsAffine U.left] [IsAffine V.left] [Flat f.left] [Surjective f.left] :
    Presieve.IsSheafFor (over S F ⋙ CategoryTheory.forget AddCommGrpCat)
      (Presieve.singleton f) := by
  let cover : StandardFpqcCover U.left := {
    isAffineTarget := inferInstance
    n := 1
    U _ := V.left
    map _ := f.left
    isAffine _ := inferInstance
    flat _ := inferInstance
    cover t := ⟨0, f.left.surjective t⟩ }
  have h := isSheafFor_over_of_baseChange F U (fun _ : Fin 1 ↦ V) (fun _ ↦ f)
    (isSheafFor_standardFpqc U.left ((pullback U.hom).obj F) cover)
  simpa only [Presieve.ofArrows_of_unique] using h

/-- Pullback sections of a quasi-coherent module form an fpqc sheaf over every base. -/
theorem isSheaf_fpqc (S : Scheme.{u}) (ℱ : S.Modules) [ℱ.IsQuasicoherent] :
    Presheaf.IsSheaf (Scheme.fpqcTopology.over S) (over S ℱ) := by
  apply Presheaf.isSheaf_of_isSheaf_comp
    (s := CategoryTheory.forget AddCommGrpCat)
  apply (isSheaf_fpqcTopology_over_iff_zariski_and_affineFaithfullyFlat S _).mpr
  constructor
  · exact Presheaf.isSheaf_comp_of_isSheaf _ _ _ (isSheaf_zariski S ℱ)
  · intro U V f _ _ _ _
    exact isSheafFor_affineFaithfullyFlat S ℱ f

/-- Pullback sections of a quasi-coherent module form a sheaf for each of the five standard
topologies on schemes over the base. -/
theorem isSheaf_standard (τ : StandardTopology) (S : Scheme.{u})
    (ℱ : S.Modules) [ℱ.IsQuasicoherent] :
    Presheaf.IsSheaf (τ.overTopology S) (over S ℱ) := by
  apply (isSheaf_fpqc S ℱ).of_le
  have hτ : τ.overTopology S = τ.precoverage.toGrothendieck.over S := by
    cases τ <;> rfl
  rw [hτ]
  intro U R hR
  exact Precoverage.toGrothendieck_mono
    (le_trans (StandardTopology.precoverage_le_fppfPrecoverage τ)
      Scheme.fppfPrecoverage_le_fpqcPrecoverage) _ hR

end AlgebraicGeometry.Scheme.Modules.PullbackSections
