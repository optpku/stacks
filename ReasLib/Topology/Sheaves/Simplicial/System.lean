module

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.Topology.Sheaves.Functors
public import ReasLib.CategoryTheory.Sites.IndexedSite.Topology
public import ReasLib.Topology.Sheaves.InverseLimit.Category
public import ReasLib.Topology.Sheaves.Simplicial.Site

/-!
# Sheaf systems on a simplicial space

The category of systems of sheaves on the stages of a simplicial space and its equivalence with
sheaves on the associated simplicial Zariski site.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace TopCat
open TopCat.Sheaf.InverseLimit
open TopCat.Presheaf.Pushforward renaming id → pushforwardId
open scoped Simplicial

noncomputable section

universe u v w

namespace CategoryTheory.SimplicialObject

variable (X : SimplicialObject TopCat.{u}) (C : Type (u + 1)) [Category.{u} C]

set_option backward.isDefEq.respectTransparency false in
/-- The assembled presheaf on `X_Zar` associated to a sheaf system. -/
def ofSheafSystemPresheaf (S : SheafSystem (C := C) X) : (zariskiSite X)ᵒᵖ ⥤ C where
  obj W := (S.stageSheaf W.unop.base).presheaf.obj (op W.unop.opens)
  map {W Z} η :=
    TopCat.Presheaf.PushforwardHomFamily.ofHomApp (S.stageMap η.unop.base).hom
      Z.unop.opens W.unop.opens η.unop.mapsTo
  map_id := by
    intro W
    dsimp [TopCat.Presheaf.PushforwardHomFamily.ofHomApp,
      DiagramOpens.Hom.base, DiagramOpens.Hom.id]
    change (S.stageMap (𝟙 W.unop.base)).hom.app (op W.unop.opens) ≫ _ = _
    rw [S.stageMap_id]
    simp [TopCat.Presheaf.pushforwardEq, ← Functor.map_comp]
    exact (S.stageSheaf W.unop.base).presheaf.map_id _
  map_comp := by
    intro U V W f g
    have hn := (S.stageMap g.unop.base).hom.naturality
      (homOfLE (show V.unop.opens ≤ (Opens.map (X.map f.unop.base)).obj U.unop.opens
        from f.unop.mapsTo)).op
    dsimp [TopCat.Presheaf.PushforwardHomFamily.ofHomApp]
    change (S.stageMap (g.unop.base ≫ f.unop.base)).hom.app (op U.unop.opens) ≫ _ = _
    rw [S.stageMap_comp]
    change (((S.stageMap f.unop.base).hom.app (op U.unop.opens) ≫
        (S.stageMap g.unop.base).hom.app
          (op ((Opens.map (X.map f.unop.base)).obj U.unop.opens))) ≫
        (TopCat.Presheaf.pushforwardEq (X.map_comp g.unop.base f.unop.base)
          (S.stageSheaf W.unop.base).presheaf).inv.app (op U.unop.opens)) ≫
        (S.stageSheaf W.unop.base).presheaf.map _ = _
    simp only [Category.assoc]
    rw [reassoc_of% hn]
    simp [TopCat.Presheaf.pushforwardEq]
    rw [← (S.stageSheaf W.unop.base).presheaf.map_comp,
      ← (S.stageSheaf W.unop.base).presheaf.map_comp]
    congr 3

/-- The component of a system morphism on sections over an object of `zariskiSite X`. -/
def _root_.TopCat.Sheaf.InverseLimit.SheafSystem.Hom.appOpens
    {S T : SheafSystem (C := C) X} (α : SheafSystem.Hom S T) (U : zariskiSite X) :
    (S.stageSheaf U.base).presheaf.obj (op U.opens) ⟶
      (T.stageSheaf U.base).presheaf.obj (op U.opens) :=
  (α.app U.base).hom.app (op U.opens)

/-- Equality of system morphisms can be checked at each stage. -/
private theorem sheafSystem_hom_ext {S T : SheafSystem (C := C) X}
    {α β : SheafSystem.Hom S T} (h : ∀ n, α.app n = β.app n) : α = β := by
  cases α with
  | mk αapp αnat =>
    cases β with
    | mk βapp βnat =>
      have he : αapp = βapp := funext h
      cases he
      rfl

theorem ofSheafSystem_isSheaf (S : SheafSystem (C := C) X) :
    Presheaf.IsSheaf (zariskiTopology X) (ofSheafSystemPresheaf X C S) := by
  have hpre : zariskiPrecoverage X =
      PreZeroHypercover.presieveImage (zariskiCoverings X) := by
    ext U R
    constructor
    · intro h
      rcases h with ⟨ι, V, hV, hSup, rfl⟩
      let eU : TopCat.DiagramOpens.ofOpens X U.base U.opens = U := by
        cases U
        rfl
      let E : PreZeroHypercover U :=
        { I₀ := ι
          X := fun i ↦ (TopCat.DiagramOpens.fiber X U.base).obj (V i)
          f := fun i ↦
            (TopCat.DiagramOpens.homOfLE (F := X) (hV i)) ≫ eqToHom eU }
      refine ⟨E, ?_, ?_⟩
      · change E.presieve₀ ∈ zariskiPrecoverage X U
        exact ⟨ι, V, hV, hSup, rfl⟩
      · apply le_antisymm
        · intro Y f hf
          rcases hf with ⟨i⟩
          exact ⟨i⟩
        · intro Y f hf
          rcases hf with ⟨i⟩
          exact ⟨i⟩
    · rintro ⟨E, hE, rfl⟩
      change E.presieve₀ ∈ zariskiPrecoverage X U
      exact hE
  have htop : zariskiTopology X =
      PreZeroHypercover.toGrothendieck (zariskiCoverings X) := by
    change (zariskiPrecoverage X).toGrothendieck = _
    rw [hpre]
    exact (PreZeroHypercover.toGrothendieck_eq_presieveImage (zariskiCoverings X)).symm
  have hmap_fiber {n : SimplexCategoryᵒᵖ} {W V : Opens (X.obj n)} (g : W ⟶ V) :
      (ofSheafSystemPresheaf X C S).map ((TopCat.DiagramOpens.fiber X n).map g).op =
        (S.stageSheaf n).presheaf.map g.op := by
    dsimp [ofSheafSystemPresheaf,
      TopCat.Presheaf.PushforwardHomFamily.ofHomApp]
    change (S.stageMap (𝟙 n)).hom.app (op V) ≫ _ = _
    rw [S.stageMap_id]
    simp [TopCat.Presheaf.pushforwardEq]
    change 𝟙 _ ≫ (S.stageSheaf n).presheaf.map _ ≫
      (S.stageSheaf n).presheaf.map _ = _
    simp only [Category.id_comp]
    rw [← (S.stageSheaf n).presheaf.map_comp]
    congr 1
  rw [htop]
  intro E
  rw [PreZeroHypercover.isSheaf_toGrothendieck_iff]
  intro U 𝒰 h𝒰
  change 𝒰.presieve₀.IsSheafFor
    (ofSheafSystemPresheaf X C S ⋙ coyoneda.obj (op E))
  have h𝒰' : 𝒰.presieve₀ ∈ zariskiPrecoverage X U := h𝒰
  rcases h𝒰' with ⟨ι, V, hV, hSup, hEq⟩
  rw [hEq]
  let eU : TopCat.DiagramOpens.ofOpens X U.base U.opens = U := by
    cases U
    rfl
  let p : ∀ i, (TopCat.DiagramOpens.fiber X U.base).obj (V i) ⟶ U :=
    fun i ↦ (TopCat.DiagramOpens.homOfLE (F := X) (hV i)) ≫ eqToHom eU
  have hmap_p (i : ι) :
      (ofSheafSystemPresheaf X C S).map (p i).op =
        (S.stageSheaf U.base).presheaf.map (homOfLE (hV i)).op := by
    dsimp [p, ofSheafSystemPresheaf,
      TopCat.Presheaf.PushforwardHomFamily.ofHomApp]
    change (S.stageMap (𝟙 U.base)).hom.app (op U.opens) ≫ _ = _
    rw [S.stageMap_id]
    simp [TopCat.Presheaf.pushforwardEq]
    change 𝟙 _ ≫ (S.stageSheaf U.base).presheaf.map _ ≫
      (S.stageSheaf U.base).presheaf.map _ = _
    simp only [Category.id_comp]
    rw [← (S.stageSheaf U.base).presheaf.map_comp]
    congr 1
  change (Presieve.ofArrows (fun i ↦ (TopCat.DiagramOpens.fiber X U.base).obj (V i)) p).IsSheafFor
    (ofSheafSystemPresheaf X C S ⋙ coyoneda.obj (op E))
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  change ∀ i, ((S.stageSheaf U.base).presheaf ⋙ coyoneda.obj (op E)).obj (op (V i)) at x
  have hstageFor :
      Presieve.IsSheafFor
        ((S.stageSheaf U.base).presheaf ⋙ coyoneda.obj (op E))
        (Presieve.ofArrows V (fun i ↦ homOfLE (hV i))) := by
    rw [Presieve.isSheafFor_iff_generate]
    apply (S.stageSheaf U.base).property E
    rw [Opens.mem_grothendieckTopology]
    intro y hy
    have hy' : y ∈ iSup V := hSup.symm ▸ hy
    obtain ⟨i, hyi⟩ := Opens.mem_iSup.mp hy'
    exact ⟨V i, homOfLE (hV i), Sieve.ofArrows_mk _ _ i, hyi⟩
  have hstageArrows :=
    (Presieve.isSheafFor_arrows_iff
      ((S.stageSheaf U.base).presheaf ⋙ coyoneda.obj (op E))
      (fun i ↦ homOfLE (hV i))).mp hstageFor
  have hx' :
      Presieve.Arrows.Compatible
        ((S.stageSheaf U.base).presheaf ⋙ coyoneda.obj (op E))
        (fun i ↦ homOfLE (hV i)) x := by
    intro i j W gi gj hij
    have hdiag : (TopCat.DiagramOpens.fiber X U.base).map gi ≫ p i =
        (TopCat.DiagramOpens.fiber X U.base).map gj ≫ p j := by
      apply TopCat.DiagramOpens.Hom.ext
      simp [p]
      rfl
    have hh := hx i j ((TopCat.DiagramOpens.fiber X U.base).obj W)
      ((TopCat.DiagramOpens.fiber X U.base).map gi)
      ((TopCat.DiagramOpens.fiber X U.base).map gj) hdiag
    change x i ≫ (ofSheafSystemPresheaf X C S).map
        ((TopCat.DiagramOpens.fiber X U.base).map gi).op =
      x j ≫ (ofSheafSystemPresheaf X C S).map
        ((TopCat.DiagramOpens.fiber X U.base).map gj).op at hh
    rw [hmap_fiber gi, hmap_fiber gj] at hh
    exact hh
  obtain ⟨t, ht, htu⟩ := hstageArrows x hx'
  refine ⟨t, ?_, ?_⟩
  · intro i
    change t ≫ (ofSheafSystemPresheaf X C S).map (p i).op = x i
    rw [hmap_p i]
    exact ht i
  · intro t' ht'
    apply htu
    intro i
    have hti := ht' i
    change t' ≫ (ofSheafSystemPresheaf X C S).map (p i).op = x i at hti
    rw [hmap_p i] at hti
    exact hti

set_option backward.isDefEq.respectTransparency false in
/-- Assemble a sheaf on `X_Zar` from a sheaf system. -/
def ofSheafSystem : SheafSystem.asCategory (C := C) (F := X) ⥤ Sheaf (zariskiTopology X) C where
  obj S := ⟨ofSheafSystemPresheaf X C S, ofSheafSystem_isSheaf X C S⟩
  map {S T} α := ObjectProperty.homMk
    { app := fun W ↦ TopCat.Sheaf.InverseLimit.SheafSystem.Hom.appOpens X C α W.unop
      naturality := by
        intro U V f
        have h := congrArg
          (fun k : S.stageSheaf U.unop.base ⟶
              (TopCat.Sheaf.pushforward C (X.map f.unop.base)).obj
                (T.stageSheaf V.unop.base) ↦
            (TopCat.Sheaf.ContinuousMapSheafMapFamily.homEquiv k).app
              V.unop.opens U.unop.opens f.unop.mapsTo)
          (α.naturality f.unop.base)
        exact (TopCat.Sheaf.ContinuousMapSheafMapFamily.homEquiv_naturality_right
          (S.stageMap f.unop.base) (α.app V.unop.base)
          V.unop.opens U.unop.opens f.unop.mapsTo).symm.trans
            (h.trans (TopCat.Sheaf.ContinuousMapSheafMapFamily.homEquiv_naturality_left
              (α.app U.unop.base) (T.stageMap f.unop.base)
              V.unop.opens U.unop.opens f.unop.mapsTo)) }
  map_id := by
    intro S
    apply ObjectProperty.hom_ext
    rfl
  map_comp := by
    intro S T U α β
    apply ObjectProperty.hom_ext
    rfl

/-- Sections of `ofSheafSystem.obj S` over `U` are the sections of `S.stageSheaf U.base`
over `U.opens`. -/
theorem ofSheafSystem_obj_app (S : SheafSystem (C := C) X) (U : zariskiSite X) :
    ((ofSheafSystem (C := C) X).obj S).obj.obj (op U) =
      (S.stageSheaf U.base).presheaf.obj (op U.opens) := rfl

/-- Section component of `toSheafSystemMap` over an open of the target stage. -/
def toSheafSystemMapApp (F : Sheaf (zariskiTopology X) C) {n m : SimplexCategoryᵒᵖ}
    (f : n ⟶ m) (V : (Opens (X.obj m))ᵒᵖ) :
    ((restrictToDegree X C m.unop).obj F).presheaf.obj V ⟶
      ((TopCat.Sheaf.pushforward C (X.map f)).obj
        ((restrictToDegree X C n.unop).obj F)).presheaf.obj V :=
  F.obj.map (pullbackHom X f V.unop).op

set_option backward.isDefEq.respectTransparency false in
/-- The transition of `toSheafSystem` at `f : n ⟶ m` is restriction of `F` along `pullbackHom f`. -/
def toSheafSystemMap (F : Sheaf (zariskiTopology X) C) {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    (restrictToDegree X C m.unop).obj F ⟶
      (TopCat.Sheaf.pushforward C (X.map f)).obj ((restrictToDegree X C n.unop).obj F) :=
  ⟨{ app := toSheafSystemMapApp X C F f,
       naturality := by
         intro U V i
         change F.obj.map ((DiagramOpens.fiber X m).map i.unop).op ≫
             F.obj.map (pullbackHom X f V.unop).op =
           F.obj.map (pullbackHom X f U.unop).op ≫
             F.obj.map ((DiagramOpens.fiber X n).map ((Opens.map (X.map f)).map i.unop)).op
         rw [← F.obj.map_comp, ← F.obj.map_comp]
         apply congrArg F.obj.map
         apply Quiver.Hom.unop_inj
         apply DiagramOpens.Hom.ext
         change f ≫ 𝟙 m = 𝟙 n ≫ f
         simp }⟩

set_option backward.isDefEq.respectTransparency false in
/-- Extract the sheaf system of degreewise restrictions from a sheaf on `X_Zar`. -/
def toSheafSystem : Sheaf (zariskiTopology X) C ⥤ SheafSystem.asCategory (C := C) (F := X) where
  obj F :=
    SheafSystem.of (F := X) (C := C)
      (fun n ↦ (restrictToDegree X C n.unop).obj F)
      (fun {n m} f ↦ toSheafSystemMap X C F f)
      (by
        intro n
        apply ObjectProperty.hom_ext
        ext V
        have hopen : (Opens.map (X.map (𝟙 n))).obj V.unop = V.unop := by
          rw [X.map_id]
          rfl
        change F.obj.map (pullbackHom X (𝟙 n) V.unop).op =
          𝟙 _ ≫ F.obj.map ((DiagramOpens.fiber X n).map (eqToHom hopen)).op
        rw [Category.id_comp]
        apply congrArg F.obj.map
        apply Quiver.Hom.unop_inj
        apply DiagramOpens.Hom.ext
        rfl)
      (by
        intro i j k a b
        apply ObjectProperty.hom_ext
        ext V
        have hopen : (Opens.map (X.map (b ≫ a))).obj V.unop =
            (Opens.map (X.map b)).obj ((Opens.map (X.map a)).obj V.unop) := by
          rw [X.map_comp]
          rfl
        change F.obj.map (pullbackHom X (b ≫ a) V.unop).op =
          (F.obj.map (pullbackHom X a V.unop).op ≫
            F.obj.map (pullbackHom X b ((Opens.map (X.map a)).obj V.unop)).op) ≫
              F.obj.map ((DiagramOpens.fiber X k).map (eqToHom hopen)).op
        rw [← F.obj.map_comp, ← F.obj.map_comp]
        apply congrArg F.obj.map
        apply Quiver.Hom.unop_inj
        apply DiagramOpens.Hom.ext
        change b ≫ a = 𝟙 k ≫ b ≫ a
        simp)

  map {F G} α :=
    TopCat.Sheaf.InverseLimit.SheafSystem.homMk
      (fun n ↦ (restrictToDegree X C n.unop).map α) (by
        intro j i a
        apply ObjectProperty.hom_ext
        ext V
        exact α.hom.naturality (pullbackHom X a V.unop).op)
  map_id := by
    intro F
    apply sheafSystem_hom_ext X C
    intro n
    exact (restrictToDegree X C n.unop).map_id F
  map_comp := by
    intro F G H α β
    apply sheafSystem_hom_ext X C
    intro n
    exact (restrictToDegree X C n.unop).map_comp α β

/-- The stage sheaf of `toSheafSystem.obj F` at `n` is the restriction of `F` to `X.obj n`. -/
theorem toSheafSystem_obj_obj (F : Sheaf (zariskiTopology X) C) (n : SimplexCategoryᵒᵖ) :
    ((toSheafSystem (C := C) X).obj F).stageSheaf n = (restrictToDegree X C n.unop).obj F := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Component of the unit isomorphism on underlying presheaves. -/
def unitIsoPresheaf (F : Sheaf (zariskiTopology X) C) :
    F.obj ⟶ ((ofSheafSystem (C := C) X).obj ((toSheafSystem (C := C) X).obj F)).obj where
  app := fun W ↦ 𝟙 _
  naturality := by
    intro U V f
    change F.obj.map f ≫ 𝟙 _ = 𝟙 _ ≫
      (F.obj.map (pullbackHom X f.unop.base U.unop.opens).op ≫
        F.obj.map ((DiagramOpens.fiber X V.unop.base).map
          (homOfLE (show V.unop.opens ≤
            (Opens.map (X.map f.unop.base)).obj U.unop.opens from f.unop.mapsTo))).op)
    simp only [Category.comp_id, Category.id_comp]
    rw [← F.obj.map_comp]
    apply congrArg F.obj.map
    apply Quiver.Hom.unop_inj
    apply DiagramOpens.Hom.ext
    change f.unop.base = 𝟙 _ ≫ f.unop.base
    simp

set_option backward.isDefEq.respectTransparency false in
/-- Component of the inverse unit isomorphism on underlying presheaves. -/
def unitIsoPresheafInv (F : Sheaf (zariskiTopology X) C) :
    ((ofSheafSystem (C := C) X).obj ((toSheafSystem (C := C) X).obj F)).obj ⟶ F.obj where
  app := fun W ↦ 𝟙 _
  naturality := by
    intro U V f
    have h := (unitIsoPresheaf X C F).naturality f
    simpa only [unitIsoPresheaf, Category.comp_id, Category.id_comp] using h.symm

set_option backward.isDefEq.respectTransparency false in
/-- The unit isomorphism of the sheaf-system equivalence, with identity components on sections. -/
def unitIso : 𝟭 (Sheaf (zariskiTopology X) C) ≅ toSheafSystem (C := C) X ⋙ ofSheafSystem (C := C) X :=
  NatIso.ofComponents
    (fun F ↦
      { hom := ObjectProperty.homMk (unitIsoPresheaf X C F)
        inv := ObjectProperty.homMk (unitIsoPresheafInv X C F)
        hom_inv_id := by
          apply ObjectProperty.hom_ext
          ext W
          exact Category.id_comp _
        inv_hom_id := by
          apply ObjectProperty.hom_ext
          ext W
          exact Category.id_comp _ })
    (by
      intro F G α
      apply ObjectProperty.hom_ext
      ext W
      change α.hom.app W ≫ 𝟙 _ = 𝟙 _ ≫ α.hom.app W
      simp)

set_option backward.isDefEq.respectTransparency false in
/-- Stagewise sheaf morphism from the assembled-then-restricted system back to `S`. -/
def counitIsoHomApp (S : SheafSystem (C := C) X) (n : SimplexCategoryᵒᵖ) :
    ((ofSheafSystem (C := C) X ⋙ toSheafSystem (C := C) X).obj S).stageSheaf n ⟶ S.stageSheaf n :=
  ⟨{
    app := fun _ ↦ 𝟙 _
    naturality := by
      intro U V i
      change ((S.stageMap (𝟙 n)).hom.app U ≫ _) ≫ 𝟙 _ =
        𝟙 _ ≫ (S.stageSheaf n).presheaf.map i
      rw [S.stageMap_id]
      simp only [TopCat.Sheaf.pushforward_obj_val, NatTrans.comp_app,
        TopCat.Presheaf.Pushforward.id_inv_app, Category.id_comp, op_unop,
        ObjectProperty.ι_obj, homOfLE_leOfHom, Category.comp_id]
      change (S.stageSheaf n).presheaf.map _ ≫ (S.stageSheaf n).presheaf.map _ =
        (S.stageSheaf n).presheaf.map i
      rw [← (S.stageSheaf n).presheaf.map_comp]
      congr 1 }⟩

set_option backward.isDefEq.respectTransparency false in
/-- Stagewise sheaf morphism from `S` to the assembled-then-restricted system. -/
def counitIsoInvApp (S : SheafSystem (C := C) X) (n : SimplexCategoryᵒᵖ) :
    S.stageSheaf n ⟶ ((ofSheafSystem (C := C) X ⋙ toSheafSystem (C := C) X).obj S).stageSheaf n :=
  ⟨{
    app := fun _ ↦ 𝟙 _
    naturality := by
      intro U V i
      have h := (counitIsoHomApp X C S n).hom.naturality i
      simpa only [counitIsoHomApp, Category.comp_id, Category.id_comp] using h.symm }⟩

set_option backward.isDefEq.respectTransparency false in
/-- The counit isomorphism of the sheaf-system equivalence, with identity components on stages. -/
def counitIso : ofSheafSystem (C := C) X ⋙ toSheafSystem (C := C) X ≅
    𝟭 (SheafSystem.asCategory (C := C) (F := X)) :=
  NatIso.ofComponents
    (fun S ↦
      { hom := TopCat.Sheaf.InverseLimit.SheafSystem.homMk (counitIsoHomApp X C S) (by
          intro j i a
          apply ObjectProperty.hom_ext
          ext V
          change ((S.stageMap a).hom.app V ≫ (S.stageSheaf j).presheaf.map (𝟙 _)) ≫
              𝟙 _ = 𝟙 _ ≫ (S.stageMap a).hom.app V
          rw [(S.stageSheaf j).presheaf.map_id]
          simp only [TopCat.Sheaf.pushforward_obj_val, Category.comp_id, Category.id_comp]
          exact Category.comp_id _)
        inv := TopCat.Sheaf.InverseLimit.SheafSystem.homMk (counitIsoInvApp X C S) (by
          intro j i a
          apply ObjectProperty.hom_ext
          ext V
          change (S.stageMap a).hom.app V ≫ 𝟙 _ =
            𝟙 _ ≫ ((S.stageMap a).hom.app V ≫ (S.stageSheaf j).presheaf.map (𝟙 _))
          rw [(S.stageSheaf j).presheaf.map_id]
          simp only [TopCat.Sheaf.pushforward_obj_val, Category.comp_id, Category.id_comp]
          exact (Category.comp_id _).symm)
        hom_inv_id := by
          apply sheafSystem_hom_ext X C
          intro n
          apply ObjectProperty.hom_ext
          ext U
          exact Category.id_comp _
        inv_hom_id := by
          apply sheafSystem_hom_ext X C
          intro n
          apply ObjectProperty.hom_ext
          ext U
          exact Category.id_comp _ })
    (by
      intro S T α
      apply sheafSystem_hom_ext X C
      intro n
      apply ObjectProperty.hom_ext
      ext U
      change (α.app n).hom.app U ≫ 𝟙 _ = 𝟙 _ ≫ (α.app n).hom.app U
      simp)

/-- The `C`-valued equivalence between sheaves on `X_Zar` and sheaf systems on `X`. -/
def sheafEquivalence : Sheaf (zariskiTopology X) C ≌
    SheafSystem.asCategory (C := C) (F := X) :=
  Equivalence.mk (toSheafSystem (C := C) X) (ofSheafSystem (C := C) X) (unitIso X C) (counitIso X C)

end CategoryTheory.SimplicialObject
