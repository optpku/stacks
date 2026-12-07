module

public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Module.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Module.AffineSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.ChangeOfRings.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct ChangeOfRings

noncomputable section

set_option maxRecDepth 4096

universe u v w

namespace AlgebraicGeometry.Scheme.Modules.PullbackSections

variable {S : Scheme.{u}}

/-- The restriction map on global sections of pullback modules along a morphism of schemes over
`S`. -/
noncomputable def map (ℱ : S.Modules) {A B : Over S} (φ : A ⟶ B) :
    Scheme.Modules.globalSections ((Scheme.Modules.pullback B.hom).obj ℱ) ⟶
      Scheme.Modules.globalSections ((Scheme.Modules.pullback A.hom).obj ℱ) :=
  let h := congrArg
    (fun f : A.left ⟶ S ↦
      Scheme.Modules.globalSections ((Scheme.Modules.pullback f).obj ℱ))
    (Over.w φ)
  Scheme.Modules.globalSectionsPullbackComp φ.left B.hom ℱ ≫ eqToHom h

private lemma sectionsMap_comp {X : Scheme.{u}} {F G H : X.Modules}
    (α : F ⟶ G) (β : G ⟶ H) :
    globalSectionsMap (α ≫ β) = globalSectionsMap α ≫ globalSectionsMap β := rfl

private lemma sectionsMap_eqToHom {X : Scheme.{u}} {F G : X.Modules} (e : F = G) :
    globalSectionsMap (eqToHom e) = eqToHom (congrArg globalSections e) := by
  subst G
  rfl

private lemma naturality {X Y : Scheme.{u}} (f : X ⟶ Y) {F G : Y.Modules} (α : F ⟶ G) :
    globalSectionsMap α ≫ globalSectionsPullback f G =
      globalSectionsPullback f F ≫ globalSectionsMap ((pullback f).map α) := by
  have h := (pullbackPushforwardAdjunction f).unit.naturality α
  have htop := congrArg (fun φ ↦ Hom.app φ ⊤) h
  exact htop

private lemma comp_unit {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (F : Z.Modules) :
    globalSectionsPullback g F ≫ globalSectionsPullback f ((pullback g).obj F) =
      globalSectionsPullback (f ≫ g) F ≫ globalSectionsMap ((pullbackComp f g).inv.app F) := by
  have h := unit_conjugateEquiv
    ((pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction f))
    (pullbackPushforwardAdjunction (f ≫ g)) (pullbackComp f g).inv F
  rw [conjugateEquiv_pullbackComp_inv, Adjunction.comp_unit_app] at h
  have htop := congrArg (fun φ ↦ Hom.app φ ⊤) h
  exact htop

set_option backward.isDefEq.respectTransparency false in
private lemma comp_coherence {W X Y Z : Scheme.{u}}
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (F : Z.Modules) :
    (pullbackComp f g).inv.app ((pullback h).obj F) ≫
      (pullback f).map ((pullbackComp g h).hom.app F) ≫
      (pullbackComp f (g ≫ h)).hom.app F ≫
      eqToHom (congrArg (fun k ↦ (pullback k).obj F) (Category.assoc f g h).symm) =
      (pullbackComp (f ≫ g) h).hom.app F := by
  have hc := congrArg (fun α ↦ α.app F) (pseudofunctor_associativity f g h)
  change (pullbackComp f (g ≫ h)).inv.app F ≫
    (pullback f).map ((pullbackComp g h).inv.app F) ≫ 𝟙 _ ≫
    (pullbackComp f g).hom.app ((pullback h).obj F) ≫
    (pullbackComp (f ≫ g) h).hom.app F =
    eqToHom (congrArg (fun k ↦ (pullback k).obj F) (Category.assoc f g h).symm) at hc
  simp only [Category.id_comp] at hc
  have hc' := congrArg (fun k ↦
    (pullbackComp f g).inv.app ((pullback h).obj F) ≫
      (pullback f).map ((pullbackComp g h).hom.app F) ≫
      (pullbackComp f (g ≫ h)).hom.app F ≫ k) hc
  have hcancel {Q : W.Modules}
      (k : (pullback f).obj ((pullback g).obj ((pullback h).obj F)) ⟶ Q) :
      (pullback f).map ((pullbackComp g h).hom.app F) ≫
        (pullback f).map ((pullbackComp g h).inv.app F) ≫ k = k := by
    rw [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
    change (pullback f).map (𝟙 ((pullback g).obj ((pullback h).obj F))) ≫ k = k
    rw [(pullback f).map_id, Category.id_comp]
  simpa only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app_assoc,
    hcancel, eqToHom_app] using hc'.symm

set_option backward.isDefEq.respectTransparency false in
private lemma comp_sections {W X Y Z : Scheme.{u}}
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (F : Z.Modules) :
    globalSectionsPullbackComp g h F ≫ globalSectionsPullbackComp f (g ≫ h) F ≫
      eqToHom (congrArg (fun k ↦ globalSections ((pullback k).obj F))
        (Category.assoc f g h).symm) =
      globalSectionsPullbackComp (f ≫ g) h F := by
  let e := eqToHom (congrArg (fun k ↦ globalSections ((pullback k).obj F))
    (Category.assoc f g h).symm)
  have hc : globalSectionsMap ((pullbackComp f g).inv.app ((pullback h).obj F)) ≫
      globalSectionsMap ((pullback f).map ((pullbackComp g h).hom.app F)) ≫
      globalSectionsMap ((pullbackComp f (g ≫ h)).hom.app F) ≫
      eqToHom (congrArg (fun k ↦ globalSections ((pullback k).obj F))
        (Category.assoc f g h).symm) =
      globalSectionsMap ((pullbackComp (f ≫ g) h).hom.app F) := by
    simpa only [sectionsMap_comp, sectionsMap_eqToHom] using
      congrArg (fun φ ↦ globalSectionsMap φ) (comp_coherence f g h F)
  dsimp only [globalSectionsPullbackComp]
  calc
    _ = globalSectionsPullback g ((pullback h).obj F) ≫
        (globalSectionsPullback f ((pullback g).obj ((pullback h).obj F)) ≫
          globalSectionsMap ((pullback f).map ((pullbackComp g h).hom.app F))) ≫
        globalSectionsMap ((pullbackComp f (g ≫ h)).hom.app F) ≫ e := by
      rw [← naturality]
      simp only [Category.assoc, e]
    _ = (globalSectionsPullback g ((pullback h).obj F) ≫
          globalSectionsPullback f ((pullback g).obj ((pullback h).obj F))) ≫
        globalSectionsMap ((pullback f).map ((pullbackComp g h).hom.app F)) ≫
        globalSectionsMap ((pullbackComp f (g ≫ h)).hom.app F) ≫ e := by
      simp only [Category.assoc]
    _ = (globalSectionsPullback (f ≫ g) ((pullback h).obj F) ≫
          globalSectionsMap ((pullbackComp f g).inv.app ((pullback h).obj F))) ≫
        globalSectionsMap ((pullback f).map ((pullbackComp g h).hom.app F)) ≫
        globalSectionsMap ((pullbackComp f (g ≫ h)).hom.app F) ≫ e := by
      rw [comp_unit]
    _ = globalSectionsPullback (f ≫ g) ((pullback h).obj F) ≫
        globalSectionsMap ((pullbackComp (f ≫ g) h).hom.app F) := by
      simpa only [Category.assoc] using congrArg
        (fun k ↦ globalSectionsPullback (f ≫ g) ((pullback h).obj F) ≫ k) hc

set_option backward.isDefEq.respectTransparency false in
/-- The restriction map on pullback-module global sections is the identity on an identity
morphism over `S`. -/
theorem map_id (ℱ : S.Modules) (A : Over S) : map ℱ (𝟙 A) = 𝟙 _ := by
  have hcomp : (pullbackComp (𝟙 A.left) A.hom).hom.app ℱ ≫
      eqToHom (congrArg (fun f ↦ (pullback f).obj ℱ) (Category.id_comp A.hom)) =
      (pullbackId A.left).hom.app ((pullback A.hom).obj ℱ) := by
    apply (cancel_epi ((pullbackComp (𝟙 A.left) A.hom).inv.app ℱ)).mp
    have h := congrArg (fun α ↦ α.app ℱ) (pseudofunctor_right_unitality A.hom)
    change (pullbackComp (𝟙 A.left) A.hom).inv.app ℱ ≫
      (pullbackId A.left).hom.app ((pullback A.hom).obj ℱ) ≫ 𝟙 _ =
      eqToHom (congrArg (fun k ↦ (pullback k).obj ℱ) (Category.id_comp A.hom)) at h
    simpa only [Category.comp_id, Iso.inv_hom_id_app_assoc] using h.symm
  have hcompG : globalSectionsMap ((pullbackComp (𝟙 A.left) A.hom).hom.app ℱ) ≫
      eqToHom (congrArg
        (fun f ↦ globalSections ((pullback f).obj ℱ)) (Category.id_comp A.hom)) =
      globalSectionsMap ((pullbackId A.left).hom.app ((pullback A.hom).obj ℱ)) := by
    simpa only [sectionsMap_comp, sectionsMap_eqToHom] using
      congrArg (fun φ ↦ globalSectionsMap φ) hcomp
  have h := unit_conjugateEquiv Adjunction.id (pullbackPushforwardAdjunction (𝟙 A.left))
    (pullbackId A.left).hom ((pullback A.hom).obj ℱ)
  rw [conjugateEquiv_pullbackId_hom] at h
  have htop := congrArg (fun φ ↦ Hom.app φ ⊤) h
  change (𝟙 (globalSections ((pullback A.hom).obj ℱ))) =
    globalSectionsPullback (𝟙 A.left) ((pullback A.hom).obj ℱ) ≫
      globalSectionsMap ((pullbackId A.left).hom.app ((pullback A.hom).obj ℱ)) at htop
  unfold map globalSectionsPullbackComp
  simp only [Over.id_left]
  rw [Category.assoc, hcompG]
  exact htop.symm

/-- Restriction maps on pullback-module global sections respect composition over `S`. -/
theorem map_comp (ℱ : S.Modules) {A B C : Over S} (φ : A ⟶ B) (ψ : B ⟶ C) :
    map ℱ (φ ≫ ψ) = map ℱ ψ ≫ map ℱ φ := by
  dsimp only [map]
  simp only [Category.assoc]
  rw [← eqToHom_naturality_assoc (fun k ↦ globalSectionsPullbackComp φ.left k ℱ) (Over.w ψ)]
  have hs := congrArg
    (fun k ↦ k ≫ eqToHom (congrArg
      (fun k ↦ globalSections ((pullback k).obj ℱ)) (Over.w (φ ≫ ψ))))
    (comp_sections φ.left ψ.left C.hom ℱ)
  simpa only [Category.assoc, eqToHom_trans, Over.comp_left] using hs.symm

/-- The presheaf on schemes over `S` sending `f : T ⟶ S` to the additive group of global
sections of `f^*ℱ`. -/
noncomputable def over (S : Scheme.{u}) (ℱ : S.Modules) :
    (Over S)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj A := Scheme.Modules.globalSections
    ((Scheme.Modules.pullback A.unop.hom).obj ℱ)
  map φ := map ℱ φ.unop
  map_id A := map_id ℱ A.unop
  map_comp φ ψ := map_comp ℱ ψ.unop φ.unop

/-- The value of `over S ℱ` at `f : T ⟶ S` is the global sections of `f^*ℱ`. -/
theorem over_obj (S : Scheme.{u}) (ℱ : S.Modules) (A : Over S) :
    (over S ℱ).obj (op A) =
      Scheme.Modules.globalSections ((Scheme.Modules.pullback A.hom).obj ℱ) := rfl

/-- The action of `over S ℱ` on a morphism over `S` is the corresponding restriction map. -/
theorem over_map (S : Scheme.{u}) (ℱ : S.Modules) {A B : Over S} (φ : A ⟶ B) :
    (over S ℱ).map φ.op = map ℱ φ := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The unit on sections respects pullback composition. -/
theorem sectionUnit_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Z.Modules) :
    globalSectionsPullback g F ≫ globalSectionsPullbackComp f g F =
      globalSectionsPullback (f ≫ g) F := by
  unfold globalSectionsPullbackComp
  rw [← Category.assoc, comp_unit, Category.assoc, ← sectionsMap_comp,
    Iso.inv_hom_id_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The identity pullback unit becomes the identity under the canonical pullback comparison. -/
theorem sectionUnit_id {X : Scheme.{u}} (F : X.Modules) :
    globalSectionsPullback (𝟙 X) F ≫ globalSectionsMap ((pullbackId X).hom.app F) =
      𝟙 (globalSections F) := by
  have h := unit_conjugateEquiv Adjunction.id (pullbackPushforwardAdjunction (𝟙 X))
    (pullbackId X).hom F
  rw [conjugateEquiv_pullbackId_hom] at h
  have htop := congrArg (fun φ ↦ Hom.app φ ⊤) h
  exact htop.symm

/-- Top-open sections with their native global-function action. -/
abbrev sectionModule {X : Scheme.{u}} (F : X.Modules) : ModuleCat.{u} Γ(X, ⊤) :=
  (RingedSpace.moduleGlobalSectionsFunctor X.toRingedSpace).obj F

/-- The actual pullback unit on top-open sections, with its semilinearity bundled. -/
def sectionUnit {X Y : Scheme.{u}} (f : X ⟶ Y) (F : Y.Modules) :
    sectionModule F ⟶ (ModuleCat.restrictScalars f.appTop.hom).obj
      (sectionModule ((pullback f).obj F)) :=
  ((pullbackPushforwardAdjunction f).unit.app F).val.app (op ⊤)

/-- The bundled linear unit evaluates to the actual sheaf unit. -/
@[simp] theorem sectionUnit_apply {X Y : Scheme.{u}} (f : X ⟶ Y) (F : Y.Modules)
    (m : sectionModule F) :
    (sectionUnit f F).hom m =
      (((pullbackPushforwardAdjunction f).unit.app F).val.app (op ⊤)).hom m := rfl

/-- Forgetting scalars in the global-section unit preserves its element map. -/
@[simp] theorem globalSectionsPullback_apply {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Y.Modules) (m : sectionModule F) :
    (globalSectionsPullback f F).hom m =
      (((pullbackPushforwardAdjunction f).unit.app F).val.app (op ⊤)).hom m := rfl

/-- The canonical tensor comparison, defined for every scheme morphism by the pullback unit.
On pure tensors it sends `a ⊗ m` to `a • f^*m`. Invertibility requires affine hypotheses. -/
def tensorToSections {X Y : Scheme.{u}} (f : X ⟶ Y) (F : Y.Modules) :
    (ModuleCat.extendScalars f.appTop.hom).obj (sectionModule F) ⟶
      sectionModule ((pullback f).obj F) :=
  ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars f.appTop.hom (sectionUnit f F)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison has the expected value on pure tensors. -/
theorem tensorToSections_tmul {X Y : Scheme.{u}} (f : X ⟶ Y) (F : Y.Modules)
    (a : Γ(X, ⊤)) (m : sectionModule F) :
    (tensorToSections f F).hom (a ⊗ₜ[Γ(Y, ⊤), f.appTop.hom] m) =
      a • (globalSectionsPullback f F).hom m := by
  letI : Module Γ(Y, ⊤) Γ(X, ⊤) := Module.compHom _ f.appTop.hom
  letI : Module Γ(Y, ⊤) (sectionModule ((pullback f).obj F)) :=
    Module.compHom _ f.appTop.hom
  unfold tensorToSections
  erw [ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars_hom_apply,
    TensorProduct.lift.tmul]
  rfl

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The tensor comparison on the identity morphism is scalar multiplication, after the
canonical identification of identity pullback with the original module. -/
theorem tensorToSections_id {X : Scheme.{u}} (F : X.Modules)
    (a : Γ(X, ⊤)) (m : sectionModule F) :
    (((pullbackId X).hom.app F).val.app (op ⊤)).hom
      ((tensorToSections (𝟙 X) F).hom (a ⊗ₜ[Γ(X, ⊤), (𝟙 X : X ⟶ X).appTop.hom] m)) =
        a • m := by
  rw [tensorToSections_tmul]
  rw [LinearMap.map_smul]
  have hi := congrArg (fun k : globalSections F ⟶ globalSections F ↦ k.hom m)
    (sectionUnit_id F)
  exact congrArg (fun t : sectionModule F ↦ a • t) hi

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Successive tensor comparison agrees on generators with comparison for the composite
morphism, using the specified pullback-composition isomorphism. -/
theorem tensorToSections_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Z.Modules) (a : Γ(X, ⊤)) (m : sectionModule F) :
    (((pullbackComp f g).hom.app F).val.app (op ⊤)).hom
      ((tensorToSections f ((pullback g).obj F)).hom
        (a ⊗ₜ[Γ(Y, ⊤), f.appTop.hom] (globalSectionsPullback g F).hom m)) =
      (tensorToSections (f ≫ g) F).hom (a ⊗ₜ[Γ(Z, ⊤), (f ≫ g).appTop.hom] m) := by
  rw [tensorToSections_tmul, tensorToSections_tmul]
  rw [LinearMap.map_smul]
  have hi := congrArg (fun k : globalSections F ⟶
      globalSections ((pullback (f ≫ g)).obj F) ↦ k.hom m) (sectionUnit_comp f g F)
  exact congrArg (fun t : sectionModule ((pullback (f ≫ g)).obj F) ↦ a • t) hi

set_option backward.isDefEq.respectTransparency false in
/-- The top affine chart comparison returns the pullback of a section to that section. -/
private theorem affineChartSections_unit {X : Scheme.{u}} [IsAffine X] (F : X.Modules)
    (m : sectionModule F) :
    (affineOpenSectionsIso F ⟨⊤, isAffineOpen_top X⟩).hom
      ((((restrictFunctorIsoPullback (isAffineOpen_top X).fromSpec).inv.app F).app ⊤)
        ((globalSectionsPullback (isAffineOpen_top X).fromSpec F).hom m)) = m := by
  have h := congrArg (fun k ↦ (k.app ⊤).hom m)
    (restrictFunctorIsoPullback_inv_unit_app (isAffineOpen_top X).fromSpec F)
  change (((restrictFunctorIsoPullback (isAffineOpen_top X).fromSpec).inv.app F).app ⊤)
    ((globalSectionsPullback (isAffineOpen_top X).fromSpec F).hom m) =
      F.presheaf.map (homOfLE ((isAffineOpen_top X).fromSpec.image_preimage_le ⊤)).op m at h
  rw [affineOpenSectionsIso_hom_apply]
  change F.presheaf.map _
    ((((restrictFunctorIsoPullback (isAffineOpen_top X).fromSpec).inv.app F).app ⊤)
      ((globalSectionsPullback (isAffineOpen_top X).fromSpec F).hom m)) = m
  rw [h]
  erw [← CategoryTheory.comp_apply, ← Functor.map_comp]
  change F.presheaf.map (𝟙 (op ⊤)) m = m
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem affineChartSections_inv_unit {X : Scheme.{u}} [IsAffine X] (F : X.Modules)
    (m : sectionModule F) :
    (((restrictFunctorIsoPullback (isAffineOpen_top X).fromSpec).hom.app F).app ⊤)
        ((affineOpenSectionsIso F ⟨⊤, isAffineOpen_top X⟩).inv m) =
      (globalSectionsPullback (isAffineOpen_top X).fromSpec F).hom m := by
  have h := affineChartSections_unit F m
  have h' := congrArg (fun x ↦
    (((restrictFunctorIsoPullback (isAffineOpen_top X).fromSpec).hom.app F).app ⊤)
      ((affineOpenSectionsIso F ⟨⊤, isAffineOpen_top X⟩).inv x)) h
  have hi := congrArg (fun k ↦ (k.app ⊤).hom
      ((globalSectionsPullback (isAffineOpen_top X).fromSpec F).hom m))
    (Iso.inv_hom_id_app (restrictFunctorIsoPullback (isAffineOpen_top X).fromSpec) F)
  change (((restrictFunctorIsoPullback (isAffineOpen_top X).fromSpec).hom.app F).app ⊤)
    ((((restrictFunctorIsoPullback (isAffineOpen_top X).fromSpec).inv.app F).app ⊤)
      ((globalSectionsPullback (isAffineOpen_top X).fromSpec F).hom m)) =
    (globalSectionsPullback (isAffineOpen_top X).fromSpec F).hom m at hi
  have he := ConcreteCategory.congr_hom
    (affineOpenSectionsIso F ⟨⊤, isAffineOpen_top X⟩).hom_inv_id
    ((((restrictFunctorIsoPullback (isAffineOpen_top X).fromSpec).inv.app F).app ⊤)
      ((globalSectionsPullback (isAffineOpen_top X).fromSpec F).hom m))
  change (affineOpenSectionsIso F ⟨⊤, isAffineOpen_top X⟩).inv
    ((affineOpenSectionsIso F ⟨⊤, isAffineOpen_top X⟩).hom
      ((((restrictFunctorIsoPullback (isAffineOpen_top X).fromSpec).inv.app F).app ⊤)
        ((globalSectionsPullback (isAffineOpen_top X).fromSpec F).hom m))) = _ at he
  erw [he, hi] at h'
  exact h'.symm

set_option backward.isDefEq.respectTransparency false in
theorem sectionUnit_congr {X Y : Scheme.{u}} (f g : X ⟶ Y) (h : f = g)
    (F : Y.Modules) :
    globalSectionsPullback f F ≫ globalSectionsMap ((pullbackCongr h).hom.app F) =
      globalSectionsPullback g F := by
  subst g
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem sectionUnit_square {W X Y Z : Scheme.{u}}
    (a : W ⟶ X) (b : X ⟶ Z) (c : W ⟶ Y) (d : Y ⟶ Z)
    (h : a ≫ b = c ≫ d) (F : Z.Modules) :
    globalSectionsPullback b F ≫ globalSectionsPullback a ((pullback b).obj F) ≫
      globalSectionsMap ((pullbackComp a b).hom.app F) ≫
      globalSectionsMap ((pullbackCongr h).hom.app F) ≫
      globalSectionsMap ((pullbackComp c d).inv.app F) =
    globalSectionsPullback d F ≫ globalSectionsPullback c ((pullback d).obj F) := by
  change globalSectionsPullback b F ≫ globalSectionsPullbackComp a b F ≫
      globalSectionsMap ((pullbackCongr h).hom.app F) ≫
      globalSectionsMap ((pullbackComp c d).inv.app F) = _
  rw [← Category.assoc, sectionUnit_comp, ← Category.assoc, sectionUnit_congr]
  exact (comp_unit c d F).symm

/-! The following construction transports the affine tilde--Γ change-of-rings
comparison along the canonical `isoSpec` maps.  In particular, its inverse is
an explicit composite of named isomorphisms; it is not obtained by choosing a
preimage of `tensorToSections`. -/

set_option backward.isDefEq.respectTransparency false in
noncomputable def affineTensorSectionsIso {X Y : Scheme.{u}} (f : X ⟶ Y) (F : Y.Modules)
    [IsAffine X] [IsAffine Y] [F.IsQuasicoherent] :
    (ModuleCat.extendScalars f.appTop.hom).obj (sectionModule F) ≅
      sectionModule ((pullback f).obj F) := by
  let R : CommRingCat.{u} := CommRingCat.of Γ(Y, ⊤)
  let T : CommRingCat.{u} := CommRingCat.of Γ(X, ⊤)
  let φ : R ⟶ T := f.appTop
  let f₀ : Spec T ⟶ Spec R := Spec.map φ
  let gY : Spec R ⟶ Y := (isAffineOpen_top Y).fromSpec
  let gX : Spec T ⟶ X := (isAffineOpen_top X).fromSpec
  let F₀ : (Spec R).Modules := (restrictFunctor gY).obj F
  letI : F₀.IsQuasicoherent := isQuasicoherent_restrictFunctor gY F
  let M₀ : ModuleCat R := (moduleSpecΓFunctor (R := R)).obj F₀
  let eY : M₀ ≅ sectionModule F :=
    affineOpenSectionsIso F ⟨⊤, isAffineOpen_top Y⟩
  let q₁ : (pullback f₀).obj F₀ ≅
      (pullback (f₀ ≫ gY)).obj F :=
    (pullback f₀).mapIso ((restrictFunctorIsoPullback gY).app F) ≪≫
      (pullbackComp f₀ gY).app F
  have hg : f₀ ≫ gY = gX ≫ f := by
    simpa only [gY, gX, f₀, φ, IsAffineOpen.fromSpec_top] using
      Scheme.isoSpec_inv_naturality f
  let q₂ : (pullback (f₀ ≫ gY)).obj F ≅
      (pullback (gX ≫ f)).obj F :=
    (pullbackCongr hg).app F
  let q₃ : (pullback (gX ≫ f)).obj F ≅
      (pullback gX).obj ((pullback f).obj F) :=
    (pullbackComp gX f).symm.app F
  let q : (pullback f₀).obj F₀ ≅
      (pullback gX).obj ((pullback f).obj F) := q₁ ≪≫ q₂ ≪≫ q₃
  let eX : (moduleSpecΓFunctor (R := T)).obj ((pullback f₀).obj F₀) ≅
      sectionModule ((pullback f).obj F) :=
    ((moduleSpecΓFunctor (R := T)).mapIso q) ≪≫
      ((moduleSpecΓFunctor (R := T)).mapIso
        ((restrictFunctorIsoPullback gX).app ((pullback f).obj F))).symm ≪≫
      (affineOpenSectionsIso ((pullback f).obj F) ⟨⊤, isAffineOpen_top X⟩)
  let eSpec : (ModuleCat.extendScalars φ.hom).obj M₀ ≅
      (moduleSpecΓFunctor (R := T)).obj ((pullback f₀).obj F₀) :=
    AlgebraicGeometry.tilde.ChangeOfRings.Pullback.sectionsIso φ F₀
  exact (ModuleCat.extendScalars φ.hom).mapIso eY.symm ≪≫ eSpec ≪≫ eX

/-- The affine comparison itself is invertible by the inverse carried by the
tilde--Γ construction.  This fact is independent of its identification with
the pullback-unit comparison. -/
theorem affineTensorSectionsIso_hom_isIso {X Y : Scheme.{u}}
    (f : X ⟶ Y) (F : Y.Modules) [IsAffine X] [IsAffine Y] [F.IsQuasicoherent] :
    IsIso (affineTensorSectionsIso f F).hom := by infer_instance

/-- The explicit affine inverse is the inverse field of `affineTensorSectionsIso`.
The displayed `Iso` is constructed from tilde--Γ and pullback comparisons; no
`asIso (tensorToSections ...)` or choice of a section is used. -/
noncomputable def sectionsToTensor {X Y : Scheme.{u}} (f : X ⟶ Y) (F : Y.Modules)
    [IsAffine X] [IsAffine Y] [F.IsQuasicoherent] :
    sectionModule ((pullback f).obj F) ⟶
      (ModuleCat.extendScalars f.appTop.hom).obj (sectionModule F) :=
  (affineTensorSectionsIso f F).inv

@[simp] theorem sectionsToTensor_eq_affineTensorSectionsIso_inv {X Y : Scheme.{u}}
    (f : X ⟶ Y) (F : Y.Modules) [IsAffine X] [IsAffine Y] [F.IsQuasicoherent] :
    sectionsToTensor f F = (affineTensorSectionsIso f F).inv := rfl

/-! The compatibility of this transported comparison with the pullback unit
is recorded as a named proposition.  The inverse data above do not depend on
this proposition. -/
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem affineTensorSectionsIso_hom_eq_tensorToSections {X Y : Scheme.{u}}
    (f : X ⟶ Y) (F : Y.Modules) [IsAffine X] [IsAffine Y] [F.IsQuasicoherent] :
    (affineTensorSectionsIso f F).hom = tensorToSections f F := by
  let R : CommRingCat.{u} := CommRingCat.of Γ(Y, ⊤)
  let T : CommRingCat.{u} := CommRingCat.of Γ(X, ⊤)
  let φ : R ⟶ T := f.appTop
  let f₀ : Spec T ⟶ Spec R := Spec.map φ
  let gY : Spec R ⟶ Y := (isAffineOpen_top Y).fromSpec
  let gX : Spec T ⟶ X := (isAffineOpen_top X).fromSpec
  let F₀ : (Spec R).Modules := (restrictFunctor gY).obj F
  letI : F₀.IsQuasicoherent := isQuasicoherent_restrictFunctor gY F
  let eY := affineOpenSectionsIso F ⟨⊤, isAffineOpen_top Y⟩
  let αY := (restrictFunctorIsoPullback gY).app F
  have hg : f₀ ≫ gY = gX ≫ f := by
    simpa only [gY, gX, f₀, φ, IsAffineOpen.fromSpec_top] using
      Scheme.isoSpec_inv_naturality f
  apply ((ModuleCat.extendRestrictScalarsAdj f.appTop.hom).homEquiv _ _).injective
  ext m
  rw [ModuleCat.extendRestrictScalarsAdj_homEquiv_apply,
    ModuleCat.extendRestrictScalarsAdj_homEquiv_apply]
  rw [tensorToSections_tmul, one_smul]
  change (affineOpenSectionsIso ((pullback f).obj F) ⟨⊤, isAffineOpen_top X⟩).hom
    ((((restrictFunctorIsoPullback gX).inv.app ((pullback f).obj F)).app ⊤)
      ((((pullbackComp gX f).inv.app F).app ⊤)
        ((((pullbackCongr hg).hom.app F).app ⊤)
          ((((pullbackComp f₀ gY).hom.app F).app ⊤)
            ((((pullback f₀).map αY.hom).app ⊤)
              ((AlgebraicGeometry.tilde.ChangeOfRings.Pullback.sectionsIso φ F₀).hom
                ((ModuleCat.extendScalars φ.hom).map eY.inv
                  ((1 : Γ(X, ⊤)) ⊗ₜ[Γ(Y, ⊤), f.appTop.hom] m)))))))) = _
  rw [ModuleCat.ExtendScalars.map_tmul]
  change (affineOpenSectionsIso ((pullback f).obj F) ⟨⊤, isAffineOpen_top X⟩).hom
    ((((restrictFunctorIsoPullback gX).inv.app ((pullback f).obj F)).app ⊤)
      ((((pullbackComp gX f).inv.app F).app ⊤)
        ((((pullbackCongr hg).hom.app F).app ⊤)
          ((((pullbackComp f₀ gY).hom.app F).app ⊤)
            ((((pullback f₀).map αY.hom).app ⊤)
              ((AlgebraicGeometry.tilde.ChangeOfRings.Pullback.sectionsIso φ F₀).hom
                ((ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app _ (eY.inv m)))))))) = _
  rw [AlgebraicGeometry.tilde.ChangeOfRings.Pullback.sectionsIso_hom_one_tmul]
  let l : globalSections ((pullback f₀).obj ((pullback gY).obj F)) →
      globalSections ((pullback gX).obj ((pullback f).obj F)) := fun x ↦
    (((pullbackComp gX f).inv.app F).app ⊤)
      ((((pullbackCongr hg).hom.app F).app ⊤)
        ((((pullbackComp f₀ gY).hom.app F).app ⊤) x))
  let k : globalSections ((pullback gX).obj ((pullback f).obj F)) →
      sectionModule ((pullback f).obj F) := fun x ↦
    (affineOpenSectionsIso ((pullback f).obj F) ⟨⊤, isAffineOpen_top X⟩).hom
      ((((restrictFunctorIsoPullback gX).inv.app ((pullback f).obj F)).app ⊤) x)
  have hn := ConcreteCategory.congr_hom (naturality f₀ αY.hom) (eY.inv m)
  change (globalSectionsPullback f₀ ((pullback gY).obj F)).hom
      ((αY.hom.app ⊤) (eY.inv m)) =
    (((pullback f₀).map αY.hom).app ⊤)
      ((globalSectionsPullback f₀ F₀).hom (eY.inv m)) at hn
  have hi : ((αY.hom.app ⊤) (eY.inv m)) =
      (globalSectionsPullback gY F).hom m := affineChartSections_inv_unit F m
  have hs := ConcreteCategory.congr_hom (sectionUnit_square f₀ gY gX f hg F) m
  change l ((globalSectionsPullback f₀ ((pullback gY).obj F)).hom
      ((globalSectionsPullback gY F).hom m)) =
    (globalSectionsPullback gX ((pullback f).obj F)).hom
      ((globalSectionsPullback f F).hom m) at hs
  change k (l ((((pullback f₀).map αY.hom).app ⊤)
    ((globalSectionsPullback f₀ F₀).hom (eY.inv m)))) = _
  calc
    _ = k (l ((globalSectionsPullback f₀ ((pullback gY).obj F)).hom
        ((αY.hom.app ⊤) (eY.inv m)))) := congrArg (fun x ↦ k (l x)) hn.symm
    _ = k (l ((globalSectionsPullback f₀ ((pullback gY).obj F)).hom
        ((globalSectionsPullback gY F).hom m))) :=
      congrArg (fun x ↦ k (l ((globalSectionsPullback f₀ ((pullback gY).obj F)).hom x))) hi
    _ = k ((globalSectionsPullback gX ((pullback f).obj F)).hom
        ((globalSectionsPullback f F).hom m)) := congrArg k hs
    _ = (globalSectionsPullback f F).hom m := affineChartSections_unit ((pullback f).obj F) _

theorem affineTensorSectionsIso_hom_inv_id {X Y : Scheme.{u}}
    (f : X ⟶ Y) (F : Y.Modules) [IsAffine X] [IsAffine Y] [F.IsQuasicoherent] :
    tensorToSections f F ≫ (affineTensorSectionsIso f F).inv = 𝟙 _ := by
  rw [← affineTensorSectionsIso_hom_eq_tensorToSections]
  exact (affineTensorSectionsIso f F).hom_inv_id

theorem affineTensorSectionsIso_inv_hom_id {X Y : Scheme.{u}}
    (f : X ⟶ Y) (F : Y.Modules) [IsAffine X] [IsAffine Y] [F.IsQuasicoherent] :
    (affineTensorSectionsIso f F).inv ≫ tensorToSections f F = 𝟙 _ := by
  rw [← affineTensorSectionsIso_hom_eq_tensorToSections]
  exact (affineTensorSectionsIso f F).inv_hom_id

/-- Affine pullback comparison for a quasi-coherent module.  Its inverse is
the explicit transported map above; only the equality with the canonical
forward map is recorded as a named proposition. -/
theorem tensorToSections_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) (F : Y.Modules)
    [IsAffine X] [IsAffine Y] [F.IsQuasicoherent] : IsIso (tensorToSections f F) := by
  rw [← affineTensorSectionsIso_hom_eq_tensorToSections]
  infer_instance

/-- The affine tensor comparison bundles the canonical forward map with the
explicit tilde--Γ inverse. -/
noncomputable def affineTensorIso {X Y : Scheme.{u}} (f : X ⟶ Y) (F : Y.Modules)
    [IsAffine X] [IsAffine Y] [F.IsQuasicoherent] :
    (ModuleCat.extendScalars f.appTop.hom).obj (sectionModule F) ≅
      sectionModule ((pullback f).obj F) where
  hom := tensorToSections f F
  inv := sectionsToTensor f F
  hom_inv_id := affineTensorSectionsIso_hom_inv_id f F
  inv_hom_id := affineTensorSectionsIso_inv_hom_id f F

@[simp] theorem tensorToSections_sectionsToTensor {X Y : Scheme.{u}}
    (f : X ⟶ Y) (F : Y.Modules) [IsAffine X] [IsAffine Y] [F.IsQuasicoherent]
    (s : sectionModule ((pullback f).obj F)) :
    (tensorToSections f F).hom ((sectionsToTensor f F).hom s) = s :=
  ConcreteCategory.congr_hom (affineTensorIso f F).inv_hom_id s

@[simp] theorem sectionsToTensor_tensorToSections {X Y : Scheme.{u}}
    (f : X ⟶ Y) (F : Y.Modules) [IsAffine X] [IsAffine Y] [F.IsQuasicoherent]
    (t : (ModuleCat.extendScalars f.appTop.hom).obj (sectionModule F)) :
    (sectionsToTensor f F).hom ((tensorToSections f F).hom t) = t :=
  ConcreteCategory.congr_hom (affineTensorIso f F).hom_inv_id t

set_option backward.isDefEq.respectTransparency false in
/-- The reverse comparison sends a scalar multiple of a pulled-back section to its pure
tensor. This is a calculation for the specified inverse, not an existence assertion. -/
@[simp] theorem sectionsToTensor_smul_pullback {X Y : Scheme.{u}}
    (f : X ⟶ Y) (F : Y.Modules) [IsAffine X] [IsAffine Y] [F.IsQuasicoherent]
    (a : Γ(X, ⊤)) (m : sectionModule F) :
    (sectionsToTensor f F).hom (a • (globalSectionsPullback f F).hom m) =
      a ⊗ₜ[Γ(Y, ⊤), f.appTop.hom] m := by
  rw [← tensorToSections_tmul, sectionsToTensor_tensorToSections]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting an affine tensor generator pulls back its coefficient. This applies in
particular to inclusions of affine basis opens. -/
theorem affineTensorIso_restrict {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Z.Modules) [IsAffine Y] [IsAffine Z] [F.IsQuasicoherent]
    (a : Γ(Y, ⊤)) (m : sectionModule F) :
    (globalSectionsPullbackComp f g F).hom
      ((affineTensorIso g F).hom.hom (a ⊗ₜ[Γ(Z, ⊤), g.appTop.hom] m)) =
    f.appTop.hom a • (globalSectionsPullback (f ≫ g) F).hom m := by
  change (globalSectionsMap ((pullbackComp f g).hom.app F)).hom
    ((globalSectionsPullback f ((pullback g).obj F)).hom
      ((tensorToSections g F).hom (a ⊗ₜ[Γ(Z, ⊤), g.appTop.hom] m))) = _
  rw [tensorToSections_tmul]
  have hu : (globalSectionsPullback f ((pullback g).obj F)).hom
      (a • (globalSectionsPullback g F).hom m) =
      f.appTop.hom a • (globalSectionsPullback f ((pullback g).obj F)).hom
        ((globalSectionsPullback g F).hom m) :=
    (sectionUnit f ((pullback g).obj F)).hom.map_smul a _
  rw [hu]
  change (((pullbackComp f g).hom.app F).val.app (op ⊤)).hom
    (f.appTop.hom a • _) = _
  rw [LinearMap.map_smul]
  have hi := congrArg (fun k : globalSections F ⟶
      globalSections ((pullback (f ≫ g)).obj F) ↦ k.hom m) (sectionUnit_comp f g F)
  exact congrArg (fun t : sectionModule ((pullback (f ≫ g)).obj F) ↦ f.appTop.hom a • t) hi

set_option backward.isDefEq.respectTransparency false in
/-- The inverse affine comparison computes restricted tensor generators without
unfolding the transported tilde construction. -/
theorem sectionsToTensor_restrict {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Z.Modules) [IsAffine X] [IsAffine Y] [IsAffine Z] [F.IsQuasicoherent]
    (a : Γ(Y, ⊤)) (m : sectionModule F) :
    (sectionsToTensor (f ≫ g) F).hom
      ((globalSectionsPullbackComp f g F).hom
        ((affineTensorIso g F).hom.hom (a ⊗ₜ[Γ(Z, ⊤), g.appTop.hom] m))) =
      f.appTop.hom a ⊗ₜ[Γ(Z, ⊤), (f ≫ g).appTop.hom] m := by
  rw [affineTensorIso_restrict, sectionsToTensor_smul_pullback]

/-- Actual restriction comparison on native top sections. -/
noncomputable def pullbackRestrictSectionsIso {X Y : Scheme.{u}}
    (j : Y ⟶ X) (U : X.Opens) (M : X.Modules) :
    sectionModule ((pullback (j ∣_ U)).obj (M.restrict U.ι)) ≅
      sectionModule (((pullback j).obj M).restrict (j ⁻¹ᵁ U).ι) :=
  (RingedSpace.moduleGlobalSectionsFunctor (j ⁻¹ᵁ U).toScheme.toRingedSpace).mapIso
    (pullbackRestrictIso j U M)

/-! The following two maps are the canonical coordinates between sections on a
restricted affine chart and native sections on the corresponding open.  They
are deliberately built from `restrictAppIso` and `ι_image_top`; no choice of
an inverse or of an auxiliary isomorphism is involved. -/

noncomputable def restrictTopSectionsIso {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsOpenImmersion f] (M : Y.Modules) :
    Γ(M.restrict f, ⊤) ≅ Γ(M, f.opensRange) :=
  (restrictAppIso f M ⊤) ≪≫
    M.presheaf.mapIso (eqToIso (f.image_top_eq_opensRange.symm)).op

noncomputable def restrictOpenSectionsIso {X : Scheme.{u}}
    (M : X.Modules) (U : X.Opens) :
    Γ(M.restrict U.ι, ⊤) ≅ Γ(M, U) :=
  (restrictAppIso U.ι M ⊤) ≪≫
    M.presheaf.mapIso (eqToIso U.ι_image_top.symm).op

def restrictedUnitSectionMap {X Y : Scheme.{u}}
    (j : Y ⟶ X) (U : X.Opens) (M : X.Modules) :
    Γ(M.restrict U.ι, ⊤) → Γ((pullback (j ∣_ U)).obj (M.restrict U.ι), ⊤) :=
  fun m => (sectionUnit (j ∣_ U) (M.restrict U.ι)).hom m

@[simp] theorem restrictedUnitSectionMap_apply {X Y : Scheme.{u}}
    (j : Y ⟶ X) (U : X.Opens) (M : X.Modules)
    (m : sectionModule (M.restrict U.ι)) :
    restrictedUnitSectionMap j U M m =
      (((pullbackPushforwardAdjunction (j ∣_ U)).unit.app (M.restrict U.ι)).val.app
        (op ⊤)).hom m := rfl

def pullbackUnitSectionMap {X Y : Scheme.{u}}
    (j : Y ⟶ X) (U : X.Opens) (M : X.Modules) :
    Γ(M, U) → Γ((pullback j).obj M, j ⁻¹ᵁ U) :=
  fun m => (((pullbackPushforwardAdjunction j).unit.app M).val.app (op U)).hom m

private theorem transportUnitSectionSquare {𝒞 : Type v} [Category.{w} 𝒞]
    {A B C D E B' C' D' : 𝒞}
    {a : A ⟶ B} {b : B ⟶ C} {c : C ⟶ D} {d : A ⟶ E} {e : E ⟶ D}
    {tB : B ⟶ B'} {tC : C ⟶ C'} {tD : D ⟶ D'}
    {a' : A ⟶ B'} {b' : B' ⟶ C'} {c' : C' ⟶ D'} {e' : E ⟶ D'}
    (h : a ≫ b ≫ c = d ≫ e) (hc : c ≫ tD = tC ≫ c')
    (hf : b ≫ tC = tB ≫ b') (hs : a ≫ tB = a') (ht : e ≫ tD = e') :
    a' ≫ b' ≫ c' = d ≫ e' := by
  have q := congrArg (fun k ↦ k ≫ tD) h
  simp only [Category.assoc] at q
  rw [hc, ← Category.assoc b tC c', hf] at q
  simp only [Category.assoc] at q
  rw [← Category.assoc a tB (b' ≫ c'), hs, ht] at q
  exact q

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The top-section form of the pullback/restriction unit comparison.  The
coordinates on both sides are the explicit `restrictAppIso` transports above.
The comparison is obtained by evaluating the unit square and transporting
along the explicit top-open coordinates. -/
theorem pullbackRestrictIso_unit_app_top {X Y : Scheme.{u}}
    (j : Y ⟶ X) (U : X.Opens) (M : X.Modules)
    (m : sectionModule (M.restrict U.ι)) :
    (restrictOpenSectionsIso ((pullback j).obj M) (j ⁻¹ᵁ U)).hom
        (((pullbackRestrictIso j U M).hom.val.app (op ⊤)).hom
          (restrictedUnitSectionMap j U M m)) =
      pullbackUnitSectionMap j U M
        ((restrictOpenSectionsIso M U).hom m) := by
  let f := j ∣_ U
  let R := M.restrict U.ι
  let P := (pullback f).obj R
  let N := ((pullback j).obj M).restrict (j ⁻¹ᵁ U).ι
  let V := U.ι ⁻¹ᵁ U
  let W := f ⁻¹ᵁ V
  let v : (⊤ : U.toScheme.Opens) ⟶ V := homOfLE U.ι_preimage_self.ge
  let w : (⊤ : (j ⁻¹ᵁ U).toScheme.Opens) ⟶ W := (TopologicalSpace.Opens.map f.base).map v
  have h := congrArg (fun k ↦ k.app U) (pullbackRestrictIso_unit_app j U M)
  simp only [Hom.comp_app, pushforward_map_app] at h
  simp only [pushforwardComp_hom_app_app] at h
  erw [Category.comp_id, Category.id_comp] at h
  simp only [pushforwardCongr_inv_app_app, restrictAdjunction_unit_app_app] at h
  have hc := (pullbackRestrictIso j U M).hom.mapPresheaf.naturality w.op
  have hf := ((pullbackPushforwardAdjunction f).unit.app R).mapPresheaf.naturality v.op
  simp only [mapPresheaf_app] at hc
  simp only [mapPresheaf_app] at hf
  change R.presheaf.map v.op ≫ ((pullbackPushforwardAdjunction f).unit.app R).app ⊤ =
    ((pullbackPushforwardAdjunction f).unit.app R).app V ≫
      ((pushforward f).obj P).presheaf.map v.op at hf
  have hfp : ((pushforward f).obj P).presheaf.map v.op = P.presheaf.map w.op :=
    pushforward_obj_presheaf_map f v
  rw [hfp] at hf
  have hs : M.presheaf.map (homOfLE (U.ι.image_preimage_le U)).op ≫
      R.presheaf.map v.op =
      (restrictOpenSectionsIso M U).inv := by
    calc
      _ = M.presheaf.map (homOfLE (U.ι.image_preimage_le U)).op ≫
          M.presheaf.map (U.ι.opensFunctor.map v).op :=
        congrArg (fun k ↦ M.presheaf.map (homOfLE (U.ι.image_preimage_le U)).op ≫ k)
          (restrict_map M U.ι v)
      _ = M.presheaf.map (eqToHom U.ι_image_top).op := by
        rw [← Functor.map_comp]
        congr 1
      _ = (restrictOpenSectionsIso M U).inv := by rfl
  have ht : (((pullback j).obj M).presheaf.map
        (homOfLE ((j ⁻¹ᵁ U).ι.image_preimage_le (j ⁻¹ᵁ U))).op ≫
      N.presheaf.map (eqToHom
        (show W = (j ⁻¹ᵁ U).ι ⁻¹ᵁ (j ⁻¹ᵁ U) by simp only [W, V, Scheme.Opens.ι_preimage_self, Scheme.Hom.preimage_top])).op) ≫
        N.presheaf.map w.op =
      (restrictOpenSectionsIso ((pullback j).obj M) (j ⁻¹ᵁ U)).inv := by
    let Z := (pullback j).obj M
    let i := (j ⁻¹ᵁ U).ι
    let eW : W = i ⁻¹ᵁ (j ⁻¹ᵁ U) := by
      simp only [W, V, Scheme.Opens.ι_preimage_self, Scheme.Hom.preimage_top, i]
    let a := Z.presheaf.map (homOfLE (i.image_preimage_le (j ⁻¹ᵁ U))).op
    calc
      _ = (a ≫ Z.presheaf.map (i.opensFunctor.map (eqToHom eW)).op) ≫
          Z.presheaf.map (i.opensFunctor.map w).op :=
        congrArg₂ (fun p q ↦ (a ≫ p) ≫ q)
          (restrict_map Z i (eqToHom eW)) (restrict_map Z i w)
      _ = Z.presheaf.map (eqToHom (j ⁻¹ᵁ U).ι_image_top).op := by
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1
      _ = (restrictOpenSectionsIso ((pullback j).obj M) (j ⁻¹ᵁ U)).inv := by rfl
  have hp := transportUnitSectionSquare
    (a := M.presheaf.map (homOfLE (U.ι.image_preimage_le U)).op)
    (b := ((pullbackPushforwardAdjunction f).unit.app R).app V)
    (c := (pullbackRestrictIso j U M).hom.app W)
    (d := ((pullbackPushforwardAdjunction j).unit.app M).app U)
    (e := ((pullback j).obj M).presheaf.map
      (homOfLE ((j ⁻¹ᵁ U).ι.image_preimage_le (j ⁻¹ᵁ U))).op ≫
      N.presheaf.map (eqToHom (show W = (j ⁻¹ᵁ U).ι ⁻¹ᵁ (j ⁻¹ᵁ U) by
        simp only [W, V, Scheme.Opens.ι_preimage_self, Scheme.Hom.preimage_top])).op)
    (tB := R.presheaf.map v.op) (tC := P.presheaf.map w.op) (tD := N.presheaf.map w.op)
    (a' := (restrictOpenSectionsIso M U).inv)
    (b' := ((pullbackPushforwardAdjunction f).unit.app R).app ⊤)
    (c' := (pullbackRestrictIso j U M).hom.app ⊤)
    (e' := (restrictOpenSectionsIso ((pullback j).obj M) (j ⁻¹ᵁ U)).inv)
    h hc.symm hf.symm hs ht
  have he := congrArg (fun k ↦
    (restrictOpenSectionsIso ((pullback j).obj M) (j ⁻¹ᵁ U)).hom
      (k ((restrictOpenSectionsIso M U).hom m))) hp
  have hm := ConcreteCategory.congr_hom (restrictOpenSectionsIso M U).hom_inv_id m
  have hn := ConcreteCategory.congr_hom
    (restrictOpenSectionsIso ((pullback j).obj M) (j ⁻¹ᵁ U)).inv_hom_id
    (((pullbackPushforwardAdjunction j).unit.app M).app U
      ((restrictOpenSectionsIso M U).hom m))
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hm hn
  simp only [ConcreteCategory.comp_apply] at he
  rw [hm] at he
  exact he.trans hn

/-- The affine comparison with the actual restricted target. -/
noncomputable def affinePullbackRestrictSectionsIso {X Y : Scheme.{u}}
    (j : Y ⟶ X) (U : X.Opens) (M : X.Modules)
    [IsAffine U.toScheme] [IsAffine (j ⁻¹ᵁ U).toScheme] [M.IsQuasicoherent] :
    (ModuleCat.extendScalars (j ∣_ U).appTop.hom).obj (sectionModule (M.restrict U.ι)) ≅
      sectionModule (((pullback j).obj M).restrict (j ⁻¹ᵁ U).ι) :=
  affineTensorSectionsIso (j ∣_ U) (M.restrict U.ι) ≪≫ pullbackRestrictSectionsIso j U M

@[simp] theorem pullbackRestrictSectionsIso_hom_apply {X Y : Scheme.{u}}
    (j : Y ⟶ X) (U : X.Opens) (M : X.Modules)
    (s : sectionModule ((pullback (j ∣_ U)).obj (M.restrict U.ι))) :
    (pullbackRestrictSectionsIso j U M).hom.hom s =
      ((pullbackRestrictIso j U M).hom.val.app (op ⊤)).hom s := rfl

@[simp] theorem pullbackRestrictSectionsIso_inv_apply {X Y : Scheme.{u}}
    (j : Y ⟶ X) (U : X.Opens) (M : X.Modules)
    (s : sectionModule (((pullback j).obj M).restrict (j ⁻¹ᵁ U).ι)) :
    (pullbackRestrictSectionsIso j U M).inv.hom s =
      ((pullbackRestrictIso j U M).inv.val.app (op ⊤)).hom s := rfl

theorem affinePullbackRestrictSectionsIso_hom_eq {X Y : Scheme.{u}}
    (j : Y ⟶ X) (U : X.Opens) (M : X.Modules)
    [IsAffine U.toScheme] [IsAffine (j ⁻¹ᵁ U).toScheme] [M.IsQuasicoherent] :
    (affinePullbackRestrictSectionsIso j U M).hom =
      (affineTensorSectionsIso (j ∣_ U) (M.restrict U.ι)).hom ≫
        (pullbackRestrictSectionsIso j U M).hom := rfl

theorem affinePullbackRestrictSectionsIso_inv_eq {X Y : Scheme.{u}}
    (j : Y ⟶ X) (U : X.Opens) (M : X.Modules)
    [IsAffine U.toScheme] [IsAffine (j ⁻¹ᵁ U).toScheme] [M.IsQuasicoherent] :
    (affinePullbackRestrictSectionsIso j U M).inv =
      (pullbackRestrictSectionsIso j U M).inv ≫
        (affineTensorSectionsIso (j ∣_ U) (M.restrict U.ι)).inv := rfl

theorem affinePullbackRestrictSectionsIso_hom_inv_id {X Y : Scheme.{u}}
    (j : Y ⟶ X) (U : X.Opens) (M : X.Modules)
    [IsAffine U.toScheme] [IsAffine (j ⁻¹ᵁ U).toScheme] [M.IsQuasicoherent] :
    (affinePullbackRestrictSectionsIso j U M).hom ≫
        (affinePullbackRestrictSectionsIso j U M).inv = 𝟙 _ := by
  exact (affinePullbackRestrictSectionsIso j U M).hom_inv_id

theorem affinePullbackRestrictSectionsIso_inv_hom_id {X Y : Scheme.{u}}
    (j : Y ⟶ X) (U : X.Opens) (M : X.Modules)
    [IsAffine U.toScheme] [IsAffine (j ⁻¹ᵁ U).toScheme] [M.IsQuasicoherent] :
    (affinePullbackRestrictSectionsIso j U M).inv ≫
        (affinePullbackRestrictSectionsIso j U M).hom = 𝟙 _ := by
  exact (affinePullbackRestrictSectionsIso j U M).inv_hom_id

set_option backward.isDefEq.respectTransparency false in
theorem affinePullbackRestrictSectionsIso_hom_tmul {X Y : Scheme.{u}}
    (j : Y ⟶ X) (U : X.Opens) (M : X.Modules)
    [IsAffine U.toScheme] [IsAffine (j ⁻¹ᵁ U).toScheme] [M.IsQuasicoherent]
    (a : Γ((j ⁻¹ᵁ U).toScheme, ⊤))
    (m : sectionModule (M.restrict U.ι)) :
    (affinePullbackRestrictSectionsIso j U M).hom.hom
        (a ⊗ₜ[Γ(U.toScheme, ⊤), (j ∣_ U).appTop.hom] m) =
      a • ((pullbackRestrictIso j U M).hom.val.app (op ⊤)).hom
        ((globalSectionsPullback (j ∣_ U) (M.restrict U.ι)).hom m) := by
  change (pullbackRestrictSectionsIso j U M).hom.hom
      ((affineTensorSectionsIso (j ∣_ U) (M.restrict U.ι)).hom.hom
        (a ⊗ₜ[Γ(U.toScheme, ⊤), (j ∣_ U).appTop.hom] m)) = _
  rw [affineTensorSectionsIso_hom_eq_tensorToSections, tensorToSections_tmul]
  rw [pullbackRestrictSectionsIso_hom_apply, LinearMap.map_smul]

set_option backward.isDefEq.respectTransparency false in
theorem affinePullbackRestrictSectionsIso_inv_apply_smul {X Y : Scheme.{u}}
    (j : Y ⟶ X) (U : X.Opens) (M : X.Modules)
    [IsAffine U.toScheme] [IsAffine (j ⁻¹ᵁ U).toScheme] [M.IsQuasicoherent]
    (a : Γ((j ⁻¹ᵁ U).toScheme, ⊤))
    (m : sectionModule (M.restrict U.ι)) :
    (affinePullbackRestrictSectionsIso j U M).inv.hom
        (a • ((pullbackRestrictIso j U M).hom.val.app (op ⊤)).hom
          ((globalSectionsPullback (j ∣_ U) (M.restrict U.ι)).hom m)) =
      a ⊗ₜ[Γ(U.toScheme, ⊤), (j ∣_ U).appTop.hom] m := by
  rw [← affinePullbackRestrictSectionsIso_hom_tmul]
  simpa using ConcreteCategory.congr_hom
    (affinePullbackRestrictSectionsIso j U M).inv_hom_id
    (a ⊗ₜ[Γ(U.toScheme, ⊤), (j ∣_ U).appTop.hom] m)

set_option backward.isDefEq.respectTransparency false in
theorem affinePullbackRestrictSectionsIso_hom_tmul_unit {X Y : Scheme.{u}}
    (j : Y ⟶ X) (U : X.Opens) (M : X.Modules)
    [IsAffine U.toScheme] [IsAffine (j ⁻¹ᵁ U).toScheme] [M.IsQuasicoherent]
    (a : Γ((j ⁻¹ᵁ U).toScheme, ⊤))
    (m : sectionModule (M.restrict U.ι)) :
    (affinePullbackRestrictSectionsIso j U M).hom.hom
        (a ⊗ₜ[Γ(U.toScheme, ⊤), (j ∣_ U).appTop.hom] m) =
      a • (restrictOpenSectionsIso ((pullback j).obj M) (j ⁻¹ᵁ U)).inv
        (pullbackUnitSectionMap j U M
          ((restrictOpenSectionsIso M U).hom m)) := by
  rw [affinePullbackRestrictSectionsIso_hom_tmul, globalSectionsPullback_apply]
  congr 1
  have h := congrArg
    (fun s ↦ (restrictOpenSectionsIso ((pullback j).obj M) (j ⁻¹ᵁ U)).inv s)
    (pullbackRestrictIso_unit_app_top j U M m)
  simp only [restrictedUnitSectionMap_apply, ← ConcreteCategory.comp_apply,
    Iso.hom_inv_id, ConcreteCategory.id_apply] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
theorem affinePullbackRestrictSectionsIso_inv_apply_smul_unit {X Y : Scheme.{u}}
    (j : Y ⟶ X) (U : X.Opens) (M : X.Modules)
    [IsAffine U.toScheme] [IsAffine (j ⁻¹ᵁ U).toScheme] [M.IsQuasicoherent]
    (a : Γ((j ⁻¹ᵁ U).toScheme, ⊤))
    (m : sectionModule (M.restrict U.ι)) :
    (affinePullbackRestrictSectionsIso j U M).inv.hom
        (a • (restrictOpenSectionsIso ((pullback j).obj M) (j ⁻¹ᵁ U)).inv
          (pullbackUnitSectionMap j U M
            ((restrictOpenSectionsIso M U).hom m))) =
      a ⊗ₜ[Γ(U.toScheme, ⊤), (j ∣_ U).appTop.hom] m := by
  rw [← affinePullbackRestrictSectionsIso_hom_tmul_unit]
  simpa using ConcreteCategory.congr_hom
    (affinePullbackRestrictSectionsIso j U M).inv_hom_id
    (a ⊗ₜ[Γ(U.toScheme, ⊤), (j ∣_ U).appTop.hom] m)

set_option backward.isDefEq.respectTransparency false in
theorem affineTensorIso_pullbackRestrictIso_unit {X Y : Scheme.{u}}
    (j : Y ⟶ X) (U : X.Opens) (M : X.Modules)
    [IsAffine U.toScheme] [IsAffine (j ⁻¹ᵁ U).toScheme] [M.IsQuasicoherent]
    (a : Γ((j ⁻¹ᵁ U).toScheme, ⊤))
    (m : sectionModule (M.restrict U.ι)) :
    ((pullbackRestrictIso j U M).hom.val.app (op ⊤)).hom
        ((affineTensorSectionsIso (j ∣_ U) (M.restrict U.ι)).hom.hom
          (a ⊗ₜ[Γ(U.toScheme, ⊤), (j ∣_ U).appTop.hom] m)) =
      a • ((pullbackRestrictIso j U M).hom.val.app (op ⊤)).hom
        ((globalSectionsPullback (j ∣_ U) (M.restrict U.ι)).hom m) := by
  rw [affineTensorSectionsIso_hom_eq_tensorToSections, tensorToSections_tmul]
  rw [LinearMap.map_smul]

/-- Changing the affine base along a morphism computes on pure tensors by the
canonical pullback-composition comparison. Affine open changes are a special case. -/
theorem affineTensorIso_changeBase {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Z.Modules) [IsAffine X] [IsAffine Y] [IsAffine Z]
    [F.IsQuasicoherent] [((pullback g).obj F).IsQuasicoherent]
    (a : Γ(X, ⊤)) (m : sectionModule F) :
    (((pullbackComp f g).hom.app F).val.app (op ⊤)).hom
      ((affineTensorIso f ((pullback g).obj F)).hom.hom
        (a ⊗ₜ[Γ(Y, ⊤), f.appTop.hom] (globalSectionsPullback g F).hom m)) =
      (affineTensorIso (f ≫ g) F).hom.hom
        (a ⊗ₜ[Γ(Z, ⊤), (f ≫ g).appTop.hom] m) :=
  tensorToSections_comp f g F a m

/-! The native open-section version of the pullback unit.  Unlike the affine
comparison above, this is defined directly from the sheaf adjunction unit at
`U`; the scalar extension therefore has exactly `j.app U` as its coefficient
map. -/
noncomputable def nativeOpenUnitTensor {X Y : Scheme.{u}} (j : Y ⟶ X)
    (U : X.Opens) (M : X.Modules) :
    (ModuleCat.extendScalars (j.app U).hom).obj (M.val.obj (op U)) ⟶
      ((pullback j).obj M).val.obj (op (j ⁻¹ᵁ U)) :=
  ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars
    (j.app U).hom (((pullbackPushforwardAdjunction j).unit.app M).val.app (op U))

set_option backward.isDefEq.respectTransparency false in
/-- The native comparison evaluates on pure tensors by the original adjunction unit. -/
theorem nativeOpenUnitTensor_tmul {X Y : Scheme.{u}} (j : Y ⟶ X)
    (U : X.Opens) (M : X.Modules) (a : Γ(Y, j ⁻¹ᵁ U)) (m : Γ(M, U)) :
    (nativeOpenUnitTensor j U M).hom (a ⊗ₜ[Γ(X, U), (j.app U).hom] m) =
      a • pullbackUnitSectionMap j U M m := by
  letI : Module Γ(X, U) Γ(Y, j ⁻¹ᵁ U) := Module.compHom _ (j.app U).hom
  letI : Module Γ(X, U) (((pullback j).obj M).val.obj (op (j ⁻¹ᵁ U))) :=
    Module.compHom _ (j.app U).hom
  unfold nativeOpenUnitTensor
  erw [ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars_hom_apply,
    TensorProduct.lift.tmul]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Coefficients in top-section coordinates agree with the native open coefficient map. -/
theorem nativeOpenUnitTensor_coefficients {X Y : Scheme.{u}} (j : Y ⟶ X)
    (U : X.Opens) :
    (j ∣_ U).appTop ≫ (j ⁻¹ᵁ U).topIso.hom = U.topIso.hom ≫ j.app U := by
  rw [morphismRestrict_appTop]
  simp only [Scheme.Opens.topIso_hom, Category.assoc, ← Functor.map_comp]
  have h := j.naturality (eqToHom U.ι_image_top.symm).op
  refine Eq.trans ?_ h.symm
  exact congrArg (fun k => j.app (U.ι ''ᵁ ⊤) ≫ Y.presheaf.map k)
    (Subsingleton.elim _ _)

set_option backward.isDefEq.respectTransparency false in
/-- Native open coordinates are semilinear for the canonical top-section ring isomorphism. -/
noncomputable def restrictOpenSectionsLinearEquiv {X : Scheme.{u}}
    (M : X.Modules) (U : X.Opens) :
    haveI := RingHomInvPair.of_ringEquiv U.topIso.commRingCatIsoToRingEquiv
    haveI := RingHomInvPair.symm (U.topIso.commRingCatIsoToRingEquiv : Γ(U.toScheme, ⊤) →+* Γ(X, U))
      (U.topIso.commRingCatIsoToRingEquiv.symm : Γ(X, U) →+* Γ(U.toScheme, ⊤))
    sectionModule (M.restrict U.ι) ≃ₛₗ[(U.topIso.commRingCatIsoToRingEquiv : Γ(U.toScheme, ⊤) →+* Γ(X, U))]
      M.val.obj (op U) :=
  haveI := RingHomInvPair.of_ringEquiv U.topIso.commRingCatIsoToRingEquiv
  haveI := RingHomInvPair.symm (U.topIso.commRingCatIsoToRingEquiv : Γ(U.toScheme, ⊤) →+* Γ(X, U))
    (U.topIso.commRingCatIsoToRingEquiv.symm : Γ(X, U) →+* Γ(U.toScheme, ⊤))
  { (restrictOpenSectionsIso M U).addCommGroupIsoToAddEquiv with
    map_smul' := by
      intro r m
      change M.presheaf.map (eqToHom U.ι_image_top.symm).op
        ((restrictAppIso U.ι M ⊤).hom (r • m)) = _
      rw [restrictAppIso_hom_smul_apply, Scheme.Opens.ι_appIso]
      exact M.map_smul _ r m }

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem nativeOpenUnitTensor_isIso {X Y : Scheme.{u}} (j : Y ⟶ X)
    (U : X.Opens) (M : X.Modules)
    [IsAffine U.toScheme] [IsAffine (j ⁻¹ᵁ U).toScheme]
    [(M.restrict U.ι).IsQuasicoherent] : IsIso (nativeOpenUnitTensor j U M) := by
  let f := j ∣_ U
  let V := j ⁻¹ᵁ U
  let eR := U.topIso.commRingCatIsoToRingEquiv
  let eS := V.topIso.commRingCatIsoToRingEquiv
  letI := RingHomInvPair.of_ringEquiv eR
  letI := RingHomInvPair.symm (eR : Γ(U.toScheme, ⊤) →+* Γ(X, U)) (eR.symm : Γ(X, U) →+* Γ(U.toScheme, ⊤))
  letI : Module Γ(U.toScheme, ⊤) Γ(V.toScheme, ⊤) := Module.compHom _ f.appTop.hom
  letI : Module Γ(X, U) Γ(Y, V) := Module.compHom _ (j.app U).hom
  let c : Γ(V.toScheme, ⊤) ≃ₛₗ[(eR : Γ(U.toScheme, ⊤) →+* Γ(X, U))] Γ(Y, V) :=
    { eS.toAddEquiv with
      map_smul' := by
        intro r a
        change eS (f.appTop.hom r * a) = (j.app U).hom (eR r) * eS a
        rw [map_mul]
        congr 1
        exact ConcreteCategory.congr_hom (nativeOpenUnitTensor_coefficients j U) r }
  let eT := TensorProduct.congr c (restrictOpenSectionsLinearEquiv M U)
  let eP := affineTensorSectionsIso f (M.restrict U.ι) ≪≫
    pullbackRestrictSectionsIso j U M
  let eN := restrictOpenSectionsLinearEquiv ((pullback j).obj M) V
  have h : (fun t => (nativeOpenUnitTensor j U M).hom (eT t)) =
      (fun t => eN (eP.hom.hom t)) := by
    funext t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simpa only [map_add] using congrArg₂ (· + ·) ha hb
    | tmul a m =>
      change (nativeOpenUnitTensor j U M).hom
        (eS a ⊗ₜ[Γ(X, U), (j.app U).hom] (restrictOpenSectionsLinearEquiv M U m)) =
          eN ((pullbackRestrictSectionsIso j U M).hom.hom
            ((affineTensorSectionsIso f (M.restrict U.ι)).hom.hom (a ⊗ₜ m)))
      rw [nativeOpenUnitTensor_tmul, affineTensorSectionsIso_hom_eq_tensorToSections,
        tensorToSections_tmul, LinearMap.map_smul, eN.map_smulₛₗ]
      congr 1
      exact (pullbackRestrictIso_unit_app_top j U M m).symm
  rw [ConcreteCategory.isIso_iff_bijective]
  have hb : Function.Bijective (fun t => eN (eP.hom.hom t)) :=
    eN.bijective.comp ((eP.toLinearEquiv).bijective)
  rw [← h] at hb
  exact (Function.Bijective.of_comp_iff _ eT.bijective).mp hb

/-! The affine-base hypothesis above is essential. For the standard open immersion
`T = 𝔸¹_k → Y = ℙ¹_k` and `F = 𝒪(-1)`, one has `Γ(Y,F) = 0`, whereas
`Γ(T,f^*F) ≅ k[t]`. Thus the global-ring tensor map cannot be invertible for a general base.
The presheaf below always uses actual pullback sections, including on non-affine bases. -/

section ModulePresheaf

variable {C : Type w} [Category.{v} C]

/-- Global sections of the pullback of a scheme module along an object of a
category over the base, with their natural module structure. -/
noncomputable abbrev moduleObj
    (p : C ⥤ Over S) (ℱ : S.Modules) (U : Cᵒᵖ) :
    ModuleCat.{u} ((Scheme.Site.structurePresheaf (p ⋙ Over.forget S)).obj U) :=
  RingedSpace.moduleGlobalSectionsFunctor
    (p.obj U.unop).left.toRingedSpace |>.obj
      ((Scheme.Modules.pullback (p.obj U.unop).hom).obj ℱ)

/-- Pullback of module sections is semilinear for pullback of global functions. -/
theorem moduleMap_smul
    (p : C ⥤ Over S) (ℱ : S.Modules) {U V : Cᵒᵖ} (f : U ⟶ V)
    (r : (Scheme.Site.structurePresheaf (p ⋙ Over.forget S)).obj U)
    (s : moduleObj p ℱ U) :
    (map ℱ (p.map f.unop)).hom (r • s) =
      @SMul.smul ((Scheme.Site.structurePresheaf (p ⋙ Over.forget S)).obj V)
        (moduleObj p ℱ V) (ModuleCat.isModule (moduleObj p ℱ V)).toSMul
        ((Scheme.Site.structurePresheaf (p ⋙ Over.forget S)).map f r)
        ((map ℱ (p.map f.unop)).hom s) := by
  let φ := p.map f.unop
  have h (a : (p.obj V.unop).left ⟶ S)
      (ha : φ.left ≫ (p.obj U.unop).hom = a) :
      (Scheme.Modules.globalSectionsPullbackComp φ.left (p.obj U.unop).hom ℱ ≫
        eqToHom (congrArg
          (fun k ↦ Scheme.Modules.globalSections ((Scheme.Modules.pullback k).obj ℱ)) ha)).hom
            (r • s) =
      φ.left.appTop.hom r •
        (Scheme.Modules.globalSectionsPullbackComp φ.left (p.obj U.unop).hom ℱ ≫
          eqToHom (congrArg
            (fun k ↦ Scheme.Modules.globalSections ((Scheme.Modules.pullback k).obj ℱ)) ha)).hom
              s := by
    subst a
    change (Scheme.Modules.globalSectionsMap
      ((Scheme.Modules.pullbackComp φ.left (p.obj U.unop).hom).hom.app ℱ)).hom
        ((Scheme.Modules.globalSectionsPullback φ.left
          ((Scheme.Modules.pullback (p.obj U.unop).hom).obj ℱ)).hom (r • s)) = _
    have hunit :
        (Scheme.Modules.globalSectionsPullback φ.left
          ((Scheme.Modules.pullback (p.obj U.unop).hom).obj ℱ)).hom (r • s) =
        φ.left.appTop.hom r •
          (Scheme.Modules.globalSectionsPullback φ.left
            ((Scheme.Modules.pullback (p.obj U.unop).hom).obj ℱ)).hom s :=
      (((Scheme.Modules.pullbackPushforwardAdjunction φ.left).unit.app
        ((Scheme.Modules.pullback (p.obj U.unop).hom).obj ℱ)).val.app (op ⊤)).hom.map_smul r s
    rw [hunit]
    exact ((((Scheme.Modules.pullbackComp φ.left (p.obj U.unop).hom).hom.app ℱ).val.app
      (op ⊤)).hom.map_smul _ _)
  exact h _ (Over.w φ)

/-- The semilinear restriction map on global sections of pullback modules. -/
noncomputable def moduleMap
    (p : C ⥤ Over S) (ℱ : S.Modules) {U V : Cᵒᵖ} (f : U ⟶ V) :
    moduleObj p ℱ U ⟶
      (ModuleCat.restrictScalars
        ((Scheme.Site.structurePresheaf (p ⋙ Over.forget S)).map f).hom).obj
          (moduleObj p ℱ V) :=
  let source := moduleObj p ℱ U
  let target :=
    (ModuleCat.restrictScalars
      ((Scheme.Site.structurePresheaf (p ⋙ Over.forget S)).map f).hom).obj
        (moduleObj p ℱ V)
  @ModuleCat.ofHom ((Scheme.Site.structurePresheaf (p ⋙ Over.forget S)).obj U) _
    (source : Type _) (target : Type _)
    (ModuleCat.isAddCommGroup source) (ModuleCat.isModule source)
    (ModuleCat.isAddCommGroup target) (ModuleCat.isModule target)
    { toFun := (map ℱ (p.map f.unop)).hom
      map_add' := (map ℱ (p.map f.unop)).hom.map_add
      map_smul' := moduleMap_smul p ℱ f }

/-- The pullback-sections restriction map on an identity is the canonical
identity map with restricted scalars. -/
theorem moduleMap_id (p : C ⥤ Over S) (ℱ : S.Modules) (U : Cᵒᵖ) :
    moduleMap p ℱ (𝟙 U) =
      (ModuleCat.restrictScalarsId'
        ((Scheme.Site.structurePresheaf (p ⋙ Over.forget S)).map (𝟙 U)).hom
        (congrArg RingCat.Hom.hom
          ((Scheme.Site.structurePresheaf (p ⋙ Over.forget S)).map_id U))).inv.app _ := by
  ext s
  change (map ℱ (p.map (𝟙 U.unop))).hom s = s
  rw [p.map_id, map_id]
  rfl

/-- Pullback-sections restriction maps respect composition. -/
theorem moduleMap_comp
    (p : C ⥤ Over S) (ℱ : S.Modules)
    {U V W : Cᵒᵖ} (f : U ⟶ V) (g : V ⟶ W) :
    moduleMap p ℱ (f ≫ g) =
      moduleMap p ℱ f ≫
        (ModuleCat.restrictScalars
          ((Scheme.Site.structurePresheaf (p ⋙ Over.forget S)).map f).hom).map
            (moduleMap p ℱ g) ≫
        (ModuleCat.restrictScalarsComp'
          ((Scheme.Site.structurePresheaf (p ⋙ Over.forget S)).map f).hom
          ((Scheme.Site.structurePresheaf (p ⋙ Over.forget S)).map g).hom
          ((Scheme.Site.structurePresheaf (p ⋙ Over.forget S)).map (f ≫ g)).hom
          (congrArg RingCat.Hom.hom
            ((Scheme.Site.structurePresheaf (p ⋙ Over.forget S)).map_comp f g))).inv.app _ := by
  ext s
  change (map ℱ (p.map (g.unop ≫ f.unop))).hom s =
    (map ℱ (p.map g.unop)).hom ((map ℱ (p.map f.unop)).hom s)
  rw [p.map_comp, map_comp]
  rfl

/-- The presheaf of modules whose value at `f : T ⟶ S` is `Γ(T, f^*ℱ)`. -/
noncomputable def modulePresheaf (p : C ⥤ Over S) (ℱ : S.Modules) :
    _root_.PresheafOfModules (Scheme.Site.structurePresheaf (p ⋙ Over.forget S)) where
  obj U := moduleObj p ℱ U
  map f := moduleMap p ℱ f
  map_id U := moduleMap_id p ℱ U
  map_comp f g := moduleMap_comp p ℱ f g

/-- Objectwise, `modulePresheaf p ℱ` is the module of global sections of the
corresponding pullback of `ℱ`. -/
theorem modulePresheaf_obj (p : C ⥤ Over S) (ℱ : S.Modules) (U : Cᵒᵖ) :
    (modulePresheaf p ℱ).obj U = moduleObj p ℱ U := rfl

/-- The restriction map of `modulePresheaf p ℱ` is the canonical semilinear
pullback-sections map. -/
theorem modulePresheaf_map
    (p : C ⥤ Over S) (ℱ : S.Modules) {U V : Cᵒᵖ} (f : U ⟶ V) :
    (modulePresheaf p ℱ).map f = moduleMap p ℱ f := rfl

end ModulePresheaf

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a section pulled back from the base gives its pullback on the smaller chart. -/
theorem map_pullback (F : S.Modules) {A B : Over S} (φ : A ⟶ B)
    (m : sectionModule F) :
    (map F φ).hom ((globalSectionsPullback B.hom F).hom m) =
      (globalSectionsPullback A.hom F).hom m := by
  have h (a : A.left ⟶ S) (ha : φ.left ≫ B.hom = a) :
      (globalSectionsPullback B.hom F ≫ globalSectionsPullbackComp φ.left B.hom F ≫
        eqToHom (congrArg (fun k ↦ globalSections ((pullback k).obj F)) ha)).hom m =
      (globalSectionsPullback a F).hom m := by
    subst a
    rw [← Category.assoc, sectionUnit_comp]
    rfl
  exact h _ (Over.w φ)

/-- Affine tensor restriction is the canonical chart restriction transported by the specified
comparisons. Its pure-tensor formula below identifies it with coefficient pullback. -/
def affineTensorMap (F : S.Modules) [IsAffine S] [F.IsQuasicoherent]
    {A B : Over S} [IsAffine A.left] [IsAffine B.left] (φ : A ⟶ B) :
    (ModuleCat.extendScalars B.hom.appTop.hom).obj (sectionModule F) →+
      (ModuleCat.extendScalars A.hom.appTop.hom).obj (sectionModule F) :=
  (sectionsToTensor A.hom F).hom.toAddMonoidHom.comp
    ((map F φ).hom.comp (tensorToSections B.hom F).hom.toAddMonoidHom)

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility with affine chart refinement, including arbitrary affine maps over the base. -/
@[simp] theorem affineTensorMap_tmul (F : S.Modules) [IsAffine S] [F.IsQuasicoherent]
    {A B : Over S} [IsAffine A.left] [IsAffine B.left] (φ : A ⟶ B)
    (a : Γ(B.left, ⊤)) (m : sectionModule F) :
    affineTensorMap F φ (a ⊗ₜ[Γ(S, ⊤), B.hom.appTop.hom] m) =
      (φ.left.appTop.hom a) ⊗ₜ[Γ(S, ⊤), A.hom.appTop.hom] m := by
  change (sectionsToTensor A.hom F).hom ((map F φ).hom
    ((tensorToSections B.hom F).hom _)) = _
  rw [tensorToSections_tmul]
  have hs := moduleMap_smul (𝟭 (Over S)) F φ.op a
    ((globalSectionsPullback B.hom F).hom m)
  change (map F φ).hom (a • (globalSectionsPullback B.hom F).hom m) =
    φ.left.appTop.hom a • (map F φ).hom ((globalSectionsPullback B.hom F).hom m) at hs
  rw [hs, map_pullback, sectionsToTensor_smul_pullback]

set_option backward.isDefEq.respectTransparency false in
/-- Identity compatibility for the affine tensor comparison. -/
@[simp] theorem affineTensorMap_id (F : S.Modules) [IsAffine S] [F.IsQuasicoherent]
    (A : Over S) [IsAffine A.left]
    (t : (ModuleCat.extendScalars A.hom.appTop.hom).obj (sectionModule F)) :
    affineTensorMap F (𝟙 A) t = t := by
  simp only [affineTensorMap, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
  rw [map_id]
  exact sectionsToTensor_tensorToSections A.hom F t

set_option backward.isDefEq.respectTransparency false in
/-- Composition compatibility for the affine tensor comparison. -/
theorem affineTensorMap_comp (F : S.Modules) [IsAffine S] [F.IsQuasicoherent]
    {A B C : Over S} [IsAffine A.left] [IsAffine B.left] [IsAffine C.left]
    (φ : A ⟶ B) (ψ : B ⟶ C)
    (t : (ModuleCat.extendScalars C.hom.appTop.hom).obj (sectionModule F)) :
    affineTensorMap F (φ ≫ ψ) t = affineTensorMap F φ (affineTensorMap F ψ t) := by
  change (sectionsToTensor A.hom F).hom ((map F (φ ≫ ψ)).hom
    ((tensorToSections C.hom F).hom t)) =
    (sectionsToTensor A.hom F).hom ((map F φ).hom ((tensorToSections B.hom F).hom
      ((sectionsToTensor B.hom F).hom ((map F ψ).hom ((tensorToSections C.hom F).hom t)))))
  rw [tensorToSections_sectionsToTensor, map_comp]
  rfl

/-- The forward comparison commutes with affine refinement. -/
theorem tensorToSections_naturality (F : S.Modules) [IsAffine S] [F.IsQuasicoherent]
    {A B : Over S} [IsAffine A.left] [IsAffine B.left] (φ : A ⟶ B)
    (t : (ModuleCat.extendScalars B.hom.appTop.hom).obj (sectionModule F)) :
    tensorToSections A.hom F (affineTensorMap F φ t) =
      (map F φ).hom (tensorToSections B.hom F t) := by
  exact tensorToSections_sectionsToTensor A.hom F _

set_option backward.isDefEq.respectTransparency false in
/-- The reverse comparison commutes with affine refinement. -/
theorem sectionsToTensor_naturality (F : S.Modules) [IsAffine S] [F.IsQuasicoherent]
    {A B : Over S} [IsAffine A.left] [IsAffine B.left] (φ : A ⟶ B)
    (s : sectionModule ((pullback B.hom).obj F)) :
    affineTensorMap F φ (sectionsToTensor B.hom F s) =
      sectionsToTensor A.hom F ((map F φ).hom s) := by
  change (sectionsToTensor A.hom F).hom ((map F φ).hom
    ((tensorToSections B.hom F).hom ((sectionsToTensor B.hom F).hom s))) = _
  rw [tensorToSections_sectionsToTensor]

end AlgebraicGeometry.Scheme.Modules.PullbackSections
