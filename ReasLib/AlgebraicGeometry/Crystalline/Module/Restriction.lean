module

public import ReasLib.AlgebraicGeometry.Crystalline.StructureSheaf
public import ReasLib.AlgebraicGeometry.Crystalline.Module

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Crystalline

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

namespace CrystallineModuleSheaf

variable {S : Scheme.{u}} {I : S.IdealSheafData}
  {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
  {h_compatible : ∀ (V : S.affineOpens) (f : Γ(S, V)),
    (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
      (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
  {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}

private theorem restriction_appTop {T T' : Scheme.{u}} (f : T ⟶ T') :
    f.appTop = f.appLE ⊤ ⊤ (by simp) := by
  simp [Scheme.Hom.appLE]

private theorem restriction_appLE {T T' : Scheme.{u}} (f : T ⟶ T')
    (U : T'.Opens) :
    (Scheme.Opens.ι U).appLE U ⊤ (by intro x _; exact x.property) ≫
        (f ∣_ U).appTop =
      f.appLE U (f ⁻¹ᵁ U) le_rfl ≫
        (Scheme.Opens.ι (f ⁻¹ᵁ U)).appLE (f ⁻¹ᵁ U) ⊤
          (by intro x _; exact x.property) := by
  rw [restriction_appTop, Scheme.Hom.appLE_comp_appLE,
    Scheme.Hom.appLE_comp_appLE]
  simp only [morphismRestrict_ι]

private theorem restrictionHom_ext
    {A B : CrystallineObject S I γ h_compatible X x₀}
    {f g : CrystallineObject.Hom A B} (h : f.thickening = g.thickening) : f = g := by
  have hs : f.source = g.source := by
    apply Over.OverMorphism.ext
    letI : IsClosedImmersion B.inclusion := B.inclusion_isThickening.toIsClosedImmersion
    apply (cancel_mono B.inclusion).mp
    rw [f.source_comm, g.source_comm, h]
  cases f
  cases g
  cases hs
  cases h
  rfl

private theorem restriction_homEquiv_comp {T₁ T₂ T₃ : Scheme.{u}} (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃)
    (M : T₃.Modules) (N : T₂.Modules) (P : T₁.Modules)
    (a : (Scheme.Modules.pullback g).obj M ⟶ N)
    (b : (Scheme.Modules.pullback f).obj N ⟶ P) :
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).homEquiv M P
        ((Scheme.Modules.pullbackComp f g).inv.app M ≫
          (Scheme.Modules.pullback f).map a ≫ b) =
      (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv M N a ≫
        (Scheme.Modules.pushforward g).map
          ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv N P b) ≫
        (Scheme.Modules.pushforwardComp f g).hom.app P := by
  let adj₁ := (Scheme.Modules.pullbackPushforwardAdjunction g).comp
    (Scheme.Modules.pullbackPushforwardAdjunction f)
  let adj₂ := Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)
  let q := (Scheme.Modules.pullback f).map a ≫ b
  have hu := unit_conjugateEquiv adj₁ adj₂ (Scheme.Modules.pullbackComp f g).inv M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at hu
  dsimp only [Functor.comp_obj, Functor.id_obj] at hu
  have ht : adj₂.homEquiv M P ((Scheme.Modules.pullbackComp f g).inv.app M ≫ q) =
      adj₁.homEquiv M P q ≫ (Scheme.Modules.pushforwardComp f g).hom.app P := by
    rw [Adjunction.homEquiv_apply, Functor.map_comp, ← Category.assoc, ← hu,
      Category.assoc]
    exact (congrArg (fun t => adj₁.unit.app M ≫ t)
      ((Scheme.Modules.pushforwardComp f g).hom.naturality q).symm).trans
        (Category.assoc _ _ _).symm
  rw [ht]
  dsimp only [adj₁]
  rw [Adjunction.comp_homEquiv]
  change (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv M _
      ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ P
        ((Scheme.Modules.pullback f).map a ≫ b)) ≫
      (Scheme.Modules.pushforwardComp f g).hom.app P = _
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right, Category.assoc]

/-- Restriction to a thickening evaluates the crystalline module on its actual open restrictions. -/
def restrictObj
    (F : SheafOfModules (structureSheaf (S := S) (I := I) (γ := γ)
      (h_compatible := h_compatible) (X := X) (x₀ := x₀)))
    (A : RelativeCRIS S I γ h_compatible X x₀) : A.1.thickening.Modules where
  val := (PresheafOfModules.pushforward (F := relativeOpensFunctor A)
    ({ app U := RingCat.ofHom
          ((Scheme.Opens.ι U.unop).appLE U.unop ⊤ (by intro x hx; exact x.property)).hom
       naturality := by
         intro U V i
         change RingCat.ofHom
             (((A.1.thickening.presheaf.map i) ≫ (Scheme.Opens.ι V.unop).appLE V.unop ⊤ _).hom) =
           RingCat.ofHom
             (((Scheme.Opens.ι U.unop).appLE U.unop ⊤ (by intro z hz; exact z.property) ≫
               (A.1.thickening.homOfLE i.unop.le).appTop).hom)
         congr 1
         rw [Scheme.Hom.map_appLE]
         have ht : (A.1.thickening.homOfLE i.unop.le).appTop =
             (A.1.thickening.homOfLE i.unop.le).appLE ⊤ ⊤ (by simp) := by
           exact restriction_appTop _
         rw [ht, Scheme.Hom.appLE_comp_appLE]
         simp only [Scheme.homOfLE_ι] } :
      A.1.thickening.ringCatSheaf.obj ⟶ (relativeOpensFunctor A).op ⋙ structureSheaf.obj)).obj F.val
  isSheaf := sorry

/-- The restriction comparison is adjoint to the maps on the actual inverse-image open restrictions. -/
def restrictComparison
    (F : SheafOfModules (structureSheaf (S := S) (I := I) (γ := γ)
      (h_compatible := h_compatible) (X := X) (x₀ := x₀)))
    {A B : RelativeCRIS S I γ h_compatible X x₀} (f : A ⟶ B) :
    (Scheme.Modules.pullback f.thickening).obj (restrictObj F B) ⟶
      restrictObj F A :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f.thickening).homEquiv _ _).symm
    { val :=
        { app U := ModuleCat.ofHom
            (X := (restrictObj F B).val.obj U)
            (Y := ((Scheme.Modules.pushforward f.thickening).obj (restrictObj F A)).val.obj U)
            { toFun := fun x => F.val.map
                  (Quiver.Hom.op (CrystallineObject.Hom.restrictOpen f U.unop :
                    relativeRestrictOpen A (f.thickening ⁻¹ᵁ U.unop) ⟶
                      relativeRestrictOpen B U.unop)) x
              map_add' := fun x y => map_add _ x y
              map_smul' := by
                intro r m
                let k : relativeRestrictOpen A (f.thickening ⁻¹ᵁ U.unop) ⟶
                    relativeRestrictOpen B U.unop := CrystallineObject.Hom.restrictOpen f U.unop
                refine (F.val.map_smul k.op
                  (((Scheme.Opens.ι U.unop).appLE U.unop ⊤ _).hom r) m).trans ?_
                apply congrArg (fun a => a •
                    (show F.val.obj (op ((relativeOpensFunctor A).obj (f.thickening ⁻¹ᵁ U.unop)))
                      from F.val.map k.op m))
                change ((f.thickening ∣_ U.unop).appTop).hom
                    (((Scheme.Opens.ι U.unop).appLE U.unop ⊤ _).hom r) =
                  ((Scheme.Opens.ι (f.thickening ⁻¹ᵁ U.unop)).appLE
                    (f.thickening ⁻¹ᵁ U.unop) ⊤ _).hom ((f.thickening.app U.unop).hom r)
                simpa only [CommRingCat.hom_comp, RingHom.comp_apply,
                  Scheme.Hom.appLE_eq_app] using
                  congrArg (fun h => h.hom r) (restriction_appLE f.thickening U.unop) }
          naturality := by
            intro U V i
            ext x
            change (F.val.presheaf.map ((relativeOpensFunctor B).op.map i) ≫
                F.val.presheaf.map (Quiver.Hom.op (CrystallineObject.Hom.restrictOpen f V.unop))) x =
              (F.val.presheaf.map (Quiver.Hom.op (CrystallineObject.Hom.restrictOpen f U.unop :
                    relativeRestrictOpen A (f.thickening ⁻¹ᵁ U.unop) ⟶ relativeRestrictOpen B U.unop)) ≫
                F.val.presheaf.map ((relativeOpensFunctor A).op.map
                  ((TopologicalSpace.Opens.map f.thickening.base).op.map i))) x
            rw [← F.val.presheaf.map_comp, ← F.val.presheaf.map_comp]
            congr 3
            apply Quiver.Hom.unop_inj
            apply restrictionHom_ext
            exact morphismRestrict_homOfLE f.thickening V.unop U.unop i.unop.le } }

/-- Restriction comparisons agree with the canonical identity pullback. -/
theorem restrictComparison_id
    (F : SheafOfModules (structureSheaf (S := S) (I := I) (γ := γ)
      (h_compatible := h_compatible) (X := X) (x₀ := x₀)))
    (A : RelativeCRIS S I γ h_compatible X x₀) :
    restrictComparison F (𝟙 A) =
      (Scheme.Modules.pullbackId A.1.thickening).hom.app (restrictObj F A) := by
  let M := restrictObj F A
  let adj := Scheme.Modules.pullbackPushforwardAdjunction (𝟙 A.1.thickening)
  have hi : adj.homEquiv M M ((Scheme.Modules.pullbackId A.1.thickening).hom.app M) =
      (Scheme.Modules.pushforwardId A.1.thickening).inv.app M := by
    have h := unit_conjugateEquiv Adjunction.id adj
      (Scheme.Modules.pullbackId A.1.thickening).hom M
    rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at h
    change 𝟙 M ≫ (Scheme.Modules.pushforwardId A.1.thickening).inv.app M =
      adj.homEquiv M M ((Scheme.Modules.pullbackId A.1.thickening).hom.app M) at h
    simpa only [Category.id_comp] using h.symm
  apply (adj.homEquiv M M).injective
  rw [hi]
  change adj.homEquiv M M ((adj.homEquiv M M).symm _) = _
  rw [Equiv.apply_symm_apply]
  apply SheafOfModules.hom_ext
  ext U x
  have hk : (CrystallineObject.Hom.restrictOpen (𝟙 A) U.unop :
      relativeRestrictOpen A U.unop ⟶ relativeRestrictOpen A U.unop) =
        𝟙 (relativeRestrictOpen A U.unop) := by
    apply restrictionHom_ext
    exact morphismRestrict_id U.unop
  change F.val.presheaf.map (Quiver.Hom.op
    (CrystallineObject.Hom.restrictOpen (𝟙 A) U.unop :
      relativeRestrictOpen A U.unop ⟶ relativeRestrictOpen A U.unop)) x = x
  rw [hk]
  change F.val.presheaf.map (𝟙 _) x = x
  simp

/-- Restriction comparisons compose through the canonical pullback compositor. -/
theorem restrictComparison_comp
    (F : SheafOfModules (structureSheaf (S := S) (I := I) (γ := γ)
      (h_compatible := h_compatible) (X := X) (x₀ := x₀)))
    {A B C : RelativeCRIS S I γ h_compatible X x₀} (f : A ⟶ B) (g : B ⟶ C) :
    restrictComparison F (f ≫ g) =
      (Scheme.Modules.pullbackComp f.thickening g.thickening).inv.app
          (restrictObj F C) ≫
        (Scheme.Modules.pullback f.thickening).map (restrictComparison F g) ≫
          restrictComparison F f := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (f.thickening ≫ g.thickening)).homEquiv
    (restrictObj F C) (restrictObj F A)).injective
  rw [restriction_homEquiv_comp]
  simp only [restrictComparison, Equiv.apply_symm_apply]
  erw [Equiv.apply_symm_apply]
  apply SheafOfModules.hom_ext
  ext U x
  let kf : (relativeOpensFunctor A).obj (f.thickening ⁻¹ᵁ g.thickening ⁻¹ᵁ U.unop) ⟶
      (relativeOpensFunctor B).obj (g.thickening ⁻¹ᵁ U.unop) := (CrystallineObject.Hom.restrictOpen f (g.thickening ⁻¹ᵁ U.unop))
  let kg : (relativeOpensFunctor B).obj (g.thickening ⁻¹ᵁ U.unop) ⟶
      (relativeOpensFunctor C).obj U.unop := (CrystallineObject.Hom.restrictOpen g U.unop)
  let kfg : (relativeOpensFunctor A).obj ((f.thickening ≫ g.thickening) ⁻¹ᵁ U.unop) ⟶
      (relativeOpensFunctor C).obj U.unop := (CrystallineObject.Hom.restrictOpen (f ≫ g) U.unop)
  have hc : kfg = kf ≫ kg := by
    apply restrictionHom_ext
    exact morphismRestrict_comp f.thickening g.thickening U.unop
  change F.val.presheaf.map kfg.op x =
    (F.val.presheaf.map kg.op ≫ F.val.presheaf.map kf.op) x
  rw [← F.val.presheaf.map_comp]
  congr 3
  apply Quiver.Hom.unop_inj
  exact hc

/-- A crystalline sheaf of modules determines a coherent family of modules on its thickenings. -/
def restrict
    (F : SheafOfModules (structureSheaf (S := S) (I := I) (γ := γ)
      (h_compatible := h_compatible) (X := X) (x₀ := x₀))) :
    ModuleSheaf (RelativeCRIS S I γ h_compatible X x₀) (fun A => A.1.thickening) (fun {A B} (f : A ⟶ B) => f.thickening) where
  obj := restrictObj F
  comparison := restrictComparison F
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  comparison_id := fun A => (restrictComparison_id F A).trans (Category.id_comp _).symm
  comparison_comp := fun f g => (restrictComparison_comp F f g).trans (Category.id_comp _).symm

/-- Evaluation of a restricted coefficient is its actual thickening restriction. -/
theorem restrict_obj
    (F : SheafOfModules (structureSheaf (S := S) (I := I) (γ := γ)
      (h_compatible := h_compatible) (X := X) (x₀ := x₀)))
    (A : RelativeCRIS S I γ h_compatible X x₀) :
    (restrict F).obj A = restrictObj F A := rfl

/-- The comparisons of the restricted family are induced by the original sheaf maps. -/
theorem restrict_comparison
    (F : SheafOfModules (structureSheaf (S := S) (I := I) (γ := γ)
      (h_compatible := h_compatible) (X := X) (x₀ := x₀)))
    {A B : RelativeCRIS S I γ h_compatible X x₀} (f : A ⟶ B) :
    (restrict F).comparison f = restrictComparison F f := rfl

/-- Restriction to a thickening evaluates the crystalline module on its actual open restrictions. -/
def CrisModuleSheaf.restrictObj
    (F : SheafOfModules (smallStructureSheaf (S := S) (I := I) (γ := γ)
      (h_compatible := h_compatible) (X := X) (x₀ := x₀)))
    (A : smallCrystallineSite S I γ h_compatible X x₀) : A.obj.1.thickening.Modules where
  val := (PresheafOfModules.pushforward (F := smallOpensFunctor A)
    ({ app U := RingCat.ofHom
          ((Scheme.Opens.ι U.unop).appLE U.unop ⊤ (by intro x hx; exact x.property)).hom
       naturality := by
         intro U V i
         change RingCat.ofHom
             (((A.obj.1.thickening.presheaf.map i) ≫ (Scheme.Opens.ι V.unop).appLE V.unop ⊤ _).hom) =
           RingCat.ofHom
             (((Scheme.Opens.ι U.unop).appLE U.unop ⊤ (by intro z hz; exact z.property) ≫
               (A.obj.1.thickening.homOfLE i.unop.le).appTop).hom)
         congr 1
         rw [Scheme.Hom.map_appLE]
         have ht : (A.obj.1.thickening.homOfLE i.unop.le).appTop =
             (A.obj.1.thickening.homOfLE i.unop.le).appLE ⊤ ⊤ (by simp) := by
           exact restriction_appTop _
         rw [ht, Scheme.Hom.appLE_comp_appLE]
         simp only [Scheme.homOfLE_ι] } :
      A.obj.1.thickening.ringCatSheaf.obj ⟶ (smallOpensFunctor A).op ⋙ smallStructureSheaf.obj)).obj F.val
  isSheaf := sorry

/-- The restriction comparison is adjoint to the maps on the actual inverse-image open restrictions. -/
def CrisModuleSheaf.restrictComparison
    (F : SheafOfModules (smallStructureSheaf (S := S) (I := I) (γ := γ)
      (h_compatible := h_compatible) (X := X) (x₀ := x₀)))
    {A B : smallCrystallineSite S I γ h_compatible X x₀} (f : A ⟶ B) :
    (Scheme.Modules.pullback f.hom.thickening).obj (CrisModuleSheaf.restrictObj F B) ⟶
      CrisModuleSheaf.restrictObj F A :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f.hom.thickening).homEquiv _ _).symm
    { val :=
        { app U := ModuleCat.ofHom
            (X := (CrisModuleSheaf.restrictObj F B).val.obj U)
            (Y := ((Scheme.Modules.pushforward f.hom.thickening).obj
              (CrisModuleSheaf.restrictObj F A)).val.obj U)
            { toFun := fun x => F.val.map
                  (ObjectProperty.homMk (CrystallineObject.Hom.restrictOpen f.hom U.unop)).op x
              map_add' := fun x y => map_add _ x y
              map_smul' := by
                intro r m
                let k := (ObjectProperty.homMk (CrystallineObject.Hom.restrictOpen f.hom U.unop : relativeRestrictOpen A.obj (f.hom.thickening ⁻¹ᵁ U.unop) ⟶ relativeRestrictOpen B.obj U.unop) : (smallOpensFunctor A).obj (f.hom.thickening ⁻¹ᵁ U.unop) ⟶ (smallOpensFunctor B).obj U.unop)
                refine (F.val.map_smul k.op
                  (((Scheme.Opens.ι U.unop).appLE U.unop ⊤ _).hom r) m).trans ?_
                apply congrArg (fun a => a •
                    (show F.val.obj (op ((smallOpensFunctor A).obj (f.hom.thickening ⁻¹ᵁ U.unop)))
                      from F.val.map k.op m))
                change ((f.hom.thickening ∣_ U.unop).appTop).hom
                    (((Scheme.Opens.ι U.unop).appLE U.unop ⊤ _).hom r) =
                  ((Scheme.Opens.ι (f.hom.thickening ⁻¹ᵁ U.unop)).appLE
                    (f.hom.thickening ⁻¹ᵁ U.unop) ⊤ _).hom ((f.hom.thickening.app U.unop).hom r)
                simpa only [CommRingCat.hom_comp, RingHom.comp_apply,
                  Scheme.Hom.appLE_eq_app] using
                  congrArg (fun h => h.hom r) (restriction_appLE f.hom.thickening U.unop) }
          naturality := by
            intro U V i
            ext x
            change (F.val.presheaf.map ((smallOpensFunctor B).op.map i) ≫
                F.val.presheaf.map (ObjectProperty.homMk (CrystallineObject.Hom.restrictOpen f.hom V.unop)).op) x =
              (F.val.presheaf.map (ObjectProperty.homMk (CrystallineObject.Hom.restrictOpen f.hom U.unop)).op ≫
                F.val.presheaf.map ((smallOpensFunctor A).op.map
                  ((TopologicalSpace.Opens.map f.hom.thickening.base).op.map i))) x
            rw [← F.val.presheaf.map_comp, ← F.val.presheaf.map_comp]
            congr 3
            apply Quiver.Hom.unop_inj
            apply ObjectProperty.hom_ext
            apply restrictionHom_ext
            exact morphismRestrict_homOfLE f.hom.thickening V.unop U.unop i.unop.le } }

/-- Restriction comparisons agree with the canonical identity pullback. -/
theorem CrisModuleSheaf.restrictComparison_id
    (F : SheafOfModules (smallStructureSheaf (S := S) (I := I) (γ := γ)
      (h_compatible := h_compatible) (X := X) (x₀ := x₀)))
    (A : smallCrystallineSite S I γ h_compatible X x₀) :
    CrisModuleSheaf.restrictComparison F (𝟙 A) =
      (Scheme.Modules.pullbackId A.obj.1.thickening).hom.app (CrisModuleSheaf.restrictObj F A) := by
  let M := CrisModuleSheaf.restrictObj F A
  let adj := Scheme.Modules.pullbackPushforwardAdjunction (𝟙 A.obj.1.thickening)
  have hi : adj.homEquiv M M ((Scheme.Modules.pullbackId A.obj.1.thickening).hom.app M) =
      (Scheme.Modules.pushforwardId A.obj.1.thickening).inv.app M := by
    have h := unit_conjugateEquiv Adjunction.id adj
      (Scheme.Modules.pullbackId A.obj.1.thickening).hom M
    rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at h
    change 𝟙 M ≫ (Scheme.Modules.pushforwardId A.obj.1.thickening).inv.app M =
      adj.homEquiv M M ((Scheme.Modules.pullbackId A.obj.1.thickening).hom.app M) at h
    simpa only [Category.id_comp] using h.symm
  apply (adj.homEquiv M M).injective
  rw [hi]
  change adj.homEquiv M M ((adj.homEquiv M M).symm _) = _
  rw [Equiv.apply_symm_apply]
  apply SheafOfModules.hom_ext
  ext U x
  have hk : (CrystallineObject.Hom.restrictOpen (𝟙 A.obj) U.unop :
      relativeRestrictOpen A.obj U.unop ⟶ relativeRestrictOpen A.obj U.unop) =
        𝟙 (relativeRestrictOpen A.obj U.unop) := by
    apply restrictionHom_ext
    exact morphismRestrict_id U.unop
  change F.val.presheaf.map (ObjectProperty.homMk
    (CrystallineObject.Hom.restrictOpen (𝟙 A.obj) U.unop :
      relativeRestrictOpen A.obj U.unop ⟶ relativeRestrictOpen A.obj U.unop)).op x = x
  rw [hk]
  change F.val.presheaf.map (𝟙 _) x = x
  simp

/-- Restriction comparisons compose through the canonical pullback compositor. -/
theorem CrisModuleSheaf.restrictComparison_comp
    (F : SheafOfModules (smallStructureSheaf (S := S) (I := I) (γ := γ)
      (h_compatible := h_compatible) (X := X) (x₀ := x₀)))
    {A B C : smallCrystallineSite S I γ h_compatible X x₀} (f : A ⟶ B) (g : B ⟶ C) :
    CrisModuleSheaf.restrictComparison F (f ≫ g) =
      (Scheme.Modules.pullbackComp f.hom.thickening g.hom.thickening).inv.app
          (CrisModuleSheaf.restrictObj F C) ≫
        (Scheme.Modules.pullback f.hom.thickening).map (CrisModuleSheaf.restrictComparison F g) ≫
          CrisModuleSheaf.restrictComparison F f := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (f.hom.thickening ≫ g.hom.thickening)).homEquiv
    (CrisModuleSheaf.restrictObj F C) (CrisModuleSheaf.restrictObj F A)).injective
  rw [restriction_homEquiv_comp]
  simp only [CrisModuleSheaf.restrictComparison, Equiv.apply_symm_apply]
  erw [Equiv.apply_symm_apply]
  apply SheafOfModules.hom_ext
  ext U x
  let kf : (smallOpensFunctor A).obj (f.hom.thickening ⁻¹ᵁ g.hom.thickening ⁻¹ᵁ U.unop) ⟶
      (smallOpensFunctor B).obj (g.hom.thickening ⁻¹ᵁ U.unop) := ObjectProperty.homMk (CrystallineObject.Hom.restrictOpen f.hom (g.hom.thickening ⁻¹ᵁ U.unop))
  let kg : (smallOpensFunctor B).obj (g.hom.thickening ⁻¹ᵁ U.unop) ⟶
      (smallOpensFunctor C).obj U.unop := ObjectProperty.homMk (CrystallineObject.Hom.restrictOpen g.hom U.unop)
  let kfg : (smallOpensFunctor A).obj ((f.hom.thickening ≫ g.hom.thickening) ⁻¹ᵁ U.unop) ⟶
      (smallOpensFunctor C).obj U.unop := ObjectProperty.homMk (CrystallineObject.Hom.restrictOpen (f.hom ≫ g.hom) U.unop)
  have hc : kfg = kf ≫ kg := by
    apply ObjectProperty.hom_ext
    apply restrictionHom_ext
    exact morphismRestrict_comp f.hom.thickening g.hom.thickening U.unop
  change F.val.presheaf.map kfg.op x =
    (F.val.presheaf.map kg.op ≫ F.val.presheaf.map kf.op) x
  rw [← F.val.presheaf.map_comp]
  congr 3
  apply Quiver.Hom.unop_inj
  exact hc

/-- A crystalline sheaf of modules determines a coherent family of modules on its thickenings. -/
def CrisModuleSheaf.restrict
    (F : SheafOfModules (smallStructureSheaf (S := S) (I := I) (γ := γ)
      (h_compatible := h_compatible) (X := X) (x₀ := x₀))) :
    CrisModuleSheaf S I γ h_compatible X x₀ where
  obj := CrisModuleSheaf.restrictObj F
  comparison := CrisModuleSheaf.restrictComparison F
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  comparison_id := fun A => (CrisModuleSheaf.restrictComparison_id F A).trans (Category.id_comp _).symm
  comparison_comp := fun f g => (CrisModuleSheaf.restrictComparison_comp F f g).trans (Category.id_comp _).symm

/-- Evaluation of a restricted coefficient is its actual thickening restriction. -/
theorem CrisModuleSheaf.restrict_obj
    (F : SheafOfModules (smallStructureSheaf (S := S) (I := I) (γ := γ)
      (h_compatible := h_compatible) (X := X) (x₀ := x₀)))
    (A : smallCrystallineSite S I γ h_compatible X x₀) :
    (CrisModuleSheaf.restrict F).obj A = CrisModuleSheaf.restrictObj F A := rfl

/-- The comparisons of the restricted family are induced by the original sheaf maps. -/
theorem CrisModuleSheaf.restrict_comparison
    (F : SheafOfModules (smallStructureSheaf (S := S) (I := I) (γ := γ)
      (h_compatible := h_compatible) (X := X) (x₀ := x₀)))
    {A B : smallCrystallineSite S I γ h_compatible X x₀} (f : A ⟶ B) :
    (CrisModuleSheaf.restrict F).comparison f = CrisModuleSheaf.restrictComparison F f := rfl

end CrystallineModuleSheaf
