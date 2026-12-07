module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.Sheafification
public import ReasLib.Algebra.Homology.DerivedCategory.AddCommGrpCat
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.ULift
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import ReasLib.AlgebraicGeometry.Crystalline.Module
public import ReasLib.AlgebraicGeometry.Crystalline.StructureSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Crystalline
open AlgebraicGeometry.Scheme.Modules
open CrystallineModuleSheaf
open scoped AlgebraicGeometry

@[expose] public section

noncomputable section

universe u w

namespace AlgebraicGeometry.Scheme.Crystalline

variable (p : ℕ) [Fact (Nat.Prime p)]
variable (S : Scheme.{u}) (I : S.IdealSheafData)
variable (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
variable (h_compatible :
  ∀ (V : S.affineOpens) (f : Γ(S, V)),
    (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
      (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
variable (s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
variable (X : Scheme.{u}) (x₀ : X ⟶ I.subscheme)
variable (h_p : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))

/-- Global sections of a module sheaf, viewed as an abelian group. -/
def abelianGlobalSections {Y : Scheme.{u}} (M : Y.Modules) : AddCommGrpCat.{u} :=
  (Scheme.Modules.presheaf M).obj (op ⊤)

/-- Global sections carry the original module structure of the assigned module sheaf. -/
instance abelianGlobalSectionsModule {Y : Scheme.{u}} (M : Y.Modules) :
    Module Γ(Y, ⊤) (abelianGlobalSections M) :=
  (M.val.obj (op ⊤)).isModule

/-- Unfolding of abelian global sections as top-open values of the underlying presheaf. -/
theorem abelianGlobalSections_eq {Y : Scheme.{u}} (M : Y.Modules) :
    abelianGlobalSections M = (Scheme.Modules.presheaf M).obj (op ⊤) :=
  rfl

/-- Global sections along a thickening morphism, after applying a module comparison. -/
def abelianGlobalSections_map {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    {MY : Y.Modules} {MZ : Z.Modules}
    (φ : (Scheme.Modules.pullback f).obj MZ ⟶ MY) :
    abelianGlobalSections MZ ⟶ abelianGlobalSections MY :=
  Modules.Hom.app
    (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv MZ MY) φ) ⊤

/-- Global sections of the canonical identity Scheme.Modules.pullback comparison give the identity map. -/
theorem abelianGlobalSections_map_id {Y : Scheme.{u}} (M : Y.Modules) :
    abelianGlobalSections_map (𝟙 Y) ((pullbackId Y).hom.app M) =
      𝟙 (abelianGlobalSections M) := sorry

/-- Global section maps compose contravariantly through the canonical Scheme.Modules.pullback compositor. -/
theorem abelianGlobalSections_map_comp {Y Z W : Scheme.{u}}
    (f : Y ⟶ Z) (g : Z ⟶ W) {MY : Y.Modules} {MZ : Z.Modules} {MW : W.Modules}
    (cf : (Scheme.Modules.pullback f).obj MZ ⟶ MY) (cg : (Scheme.Modules.pullback g).obj MW ⟶ MZ) :
    abelianGlobalSections_map (f ≫ g)
        ((pullbackComp f g).inv.app MW ≫ (Scheme.Modules.pullback f).map cg ≫ cf) =
      abelianGlobalSections_map g cg ≫ abelianGlobalSections_map f cf := sorry

/-- The section comparison is semilinear along the actual map on global functions. -/
theorem abelianGlobalSections_map_smul {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    {MY : Y.Modules} {MZ : Z.Modules}
    (φ : (Scheme.Modules.pullback f).obj MZ ⟶ MY)
    (r : Γ(Z, ⊤)) (m : abelianGlobalSections MZ) :
    abelianGlobalSections_map f φ (r • m) =
      f.appTop r • abelianGlobalSections_map f φ m := by
  exact Modules.Hom.app_smul
    (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv MZ MY) φ) r m

/-- The abelian presheaf of global sections of a crystalline module sheaf on `Cris(X/S)`. -/
def toAbelianPresheaf (F : CrisModuleSheaf S I γ h_compatible X x₀) :
    (smallCrystallineSite S I γ h_compatible X x₀)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj T := abelianGlobalSections (F.obj T.unop)
  map {T U} f :=
    abelianGlobalSections_map
      (smallCrystallineHom_thickening S I γ h_compatible X x₀ f.unop)
      (F.comparison f.unop)
  map_id T := by
    have h := F.comparison_id T.unop
    change F.comparison (𝟙 T.unop) = 𝟙 _ ≫ _ at h
    rw [Category.id_comp] at h
    change abelianGlobalSections_map (𝟙 _) (F.comparison (𝟙 T.unop)) = _
    rw [h]
    exact abelianGlobalSections_map_id (F.obj T.unop)
  map_comp f g := by
    have h := F.comparison_comp g.unop f.unop
    change F.comparison (g.unop ≫ f.unop) = 𝟙 _ ≫ _ ≫ _ ≫ _ at h
    rw [Category.id_comp] at h
    change abelianGlobalSections_map (g.unop.hom.thickening ≫ f.unop.hom.thickening)
      (F.comparison (g.unop ≫ f.unop)) = _
    rw [h]
    exact abelianGlobalSections_map_comp g.unop.hom.thickening f.unop.hom.thickening
      (F.comparison g.unop) (F.comparison f.unop)

/-- The section modules and their semilinear restriction maps over the actual small
structure presheaf. This construction requires no crystal or quasi-coherence condition. -/
def toModulePresheaf (F : CrisModuleSheaf S I γ h_compatible X x₀) :
    _root_.PresheafOfModules.{u} (smallStructurePresheaf (S := S) (I := I) (γ := γ)
      (h_compatible := h_compatible) (X := X) (x₀ := x₀)) where
  obj T := (F.obj T.unop).val.obj (op ⊤)
  map {T U} f :=
    -- Pin the codomain action to restriction of scalars along this particular map.
    letI : Module (T.unop.obj.1.thickening.ringCatSheaf.obj.obj (op ⊤))
        ((F.obj U.unop).val.obj (op ⊤)) :=
      ((ModuleCat.restrictScalars
        ((smallStructurePresheaf (S := S) (I := I) (γ := γ)
          (h_compatible := h_compatible) (X := X) (x₀ := x₀)).map f).hom).obj
        ((F.obj U.unop).val.obj (op ⊤))).isModule
    ModuleCat.ofHom
      { toFun := (toAbelianPresheaf S I γ h_compatible X x₀ F).map f
        map_add' := map_add _
        map_smul' := abelianGlobalSections_map_smul _ _ }
  map_id T := by
    ext m
    exact CategoryTheory.congr_fun
      ((toAbelianPresheaf S I γ h_compatible X x₀ F).map_id T) m
  map_comp f g := by
    ext m
    exact CategoryTheory.congr_fun
      ((toAbelianPresheaf S I γ h_compatible X x₀ F).map_comp f g) m

/-- Forgetting scalars recovers the section presheaf, including all restriction maps. -/
theorem toModulePresheaf_presheaf (F : CrisModuleSheaf S I γ h_compatible X x₀) :
    (toModulePresheaf S I γ h_compatible X x₀ F).presheaf =
      toAbelianPresheaf S I γ h_compatible X x₀ F := rfl

/-- Underlying abelian sheaf of a crystalline module sheaf on the small crystalline site. -/
def toAbelianSheaf
    [HasWeakSheafify (smallCrystallineTopology p S I γ h_compatible s X x₀ h_p)
      AddCommGrpCat.{u}]
    (F : CrisModuleSheaf S I γ h_compatible X x₀) :
    Sheaf (smallCrystallineTopology p S I γ h_compatible s X x₀ h_p) AddCommGrpCat.{u} :=
  (presheafToSheaf (smallCrystallineTopology p S I γ h_compatible s X x₀ h_p)
      AddCommGrpCat.{u}).obj
    (toAbelianPresheaf S I γ h_compatible X x₀ F)

/-- Sheafification of the global-section presheaf recovers `toAbelianSheaf`. -/
theorem toAbelianSheaf_obj
    [HasWeakSheafify (smallCrystallineTopology p S I γ h_compatible s X x₀ h_p)
      AddCommGrpCat.{u}]
    (F : CrisModuleSheaf S I γ h_compatible X x₀) :
    toAbelianSheaf p S I γ h_compatible s X x₀ h_p F =
      (presheafToSheaf (smallCrystallineTopology p S I γ h_compatible s X x₀ h_p)
          AddCommGrpCat.{u}).obj
        (toAbelianPresheaf S I γ h_compatible X x₀ F) :=
  rfl

/-- Restriction of an abelian sheaf on `Cris(X/S)` to the chaotic whole-source subcategory. -/
def restrictToChaotic
    (F : Sheaf (smallCrystallineTopology p S I γ h_compatible s X x₀ h_p) AddCommGrpCat.{w}) :
    Sheaf (chaoticTopology S I γ h_compatible X x₀) AddCommGrpCat.{w} where
  obj := (chaoticInclusion S I γ h_compatible X x₀).op ⋙ F.obj
  property := Presheaf.isSheaf_bot _

/-- Restriction to the chaotic site is composition with the opposite inclusion. -/
theorem restrictToChaotic_obj
    (F : Sheaf (smallCrystallineTopology p S I γ h_compatible s X x₀ h_p) AddCommGrpCat.{w}) :
    (restrictToChaotic p S I γ h_compatible s X x₀ h_p F).obj =
      (chaoticInclusion S I γ h_compatible X x₀).op ⋙ F.obj :=
  rfl

end AlgebraicGeometry.Scheme.Crystalline

namespace CrystallineModuleSheaf

variable {S : Scheme.{u}} {I : S.IdealSheafData}
variable {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
variable {h_compatible : ∀ (V : S.affineOpens) (f : Γ(S, V)),
  (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
    (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
variable {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}

/-- The intrinsic coherence and Zariski descent laws for a crystalline module assignment.
The open-immersion condition identifies its module sheaves with restrictions of one sheaf;
comparisons along general morphisms need not be isomorphisms. -/
structure IsCrisSheaf.{v}
    {S : Scheme.{v}} {I : S.IdealSheafData}
    {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
    {h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
    {X : Scheme.{v}} {x₀ : X ⟶ I.subscheme}
    (p : ℕ) [Fact (Nat.Prime p)]
    (s : S ⟶ Spec (.of (ULift.{v} (Int.LocalizationAtPrime p))))
    (h_p : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))
    (F : CrisModuleSheaf S I γ h_compatible X x₀) : Prop where
  /-- Comparisons preserve identity morphisms, using canonical Scheme.Modules.pullback identification. -/
  comparison_id (T : smallCrystallineSite S I γ h_compatible X x₀) :
    F.comparison (𝟙 T) = (pullbackId T.obj.1.thickening).hom.app (F.obj T)
  /-- Comparisons preserve composition, using the canonical Scheme.Modules.pullback compositor. -/
  comparison_comp {T U V : smallCrystallineSite S I γ h_compatible X x₀}
      (f : T ⟶ U) (g : U ⟶ V) :
    F.comparison (f ≫ g) =
      (pullbackComp f.hom.thickening g.hom.thickening).inv.app (F.obj V) ≫
        (Scheme.Modules.pullback f.hom.thickening).map (F.comparison g) ≫ F.comparison f
  /-- Restricting a thickening to an open restricts its assigned module sheaf. -/
  restriction {T U : smallCrystallineSite S I γ h_compatible X x₀} (f : T ⟶ U)
      (h_open : IsOpenImmersion f.hom.thickening) : IsIso (F.comparison f)
  /-- Global sections of the assignments satisfy descent on the crystalline site. -/
  descent : Presheaf.IsSheaf (smallCrystallineTopology p S I γ h_compatible s X x₀ h_p)
    (toAbelianPresheaf S I γ h_compatible X x₀ F)

variable (p : ℕ) [Fact (Nat.Prime p)]
variable (s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
variable (h_p : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))

/-- Recognize a genuine crystalline sheaf from its intrinsic comparison and descent laws. -/
def IsCrisSheaf.of (F : CrisModuleSheaf S I γ h_compatible X x₀)
    (comparison_id : ∀ T : smallCrystallineSite S I γ h_compatible X x₀,
      F.comparison (𝟙 T) = (pullbackId T.obj.1.thickening).hom.app (F.obj T))
    (comparison_comp : ∀ {T U V : smallCrystallineSite S I γ h_compatible X x₀}
      (f : T ⟶ U) (g : U ⟶ V),
      F.comparison (f ≫ g) =
        (pullbackComp f.hom.thickening g.hom.thickening).inv.app (F.obj V) ≫
          (Scheme.Modules.pullback f.hom.thickening).map (F.comparison g) ≫ F.comparison f)
    (restriction : ∀ {T U : smallCrystallineSite S I γ h_compatible X x₀}
      (f : T ⟶ U), IsOpenImmersion f.hom.thickening → IsIso (F.comparison f))
    (descent : Presheaf.IsSheaf (smallCrystallineTopology p S I γ h_compatible s X x₀ h_p)
      (toAbelianPresheaf S I γ h_compatible X x₀ F)) : IsCrisSheaf p s h_p F :=
  { comparison_id, comparison_comp, restriction, descent }

/-- A genuine crystalline sheaf has both identity and composition compatibility. -/
theorem IsCrisSheaf.comparison_spec {F : CrisModuleSheaf S I γ h_compatible X x₀}
    (hF : IsCrisSheaf p s h_p F) :
    (∀ T : smallCrystallineSite S I γ h_compatible X x₀,
      F.comparison (𝟙 T) = (pullbackId T.obj.1.thickening).hom.app (F.obj T)) ∧
    (∀ {T U V : smallCrystallineSite S I γ h_compatible X x₀} (f : T ⟶ U) (g : U ⟶ V),
      F.comparison (f ≫ g) =
        (pullbackComp f.hom.thickening g.hom.thickening).inv.app (F.obj V) ≫
          (Scheme.Modules.pullback f.hom.thickening).map (F.comparison g) ≫ F.comparison f) := ⟨hF.comparison_id, hF.comparison_comp⟩

/-- A genuine crystalline sheaf restricts correctly to opens and satisfies descent. -/
theorem IsCrisSheaf.descent_spec {F : CrisModuleSheaf S I γ h_compatible X x₀}
    (hF : IsCrisSheaf p s h_p F) :
    (∀ {T U : smallCrystallineSite S I γ h_compatible X x₀} (f : T ⟶ U),
      IsOpenImmersion f.hom.thickening → IsIso (F.comparison f)) ∧
    Presheaf.IsSheaf (smallCrystallineTopology p S I γ h_compatible s X x₀ h_p)
      (toAbelianPresheaf S I γ h_compatible X x₀ F) := ⟨hF.restriction, hF.descent⟩

/-- The underlying abelian sheaf of a coherent crystalline module assignment, with its
actual sections and comparison maps, rather than an unrelated sheafification. -/
def IsCrisSheaf.abelianSheaf {F : CrisModuleSheaf S I γ h_compatible X x₀}
    (hF : IsCrisSheaf p s h_p F) :
    Sheaf (smallCrystallineTopology p S I γ h_compatible s X x₀ h_p) AddCommGrpCat.{u} :=
  ⟨toAbelianPresheaf S I γ h_compatible X x₀ F, hF.descent⟩

/-- The abelian sheaf has exactly the sections and restriction maps induced by the assignment. -/
theorem IsCrisSheaf.abelianSheaf_obj {F : CrisModuleSheaf S I γ h_compatible X x₀}
    (hF : IsCrisSheaf p s h_p F) :
    (hF.abelianSheaf p s h_p).obj = toAbelianPresheaf S I γ h_compatible X x₀ F := rfl

/-- Descending section modules give coefficients over `smallStructureSheaf`.
Only the sheaf proof is transported across the comparison of the two small topologies;
the modules, scalar action, and maps remain the given section data. -/
def IsCrisSheaf.moduleSheaf {F : CrisModuleSheaf S I γ h_compatible X x₀}
    (hF : IsCrisSheaf p s h_p F) :
    SheafOfModules.{u} (smallStructureSheaf (S := S) (I := I) (γ := γ)
      (h_compatible := h_compatible) (X := X) (x₀ := x₀)) where
  val := toModulePresheaf S I γ h_compatible X x₀ F
  isSheaf := by
    change Presheaf.IsSheaf _ (toAbelianPresheaf S I γ h_compatible X x₀ F)
    exact (congrArg (fun J => Presheaf.IsSheaf J
      (toAbelianPresheaf S I γ h_compatible X x₀ F))
      (smallCrystallineTopology_eq_induced (S := S) (I := I) (γ := γ)
        (h_compatible := h_compatible) (X := X) (x₀ := x₀))).mp hF.descent

/-- Objectwise coefficient formula: the module is exactly the global sections on the
assigned thickening, with its original scalar action. -/
theorem IsCrisSheaf.moduleSheaf_obj {F : CrisModuleSheaf S I γ h_compatible X x₀}
    (hF : IsCrisSheaf p s h_p F)
    (T : smallCrystallineSite S I γ h_compatible X x₀) :
    (hF.moduleSheaf p s h_p).val.obj (op T) = (F.obj T).val.obj (op ⊤) := rfl

/-- Naturality of the coefficient formula along every small crystalline morphism. -/
theorem IsCrisSheaf.moduleSheaf_map {F : CrisModuleSheaf S I γ h_compatible X x₀}
    (hF : IsCrisSheaf p s h_p F)
    {T U : smallCrystallineSite S I γ h_compatible X x₀} (f : T ⟶ U)
    (m : abelianGlobalSections (F.obj U)) :
    (hF.moduleSheaf p s h_p).val.map f.op m =
      abelianGlobalSections_map f.hom.thickening (F.comparison f) m := rfl

/-- The scalar action in the coefficient sheaf is the given action on global sections. -/
theorem IsCrisSheaf.moduleSheaf_smul {F : CrisModuleSheaf S I γ h_compatible X x₀}
    (hF : IsCrisSheaf p s h_p F)
    (T : smallCrystallineSite S I γ h_compatible X x₀)
    (r : (smallStructureSheaf (S := S) (I := I) (γ := γ)
      (h_compatible := h_compatible) (X := X) (x₀ := x₀)).obj.obj (op T))
    (m : (hF.moduleSheaf p s h_p).val.obj (op T)) :
    r • m = (r • m : (F.obj T).val.obj (op ⊤)) := rfl

/-- The underlying coefficients agree naturally with the previously constructed abelian
section sheaf, at the presheaf level common to the two topology presentations. -/
def IsCrisSheaf.moduleSheafUnderlyingIso {F : CrisModuleSheaf S I γ h_compatible X x₀}
    (hF : IsCrisSheaf p s h_p F) :
    (hF.moduleSheaf p s h_p).val.presheaf ≅ (hF.abelianSheaf p s h_p).obj :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro T U f
    ext m
    rfl)

/-- The coefficient comparison is the identity on each actual section module. -/
theorem IsCrisSheaf.moduleSheafUnderlyingIso_hom_app
    {F : CrisModuleSheaf S I γ h_compatible X x₀}
    (hF : IsCrisSheaf p s h_p F)
    (T : smallCrystallineSite S I γ h_compatible X x₀) :
    (hF.moduleSheafUnderlyingIso p s h_p).hom.app (op T) =
      𝟙 (abelianGlobalSections (F.obj T)) := rfl

/-- Coefficients of a big module family are constructed after restricting along the
actual small-to-big inclusion. Descent is required only for this restricted family;
no equivalence with unrestricted big-family data is asserted. -/
def smallCoefficients (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
    (hF : IsCrisSheaf p s h_p (restrictCrystallineModule F)) :
    SheafOfModules.{u} (smallStructureSheaf (S := S) (I := I) (γ := γ)
      (h_compatible := h_compatible) (X := X) (x₀ := x₀)) :=
  hF.moduleSheaf p s h_p

/-- The small coefficients of a big family have precisely its sections on small objects. -/
theorem smallCoefficients_obj (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
    (hF : IsCrisSheaf p s h_p (restrictCrystallineModule F))
    (T : smallCrystallineSite S I γ h_compatible X x₀) :
    (smallCoefficients p s h_p F hF).val.obj (op T) =
      (F.obj T.obj.1).val.obj (op ⊤) := rfl

/-- Restriction maps of the small coefficients use the original big-family comparison. -/
theorem smallCoefficients_map (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
    (hF : IsCrisSheaf p s h_p (restrictCrystallineModule F))
    {T U : smallCrystallineSite S I γ h_compatible X x₀} (f : T ⟶ U)
    (m : abelianGlobalSections (F.obj U.obj.1)) :
    (smallCoefficients p s h_p F hF).val.map f.op m =
      abelianGlobalSections_map f.hom.thickening (F.comparison f.hom) m := rfl

/-- The scalar action on small coefficients is the original action on sections. -/
theorem smallCoefficients_smul (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
    (hF : IsCrisSheaf p s h_p (restrictCrystallineModule F))
    (T : smallCrystallineSite S I γ h_compatible X x₀)
    (r : (smallStructureSheaf (S := S) (I := I) (γ := γ)
      (h_compatible := h_compatible) (X := X) (x₀ := x₀)).obj.obj (op T))
    (m : (smallCoefficients p s h_p F hF).val.obj (op T)) :
    r • m = (r • m : (F.obj T.obj.1).val.obj (op ⊤)) := rfl

/-- The open inclusion on a thickening preserves its restricted divided powers. -/
private theorem dividedPowersEquivMorphism {R R' : Type*} [CommRing R] [CommRing R']
    {J : Ideal R} {J' : Ideal R'} {e : R ≃+* R'} (h : J.map e = J')
    (δ : DividedPowers J) : δ.IsDPMorphism (DividedPowers.ofRingEquiv h δ) e.toRingHom := by
  refine ⟨le_of_eq h, ?_⟩
  intro n a ha
  exact DividedPowers.ofRingEquiv_dpow_apply h δ

private theorem quasiCompactOfClosed {A B : Scheme.{u}} (f : A ⟶ B)
    [IsClosedImmersion f] : QuasiCompact f := inferInstance

theorem smallOpenInclusion_dividedPowers_obligation
    (T : smallCrystallineSite S I γ h_compatible X x₀)
    (W : T.obj.1.thickening.Opens)
    (V : T.obj.1.thickening.affineOpens)
    (V' : ((smallOpensFunctor T).obj W).obj.1.thickening.affineOpens)
    (h : V'.1 ≤ W.ι ⁻¹ᵁ V.1) :
    (T.obj.1.gamma V).IsDPMorphism
      (((smallOpensFunctor T).obj W).obj.1.gamma V') (W.ι.appLE V.1 V'.1 h).hom := by
  haveI : IsOpenImmersion W.ι := by infer_instance
  haveI : IsOpenImmersion (Scheme.Opens.ι W) := inferInstance
  change W.toScheme.affineOpens at V'
  have h' : W.ι ''ᵁ V'.1 ≤ V.1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact h hy
  have H := (CrystallineObject.Hom.id T.obj.1).dividedPowers_compatible
    V ⟨W.ι ''ᵁ V'.1, V'.2.image_of_isOpenImmersion (Scheme.Opens.ι W)⟩ h'
  let e := (W.ι.appIso V'.1).commRingCatIsoToRingEquiv
  have hIdeal :
      (T.obj.1.ideal.ideal ⟨W.ι ''ᵁ V'.1,
        V'.2.image_of_isOpenImmersion (Scheme.Opens.ι W)⟩).map e.toRingHom =
        (T.obj.1.inclusion ∣_ W).ker.ideal V' := by
    have hqc : QuasiCompact T.obj.1.inclusion :=
      @quasiCompactOfClosed _ _ _
        T.obj.1.inclusion_isThickening.toIsClosedImmersion
    rw [T.obj.1.ideal_eq_ker,
      @Scheme.ker_morphismRestrict_ideal _ _ T.obj.1.inclusion hqc]
    simp [e]
    change Ideal.map (RingHom.id _) _ = _
    exact (RingHom.ker _).map_id
  have he : (T.obj.1.gamma ⟨W.ι ''ᵁ V'.1,
      V'.2.image_of_isOpenImmersion (Scheme.Opens.ι W)⟩).IsDPMorphism
      (((smallOpensFunctor T).obj W).obj.1.gamma V') e.toRingHom := by
    change (T.obj.1.gamma _).IsDPMorphism
      ((CrystallineObject.restrictOpen T.obj.1 W).gamma V') _
    exact dividedPowersEquivMorphism hIdeal _
  convert DividedPowers.IsDPMorphism.comp _ he H using 1
  ext a
  simp only [RingHom.comp_apply, e]
  change (W.ι.appLE V V'.1 h).hom a = (W.ι.appIso V'.1).hom.hom
    ((Scheme.Hom.appLE (𝟙 T.obj.1.thickening) V (W.ι ''ᵁ V'.1) h').hom a)
  rw [← CommRingCat.comp_apply]
  apply congrArg (fun g : CommRingCat.Hom _ _ => g.hom a)
  rw [Scheme.Hom.appIso_hom']
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
  change W.ι.appLE V V'.1 h = T.obj.1.thickening.presheaf.map (homOfLE h').op ≫
    W.ι.appLE (W.ι ''ᵁ V'.1) V'.1 _
  simp only [Scheme.Opens.ι_appLE]
  let Y := T.obj.1.thickening
  change Y.presheaf.map _ = Y.presheaf.map _ ≫ Y.presheaf.map _
  rw [← Y.presheaf.map_comp]
  rfl

theorem smallOpenInclusion_dividedPowers
    (T : smallCrystallineSite S I γ h_compatible X x₀)
    (W : T.obj.1.thickening.Opens)
    (V : T.obj.1.thickening.affineOpens)
    (V' : ((smallOpensFunctor T).obj W).obj.1.thickening.affineOpens)
    (h : V'.1 ≤ W.ι ⁻¹ᵁ V.1) :
    (T.obj.1.gamma V).IsDPMorphism
      (((smallOpensFunctor T).obj W).obj.1.gamma V') (W.ι.appLE V.1 V'.1 h).hom := by
  apply smallOpenInclusion_dividedPowers_obligation

/-- The defining ideal restricts along the actual open inclusion. -/
theorem smallOpenInclusion_ideal
    (T : smallCrystallineSite S I γ h_compatible X x₀)
    (W : T.obj.1.thickening.Opens) :
    T.obj.1.ideal.comap W.ι ≤ ((smallOpensFunctor T).obj W).obj.1.ideal := by
  change T.obj.1.ideal.comap W.ι ≤ (T.obj.1.inclusion ∣_ W).ker
  rw [T.obj.1.ideal_eq_ker]
  apply Scheme.IdealSheafData.le_map_iff_comap_le.mp
  rw [Scheme.IdealSheafData.map_ker, morphismRestrict_ι]
  exact Scheme.Hom.le_ker_comp _ _

/-- The crystalline morphism `T|W ⟶ T`, with the actual inclusions on source
and thickening. Only its compatibility proofs use the restriction lemmas. -/
def smallOpenInclusion
    (T : smallCrystallineSite S I γ h_compatible X x₀)
    (W : T.obj.1.thickening.Opens) : (smallOpensFunctor T).obj W ⟶ T :=
  ObjectProperty.homMk
    { source := Over.homMk (T.obj.1.inclusion ⁻¹ᵁ W).ι rfl
      thickening := W.ι
      source_comm := by
        change (T.obj.1.inclusion ⁻¹ᵁ W).ι ≫ T.obj.1.inclusion =
          (T.obj.1.inclusion ∣_ W) ≫ W.ι
        exact (morphismRestrict_ι T.obj.1.inclusion W).symm
      base_comm := rfl
      ideal_compatible := smallOpenInclusion_ideal T W
      dividedPowers_compatible := smallOpenInclusion_dividedPowers T W }

/-- The comparison on module sheaves associated to `T|W ⟶ T`, after the
standard identification of restriction with pullback. -/
def openModuleComparison
    (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
    (T : smallCrystallineSite S I γ h_compatible X x₀)
    (W : T.obj.1.thickening.Opens) :
    (F.obj T.obj.1).restrict W.ι ⟶ F.obj ((smallOpensFunctor T).obj W).obj.1 :=
  (Scheme.Modules.restrictFunctorIsoPullback W.ι).hom.app (F.obj T.obj.1) ≫
    F.comparison (smallOpenInclusion T W).hom

set_option backward.isDefEq.respectTransparency false in
/-- This is the given open-restriction condition, applied to the specified
comparison. No existence theorem for an unrelated isomorphism is used. -/
theorem openModuleComparison_isIso
    (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
    (hF : IsCrisSheaf p s h_p (restrictCrystallineModule F))
    (T : smallCrystallineSite S I γ h_compatible X x₀)
    (W : T.obj.1.thickening.Opens) :
    IsIso (C := W.toScheme.Modules) (openModuleComparison F T W) := by
  letI : IsIso (F.comparison (smallOpenInclusion T W).hom) :=
    hF.restriction (smallOpenInclusion T W) (by change IsOpenImmersion W.ι; infer_instance)
  haveI : IsIso (C := W.toScheme.Modules)
      ((Scheme.Modules.restrictFunctorIsoPullback W.ι).hom.app (F.obj T.obj.1)) :=
    inferInstance
  change IsIso (C := W.toScheme.Modules)
    ((Scheme.Modules.restrictFunctorIsoPullback W.ι).hom.app (F.obj T.obj.1) ≫
      F.comparison (smallOpenInclusion T W).hom)
  apply IsIso.comp_isIso'
  · exact inferInstance
  · exact hF.restriction (smallOpenInclusion T W)
      (by change IsOpenImmersion W.ι; infer_instance)

/-- The specified comparison `F_T(W) → smallCoefficients(T|W)` is induced by
`F.comparison` for `T|W ⟶ T`. The first map merely identifies the same open. -/
def smallSectionComparison
    (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
    (T : smallCrystallineSite S I γ h_compatible X x₀)
    (W : T.obj.1.thickening.Opens) :
    Γ(F.obj T.obj.1, W) ⟶ abelianGlobalSections (F.obj ((smallOpensFunctor T).obj W).obj.1) :=
  (F.obj T.obj.1).presheaf.map (eqToHom W.ι_image_top).op ≫
    ((F.obj T.obj.1).restrictAppIso W.ι ⊤).inv ≫
    (openModuleComparison F T W).app ⊤

set_option backward.isDefEq.respectTransparency false in
theorem smallCoefficient_homEquiv_comp {T₁ T₂ T₃ : Scheme.{u}} (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃)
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

/-- Coefficient transport to a specified open of the source. -/
def smallCoefficientSectionMap
    (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
    {T U : smallCrystallineSite S I γ h_compatible X x₀} (f : T ⟶ U)
    (V : U.obj.1.thickening.Opens) (W : T.obj.1.thickening.Opens)
    (h : W ≤ f.hom.thickening ⁻¹ᵁ V) :
    Γ(F.obj U.obj.1, V) → Γ(F.obj T.obj.1, W) := fun m =>
  (F.obj T.obj.1).val.map (homOfLE h).op
    (((Scheme.Modules.pullbackPushforwardAdjunction f.hom.thickening).homEquiv _ _
      (F.comparison f.hom)).val.app (op V) m)

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem smallCoefficientSectionMap_self
    (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
    {T U : smallCrystallineSite S I γ h_compatible X x₀} (f : T ⟶ U)
    (V : U.obj.1.thickening.Opens) (m : Γ(F.obj U.obj.1, V)) :
    smallCoefficientSectionMap F f V (f.hom.thickening ⁻¹ᵁ V) le_rfl m =
      ((Scheme.Modules.pullbackPushforwardAdjunction f.hom.thickening).homEquiv _ _
        (F.comparison f.hom)).val.app (op V) m := by
  unfold smallCoefficientSectionMap
  change (F.obj T.obj.1).val.map (𝟙 _) _ = _
  erw [(F.obj T.obj.1).val.map_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem smallCoefficientSectionMap_top
    (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
    {T U : smallCrystallineSite S I γ h_compatible X x₀} (f : T ⟶ U)
    (m : abelianGlobalSections (F.obj U.obj.1)) :
    smallCoefficientSectionMap F f ⊤ ⊤ (by simp) m =
      abelianGlobalSections_map f.hom.thickening (F.comparison f.hom) m := by
  exact smallCoefficientSectionMap_self F f ⊤ m

set_option backward.isDefEq.respectTransparency false in
/-- The section transports compose through the specified crystalline comparisons. -/
theorem smallCoefficientSectionMap_comp
    (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
    {T U V : smallCrystallineSite S I γ h_compatible X x₀}
    (f : T ⟶ U) (g : U ⟶ V)
    (A : V.obj.1.thickening.Opens) (C : U.obj.1.thickening.Opens)
    (D : T.obj.1.thickening.Opens) (hC : C ≤ g.hom.thickening ⁻¹ᵁ A)
    (hD : D ≤ f.hom.thickening ⁻¹ᵁ C) (m : Γ(F.obj V.obj.1, A)) :
    smallCoefficientSectionMap F (f ≫ g) A D
      (fun x hx => hC (hD hx)) m =
      smallCoefficientSectionMap F f C D hD
        (smallCoefficientSectionMap F g A C hC m) := by
  have hc := F.comparison_comp f.hom g.hom
  have ha := congrArg
    ((Scheme.Modules.pullbackPushforwardAdjunction
      (f.hom.thickening ≫ g.hom.thickening)).homEquiv _ _) hc
  rw [smallCoefficient_homEquiv_comp] at ha
  unfold smallCoefficientSectionMap
  erw [ha]
  change (F.obj T.obj.1).val.map _
    (((Scheme.Modules.pullbackPushforwardAdjunction f.hom.thickening).homEquiv _ _
      (F.comparison f.hom)).val.app _
      (((Scheme.Modules.pullbackPushforwardAdjunction g.hom.thickening).homEquiv _ _
        (F.comparison g.hom)).val.app _ m)) = _
  erw [PresheafOfModules.naturality_apply]
  erw [← PresheafOfModules.map_comp_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the input agrees with restricting the transported coefficient. -/
theorem smallCoefficientSectionMap_restrict
    (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
    {T U : smallCrystallineSite S I γ h_compatible X x₀} (f : T ⟶ U)
    {A V : U.obj.1.thickening.Opens} (h : A ≤ V)
    (W : T.obj.1.thickening.Opens) (hW : W ≤ f.hom.thickening ⁻¹ᵁ A)
    (m : Γ(F.obj U.obj.1, V)) :
    smallCoefficientSectionMap F f A W hW
        ((F.obj U.obj.1).val.map (homOfLE h).op m) =
      smallCoefficientSectionMap F f V W (fun x hx => h (hW hx)) m := by
  unfold smallCoefficientSectionMap
  erw [PresheafOfModules.naturality_apply]
  erw [← PresheafOfModules.map_comp_apply]
  rfl

/-- Crystalline morphisms are determined by the thickening map. -/
theorem smallCoefficient_hom_ext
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

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The open comparison is the adjoint coefficient map, restricted to the top
of the open subscheme. -/
theorem smallSectionComparison_eq_adjoint
    (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
    (T : smallCrystallineSite S I γ h_compatible X x₀)
    (W : T.obj.1.thickening.Opens) (m : Γ(F.obj T.obj.1, W)) :
    smallSectionComparison F T W m =
      (F.obj ((smallOpensFunctor T).obj W).obj.1).val.map
        (homOfLE (show ⊤ ≤ W.ι ⁻¹ᵁ W from fun y _ => y.property)).op
        ((((Scheme.Modules.pullbackPushforwardAdjunction W.ι).homEquiv _ _)
          (F.comparison (smallOpenInclusion T W).hom)).val.app (op W) m) := by
  let M := F.obj T.obj.1
  let i := W.ι
  let φ := F.comparison (smallOpenInclusion T W).hom
  have hu := Adjunction.unit_leftAdjointUniq_hom_app
    (Scheme.Modules.restrictAdjunction i)
    (Scheme.Modules.pullbackPushforwardAdjunction i) M
  have ht := congrArg (fun f => (Scheme.Modules.Hom.app f W)) hu
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.restrictAdjunction_unit_app_app] at ht
  rw [Adjunction.homEquiv_unit]
  change _ = (F.obj ((smallOpensFunctor T).obj W).obj.1).val.map _
    ((((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M).app W ≫
      ((Scheme.Modules.pushforward i).map φ).app W) m)
  erw [← ht]
  change _ = ((openModuleComparison F T W).val.app _ ≫
    (F.obj ((smallOpensFunctor T).obj W).obj.1).val.map _) _
  rw [← (openModuleComparison F T W).val.naturality]
  change _ = (M.presheaf.map _ ≫ (M.restrictAppIso i _).inv ≫
    (M.restrict i).presheaf.map _ ≫ (openModuleComparison F T W).app ⊤) m
  erw [M.restrictAppIso_inv_map_assoc (f := i)]
  simp only [← Category.assoc, ← Functor.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Open coefficient comparison commutes with every restricted crystalline morphism. -/
theorem smallSectionComparison_map
    (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
    {T U : smallCrystallineSite S I γ h_compatible X x₀} (f : T ⟶ U)
    (W : U.obj.1.thickening.Opens) (m : Γ(F.obj U.obj.1, W)) :
    smallSectionComparison F T (f.hom.thickening ⁻¹ᵁ W)
      (smallCoefficientSectionMap F f W (f.hom.thickening ⁻¹ᵁ W) le_rfl m) =
    abelianGlobalSections_map (f.hom.thickening ∣_ W)
      (F.comparison (CrystallineObject.Hom.restrictOpen f.hom W))
      (smallSectionComparison F U W m) := by
  let k : (smallOpensFunctor T).obj (f.hom.thickening ⁻¹ᵁ W) ⟶
      (smallOpensFunctor U).obj W :=
    ObjectProperty.homMk (CrystallineObject.Hom.restrictOpen f.hom W)
  have hc : smallOpenInclusion T (f.hom.thickening ⁻¹ᵁ W) ≫ f =
      k ≫ smallOpenInclusion U W := by
    apply ObjectProperty.hom_ext
    apply smallCoefficient_hom_ext
    exact (morphismRestrict_ι f.hom.thickening W).symm
  erw [← smallCoefficientSectionMap_top F k]
  rw [smallSectionComparison_eq_adjoint, smallSectionComparison_eq_adjoint]
  change smallCoefficientSectionMap F (smallOpenInclusion T _) _ ⊤ _
    (smallCoefficientSectionMap F f W _ le_rfl m) =
    smallCoefficientSectionMap F k ⊤ ⊤ (by simp)
      (smallCoefficientSectionMap F (smallOpenInclusion U W) W ⊤ _ m)
  rw [← smallCoefficientSectionMap_comp, ← smallCoefficientSectionMap_comp]
  simp only [hc]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical section comparison is invertible because the original
module comparison for this open inclusion is invertible. -/
theorem smallSectionComparison_isIso
    (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
    (hF : IsCrisSheaf p s h_p (restrictCrystallineModule F))
    (T : smallCrystallineSite S I γ h_compatible X x₀)
    (W : T.obj.1.thickening.Opens) : IsIso (smallSectionComparison F T W) := by
  letI := openModuleComparison_isIso p s h_p F hF T W
  haveI : IsIso ((openModuleComparison F T W).app ⊤) :=
    Scheme.Modules.Hom.isIso_iff_isIso_app.mp inferInstance ⊤
  unfold smallSectionComparison
  apply IsIso.comp_isIso'
  · exact inferInstance
  · apply IsIso.comp_isIso'
    · exact inferInstance
    · exact Scheme.Modules.Hom.isIso_iff_isIso_app.mp
        (openModuleComparison_isIso p s h_p F hF T W) ⊤

/-- The inverse of this particular comparison, using its proved `IsIso`
certificate from `hF.restriction`. -/
def smallSectionComparisonInv
    (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
    (hF : IsCrisSheaf p s h_p (restrictCrystallineModule F))
    (T : smallCrystallineSite S I γ h_compatible X x₀)
    (W : T.obj.1.thickening.Opens) :
    abelianGlobalSections (F.obj ((smallOpensFunctor T).obj W).obj.1) ⟶
      Γ(F.obj T.obj.1, W) :=
  letI := smallSectionComparison_isIso p s h_p F hF T W
  inv (smallSectionComparison F T W)

@[simp]
theorem smallSectionComparison_inv_apply
    (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
    (hF : IsCrisSheaf p s h_p (restrictCrystallineModule F))
    (T : smallCrystallineSite S I γ h_compatible X x₀)
    (W : T.obj.1.thickening.Opens) (m : Γ(F.obj T.obj.1, W)) :
    smallSectionComparisonInv p s h_p F hF T W (smallSectionComparison F T W m) = m := by
  letI := smallSectionComparison_isIso p s h_p F hF T W
  exact CategoryTheory.congr_fun (IsIso.hom_inv_id (smallSectionComparison F T W)) m

@[simp]
theorem smallSectionComparison_apply_inv
    (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
    (hF : IsCrisSheaf p s h_p (restrictCrystallineModule F))
    (T : smallCrystallineSite S I γ h_compatible X x₀)
    (W : T.obj.1.thickening.Opens)
    (m : abelianGlobalSections (F.obj ((smallOpensFunctor T).obj W).obj.1)) :
    smallSectionComparison F T W (smallSectionComparisonInv p s h_p F hF T W m) = m := by
  letI := smallSectionComparison_isIso p s h_p F hF T W
  exact CategoryTheory.congr_fun (IsIso.inv_hom_id (smallSectionComparison F T W)) m

/-- A left inverse of the specified comparison equals its canonical inverse. -/
theorem smallSectionComparisonInv_unique
    (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
    (hF : IsCrisSheaf p s h_p (restrictCrystallineModule F))
    (T : smallCrystallineSite S I γ h_compatible X x₀)
    (W : T.obj.1.thickening.Opens)
    (g : abelianGlobalSections (F.obj ((smallOpensFunctor T).obj W).obj.1) ⟶
      Γ(F.obj T.obj.1, W))
    (hg : smallSectionComparison F T W ≫ g = 𝟙 _) :
    g = smallSectionComparisonInv p s h_p F hF T W := by
  letI := smallSectionComparison_isIso p s h_p F hF T W
  exact IsIso.eq_inv_of_hom_inv_id hg

/-- Equality can be tested after the specified comparison. -/
theorem smallSectionComparison_injective
    (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
    (hF : IsCrisSheaf p s h_p (restrictCrystallineModule F))
    (T : smallCrystallineSite S I γ h_compatible X x₀)
    (W : T.obj.1.thickening.Opens) : Function.Injective (smallSectionComparison F T W) :=
  Function.LeftInverse.injective (smallSectionComparison_inv_apply p s h_p F hF T W)

set_option backward.isDefEq.respectTransparency false in
/-- Semilinearity is along the actual restriction map on functions. -/
theorem smallSectionComparison_smul_obligation
    (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
    (T : smallCrystallineSite S I γ h_compatible X x₀)
    (W : T.obj.1.thickening.Opens) (r : Γ(T.obj.1.thickening, W))
    (m : Γ(F.obj T.obj.1, W)) :
    letI : Module Γ(((smallOpensFunctor T).obj W).obj.1.thickening, ⊤)
        (abelianGlobalSections (F.obj ((smallOpensFunctor T).obj W).obj.1)) :=
      abelianGlobalSectionsModule _
    smallSectionComparison F T W (r • m) =
      (W.ι.appLE W ⊤ (fun y _ => y.property) r :
        Γ(((smallOpensFunctor T).obj W).obj.1.thickening, ⊤)) •
          smallSectionComparison F T W m := by
  let M := F.obj T.obj.1
  let i := W.ι
  let e := eqToHom W.ι_image_top
  have hs := CategoryTheory.congr_fun
    (M.smul_restrictAppIso_inv i ⊤
      (T.obj.1.thickening.presheaf.map e.op r))
    (M.presheaf.map e.op m)
  change (openModuleComparison F T W).app ⊤
    ((M.restrictAppIso i ⊤).inv (M.presheaf.map e.op (r • m))) = _
  rw [M.map_smul]
  change (openModuleComparison F T W).app ⊤
    ((M.restrictAppIso i ⊤).inv
      (T.obj.1.thickening.presheaf.map e.op r • M.presheaf.map e.op m)) = _
  change (M.restrictAppIso i ⊤).inv
      (T.obj.1.thickening.presheaf.map e.op r • M.presheaf.map e.op m) =
    (i.appIso ⊤).hom (T.obj.1.thickening.presheaf.map e.op r) •
      (M.restrictAppIso i ⊤).inv (M.presheaf.map e.op m) at hs
  erw [hs, Scheme.Modules.Hom.app_smul]
  congr 1
  change (i.appIso ⊤).hom (T.obj.1.thickening.presheaf.map e.op r) = _
  rw [← CommRingCat.comp_apply, Scheme.Hom.appIso_hom']
  change (T.obj.1.thickening.presheaf.map e.op ≫ i.appLE _ _ _) r = _
  simp only [i, Scheme.Opens.ι_appLE]
  rw [← Functor.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem smallSectionComparison_smul
    (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
    (T : smallCrystallineSite S I γ h_compatible X x₀)
    (W : T.obj.1.thickening.Opens) (r : Γ(T.obj.1.thickening, W))
    (m : Γ(F.obj T.obj.1, W)) :
    letI : Module Γ(((smallOpensFunctor T).obj W).obj.1.thickening, ⊤)
        (abelianGlobalSections (F.obj ((smallOpensFunctor T).obj W).obj.1)) :=
      abelianGlobalSectionsModule _
    smallSectionComparison F T W (r • m) =
      (W.ι.appLE W ⊤ (fun y _ => y.property) r :
        Γ(((smallOpensFunctor T).obj W).obj.1.thickening, ⊤)) •
          smallSectionComparison F T W m := by
  exact smallSectionComparison_smul_obligation F T W r m

set_option backward.isDefEq.respectTransparency false in
/-- The specified comparisons commute with restriction to smaller opens. -/
theorem smallSectionComparison_naturality_obligation
    (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
    (T : smallCrystallineSite S I γ h_compatible X x₀)
    {W V : T.obj.1.thickening.Opens} (h : W ≤ V) (m : Γ(F.obj T.obj.1, V)) :
    smallSectionComparison F T W ((F.obj T.obj.1).val.map (homOfLE h).op m) =
      (toAbelianPresheaf S I γ h_compatible X x₀ (restrictCrystallineModule F)).map
        ((smallOpensFunctor T).map (homOfLE h)).op (smallSectionComparison F T V m) := by
  let g := (smallOpensFunctor T).map (homOfLE h)
  have hc : g ≫ smallOpenInclusion T V = smallOpenInclusion T W := by
    apply ObjectProperty.hom_ext
    apply smallCoefficient_hom_ext
    exact Scheme.homOfLE_ι _ h
  change _ = abelianGlobalSections_map g.hom.thickening (F.comparison g.hom) _
  rw [← smallCoefficientSectionMap_top F g]
  rw [smallSectionComparison_eq_adjoint, smallSectionComparison_eq_adjoint]
  change smallCoefficientSectionMap F (smallOpenInclusion T W) W ⊤ _
    ((F.obj T.obj.1).val.map (homOfLE h).op m) =
    smallCoefficientSectionMap F g ⊤ ⊤ (by simp) 
      (smallCoefficientSectionMap F (smallOpenInclusion T V) V ⊤ _ m)
  rw [← smallCoefficientSectionMap_comp, smallCoefficientSectionMap_restrict]
  simp only [hc]

theorem smallSectionComparison_naturality
    (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
    (T : smallCrystallineSite S I γ h_compatible X x₀)
    {W V : T.obj.1.thickening.Opens} (h : W ≤ V) (m : Γ(F.obj T.obj.1, V)) :
    smallSectionComparison F T W ((F.obj T.obj.1).val.map (homOfLE h).op m) =
      (toAbelianPresheaf S I γ h_compatible X x₀ (restrictCrystallineModule F)).map
        ((smallOpensFunctor T).map (homOfLE h)).op (smallSectionComparison F T V m) := by
  apply smallSectionComparison_naturality_obligation

/-- On the top open the specified comparison is the original small-site map. -/
theorem smallSectionComparison_top_obligation
    (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
    (T : smallCrystallineSite S I γ h_compatible X x₀)
    (m : abelianGlobalSections (F.obj T.obj.1)) :
    smallSectionComparison F T ⊤ m =
      abelianGlobalSections_map (smallOpenInclusion T ⊤).hom.thickening
        (F.comparison (smallOpenInclusion T ⊤).hom) m := by
  let M := F.obj T.obj.1
  let i := (⊤ : T.obj.1.thickening.Opens).ι
  let φ := F.comparison (smallOpenInclusion T ⊤).hom
  have hu := Adjunction.unit_leftAdjointUniq_hom_app
    (Scheme.Modules.restrictAdjunction i)
    (Scheme.Modules.pullbackPushforwardAdjunction i) M
  have ht := congrArg (fun f => (Scheme.Modules.Hom.app f ⊤)) hu
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.restrictAdjunction_unit_app_app] at ht
  unfold abelianGlobalSections_map
  rw [Adjunction.homEquiv_unit]
  change smallSectionComparison F T ⊤ m =
    (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M).app ⊤ ≫
      ((Scheme.Modules.pushforward i).map φ).app ⊤) m
  erw [← ht]
  rfl

theorem smallSectionComparison_top
    (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
    (T : smallCrystallineSite S I γ h_compatible X x₀)
    (m : abelianGlobalSections (F.obj T.obj.1)) :
    smallSectionComparison F T ⊤ m =
      abelianGlobalSections_map (smallOpenInclusion T ⊤).hom.thickening
        (F.comparison (smallOpenInclusion T ⊤).hom) m := by
  apply smallSectionComparison_top_obligation

/-- The canonical universe lift of the underlying abelian sheaf of a crystalline module. -/
def IsCrisSheaf.abelianSheafULift {F : CrisModuleSheaf S I γ h_compatible X x₀}
    (hF : IsCrisSheaf p s h_p F) :
    Sheaf (smallCrystallineTopology p S I γ h_compatible s X x₀ h_p) AddCommGrpCat.{u + 1} :=
  (sheafCompose (smallCrystallineTopology p S I γ h_compatible s X x₀ h_p)
    AddCommGrpCat.uliftFunctor.{u + 1, u}).obj (hF.abelianSheaf p s h_p)

/-- The underlying presheaf of the lifted abelian sheaf is the canonical universe lift of
the crystalline section presheaf. -/
theorem IsCrisSheaf.abelianSheafULift_obj {F : CrisModuleSheaf S I γ h_compatible X x₀}
    (hF : IsCrisSheaf p s h_p F) :
    (hF.abelianSheafULift p s h_p).obj =
      toAbelianPresheaf S I γ h_compatible X x₀ F ⋙
        AddCommGrpCat.uliftFunctor.{u + 1, u} := rfl

end CrystallineModuleSheaf

namespace AlgebraicGeometry.Scheme.Crystalline

variable (p : ℕ) [Fact (Nat.Prime p)]
variable (S : Scheme.{u}) (I : S.IdealSheafData)
variable (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
variable (h_compatible :
  ∀ (V : S.affineOpens) (f : Γ(S, V)),
    (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
      (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
variable (s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
variable (X : Scheme.{u}) (x₀ : X ⟶ I.subscheme)
variable (h_p : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))


/-- For affine `X` and `S`, for every locally
quasi-coherent `𝒪_{X/S}`-module `F` the derived global sections on the chaotic full
subcategory of whole-source objects `(X, T, δ)` recover the derived global sections on
`Cris(X/S)`. -/
theorem locallyQuasiCoherent_derivedGlobalSections_iso_chaotic
    [IsAffine X] [IsAffine S]
    (h_I_quasiCoherent : I.toModule.IsQuasicoherent)
    (F : CrisModuleSheaf S I γ h_compatible X x₀)
    [ModuleSheaf.IsLocallyQuasiCoherent F]
    (hF : IsCrisSheaf p s h_p F) :
    IsIsomorphic
      ((siteAbelianGlobalSectionsDerived (chaoticTopology S I γ h_compatible X x₀)).obj
        ((DerivedCategory.singleFunctor
            (Sheaf (chaoticTopology S I γ h_compatible X x₀) AddCommGrpCat.{u + 1}) 0).obj
          (restrictToChaotic p S I γ h_compatible s X x₀ h_p
            (hF.abelianSheafULift p s h_p))))
      ((siteAbelianGlobalSectionsDerived
          (smallCrystallineTopology p S I γ h_compatible s X x₀ h_p)).obj
        ((DerivedCategory.singleFunctor
            (Sheaf (smallCrystallineTopology p S I γ h_compatible s X x₀ h_p)
              AddCommGrpCat.{u + 1}) 0).obj
          (hF.abelianSheafULift p s h_p))) := sorry

end AlgebraicGeometry.Scheme.Crystalline
