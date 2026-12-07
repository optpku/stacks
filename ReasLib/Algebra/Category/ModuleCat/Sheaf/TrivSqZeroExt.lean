module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite

/-!
# Trivial square-zero extension sheaves on a ringed site

The sheaf of algebras `R ⊕ N` on a site, with objectwise `TrivSqZeroExt` rings.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.TrivSqZeroExt

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- The canonical right action of a commutative ring on one of its modules. -/
instance instModuleMulOpposite (R : CommRingCat.{w}) (M : ModuleCat.{w} R) :
    Module Rᵐᵒᵖ M :=
  Module.compHom M ((RingHom.id R).fromOpposite fun x y ↦ mul_comm x y)

/-- The canonical left and right actions of a commutative ring on a module agree. -/
theorem opposite_smul_eq_smul (R : CommRingCat.{w}) (M : ModuleCat.{w} R) (r : R) (x : M) :
    MulOpposite.op r • x = r • x := by
  rfl

/-- The canonical left and right actions of a commutative ring on a module agree. -/
instance instIsCentralScalar (R : CommRingCat.{w}) (M : ModuleCat.{w} R) :
    IsCentralScalar R M where
  op_smul_eq_smul := opposite_smul_eq_smul R M

/-- The trivial square-zero extension of the sections of `R` by the sections of `N` over `U`. -/
def sectionRing (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R))
    (U : Cᵒᵖ) : CommRingCat.{w} :=
  CommRingCat.of (_root_.TrivSqZeroExt (R.obj.obj U) (N.val.obj U))

/-- Restriction of a section of `R ⊕ N` along a morphism of the site. -/
def restrictionApply (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R))
    {U V : Cᵒᵖ} (rho : U ⟶ V) (x : sectionRing R N U) : sectionRing R N V :=
  (R.obj.map rho x.1, N.val.map rho x.2)

/-- Restriction of `R ⊕ N` preserves zero. -/
theorem restrictionApply_zero (R : Sheaf J CommRingCat.{w})
    (N : SheafOfModules.{w} (ringSheaf J R)) {U V : Cᵒᵖ} (rho : U ⟶ V) :
    restrictionApply R N rho 0 = 0 := by
  exact Prod.ext (map_zero (R.obj.map rho).hom) (map_zero (N.val.map rho).hom)

/-- Restriction of `R ⊕ N` preserves one. -/
theorem restrictionApply_one (R : Sheaf J CommRingCat.{w})
    (N : SheafOfModules.{w} (ringSheaf J R)) {U V : Cᵒᵖ} (rho : U ⟶ V) :
    restrictionApply R N rho 1 = 1 := by
  exact Prod.ext (map_one (R.obj.map rho).hom) (map_zero (N.val.map rho).hom)

/-- Restriction of `R ⊕ N` preserves addition. -/
theorem restrictionApply_add (R : Sheaf J CommRingCat.{w})
    (N : SheafOfModules.{w} (ringSheaf J R)) {U V : Cᵒᵖ} (rho : U ⟶ V)
    (x y : sectionRing R N U) :
    restrictionApply R N rho (x + y) =
      restrictionApply R N rho x + restrictionApply R N rho y := by
  exact Prod.ext (map_add (R.obj.map rho).hom x.1 y.1)
    (map_add (N.val.map rho).hom x.2 y.2)

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of `R ⊕ N` preserves multiplication. -/
theorem restrictionApply_mul (R : Sheaf J CommRingCat.{w})
    (N : SheafOfModules.{w} (ringSheaf J R)) {U V : Cᵒᵖ} (rho : U ⟶ V)
    (x y : sectionRing R N U) :
    restrictionApply R N rho (x * y) =
      restrictionApply R N rho x * restrictionApply R N rho y := by
  apply Prod.ext
  · exact map_mul (R.obj.map rho).hom x.1 y.1
  · change N.val.map rho (x.1 • y.2 + MulOpposite.op y.1 • x.2) = _
    rw [opposite_smul_eq_smul, (N.val.map rho).hom.map_add]
    exact congrArg₂ (· + ·) (N.val.map_smul rho x.1 y.2)
      (N.val.map_smul rho y.1 x.2)

/-- Restriction maps of `R` and `N` induce restriction maps of `R ⊕ N`. -/
def restriction (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R))
    {U V : Cᵒᵖ} (rho : U ⟶ V) : sectionRing R N U ⟶ sectionRing R N V :=
  CommRingCat.ofHom
    { toFun := restrictionApply R N rho
      map_zero' := restrictionApply_zero R N rho
      map_one' := restrictionApply_one R N rho
      map_add' := restrictionApply_add R N rho
      map_mul' := restrictionApply_mul R N rho }

/-- Restriction along an identity morphism is the identity. -/
theorem restriction_id (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R))
    (U : Cᵒᵖ) : restriction R N (𝟙 U) = 𝟙 (sectionRing R N U) := by
  ext x
  apply Prod.ext
  · change R.obj.map (𝟙 U) x.1 = x.1
    simp
  · change N.val.presheaf.map (𝟙 U) x.2 = x.2
    rw [N.val.presheaf.map_id]
    rfl

/-- Restriction along a composite morphism is the composite restriction. -/
theorem restriction_comp (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R))
    {U V W : Cᵒᵖ} (rho : U ⟶ V) (sigma : V ⟶ W) :
    restriction R N (rho ≫ sigma) = restriction R N rho ≫ restriction R N sigma := by
  ext x
  apply Prod.ext
  · change R.obj.map (rho ≫ sigma) x.1 = R.obj.map sigma (R.obj.map rho x.1)
    simp
  · exact N.val.map_comp_apply rho sigma x.2

/-- The presheaf of trivial square-zero extensions of a commutative ring sheaf by a module
sheaf. -/
def presheaf (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R)) :
    Cᵒᵖ ⥤ CommRingCat.{w} where
  obj U := sectionRing R N U
  map rho := restriction R N rho
  map_id U := restriction_id R N U
  map_comp rho sigma := restriction_comp R N rho sigma

/-- The presheaf of trivial square-zero extensions satisfies the sheaf condition. -/
theorem presheaf_isSheaf (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R)) :
    Presheaf.IsSheaf J (presheaf R N) := by
  -- The site can be larger than the coefficient universe. A limiting cone of
  -- underlying sets still makes the type of compatible sections small.
  letI : Limits.ReflectsLimitsOfSize.{v, max u v}
      (CategoryTheory.forget CommRingCat.{w}) := {
    reflectsLimitsOfShape {D} _ := {
      reflectsLimit {F} := {
        reflects {c} hc := by
          letI : Limits.HasLimit (F ⋙ CategoryTheory.forget CommRingCat.{w}) := ⟨_, hc⟩
          letI : Small.{w} (F ⋙ CategoryTheory.forget CommRingCat.{w}).sections :=
            (Limits.Types.hasLimit_iff_small_sections _).mp inferInstance
          letI : Limits.HasLimit F := CommRingCat.hasLimit F
          exact (Limits.reflectsLimit_of_reflectsIsomorphisms F
            (CategoryTheory.forget CommRingCat.{w})).reflects hc } } }
  apply Presheaf.isSheaf_of_isSheaf_comp J _ (CategoryTheory.forget CommRingCat.{w})
  rw [isSheaf_iff_isSheaf_of_type]
  have hR := (isSheaf_iff_isSheaf_of_type J (R.obj ⋙ CategoryTheory.forget CommRingCat.{w})).1
    (Presheaf.isSheaf_comp_of_isSheaf J _ (CategoryTheory.forget CommRingCat.{w}) R.property)
  have hN := (isSheaf_iff_isSheaf_of_type J (N.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{w})).1
    (Presheaf.isSheaf_comp_of_isSheaf J _ (CategoryTheory.forget AddCommGrpCat.{w}) N.isSheaf)
  intro U S hS x hx
  let xr : S.arrows.FamilyOfElements (R.obj ⋙ CategoryTheory.forget CommRingCat.{w}) :=
    fun V f hf ↦ (x f hf).1
  let xn : S.arrows.FamilyOfElements (N.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{w}) :=
    fun V f hf ↦ (x f hf).2
  have hxr : xr.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ h
    exact congrArg Prod.fst (hx g₁ g₂ hf₁ hf₂ h)
  have hxn : xn.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ h
    exact congrArg Prod.snd (hx g₁ g₂ hf₁ hf₂ h)
  obtain ⟨r, hr, ur⟩ := hR S hS xr hxr
  obtain ⟨n, hn, un⟩ := hN S hS xn hxn
  refine ⟨(r, n), ?_, ?_⟩
  · intro V f hf
    exact Prod.ext (hr f hf) (hn f hf)
  · intro y hy
    apply Prod.ext
    · apply ur y.1
      intro V f hf
      exact congrArg Prod.fst (hy f hf)
    · apply un y.2
      intro V f hf
      exact congrArg Prod.snd (hy f hf)

/-- The sheaf of algebras `R ⊕ N` on a ringed site. -/
def trivSqZeroExt (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R)) :
    Sheaf J CommRingCat.{w} :=
  ⟨presheaf R N, presheaf_isSheaf R N⟩

/-- The ring-sheaf projection `R ⊕ N ⟶ R` on sections. -/
def fstApply (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R))
    (U : Cᵒᵖ) (x : (trivSqZeroExt R N).obj.obj U) : R.obj.obj U :=
  _root_.TrivSqZeroExt.fst x

/-- The sectionwise projection `R ⊕ N ⟶ R` preserves zero. -/
theorem fstApply_zero (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R))
    (U : Cᵒᵖ) : fstApply R N U 0 = 0 := by
  rfl

/-- The sectionwise projection `R ⊕ N ⟶ R` preserves one. -/
theorem fstApply_one (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R))
    (U : Cᵒᵖ) : fstApply R N U 1 = 1 := by
  rfl

/-- The sectionwise projection `R ⊕ N ⟶ R` preserves addition. -/
theorem fstApply_add (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R))
    (U : Cᵒᵖ) (x y : (trivSqZeroExt R N).obj.obj U) :
    fstApply R N U (x + y) = fstApply R N U x + fstApply R N U y := by
  rfl

/-- The sectionwise projection `R ⊕ N ⟶ R` preserves multiplication. -/
theorem fstApply_mul (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R))
    (U : Cᵒᵖ) (x y : (trivSqZeroExt R N).obj.obj U) :
    fstApply R N U (x * y) = fstApply R N U x * fstApply R N U y := by
  rfl

/-- The component of the ring-sheaf projection `R ⊕ N ⟶ R` over `U`. -/
def fstApp (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R)) (U : Cᵒᵖ) :
    (trivSqZeroExt R N).obj.obj U ⟶ R.obj.obj U :=
  CommRingCat.ofHom
    { toFun := fstApply R N U
      map_zero' := fstApply_zero R N U
      map_one' := fstApply_one R N U
      map_add' := fstApply_add R N U
      map_mul' := fstApply_mul R N U }

/-- The components of `fst` commute with restriction. -/
theorem fstApp_naturality (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R))
    {U V : Cᵒᵖ} (rho : U ⟶ V) :
    (trivSqZeroExt R N).obj.map rho ≫ fstApp R N V =
      fstApp R N U ≫ R.obj.map rho := by
  ext x
  rfl

/-- The canonical projection of sheaves of algebras `R ⊕ N ⟶ R`. -/
def fst (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R)) :
    trivSqZeroExt R N ⟶ R :=
  ObjectProperty.homMk
    { app U := fstApp R N U
      naturality {U V} rho := fstApp_naturality R N rho }

/-- The algebra inclusion `R ⟶ R ⊕ N` on sections. -/
def inlApply (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R))
    (U : Cᵒᵖ) (r : R.obj.obj U) : (trivSqZeroExt R N).obj.obj U :=
  _root_.TrivSqZeroExt.inl r

/-- The sectionwise inclusion `R ⟶ R ⊕ N` preserves zero. -/
theorem inlApply_zero (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R))
    (U : Cᵒᵖ) : inlApply R N U 0 = 0 := by
  rfl

/-- The sectionwise inclusion `R ⟶ R ⊕ N` preserves one. -/
theorem inlApply_one (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R))
    (U : Cᵒᵖ) : inlApply R N U 1 = 1 := by
  rfl

/-- The sectionwise inclusion `R ⟶ R ⊕ N` preserves addition. -/
theorem inlApply_add (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R))
    (U : Cᵒᵖ) (r s : R.obj.obj U) :
    inlApply R N U (r + s) = inlApply R N U r + inlApply R N U s := by
  exact _root_.TrivSqZeroExt.inl_add _ r s

/-- The sectionwise inclusion `R ⟶ R ⊕ N` preserves multiplication. -/
theorem inlApply_mul (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R))
    (U : Cᵒᵖ) (r s : R.obj.obj U) :
    inlApply R N U (r * s) = inlApply R N U r * inlApply R N U s := by
  exact _root_.TrivSqZeroExt.inl_mul _ r s

/-- The component of the algebra inclusion `R ⟶ R ⊕ N` over `U`. -/
def inlApp (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R)) (U : Cᵒᵖ) :
    R.obj.obj U ⟶ (trivSqZeroExt R N).obj.obj U :=
  CommRingCat.ofHom
    { toFun := inlApply R N U
      map_zero' := inlApply_zero R N U
      map_one' := inlApply_one R N U
      map_add' := inlApply_add R N U
      map_mul' := inlApply_mul R N U }

/-- The components of `inl` commute with restriction. -/
theorem inlApp_naturality (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R))
    {U V : Cᵒᵖ} (rho : U ⟶ V) :
    R.obj.map rho ≫ inlApp R N V =
      inlApp R N U ≫ (trivSqZeroExt R N).obj.map rho := by
  ext r
  apply Prod.ext
  · rfl
  · change 0 = N.val.map rho 0
    simp

/-- The canonical algebra structure map `R ⟶ R ⊕ N`. -/
def inl (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R)) :
    R ⟶ trivSqZeroExt R N :=
  ObjectProperty.homMk
    { app U := inlApp R N U
      naturality {U V} rho := inlApp_naturality R N rho }

/-- The algebra inclusion of `R` is a section of the projection `R ⊕ N ⟶ R`. -/
theorem fst_comp_inl (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R)) :
    inl R N ≫ fst R N = 𝟙 R := by
  ext U r
  rfl

/-- The module coordinate of a section of `R ⊕ N`. -/
def snd (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R)) {U : Cᵒᵖ}
    (x : (trivSqZeroExt R N).obj.obj U) : N.val.obj U :=
  _root_.TrivSqZeroExt.snd x

/-- The additive inclusion of a module section into `R ⊕ N`. -/
def inr (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R)) {U : Cᵒᵖ}
    (m : N.val.obj U) : (trivSqZeroExt R N).obj.obj U :=
  _root_.TrivSqZeroExt.inr m

/-- The module coordinate of `R ⊕ N` is natural in the site. -/
theorem snd_naturality (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R))
    {U V : Cᵒᵖ} (rho : U ⟶ V) (x : (trivSqZeroExt R N).obj.obj U) :
    snd R N ((trivSqZeroExt R N).obj.map rho x) = N.val.map rho (snd R N x) := by
  rfl

/-- The projection `fst` acts by the ring coordinate on sections. -/
theorem fst_apply (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R))
    (U : Cᵒᵖ) (x : (trivSqZeroExt R N).obj.obj U) :
    (fst R N).hom.app U x = fstApply R N U x := by
  rfl

/-- The inclusion `inl` acts by the algebra inclusion on sections. -/
theorem inl_apply (R : Sheaf J CommRingCat.{w}) (N : SheafOfModules.{w} (ringSheaf J R))
    (U : Cᵒᵖ) (r : R.obj.obj U) :
    (inl R N).hom.app U r = inlApply R N U r := by
  rfl

end SheafOfModules.RingedSite.TrivSqZeroExt
