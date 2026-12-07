module

public import ReasLib.AlgebraicGeometry.Scheme.K0.VectorBundle.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Dual
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Dual
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk.InternalHom
public import ReasLib.CategoryTheory.Monoidal.Closed.Exactness

/-!
# Duality on the Grothendieck ring of vector bundles

Dualization of finite locally free modules descends to a ring endomorphism of their
Grothendieck group and commutes with pullback.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.VectorBundleK0

variable {X Y : Scheme.{u}}

/-- Dualize a finite locally free module while retaining its finite locally free property. -/
noncomputable def dualObj (X : Scheme.{u})
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)) :
    ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) :=
  ⟨Scheme.Modules.dual E.obj,
    @Scheme.Modules.IsFiniteLocallyFree.dual X E.obj E.property⟩

/-- The underlying module of `dualObj X E` is the internal-Hom dual of `E.obj`. -/
theorem dualObj_obj (X : Scheme.{u})
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)) :
    (dualObj X E).obj = Scheme.Modules.dual E.obj := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Dualizing a short exact sequence of finite locally free modules remains short exact.
The sequence splits at each stalk, since its quotient stalk is projective. -/
private theorem dual_shortExact (X : Scheme.{u}) (S : ShortComplex X.Modules) (hS : S.ShortExact)
    [SheafOfModules.IsFiniteLocallyFree S.X₁]
    [SheafOfModules.IsFiniteLocallyFree S.X₂]
    [SheafOfModules.IsFiniteLocallyFree S.X₃] :
    (S.op.map ((MonoidalClosed.internalHom (C := X.Modules)).flip.obj
      (𝟙_ X.Modules))).ShortExact := by
  letI := Scheme.Modules.instSymmetricCategory X
  have hleft := MonoidalClosed.InternalHom.mapOp_exact_of_exact_epi
    (S := S) ⟨hS.exact, hS.epi_g⟩ (𝟙_ X.Modules)
  have hepi : Epi (Scheme.Modules.dualMap S.f) := by
    apply (RingedSpace.epi_iff_moduleStalkHom_epi (X := X.toRingedSpace) _).2
    intro x
    let sx := RingedSpace.moduleStalkShortComplex S x
    have hx : sx.ShortExact := RingedSpace.moduleStalkShortComplex_shortExact S x hS
    letI : Module.Projective (X.presheaf.stalk x) sx.X₃ :=
      SheafOfModules.IsFiniteLocallyFree.moduleStalkProjective S.X₃ x
    obtain ⟨s, hs⟩ := Module.projective_lifting_property sx.g.hom LinearMap.id
      ((ModuleCat.epi_iff_surjective sx.g).1 hx.epi_g)
    let sp : sx.Splitting := ShortComplex.Splitting.ofExactOfSection sx hx.exact
      (ModuleCat.ofHom s) (by apply ModuleCat.hom_ext; exact hs) hx.mono_f
    let U := RingedSpace.stalkModuleCat (𝟙_ X.Modules) x
    let df := (MonoidalClosed.pre sx.f).app U
    haveI : IsSplitEpi df := IsSplitEpi.mk'
      { section_ := (MonoidalClosed.pre sp.r).app U
        id := by
          change (MonoidalClosed.pre sp.r).app U ≫
            (MonoidalClosed.pre sx.f).app U = 𝟙 _
          rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, sp.f_r,
            MonoidalClosed.pre_id]
          rfl }
    have hc := RingedSpace.InternalHom.Stalk.comparison_naturality_left
      S.f (𝟙_ X.Modules) x
    haveI : Epi (RingedSpace.InternalHom.Stalk.comparison S.X₂ (𝟙_ X.Modules) x) :=
      inferInstance
    haveI : Epi (RingedSpace.moduleStalkHom x (Scheme.Modules.dualMap S.f) ≫
        RingedSpace.InternalHom.Stalk.comparison S.X₁ (𝟙_ X.Modules) x) := by
      rw [← hc]
      exact epi_comp _ df
    exact (epi_comp_iff_of_isIso
      (RingedSpace.moduleStalkHom x (Scheme.Modules.dualMap S.f))
      (RingedSpace.InternalHom.Stalk.comparison S.X₁ (𝟙_ X.Modules) x)).1 inferInstance
  exact ShortComplex.ShortExact.mk' hleft.1 hleft.2 hepi

set_option backward.isDefEq.respectTransparency false in
/-- Dual classes kill the short-exact relations defining vector-bundle `K₀`. -/
theorem relations_le_ker_dual (X : Scheme.{u}) :
    ObjectProperty.GrothendieckGroup.relations
        (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) ≤
      (FreeAbelianGroup.lift fun E : ObjectProperty.FullSubcategory
          (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) ↦
        ObjectProperty.GrothendieckGroup.of
          (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)
          (dualObj X E)).ker := by
  letI := Scheme.Modules.instSymmetricCategory X
  apply (AddSubgroup.closure_le _).2
  rintro _ ⟨⟨S, hS⟩, rfl⟩
  let P : ObjectProperty X.Modules := SheafOfModules.IsFiniteLocallyFree
  let D : X.Modulesᵒᵖ ⥤ X.Modules :=
    (MonoidalClosed.internalHom (C := X.Modules)).flip.obj (𝟙_ X.Modules)
  let SD : ShortComplex P.FullSubcategory := ShortComplex.mk
    (X₁ := dualObj X S.X₃) (X₂ := dualObj X S.X₂) (X₃ := dualObj X S.X₁)
    (ObjectProperty.homMk (D.map S.g.hom.op))
    (ObjectProperty.homMk (D.map S.f.hom.op)) (by
      apply ObjectProperty.hom_ext
      change D.map S.g.hom.op ≫ D.map S.f.hom.op = 0
      rw [← D.map_comp]
      change D.map ((S.f ≫ S.g).hom.op) = 0
      rw [S.zero]
      exact D.map_zero _ _)
  have hSD : (SD.map P.ι).ShortExact :=
    @dual_shortExact X (S.map P.ι) hS S.X₁.property S.X₂.property S.X₃.property
  change (FreeAbelianGroup.lift _) (FreeAbelianGroup.of S.X₂ -
    FreeAbelianGroup.of S.X₁ - FreeAbelianGroup.of S.X₃) = 0
  simp only [map_sub, FreeAbelianGroup.lift_apply_of]
  have h := ObjectProperty.GrothendieckGroup.of_shortExact SD hSD
  change ObjectProperty.GrothendieckGroup.of P (dualObj X S.X₂) =
    ObjectProperty.GrothendieckGroup.of P (dualObj X S.X₃) +
      ObjectProperty.GrothendieckGroup.of P (dualObj X S.X₁) at h
  rw [add_comm] at h
  exact sub_eq_zero.mpr (sub_eq_iff_eq_add'.mpr h)

/-- The additive endomorphism of vector-bundle `K₀` induced by dualization. -/
noncomputable def dualAdd (X : Scheme.{u}) : VectorBundleK0 X →+ VectorBundleK0 X :=
  ObjectProperty.GrothendieckGroup.lift
    (fun E ↦ ObjectProperty.GrothendieckGroup.of
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) (dualObj X E))
    (relations_le_ker_dual X)

/-- Additive dualization sends a vector-bundle generator to its dual class. -/
theorem dualAdd_of (X : Scheme.{u})
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)) :
    dualAdd X (ObjectProperty.GrothendieckGroup.of
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) E) =
      ObjectProperty.GrothendieckGroup.of
        (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)
        (dualObj X E) := by
  exact FreeAbelianGroup.lift_apply_of _ E

private theorem dual_class_eq_of_iso (X : Scheme.{u})
    {E F : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)}
    (e : E.obj ≅ F.obj) :
    ObjectProperty.GrothendieckGroup.of
        (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) E =
      ObjectProperty.GrothendieckGroup.of
        (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) F := by
  let Z : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) :=
    ⟨SheafOfModules.free (R := X.ringCatSheaf) PEmpty.{u + 1}, inferInstance⟩
  have hZ : CategoryTheory.Limits.IsZero Z.obj := by
    apply (CategoryTheory.Limits.IsZero.iff_id_eq_zero _).2
    apply (SheafOfModules.freeHomEquiv Z.obj).injective
    exact Subsingleton.elim _ _
  exact ObjectProperty.GrothendieckGroup.of_iso Z hZ (ObjectProperty.isoMk _ e)

/-- Additive dualization preserves the multiplicative unit. -/
theorem dualAdd_map_one (X : Scheme.{u}) :
    dualAdd X (1 : VectorBundleK0 X) = 1 := by
  rw [one_eq, dualAdd_of]
  let e := SheafOfModules.RingedSite.unitIsoTensorUnit
    (𝒪 := X.toRingedSpace.sheaf)
  apply dual_class_eq_of_iso X
  exact ((MonoidalClosed.internalHom.mapIso e.symm.op).app
    (MonoidalCategory.tensorUnit X.Modules)) ≪≫
    MonoidalClosed.unitIsoSelf (MonoidalCategory.tensorUnit X.Modules) ≪≫ e.symm

private theorem dual_addHom_ext {M : Type*} [AddCommGroup M]
    {p q : VectorBundleK0 X →+ M}
    (h : ∀ E, p (ObjectProperty.GrothendieckGroup.of
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) E) =
        q (ObjectProperty.GrothendieckGroup.of
          (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) E)) : p = q := by
  apply QuotientAddGroup.addMonoidHom_ext
  exact FreeAbelianGroup.lift_ext _ _ h

/-- Additive dualization preserves tensor-induced multiplication. -/
theorem dualAdd_map_mul (X : Scheme.{u}) (a b : VectorBundleK0 X) :
    dualAdd X (a * b) = dualAdd X a * dualAdd X b := by
  letI := Scheme.Modules.instSymmetricCategory X
  have h : (mul X).compr₂ (dualAdd X) =
      ((mul X).comp (dualAdd X)).compl₂ (dualAdd X) := by
    apply dual_addHom_ext
    intro E
    apply dual_addHom_ext
    intro F
    simp only [AddMonoidHom.compr₂_apply, AddMonoidHom.compl₂_apply,
      AddMonoidHom.comp_apply]
    rw [mul_of, dualAdd_of, dualAdd_of, dualAdd_of, mul_of]
    obtain ⟨qE, hEfree, hEfinite⟩ := E.property.exists_data
    obtain ⟨qF, hFfree, hFfinite⟩ := F.property.exists_data
    letI := hEfree
    letI := hEfinite
    letI := hFfree
    letI := hFfinite
    letI : ExactPairing E.obj (Scheme.Modules.dual E.obj) :=
      SheafOfModules.IsFiniteLocallyFree.finiteFreeExactPairing
        (X := X.toRingedSpace) E.obj qE
    letI : ExactPairing F.obj (Scheme.Modules.dual F.obj) :=
      SheafOfModules.IsFiniteLocallyFree.finiteFreeExactPairing
        (X := X.toRingedSpace) F.obj qF
    let p : ExactPairing (E.obj ⊗ F.obj)
        (Scheme.Modules.dual F.obj ⊗ Scheme.Modules.dual E.obj) := inferInstance
    exact dual_class_eq_of_iso X
      (p.braidedSwap.curryEvaluationIso.symm ≪≫
        @BraidedCategory.braiding X.Modules _ _
          (Scheme.Modules.instSymmetricCategory X).toBraidedCategory
          (Scheme.Modules.dual F.obj) (Scheme.Modules.dual E.obj))
  exact DFunLike.congr_fun (DFunLike.congr_fun h a) b

/-- Dualization on the Grothendieck ring of finite locally free modules. -/
noncomputable def dual (X : Scheme.{u}) : VectorBundleK0 X →+* VectorBundleK0 X :=
  { dualAdd X with
    map_one' := dualAdd_map_one X
    map_mul' := dualAdd_map_mul X }

/-- The additive part of `dual X` is `dualAdd X`. -/
theorem dual_toAddMonoidHom (X : Scheme.{u}) :
    (dual X).toAddMonoidHom = dualAdd X := rfl

/-- Dualization sends a vector-bundle generator to the class of its dual. -/
theorem dual_of (X : Scheme.{u})
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)) :
    dual X (ObjectProperty.GrothendieckGroup.of
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) E) =
      ObjectProperty.GrothendieckGroup.of
        (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)
        (dualObj X E) :=
  dualAdd_of X E

/-- Dualization on vector-bundle `K₀` commutes with pullback. -/
theorem dual_pullback (f : X ⟶ Y) :
    (dual X).comp (pullback f) = (pullback f).comp (dual Y) := by
  apply RingHom.coe_addMonoidHom_injective
  apply QuotientAddGroup.addMonoidHom_ext
  apply FreeAbelianGroup.lift_ext
  intro E
  change dual X (pullback f (ObjectProperty.GrothendieckGroup.of
    (SheafOfModules.IsFiniteLocallyFree : ObjectProperty Y.Modules) E)) =
      pullback f (dual Y (ObjectProperty.GrothendieckGroup.of
        (SheafOfModules.IsFiniteLocallyFree : ObjectProperty Y.Modules) E))
  rw [pullback_of, dual_of, dual_of, pullback_of]
  exact dual_class_eq_of_iso X
    (Scheme.Modules.pullbackDualIso f E.obj E.property).symm

end AlgebraicGeometry.Scheme.VectorBundleK0
