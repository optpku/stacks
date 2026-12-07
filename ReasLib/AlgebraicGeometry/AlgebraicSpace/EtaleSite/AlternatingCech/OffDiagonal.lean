module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.ExteriorPower.RestrictScalars
import all ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.IntegerComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.IntegerComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Koszul
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.OffDiagonal

/-! # Exterior powers and off-diagonal sign-semi-invariant sections -/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

/-- The `i`-th projection of an off-diagonal slice morphism `V ⟶ W ⊂ U^{×_X n}` as a
slice morphism `V ⟶ U` over `X`. -/
noncomputable def offDiagonalSliceπ {U X : AlgebraicSpace S} (f : U ⟶ X)
    [Separated f] {n : ℕ} {V : smallEtaleSite X}
    (φ : SliceHom (offDiagonalToBase f n) V) (i : Fin n) : SliceHom f V where
  hom := φ.hom ≫ offDiagonalι f n ≫ selfFibrePowerπ f n i
  w := by
    simpa only [Category.assoc, selfFibrePowerπ_comp_toBase, ← offDiagonalToBase_eq]
      using φ.w

/-- `offDiagonalSliceπ` is postcomposition with the off-diagonal inclusion and the
`i`-th fibre-power projection. -/
theorem offDiagonalSliceπ_hom {U X : AlgebraicSpace S} (f : U ⟶ X) [Separated f]
    {n : ℕ} {V : smallEtaleSite X}
    (φ : SliceHom (offDiagonalToBase f n) V) (i : Fin n) :
    (offDiagonalSliceπ f φ i).hom =
      φ.hom ≫ offDiagonalι f n ≫ selfFibrePowerπ f n i :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Presheaf-level alternating comparison sending a map into `W` to the wedge of its
`n` projections into `U`, via `ModuleCat.exteriorPower.mk`. -/
noncomputable def offDiagonalExteriorPresheaf {U X : AlgebraicSpace S} (f : U ⟶ X)
    [Separated f] (n : ℕ) :
    integerExtensionPresheaf (offDiagonalToBase f n) ⟶
      integerExtensionPresheaf f ⋙ ModuleCat.exteriorPower.functor integerModule n where
  app V :=
    ModuleCat.freeDesc
      (↾fun φ : SliceHom (offDiagonalToBase f n) (unop V) ↦
        ModuleCat.exteriorPower.mk fun i ↦ ModuleCat.freeMk (offDiagonalSliceπ f φ i))
  naturality := by
    intro V W g
    apply ModuleCat.free_hom_ext
    intro φ
    simp only [integerExtensionPresheaf, Functor.comp_map, ModuleCat.comp_apply,
      ModuleCat.exteriorPower.functor_map]
    erw [ModuleCat.free_map_apply, ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply,
      ModuleCat.exteriorPower.map_mk]
    apply congrArg ModuleCat.exteriorPower.mk
    funext i
    dsimp only [Function.comp_apply]
    erw [ModuleCat.free_map_apply]
    apply congrArg ModuleCat.freeMk
    cases φ
    rfl

/-- The component of `offDiagonalExteriorPresheaf` is `freeDesc` of the wedge of
projected slice morphisms. -/
theorem offDiagonalExteriorPresheaf_app {U X : AlgebraicSpace S} (f : U ⟶ X)
    [Separated f] (n : ℕ) (V : (smallEtaleSite X)ᵒᵖ) :
    (offDiagonalExteriorPresheaf f n).app V =
      ModuleCat.freeDesc
        (↾fun φ : SliceHom (offDiagonalToBase f n) (unop V) ↦
          ModuleCat.exteriorPower.mk fun i ↦ ModuleCat.freeMk (offDiagonalSliceπ f φ i)) :=
  rfl

/-- Sheafification of the alternating comparison on free integer extension-by-zero. -/
noncomputable def offDiagonalExteriorSheaf {U X : AlgebraicSpace S} (f : U ⟶ X)
    [Separated f] (n : ℕ) :
    freeExtensionByZeroInteger (offDiagonalToBase f n) ⟶
      (presheafToSheaf (smallEtaleTopology X) IntegerModuleCat).obj
        (integerExtensionPresheaf f ⋙ ModuleCat.exteriorPower.functor integerModule n) :=
  (presheafToSheaf (smallEtaleTopology X) IntegerModuleCat).map
    (offDiagonalExteriorPresheaf f n)

/-- `offDiagonalExteriorSheaf` is sheafification of `offDiagonalExteriorPresheaf`. -/
theorem offDiagonalExteriorSheaf_eq {U X : AlgebraicSpace S} (f : U ⟶ X)
    [Separated f] (n : ℕ) :
    offDiagonalExteriorSheaf f n =
      (presheafToSheaf (smallEtaleTopology X) IntegerModuleCat).map
        (offDiagonalExteriorPresheaf f n) :=
  rfl

/-- The underlying `integerModule`-module of a section of `extensionByZeroInteger f`. -/
noncomputable def extensionByZeroIntegerSectionModule {U X : AlgebraicSpace S}
    (f : U ⟶ X) [Etale f] (V : (smallEtaleSite X)ᵒᵖ) : IntegerModuleCat :=
  @ModuleCat.of integerModule inferInstance
    (((SheafOfModules.toSheaf (constantIntegerRingSheaf X).ringSheafOfComm).obj
        (extensionByZeroInteger f)).obj.obj V)
    inferInstance
    (instModuleULiftIntOfAddCommGrpCat
      (((SheafOfModules.toSheaf (constantIntegerRingSheaf X).ringSheafOfComm).obj
          (extensionByZeroInteger f)).obj.obj V))

/-- `extensionByZeroIntegerSectionModule` is `ModuleCat.of` the underlying abelian
section of `extensionByZeroInteger f`. -/
theorem extensionByZeroIntegerSectionModule_eq {U X : AlgebraicSpace S}
    (f : U ⟶ X) [Etale f] (V : (smallEtaleSite X)ᵒᵖ) :
    extensionByZeroIntegerSectionModule f V =
      @ModuleCat.of integerModule inferInstance
        (((SheafOfModules.toSheaf (constantIntegerRingSheaf X).ringSheafOfComm).obj
            (extensionByZeroInteger f)).obj.obj V)
        inferInstance
        (instModuleULiftIntOfAddCommGrpCat
          (((SheafOfModules.toSheaf (constantIntegerRingSheaf X).ringSheafOfComm).obj
              (extensionByZeroInteger f)).obj.obj V)) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The integer-module identification of a section of `moduleExtensionByZeroInteger f`
with a section of `extensionByZeroInteger f`. -/
noncomputable def moduleExtensionToIntegerRestrict {U X : AlgebraicSpace S}
    (f : U ⟶ X) [Etale f] (V : (smallEtaleSite X)ᵒᵖ) :
    (moduleExtensionByZeroInteger f).obj.obj V ⟶
      extensionByZeroIntegerSectionModule f V :=
  ModuleCat.ofHom
    { toFun := fun m ↦
        ConcreteCategory.hom ((extensionByZeroInteger_toSheafIso f).inv.hom.app V)
          (ConcreteCategory.hom
            ((moduleExtensionByZeroInteger_toAbelian f).hom.hom.app V) m)
      map_add' := by
        intro x y
        exact (((extensionByZeroInteger_toSheafIso f).inv.hom.app V).hom.comp
          ((moduleExtensionByZeroInteger_toAbelian f).hom.hom.app V).hom).map_add x y
      map_smul' := by
        rintro ⟨r⟩ m
        let a := ((extensionByZeroInteger_toSheafIso f).inv.hom.app V).hom.comp
          ((moduleExtensionByZeroInteger_toAbelian f).hom.hom.app V).hom
        exact map_intCast_smul
          (M := (moduleExtensionByZeroInteger f).obj.obj V)
          (M₂ := extensionByZeroIntegerSectionModule f V) a
          integerModule integerModule r m }

/-- `moduleExtensionToIntegerRestrict` evaluates as the pointwise adjunct of the
integer-module forgetful identification of `f_! ℤ̲`. -/
theorem moduleExtensionToIntegerRestrict_apply {U X : AlgebraicSpace S}
    (f : U ⟶ X) [Etale f] (V : (smallEtaleSite X)ᵒᵖ)
    (m : (moduleExtensionByZeroInteger f).obj.obj V) :
    moduleExtensionToIntegerRestrict f V m =
      ConcreteCategory.hom ((extensionByZeroInteger_toSheafIso f).inv.hom.app V)
        (ConcreteCategory.hom
          ((moduleExtensionByZeroInteger_toAbelian f).hom.hom.app V) m) :=
  rfl

/-- Ring homomorphism `integerModule ⟶ 𝒪(V)` from the sheafification unit of the
constant integer ring sheaf. -/
noncomputable def integerModuleToConstRing (X : AlgebraicSpace S)
    (V : (smallEtaleSite X)ᵒᵖ) :
    integerModule →+* (constantIntegerRingSheaf X).obj.obj V :=
  (((sheafificationAdjunction (smallEtaleTopology X) CommRingCat.{u + 1}).unit.app
        ((Functor.const ((smallEtaleSite X)ᵒᵖ)).obj
          (CommRingCat.of (ULift.{u + 1} ℤ)))).app V).hom

/-- `integerModuleToConstRing` is the section of the constant-ring sheafification unit. -/
theorem integerModuleToConstRing_eq (X : AlgebraicSpace S)
    (V : (smallEtaleSite X)ᵒᵖ) :
    integerModuleToConstRing X V =
      (((sheafificationAdjunction (smallEtaleTopology X) CommRingCat.{u + 1}).unit.app
            ((Functor.const ((smallEtaleSite X)ᵒᵖ)).obj
              (CommRingCat.of (ULift.{u + 1} ℤ)))).app V).hom :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A section of `extensionByZeroInteger f`, as an `integerModule`-module, maps to the
restriction of scalars of the commutative section module. -/
noncomputable def sectionModuleToRinged {U X : AlgebraicSpace S}
    (f : U ⟶ X) [Etale f] (V : (smallEtaleSite X)ᵒᵖ) :
    extensionByZeroIntegerSectionModule f V ⟶
      (ModuleCat.restrictScalars (integerModuleToConstRing X V)).obj
        ((extensionByZeroInteger f).val.obj V) :=
  ConcreteCategory.ofHom
    { toFun := fun x ↦ x
      map_add' := by intros; rfl
      map_smul' := by
        rintro ⟨r⟩ m
        exact (Int.cast_smul_eq_zsmul
          (M := (ModuleCat.restrictScalars (integerModuleToConstRing X V)).obj
            ((extensionByZeroInteger f).val.obj V)) integerModule r m).symm }

/-- `sectionModuleToRinged` is the pointwise identity on underlying additive sections. -/
theorem sectionModuleToRinged_apply {U X : AlgebraicSpace S}
    (f : U ⟶ X) [Etale f] (V : (smallEtaleSite X)ᵒᵖ)
    (x : extensionByZeroIntegerSectionModule f V) :
    sectionModuleToRinged f V x = x :=
  rfl

/-- Underlying additive comparison from the integer-module exterior power of a
section of `extensionByZeroInteger f` to a section of `K^p`. -/
noncomputable def sectionExteriorToKoszul {U X : AlgebraicSpace S}
    (f : U ⟶ X) [Etale f] [Surjective f] (p : ℕ) (V : (smallEtaleSite X)ᵒᵖ) :
    (forget₂ IntegerModuleCat AddCommGrpCat.{u + 1}).obj
        ((ModuleCat.exteriorPower.functor integerModule (p + 1)).obj
          (extensionByZeroIntegerSectionModule f V)) ⟶
      ((sheafToPresheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}).obj
        ((koszulComplex f).X p)).obj V :=
  (forget₂ IntegerModuleCat AddCommGrpCat.{u + 1}).map
      (ModuleCat.exteriorPower.mapRestrictScalars (integerModuleToConstRing X V)
        (sectionModuleToRinged f V) (p + 1)) ≫
    (forget₂ IntegerModuleCat AddCommGrpCat.{u + 1}).map
      ((ModuleCat.restrictScalars (integerModuleToConstRing X V)).map
        ((moduleSheafificationUnitToVal.{u + 1, u, u + 1, u + 1}
            (constantIntegerRingSheaf X)
            (ExteriorPower.presheaf (constantIntegerRingSheaf X)
              (extensionByZeroInteger f) (p + 1))).app V))

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Sectionwise exterior powers of the free integer model of `f_! ℤ̲` map to the
underlying additive presheaf of `K^p`. -/
noncomputable def freeExteriorToKoszulPresheaf {U X : AlgebraicSpace S}
    (f : U ⟶ X) [Etale f] [Surjective f] (p : ℕ) :
    integerExtensionPresheaf f ⋙
        ModuleCat.exteriorPower.functor integerModule (p + 1) ⋙
        forget₂ IntegerModuleCat AddCommGrpCat.{u + 1} ⟶
      (sheafToPresheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}).obj
        ((koszulComplex f).X p) where
  app V :=
    (forget₂ IntegerModuleCat AddCommGrpCat.{u + 1}).map
        (ModuleCat.exteriorPower.map
          (((sheafificationAdjunction (smallEtaleTopology X) IntegerModuleCat).unit.app
                (integerExtensionPresheaf f) ≫
              (sheafToPresheaf (smallEtaleTopology X) IntegerModuleCat).map
                (ExtensionByZeroInteger.freeIso f).hom).app V) (p + 1)) ≫
      (forget₂ IntegerModuleCat AddCommGrpCat.{u + 1}).map
        (ModuleCat.exteriorPower.map (moduleExtensionToIntegerRestrict f V) (p + 1)) ≫
      sectionExteriorToKoszul f p V
  naturality := by
    intro V W g
    let a := (sheafificationAdjunction (smallEtaleTopology X) IntegerModuleCat).unit.app
        (integerExtensionPresheaf f) ≫
      (sheafToPresheaf (smallEtaleTopology X) IntegerModuleCat).map
        (ExtensionByZeroInteger.freeIso f).hom
    let b := (moduleExtensionByZeroInteger_toAbelian f).hom.hom ≫
      (extensionByZeroInteger_toSheafIso f).inv.hom
    let P := PresheafOfModules.ExteriorPower.presheaf.{u + 1, u, u + 1, u + 1}
      (constantIntegerRingSheaf X).obj (extensionByZeroInteger f).val (p + 1)
    let η := moduleSheafificationUnitToVal.{u + 1, u, u + 1, u + 1}
      (constantIntegerRingSheaf X) P
    let app (Y : (smallEtaleSite X)ᵒᵖ) :
        (forget₂ IntegerModuleCat AddCommGrpCat.{u + 1}).obj
          (((integerExtensionPresheaf f).obj Y).exteriorPower (p + 1)) ⟶
        ((sheafToPresheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}).obj
          ((koszulComplex f).X p)).obj Y :=
      (forget₂ IntegerModuleCat AddCommGrpCat.{u + 1}).map
          (ModuleCat.exteriorPower.map (a.app Y) (p + 1)) ≫
        (forget₂ IntegerModuleCat AddCommGrpCat.{u + 1}).map
          (ModuleCat.exteriorPower.map (moduleExtensionToIntegerRestrict f Y) (p + 1)) ≫
        sectionExteriorToKoszul f p Y
    change _ ≫ app W = app V ≫ _
    have hsec (Y : (smallEtaleSite X)ᵒᵖ)
        (m : Fin (p + 1) → extensionByZeroIntegerSectionModule f Y) :
        sectionExteriorToKoszul f p Y (ModuleCat.exteriorPower.mk m) =
          η.app Y (ModuleCat.exteriorPower.mk
            (R := (constantIntegerRingSheaf X).obj.obj Y)
            (M := (extensionByZeroInteger f).val.obj Y) (fun i ↦ m i)) := by
      change η.app Y
        (ModuleCat.exteriorPower.mapRestrictScalars (integerModuleToConstRing X Y)
          (sectionModuleToRinged f Y) (p + 1) (ModuleCat.exteriorPower.mk m)) = _
      rw [ModuleCat.exteriorPower.mapRestrictScalars_mk]
      rfl
    have happ (Y : (smallEtaleSite X)ᵒᵖ)
        (m : Fin (p + 1) → (integerExtensionPresheaf f).obj Y) :
        app Y (ModuleCat.exteriorPower.mk m) =
          η.app Y (ModuleCat.exteriorPower.mk
            (R := (constantIntegerRingSheaf X).obj.obj Y)
            (M := (extensionByZeroInteger f).val.obj Y) (fun i ↦ b.app Y (a.app Y (m i)))) := by
      change sectionExteriorToKoszul f p Y
        (ModuleCat.exteriorPower.map (moduleExtensionToIntegerRestrict f Y) (p + 1)
          (ModuleCat.exteriorPower.map (a.app Y) (p + 1) (ModuleCat.exteriorPower.mk m))) = _
      erw [ModuleCat.exteriorPower.map_mk, ModuleCat.exteriorPower.map_mk, hsec]
      rfl
    apply AddCommGrpCat.ext
    intro z
    have hz : z ∈ Submodule.span integerModule
        (Set.range (exteriorPower.ιMulti integerModule (p + 1)
          (M := (integerExtensionPresheaf f).obj V))) := by
      rw [exteriorPower.ιMulti_span]
      trivial
    induction hz using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨m, rfl⟩
      change app W (ModuleCat.exteriorPower.map ((integerExtensionPresheaf f).map g)
          (p + 1) (ModuleCat.exteriorPower.mk m)) =
        ((sheafToPresheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}).obj
          ((koszulComplex f).X p)).map g (app V (ModuleCat.exteriorPower.mk m))
      rw [ModuleCat.exteriorPower.map_mk, happ, happ]
      change η.app W (ModuleCat.exteriorPower.mk
          (R := (constantIntegerRingSheaf X).obj.obj W)
          (M := (extensionByZeroInteger f).val.obj W) (fun i ↦ b.app W (a.app W ((integerExtensionPresheaf f).map g (m i))))) =
        (((moduleSheafification.{u + 1, u, u + 1, u + 1} (constantIntegerRingSheaf X)).obj P).val.map g)
          (η.app V (ModuleCat.exteriorPower.mk
            (R := (constantIntegerRingSheaf X).obj.obj V)
            (M := (extensionByZeroInteger f).val.obj V) (fun i ↦ b.app V (a.app V (m i)))))
      erw [← PresheafOfModules.naturality_apply η]
      apply congrArg (η.app W)
      change ModuleCat.exteriorPower.mk
          (R := (constantIntegerRingSheaf X).obj.obj W)
          (M := (extensionByZeroInteger f).val.obj W) _ =
        PresheafOfModules.ExteriorPower.map.{u + 1, u, u + 1, u + 1}
          (constantIntegerRingSheaf X).obj (extensionByZeroInteger f).val (p + 1) g
          (ModuleCat.exteriorPower.mk
            (R := (constantIntegerRingSheaf X).obj.obj V)
            (M := (extensionByZeroInteger f).val.obj V) _)
      erw [PresheafOfModules.ExteriorPower.map_mk]
      apply congrArg (ModuleCat.exteriorPower.mk
        (R := (constantIntegerRingSheaf X).obj.obj W)
        (M := (extensionByZeroInteger f).val.obj W))
      funext i
      have ha := ConcreteCategory.congr_hom (a.naturality g) (m i)
      have hb := ConcreteCategory.congr_hom (b.naturality g) (a.app V (m i))
      exact (congrArg (b.app W) ha).trans hb
    | zero => simp only [map_zero]
    | add z w hz hw iz iw => simp only [map_add, iz, iw]
    | smul r z hz iz =>
      have hr : r = (r.down : integerModule) := by cases r; rfl
      rw [hr]
      simp only [Int.cast_smul_eq_zsmul, map_zsmul, iz]

/-- `freeExteriorToKoszulPresheaf` is exterior power of the free-to-canonical
comparison of `f_! ℤ̲`, followed by the additive identification into `K^p`. -/
theorem freeExteriorToKoszulPresheaf_app {U X : AlgebraicSpace S}
    (f : U ⟶ X) [Etale f] [Surjective f] (p : ℕ) (V : (smallEtaleSite X)ᵒᵖ) :
    (freeExteriorToKoszulPresheaf f p).app V =
      (forget₂ IntegerModuleCat AddCommGrpCat.{u + 1}).map
          (ModuleCat.exteriorPower.map
            (((sheafificationAdjunction (smallEtaleTopology X) IntegerModuleCat).unit.app
                  (integerExtensionPresheaf f) ≫
                (sheafToPresheaf (smallEtaleTopology X) IntegerModuleCat).map
                  (ExtensionByZeroInteger.freeIso f).hom).app V) (p + 1)) ≫
        (forget₂ IntegerModuleCat AddCommGrpCat.{u + 1}).map
          (ModuleCat.exteriorPower.map (moduleExtensionToIntegerRestrict f V)
            (p + 1)) ≫
        sectionExteriorToKoszul f p V :=
  rfl

/-- The maximal `S_{p+1}`-anti-invariant quotient
`(W_p → X)_! ℤ̲ ⟶ ∧^{p+1}(f_! ℤ̲)`, as the free alternating comparison of
off-diagonal slices, transported along `freeIso` and `toAbelian` into the
underlying abelian sheaf of `ExteriorPower.sheaf` of `extensionByZeroInteger f`,
i.e. into `(koszulComplex f).X p`. -/
noncomputable def offDiagonalToKoszul {U X : AlgebraicSpace S} (f : U ⟶ X)
    [Etale f] [Surjective f] [Separated f] (p : ℕ) :
    (abelianExtensionByZero (offDiagonalToBase f (p + 1))).obj
        (CategoryTheory.constantIntegerSheaf.{u + 1, u, u + 1} (smallEtaleTopology (offDiagonal f (p + 1)))) ⟶
      (koszulComplex f).X p :=
  (moduleExtensionByZeroInteger_toAbelian (offDiagonalToBase f (p + 1))).inv ≫
    (sheafCompose (smallEtaleTopology X)
        (forget₂ IntegerModuleCat AddCommGrpCat.{u + 1})).map
      (ExtensionByZeroInteger.freeIso (offDiagonalToBase f (p + 1))).inv ≫
    (sheafCompose (smallEtaleTopology X)
        (forget₂ IntegerModuleCat AddCommGrpCat.{u + 1})).map
      (offDiagonalExteriorSheaf f (p + 1)) ≫
    (sheafComposeNatIso (smallEtaleTopology X)
        (forget₂ IntegerModuleCat AddCommGrpCat.{u + 1})
        (sheafificationAdjunction (smallEtaleTopology X) IntegerModuleCat)
        (sheafificationAdjunction (smallEtaleTopology X)
          AddCommGrpCat.{u + 1})).inv.app
      (integerExtensionPresheaf f ⋙
        ModuleCat.exteriorPower.functor integerModule (p + 1)) ≫
    (presheafToSheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}).map
      (freeExteriorToKoszulPresheaf f p) ≫
    (sheafificationAdjunction (smallEtaleTopology X)
        AddCommGrpCat.{u + 1}).counit.app ((koszulComplex f).X p)

/-- `offDiagonalToKoszul` is the free alternating comparison of off-diagonal slices,
transported along `freeIso`, `toAbelian`, and the sheafification identification
of `ExteriorPower.sheaf` into `K^p = (koszulComplex f).X p`. -/
theorem offDiagonalToKoszul_eq {U X : AlgebraicSpace S} (f : U ⟶ X) [Etale f]
    [Surjective f] [Separated f] (p : ℕ) :
    offDiagonalToKoszul f p =
      (moduleExtensionByZeroInteger_toAbelian (offDiagonalToBase f (p + 1))).inv ≫
        (sheafCompose (smallEtaleTopology X)
            (forget₂ IntegerModuleCat AddCommGrpCat.{u + 1})).map
          (ExtensionByZeroInteger.freeIso (offDiagonalToBase f (p + 1))).inv ≫
        (sheafCompose (smallEtaleTopology X)
            (forget₂ IntegerModuleCat AddCommGrpCat.{u + 1})).map
          (offDiagonalExteriorSheaf f (p + 1)) ≫
        (sheafComposeNatIso (smallEtaleTopology X)
            (forget₂ IntegerModuleCat AddCommGrpCat.{u + 1})
            (sheafificationAdjunction (smallEtaleTopology X) IntegerModuleCat)
            (sheafificationAdjunction (smallEtaleTopology X)
              AddCommGrpCat.{u + 1})).inv.app
          (integerExtensionPresheaf f ⋙
            ModuleCat.exteriorPower.functor integerModule (p + 1)) ≫
        (presheafToSheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}).map
          (freeExteriorToKoszulPresheaf f p) ≫
        (sheafificationAdjunction (smallEtaleTopology X)
            AddCommGrpCat.{u + 1}).counit.app ((koszulComplex f).X p) :=
  rfl

/-- The off-diagonal comparison `(W → X)_! ℤ̲ ⟶ K^p` is an epimorphism. -/
instance instEpi_offDiagonalToKoszul {U X : AlgebraicSpace S} (f : U ⟶ X) [Etale f]
    [Surjective f] [Separated f] (p : ℕ) : Epi (offDiagonalToKoszul f p) :=
  sorry

/-- Adjunction identification of `Hom((W → X)_! ℤ̲, F)` with `F(W)`. -/
noncomputable def offDiagonalGlobalSectionsIso {U X : AlgebraicSpace S}
    (f : U ⟶ X) [Etale f] [Separated f] (n : ℕ)
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) :
    (preadditiveYoneda.obj F).obj
        (op ((abelianExtensionByZero (offDiagonalToBase f n)).obj
          (CategoryTheory.constantIntegerSheaf.{u + 1, u, u + 1} (smallEtaleTopology (offDiagonal f n))))) ≅
      (globalSections (offDiagonal f n)).obj
        ((etaleRestrictionSheaf (offDiagonalToBase f n) AddCommGrpCat.{u + 1}).obj F) where
  hom :=
    AddCommGrpCat.ofHom
      { toFun :=
          (abelianExtensionByZero_adjunction (offDiagonalToBase f n)).homEquiv
            (CategoryTheory.constantIntegerSheaf.{u + 1, u, u + 1} (smallEtaleTopology (offDiagonal f n))) F
        map_zero' := by
          letI : (etaleRestrictionSheaf (offDiagonalToBase f n)
              AddCommGrpCat.{u + 1}).Additive := ⟨rfl⟩
          letI := (abelianExtensionByZero_adjunction
            (offDiagonalToBase f n)).left_adjoint_additive
          exact (abelianExtensionByZero_adjunction
            (offDiagonalToBase f n)).homAddEquiv_zero _ _
        map_add' := by
          letI : (etaleRestrictionSheaf (offDiagonalToBase f n)
              AddCommGrpCat.{u + 1}).Additive := ⟨rfl⟩
          letI := (abelianExtensionByZero_adjunction
            (offDiagonalToBase f n)).left_adjoint_additive
          exact (abelianExtensionByZero_adjunction
            (offDiagonalToBase f n)).homAddEquiv_add _ _ }
  inv :=
    AddCommGrpCat.ofHom
      { toFun :=
          ((abelianExtensionByZero_adjunction (offDiagonalToBase f n)).homEquiv
            (CategoryTheory.constantIntegerSheaf.{u + 1, u, u + 1} (smallEtaleTopology (offDiagonal f n))) F).symm
        map_zero' := by
          letI : (etaleRestrictionSheaf (offDiagonalToBase f n)
              AddCommGrpCat.{u + 1}).Additive := ⟨rfl⟩
          letI := (abelianExtensionByZero_adjunction
            (offDiagonalToBase f n)).left_adjoint_additive
          exact (abelianExtensionByZero_adjunction
            (offDiagonalToBase f n)).homAddEquiv_symm_zero _ _
        map_add' := by
          letI : (etaleRestrictionSheaf (offDiagonalToBase f n)
              AddCommGrpCat.{u + 1}).Additive := ⟨rfl⟩
          letI := (abelianExtensionByZero_adjunction
            (offDiagonalToBase f n)).left_adjoint_additive
          exact (abelianExtensionByZero_adjunction
            (offDiagonalToBase f n)).homAddEquiv_symm_add _ _ }
  hom_inv_id := by
    apply AddCommGrpCat.ext
    intro φ
    exact ((abelianExtensionByZero_adjunction
      (offDiagonalToBase f n)).homEquiv _ _).symm_apply_apply φ
  inv_hom_id := by
    apply AddCommGrpCat.ext
    intro φ
    exact ((abelianExtensionByZero_adjunction
      (offDiagonalToBase f n)).homEquiv _ _).apply_symm_apply φ

/-- The adjunction comparison evaluates as the extension-by-zero adjunction equivalence. -/
theorem offDiagonalGlobalSectionsIso_hom_eq {U X : AlgebraicSpace S} (f : U ⟶ X)
    [Etale f] [Separated f] (n : ℕ)
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})
    (φ : (abelianExtensionByZero (offDiagonalToBase f n)).obj
      (CategoryTheory.constantIntegerSheaf.{u + 1, u, u + 1}
        (smallEtaleTopology (offDiagonal f n))) ⟶ F) :
    (offDiagonalGlobalSectionsIso f n F).hom φ =
      (abelianExtensionByZero_adjunction (offDiagonalToBase f n)).homEquiv
        (CategoryTheory.constantIntegerSheaf.{u + 1, u, u + 1}
          (smallEtaleTopology (offDiagonal f n))) F φ :=
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem offDiagonalComparison_coeff_adjunction {U X : AlgebraicSpace S} (f : U ⟶ X) [Etale f]
    (M : Sheaf (smallEtaleTopology U) IntegerModuleCat)
    (A : Sheaf (smallEtaleTopology X) IntegerModuleCat)
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})
    (m : (moduleExtensionByZero f).obj M ⟶ A)
    (φ : (sheafCompose (smallEtaleTopology X)
      (forget₂ IntegerModuleCat AddCommGrpCat.{u + 1})).obj A ⟶ F) :
    (abelianExtensionByZero_adjunction f).homEquiv
      ((sheafCompose (smallEtaleTopology U)
        (forget₂ IntegerModuleCat AddCommGrpCat.{u + 1})).obj M) F
      (((Functor.sheafPullbackConstruction.compSheafComposeIso (etaleRestriction f)
        (forget₂ IntegerModuleCat AddCommGrpCat.{u + 1})
        (smallEtaleTopology U) (smallEtaleTopology X)).inv.app M) ≫
        (sheafCompose (smallEtaleTopology X)
          (forget₂ IntegerModuleCat AddCommGrpCat.{u + 1})).map m ≫ φ) =
    (sheafCompose (smallEtaleTopology U)
      (forget₂ IntegerModuleCat AddCommGrpCat.{u + 1})).map
      ((etaleExtensionByZero_adjunction f IntegerModuleCat).homEquiv M A m) ≫
        (etaleRestrictionSheaf f AddCommGrpCat.{u + 1}).map φ := by
  apply Sheaf.hom_ext
  let B := forget₂ IntegerModuleCat AddCommGrpCat.{u + 1}
  let e := Functor.sheafPullbackConstruction.compSheafComposeIso (etaleRestriction f)
    B (smallEtaleTopology U) (smallEtaleTopology X)
  have h := Functor.sheafPullbackConstruction.compSheafComposeIso_unit
    (etaleRestriction f) B (smallEtaleTopology U) (smallEtaleTopology X) M
  simp only [Adjunction.homEquiv_unit, Functor.map_comp]
  change ((abelianExtensionByZero_adjunction f).unit.app _).hom ≫
      Functor.whiskerLeft (etaleRestriction f).op
        ((e.inv.app M).hom ≫ Functor.whiskerRight m.hom B ≫ φ.hom) =
    Functor.whiskerRight
      (((etaleExtensionByZero_adjunction f IntegerModuleCat).unit.app M).hom ≫
        Functor.whiskerLeft (etaleRestriction f).op m.hom) B ≫
      Functor.whiskerLeft (etaleRestriction f).op φ.hom
  erw [← h]
  simp only [Functor.whiskerLeft_comp, Functor.whiskerRight_comp, Category.assoc]
  erw [← Category.assoc (Functor.whiskerLeft _ (e.hom.app M).hom),
    ← Functor.whiskerLeft_comp]
  have he : (e.hom.app M).hom ≫ (e.inv.app M).hom = 𝟙 _ :=
    congrArg (fun k => k.hom) (e.hom_inv_id_app M)
  erw [he]
  rfl


set_option backward.isDefEq.respectTransparency false in
private theorem offDiagonalComparison_constantIntegerModuleSheaf_unit (U : AlgebraicSpace S) :
    toSheafify (smallEtaleTopology U)
        ((Functor.const (smallEtaleSite U)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
      (constantIntegerModuleSheaf_toAbelian U).inv.hom =
    Functor.whiskerRight
      (toSheafify (smallEtaleTopology U)
        ((Functor.const (smallEtaleSite U)ᵒᵖ).obj
          (ModuleCat.of integerModule integerModule)))
      (forget₂ IntegerModuleCat AddCommGrpCat.{u + 1}) := by
  let J := smallEtaleTopology U
  let B := forget₂ IntegerModuleCat AddCommGrpCat.{u + 1}
  let M := ModuleCat.of integerModule integerModule
  apply (cancel_mono (constantIntegerModuleSheaf_toAbelian U).hom.hom).1
  have hc : (constantIntegerModuleSheaf_toAbelian U).inv.hom ≫
      (constantIntegerModuleSheaf_toAbelian U).hom.hom = 𝟙 _ :=
    congrArg (fun k => k.hom) (constantIntegerModuleSheaf_toAbelian U).inv_hom_id
  erw [Category.assoc, hc, Category.comp_id]
  change _ = Functor.whiskerRight (toSheafify J ((Functor.const _).obj M)) B ≫
    ((constantCommuteCompose J B).hom.app M).hom
  erw [constantCommuteCompose_hom_app_hom]
  erw [← Category.assoc, sheafComposeIso_inv_fac]
  change toSheafify J ((Functor.const _).obj (B.obj M)) =
    toSheafify J (((Functor.const _).obj M) ⋙ B) ≫
      sheafifyMap J (Functor.constComp (smallEtaleSite U)ᵒᵖ M B).hom
  erw [← toSheafify_naturality]
  ext W z
  rfl

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem offDiagonalComparison_freeAdjunction_generator {U X : AlgebraicSpace S}
    (f : U ⟶ X) [Etale f]
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})
    (ψ : (sheafCompose (smallEtaleTopology X)
      (forget₂ IntegerModuleCat AddCommGrpCat.{u + 1})).obj
      (freeExtensionByZeroInteger f) ⟶ F)
    (W : (smallEtaleSite U)ᵒᵖ) :
    (toSheafify (smallEtaleTopology U)
        ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
      ((abelianExtensionByZero_adjunction f).homEquiv
        (CategoryTheory.constantIntegerSheaf.{u + 1, u, u + 1} (smallEtaleTopology U)) F
        ((moduleExtensionByZeroInteger_toAbelian f).inv ≫
          (sheafCompose (smallEtaleTopology X)
            (forget₂ IntegerModuleCat AddCommGrpCat.{u + 1})).map
            (ExtensionByZeroInteger.freeIso f).inv ≫ ψ)).hom).app W (1 : ULift.{u + 1} ℤ) =
    ψ.hom.app ((etaleRestriction f).op.obj W)
      ((toSheafify (smallEtaleTopology X) (integerExtensionPresheaf f)).app
        ((etaleRestriction f).op.obj W)
        (ModuleCat.freeMk (siteToSliceHom (unop W)))) := by
  let B := forget₂ IntegerModuleCat AddCommGrpCat.{u + 1}
  let C := constantIntegerModuleSheaf U
  let e := Functor.sheafPullbackConstruction.compSheafComposeIso
    (etaleRestriction f) B (smallEtaleTopology U) (smallEtaleTopology X)
  let c := constantIntegerModuleSheaf_toAbelian U
  have h : (abelianExtensionByZero_adjunction f).homEquiv _ F
      ((moduleExtensionByZeroInteger_toAbelian f).inv ≫
        (sheafCompose (smallEtaleTopology X) B).map
          (ExtensionByZeroInteger.freeIso f).inv ≫ ψ) =
      c.inv ≫ (sheafCompose (smallEtaleTopology U) B).map
        ((etaleExtensionByZero_adjunction f IntegerModuleCat).homEquiv C
          (freeExtensionByZeroInteger f) (ExtensionByZeroInteger.freeIso f).inv) ≫
        (etaleRestrictionSheaf f AddCommGrpCat.{u + 1}).map ψ := by
    change (abelianExtensionByZero_adjunction f).homEquiv _ F
      ((abelianExtensionByZero f).map c.inv ≫ (e.inv.app C ≫
        (sheafCompose (smallEtaleTopology X) B).map
          (ExtensionByZeroInteger.freeIso f).inv ≫ ψ)) = _
    erw [Adjunction.homEquiv_naturality_left, offDiagonalComparison_coeff_adjunction]
  erw [h]
  change ((toSheafify (smallEtaleTopology U) _ ≫ c.inv.hom) ≫
      Functor.whiskerRight
        ((etaleExtensionByZero_adjunction f IntegerModuleCat).homEquiv C
          (freeExtensionByZeroInteger f) (ExtensionByZeroInteger.freeIso f).inv).hom B ≫
        Functor.whiskerLeft (etaleRestriction f).op ψ.hom).app W (1 : ULift.{u + 1} ℤ) = _
  erw [offDiagonalComparison_constantIntegerModuleSheaf_unit]
  let η := ExtensionByZeroInteger.sliceFromFree f (𝟙 (freeExtensionByZeroInteger f))
  change ψ.hom.app ((etaleRestriction f).op.obj W)
      (((sheafificationAdjunction (smallEtaleTopology U) IntegerModuleCat).homEquiv _ _
        ((etaleExtensionByZero_adjunction f IntegerModuleCat).homEquiv _ _
          (ExtensionByZeroInteger.canonicalFromSlice f η))).app W (1 : ULift.{u + 1} ℤ)) = _
  unfold ExtensionByZeroInteger.canonicalFromSlice
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  dsimp [Functor.sheafPushforwardContinuousCompSheafToPresheafIso,
    Functor.constCompWhiskeringLeftIso, NatIso.ofComponents, Iso.refl,
    ExtensionByZeroInteger.canonicalFromSlice._private_1]
  try erw [ModuleCat.hom_id]
  try erw [ModuleCat.hom_id]
  try dsimp only [LinearMap.id_apply]
  -- The singleton-span constructor is private in the imported implementation.
  unfold integerModuleToSpan
  erw [LinearMap.id_apply (R := integerModule)
      (M := (freeExtensionByZeroInteger f).obj.obj ((etaleRestriction f).op.obj W)),
    LinearMap.id_apply (R := integerModule) (M := integerModule),
    ModuleCat.hom_ofHom (R := integerModule),
    LinearMap.toSpanSingleton_apply_one integerModule
      ((freeExtensionByZeroInteger f).obj.obj ((etaleRestriction f).op.obj W))] <;> rfl


set_option backward.isDefEq.respectTransparency false in
/-- Permuting an off-diagonal tuple multiplies its wedge by the sign of the permutation. -/
theorem offDiagonalExteriorPresheaf_perm {U X : AlgebraicSpace S}
    (f : U ⟶ X) [Separated f] (n : ℕ) (σ : Equiv.Perm (Fin n))
    (V : (smallEtaleSite X)ᵒᵖ)
    (φ ψ : SliceHom (offDiagonalToBase f n) (unop V))
    (hψ : ψ.hom = φ.hom ≫ (offDiagonalPerm f n σ).hom) :
    (offDiagonalExteriorPresheaf f n).app V (ModuleCat.freeMk ψ) =
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
        (offDiagonalExteriorPresheaf f n).app V (ModuleCat.freeMk φ) := by
  have hπ (i : Fin n) :
      offDiagonalSliceπ f ψ i = offDiagonalSliceπ f φ (σ.symm i) := by
    have hh : (offDiagonalSliceπ f ψ i).hom =
        (offDiagonalSliceπ f φ (σ.symm i)).hom := by
      change ψ.hom ≫ offDiagonalι f n ≫ selfFibrePowerπ f n i = _
      erw [hψ, Category.assoc]
      change φ.hom ≫ (offDiagonalLift f n
        (offDiagonalι f n ≫ (selfFibrePowerPerm f n σ).hom) _) ≫
          offDiagonalι f n ≫ selfFibrePowerπ f n i = _
      erw [← Category.assoc _ (offDiagonalι f n), offDiagonalLift_comp,
        Category.assoc, selfFibrePowerPerm_π]
      rfl
    revert hh
    generalize offDiagonalSliceπ f ψ i = a
    generalize offDiagonalSliceπ f φ (σ.symm i) = b
    cases a with
    | mk a ha =>
      cases b with
      | mk b hb =>
        intro hh
        cases hh
        rfl
  erw [offDiagonalExteriorPresheaf_app, ModuleCat.freeDesc_apply,
    ModuleCat.freeDesc_apply]
  change ModuleCat.exteriorPower.mk (fun i ↦ ModuleCat.freeMk (offDiagonalSliceπ f ψ i)) =
    ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
      ModuleCat.exteriorPower.mk (fun i ↦ ModuleCat.freeMk (offDiagonalSliceπ f φ i))
  simp only [hπ]
  simpa only [Function.comp_def, Units.smul_def, Equiv.Perm.sign_symm] using
    (ModuleCat.exteriorPower.mk (R := integerModule)).map_perm
      (fun i ↦ ModuleCat.freeMk (offDiagonalSliceπ f φ i)) σ.symm


set_option backward.isDefEq.respectTransparency false in
private theorem offDiagonalComparison_presheaf_unit (X : AlgebraicSpace S)
    (P Q : (smallEtaleSite X)ᵒᵖ ⥤ IntegerModuleCat)
    (E : P ⟶ Q)
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})
    (a : Q ⋙ forget₂ IntegerModuleCat AddCommGrpCat.{u + 1} ⟶ F.obj) :
    Functor.whiskerRight (toSheafify (smallEtaleTopology X) P)
        (forget₂ IntegerModuleCat AddCommGrpCat.{u + 1}) ≫
      ((sheafCompose (smallEtaleTopology X)
          (forget₂ IntegerModuleCat AddCommGrpCat.{u + 1})).map
          ((presheafToSheaf (smallEtaleTopology X) IntegerModuleCat).map E) ≫
        (sheafComposeNatIso (smallEtaleTopology X)
          (forget₂ IntegerModuleCat AddCommGrpCat.{u + 1})
          (sheafificationAdjunction (smallEtaleTopology X) IntegerModuleCat)
          (sheafificationAdjunction (smallEtaleTopology X) AddCommGrpCat.{u + 1})).inv.app Q ≫
        (presheafToSheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}).map a ≫
        (sheafificationAdjunction (smallEtaleTopology X) AddCommGrpCat.{u + 1}).counit.app F).hom =
    Functor.whiskerRight E (forget₂ IntegerModuleCat AddCommGrpCat.{u + 1}) ≫ a := by
  let J := smallEtaleTopology X
  let B := forget₂ IntegerModuleCat AddCommGrpCat.{u + 1}
  let adj := sheafificationAdjunction J AddCommGrpCat.{u + 1}
  change Functor.whiskerRight (toSheafify J P) B ≫
    Functor.whiskerRight (sheafifyMap J E) B ≫
      (sheafifyComposeIso J B Q).inv ≫
        sheafifyMap J a ≫ (adj.counit.app F).hom = _
  erw [← Category.assoc (Functor.whiskerRight (toSheafify J P) B)]
  erw [← Functor.whiskerRight_comp, ← toSheafify_naturality,
    Functor.whiskerRight_comp]
  simp only [Category.assoc]
  erw [← Category.assoc (Functor.whiskerRight (toSheafify J Q) B)]
  erw [sheafComposeIso_inv_fac]
  have h := (adj.homEquiv (Q ⋙ B) F).apply_symm_apply a
  change toSheafify J (Q ⋙ B) ≫ sheafifyMap J a ≫ (adj.counit.app F).hom = a at h
  simpa only [Category.assoc] using congrArg (fun k => Functor.whiskerRight E B ≫ k) h

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The adjunct of the off-diagonal comparison evaluates on `1` as the specified wedge of projections. -/
theorem offDiagonalToKoszul_adjunction_one {U X : AlgebraicSpace S}
    (f : U ⟶ X) [Etale f] [Surjective f] [Separated f] (p : ℕ)
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})
    (φ : (koszulComplex f).X p ⟶ F)
    (W : (smallEtaleSite (offDiagonal f (p + 1)))ᵒᵖ) :
    (toSheafify (smallEtaleTopology (offDiagonal f (p + 1)))
        ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
      ((offDiagonalGlobalSectionsIso f (p + 1) F).hom
        (offDiagonalToKoszul f p ≫ φ)).hom).app W (1 : ULift.{u + 1} ℤ) =
    φ.hom.app ((etaleRestriction (offDiagonalToBase f (p + 1))).op.obj W)
      ((freeExteriorToKoszulPresheaf f p).app
        ((etaleRestriction (offDiagonalToBase f (p + 1))).op.obj W)
        ((offDiagonalExteriorPresheaf f (p + 1)).app
          ((etaleRestriction (offDiagonalToBase f (p + 1))).op.obj W)
          (ModuleCat.freeMk (siteToSliceHom (unop W))))) := by
  let g := offDiagonalToBase f (p + 1)
  let P := integerExtensionPresheaf g
  let Q := integerExtensionPresheaf f ⋙ ModuleCat.exteriorPower.functor integerModule (p + 1)
  let B := forget₂ IntegerModuleCat AddCommGrpCat.{u + 1}
  let adj := sheafificationAdjunction (smallEtaleTopology X) AddCommGrpCat.{u + 1}
  let t : (sheafCompose (smallEtaleTopology X) B).obj
      (freeExtensionByZeroInteger g) ⟶ (koszulComplex f).X p :=
    (sheafCompose (smallEtaleTopology X) B).map
        (offDiagonalExteriorSheaf f (p + 1)) ≫
      (sheafComposeNatIso (smallEtaleTopology X) B
        (sheafificationAdjunction (smallEtaleTopology X) IntegerModuleCat) adj).inv.app Q ≫
      (presheafToSheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}).map
        (freeExteriorToKoszulPresheaf f p) ≫ adj.counit.app ((koszulComplex f).X p)
  have h := offDiagonalComparison_freeAdjunction_generator g F (t ≫ φ) W
  change (toSheafify (smallEtaleTopology (offDiagonal f (p + 1))) _ ≫
      ((offDiagonalGlobalSectionsIso f (p + 1) F).hom
        (offDiagonalToKoszul f p ≫ φ)).hom).app W (1 : ULift.{u + 1} ℤ) = _ at h
  erw [h]
  change φ.hom.app _ (t.hom.app _ ((toSheafify (smallEtaleTopology X) P).app _
    (ModuleCat.freeMk (siteToSliceHom (unop W))))) = _
  have ht := offDiagonalComparison_presheaf_unit X P Q (offDiagonalExteriorPresheaf f (p + 1))
    ((koszulComplex f).X p) (freeExteriorToKoszulPresheaf f p)
  exact congrArg (φ.hom.app _)
    (ConcreteCategory.congr_hom (NatTrans.congr_app ht _)
      (ModuleCat.freeMk (siteToSliceHom (unop W))))


set_option backward.isDefEq.respectTransparency false in
private theorem offDiagonalComparison_constantIntegerPullback_unit {U X : AlgebraicSpace S}
    (f : U ⟶ X) [Etale f] :
    toSheafify (smallEtaleTopology U)
        ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
      (constantIntegerPullbackHom f).hom =
    Functor.whiskerLeft (etaleRestriction f).op
      (toSheafify (smallEtaleTopology X)
        ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))) := by
  let M := AddCommGrpCat.of (ULift.{u + 1} ℤ)
  let adj := sheafificationAdjunction (smallEtaleTopology U) AddCommGrpCat.{u + 1}
  have h := (adj.homEquiv ((Functor.const _).obj M)
    ((etaleRestrictionSheaf f AddCommGrpCat.{u + 1}).obj
      (constantIntegerSheaf.{u + 1, u, u + 1} (smallEtaleTopology X)))).apply_symm_apply
    ((Functor.constCompWhiskeringLeftIso ((smallEtaleSite U)ᵒᵖ)
        (C := AddCommGrpCat.{u + 1}) (etaleRestriction f).op).inv.app M ≫
      Functor.whiskerLeft (etaleRestriction f).op
        (toSheafify (smallEtaleTopology X) ((Functor.const _).obj M)))
  change toSheafify (smallEtaleTopology U) _ ≫ (constantIntegerPullbackHom f).hom = _ at h
  calc
    _ = _ := h
    _ = _ := by
      apply NatTrans.ext
      funext V
      change 𝟙 M ≫ _ = _
      exact Category.id_comp _

section Generic
universe v w z
variable {C : Type v} [Category C] {D : Type w} [Category D] {E : Type z} [Category E]

private theorem offDiagonalComparison_eqToHom_whiskerLeft_app (A B : C ⥤ D) (h : A = B)
    (P : Dᵒᵖ ⥤ E) (W : Cᵒᵖ) :
    (eqToHom (congrArg (fun R => R.op ⋙ P) h)).app W =
      P.map (eqToHom (congrArg (fun R => R.obj (unop W)) h).symm).op := by
  subst B
  change 𝟙 _ = P.map (𝟙 _)
  exact (P.map_id _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem offDiagonalComparison_pushforward_eqToIso_hom (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) {A B : C ⥤ D}
    [A.IsContinuous J K] [B.IsContinuous J K] (p : A = B)
    (F : Sheaf K E) (h : A.op ⋙ F.obj = B.op ⋙ F.obj) :
    ((Functor.sheafPushforwardContinuousIso (eqToIso p) E J K).hom.app F).hom =
      eqToHom h := by
  subst B
  ext V
  simp [Functor.sheafPushforwardContinuousIso, Functor.sheafPushforwardContinuousNatTrans]
end Generic

set_option backward.isDefEq.respectTransparency false in
private theorem offDiagonalComparison_restriction_comp_eq {U X : AlgebraicSpace S}
    (f : U ⟶ X) [Etale f] [Separated f] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    etaleRestriction (offDiagonalPerm f n σ).hom ⋙
      etaleRestriction (offDiagonalToBase f n) =
      etaleRestriction (offDiagonalToBase f n) := by
  have hc : ∀ (a b : offDiagonal f n ⟶ X) (ha : Etale a) (hb : Etale b),
      a = b → @etaleRestriction S _ _ a ha = @etaleRestriction S _ _ b hb := by
    intro a b ha hb hab
    cases hab
    rfl
  exact (etaleRestriction_comp (offDiagonalPerm f n σ).hom
    (offDiagonalToBase f n)).symm.trans
    (hc _ _ inferInstance inferInstance (offDiagonalPerm_comp_toBase f n σ))

set_option backward.isDefEq.respectTransparency false in
private theorem offDiagonalComparison_restrictionPastingIso_app {U X : AlgebraicSpace S}
    (f : U ⟶ X) [Etale f] [Separated f] (n : ℕ) (σ : Equiv.Perm (Fin n))
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})
    (W : (smallEtaleSite (offDiagonal f n))ᵒᵖ) :
    ((offDiagonalRestrictionPastingIso f n σ).hom.app F).hom.app W =
      F.obj.map (eqToHom
        (congrArg (fun R => R.obj (unop W))
          (offDiagonalComparison_restriction_comp_eq f n σ)).symm).op := by
  let h := offDiagonalComparison_restriction_comp_eq f n σ
  have hp : ((offDiagonalRestrictionPastingIso f n σ).hom.app F).hom =
      eqToHom (congrArg (fun R => R.op ⋙ F.obj) h) := by
    letI := Functor.isContinuous_comp (etaleRestriction (offDiagonalPerm f n σ).hom)
      (etaleRestriction (offDiagonalToBase f n)) (smallEtaleTopology (offDiagonal f n))
      (smallEtaleTopology (offDiagonal f n)) (smallEtaleTopology X)
    unfold offDiagonalRestrictionPastingIso
    dsimp only [Functor.sheafPushforwardContinuousComp', Functor.sheafPushforwardContinuousComp]
    erw [Iso.refl_trans]
    apply offDiagonalComparison_pushforward_eqToIso_hom
  erw [hp]
  exact offDiagonalComparison_eqToHom_whiskerLeft_app _ _ h F.obj W

set_option backward.isDefEq.respectTransparency false in
private theorem offDiagonalComparison_pullback_unit_one {U X : AlgebraicSpace S}
    (f : U ⟶ X) [Etale f] [Separated f] (n : ℕ) (σ : Equiv.Perm (Fin n))
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})
    (s : (globalSections (offDiagonal f n)).obj
      ((etaleRestrictionSheaf (offDiagonalToBase f n) AddCommGrpCat.{u + 1}).obj F))
    (W : (smallEtaleSite (offDiagonal f n))ᵒᵖ) :
    (toSheafify (smallEtaleTopology (offDiagonal f n))
        ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
      (constantIntegerPullbackHom (offDiagonalPerm f n σ).hom ≫
        (etaleRestrictionSheaf (offDiagonalPerm f n σ).hom AddCommGrpCat.{u + 1}).map s ≫
        (offDiagonalRestrictionPastingIso f n σ).hom.app F).hom).app W (1 : ULift.{u + 1} ℤ) =
    F.obj.map (eqToHom
      (congrArg (fun R => R.obj (unop W))
        (offDiagonalComparison_restriction_comp_eq f n σ)).symm).op
      ((toSheafify (smallEtaleTopology (offDiagonal f n))
          ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫ s.hom).app
        ((etaleRestriction (offDiagonalPerm f n σ).hom).op.obj W) (1 : ULift.{u + 1} ℤ)) := by
  change (toSheafify (smallEtaleTopology (offDiagonal f n)) _ ≫
      (constantIntegerPullbackHom (offDiagonalPerm f n σ).hom).hom ≫
      Functor.whiskerLeft (etaleRestriction (offDiagonalPerm f n σ).hom).op s.hom ≫
      ((offDiagonalRestrictionPastingIso f n σ).hom.app F).hom).app W (1 : ULift.{u + 1} ℤ) = _
  erw [← Category.assoc, offDiagonalComparison_constantIntegerPullback_unit]
  change ((offDiagonalRestrictionPastingIso f n σ).hom.app F).hom.app W _ = _
  erw [offDiagonalComparison_restrictionPastingIso_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem offDiagonalComparison_antiInvariants_of_generators {U X : AlgebraicSpace S}
    (f : U ⟶ X) [Etale f] [Separated f] (n : ℕ)
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})
    (a : integerExtensionPresheaf (offDiagonalToBase f n) ⋙
      forget₂ IntegerModuleCat AddCommGrpCat.{u + 1} ⟶ F.obj)
    (s : (globalSections (offDiagonal f n)).obj
      ((etaleRestrictionSheaf (offDiagonalToBase f n) AddCommGrpCat.{u + 1}).obj F))
    (hs : ∀ W : (smallEtaleSite (offDiagonal f n))ᵒᵖ,
      (toSheafify (smallEtaleTopology (offDiagonal f n))
        ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫ s.hom).app W (1 : ULift.{u + 1} ℤ) =
      a.app ((etaleRestriction (offDiagonalToBase f n)).op.obj W)
        (ModuleCat.freeMk (siteToSliceHom (unop W))))
    (ha : ∀ (σ : Equiv.Perm (Fin n)) (V : (smallEtaleSite X)ᵒᵖ)
      (α β : SliceHom (offDiagonalToBase f n) (unop V)),
      β.hom = α.hom ≫ (offDiagonalPerm f n σ).hom →
      a.app V (ModuleCat.freeMk β) =
        ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • a.app V (ModuleCat.freeMk α)) :
    s ∈ IntegerCharacter.invariantsAddSubgroup (offDiagonalSectionsAction f n F)
      (IntegerCharacter.permutationSign n) := by
  intro σ
  apply Sheaf.hom_ext
  apply sheafify_hom_ext (smallEtaleTopology (offDiagonal f n))
    _ _ ((etaleRestrictionSheaf (offDiagonalToBase f n) AddCommGrpCat.{u + 1}).obj F).property
  apply NatTrans.ext
  funext W
  apply AddCommGrpCat.ext
  intro z
  have h1 :
      ((toSheafify (smallEtaleTopology (offDiagonal f n)) _ ≫
        ((offDiagonalSectionsAction f n F σ).hom s).hom).app W) (1 : ULift.{u + 1} ℤ) =
      ((toSheafify (smallEtaleTopology (offDiagonal f n)) _ ≫
        (((IntegerCharacter.permutationSign n σ : ℤˣ) : ℤ) • s).hom).app W) (1 : ULift.{u + 1} ℤ) := by
    change (toSheafify (smallEtaleTopology (offDiagonal f n)) _ ≫
        (constantIntegerPullbackHom (offDiagonalPerm f n σ.down⁻¹).hom ≫
          (etaleRestrictionSheaf (offDiagonalPerm f n σ.down⁻¹).hom AddCommGrpCat.{u + 1}).map s ≫
          (offDiagonalRestrictionPastingIso f n σ.down⁻¹).hom.app F).hom).app W (1 : ULift.{u + 1} ℤ) =
      ((IntegerCharacter.permutationSign n σ : ℤˣ) : ℤ) •
        ((toSheafify (smallEtaleTopology (offDiagonal f n)) _ ≫ s.hom).app W (1 : ULift.{u + 1} ℤ))
    erw [offDiagonalComparison_pullback_unit_one, hs, hs]
    let V := (etaleRestriction (offDiagonalToBase f n)).op.obj W
    let W' := (etaleRestriction (offDiagonalPerm f n σ.down⁻¹).hom).op.obj W
    let V' := (etaleRestriction (offDiagonalToBase f n)).op.obj W'
    let e : unop V' = unop V := congrArg (fun R => R.obj (unop W))
      (offDiagonalComparison_restriction_comp_eq f n σ.down⁻¹)
    let q : V' ⟶ V := (eqToHom e.symm).op
    let α := siteToSliceHom (f := offDiagonalToBase f n) (unop W')
    let β := α.restrict q.unop
    have hn : F.obj.map q (a.app V' (ModuleCat.freeMk α)) =
        a.app V (ModuleCat.freeMk β) := by
      have h := ConcreteCategory.congr_hom (a.naturality q) (ModuleCat.freeMk α)
      change a.app V ((ModuleCat.free integerModule).map
        ((sliceHomPresheaf (offDiagonalToBase f n)).map q) (ModuleCat.freeMk α)) = _ at h
      erw [ModuleCat.free_map_apply] at h
      exact h.symm
    change F.obj.map q (a.app V' (ModuleCat.freeMk α)) = _
    erw [hn]
    have hβ : β.hom = (siteToSliceHom (f := offDiagonalToBase f n) (unop W)).hom ≫
        (offDiagonalPerm f n σ.down⁻¹).hom := by
      change ofOverMap (eqToHom e.symm).left ≫ _ = _
      simp only [MorphismProperty.Comma.eqToHom_left]
      change (ofOverFunctor S).map (𝟙 (unop W).left) ≫ _ = _
      erw [CategoryTheory.Functor.map_id, Category.id_comp]
    simpa only [IntegerCharacter.permutationSign_apply, map_inv, Int.units_inv_eq_self] using
      ha σ.down⁻¹ V (siteToSliceHom (unop W)) β hβ
  have hz : z = z.down • (1 : ULift.{u + 1} ℤ) := by
    apply ULift.ext
    change z.down = z.down • (1 : ℤ)
    simp
  erw [hz, map_zsmul, map_zsmul, h1]

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A morphism out of `K^p` gives an off-diagonal section transforming by the sign character. -/
theorem homKoszul_antiInvariants_mem {U X : AlgebraicSpace S}
    (f : U ⟶ X) [Etale f] [Surjective f] [Separated f] (p : ℕ)
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})
    (φ : (koszulComplex f).X p ⟶ F) :
    (offDiagonalGlobalSectionsIso f (p + 1) F).hom (offDiagonalToKoszul f p ≫ φ) ∈
      IntegerCharacter.invariantsAddSubgroup (offDiagonalSectionsAction f (p + 1) F)
        (IntegerCharacter.permutationSign (p + 1)) := by
  let a := Functor.whiskerRight (offDiagonalExteriorPresheaf f (p + 1))
      (forget₂ IntegerModuleCat AddCommGrpCat.{u + 1}) ≫
    freeExteriorToKoszulPresheaf f p ≫ φ.hom
  apply offDiagonalComparison_antiInvariants_of_generators f (p + 1) F a _
  · exact offDiagonalToKoszul_adjunction_one f p F φ
  · intro σ V α β hβ
    change φ.hom.app V ((freeExteriorToKoszulPresheaf f p).app V
        ((offDiagonalExteriorPresheaf f (p + 1)).app V (ModuleCat.freeMk β))) = _
    erw [offDiagonalExteriorPresheaf_perm f (p + 1) σ V α β hβ, map_zsmul, map_zsmul]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The comparison `Hom(K^p, F)` to sign-semi-invariant off-diagonal sections given by precomposition
with `offDiagonalToKoszul` and the extension-by-zero adjunction. -/
noncomputable def homKoszul_antiInvariantsHom {U X : AlgebraicSpace S}
    (f : U ⟶ X) [Etale f] [Surjective f] [Separated f] (p : ℕ)
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) :
    (preadditiveYoneda.obj F).obj (op ((koszulComplex f).X p)) ⟶
      IntegerCharacter.invariants (offDiagonalSectionsAction f (p + 1) F) (IntegerCharacter.permutationSign (p + 1)) :=
  AddCommGrpCat.ofHom
    { toFun := fun φ ↦
        ⟨(offDiagonalGlobalSectionsIso f (p + 1) F).hom
          ((preadditiveYoneda.obj F).map (offDiagonalToKoszul f p).op φ),
          homKoszul_antiInvariants_mem f p F φ⟩
      map_zero' := by
        apply Subtype.ext
        exact ((offDiagonalGlobalSectionsIso f (p + 1) F).hom.hom.comp
          ((preadditiveYoneda.obj F).map (offDiagonalToKoszul f p).op).hom).map_zero
      map_add' := by
        intro φ ψ
        apply Subtype.ext
        exact ((offDiagonalGlobalSectionsIso f (p + 1) F).hom.hom.comp
          ((preadditiveYoneda.obj F).map (offDiagonalToKoszul f p).op).hom).map_add φ ψ }

set_option backward.isDefEq.respectTransparency false in
/-- The inverse comparison, descending an anti-invariant section along the epimorphism
`offDiagonalToKoszul`. -/
noncomputable def homKoszul_antiInvariantsInv {U X : AlgebraicSpace S}
    (f : U ⟶ X) [Etale f] [Surjective f] [Separated f] (p : ℕ)
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) :
    IntegerCharacter.invariants (offDiagonalSectionsAction f (p + 1) F) (IntegerCharacter.permutationSign (p + 1)) ⟶
      (preadditiveYoneda.obj F).obj (op ((koszulComplex f).X p)) :=
  AddCommGrpCat.ofHom
    { toFun := fun a ↦
        CategoryTheory.Abelian.epiDesc (offDiagonalToKoszul f p)
          ((offDiagonalGlobalSectionsIso f (p + 1) F).inv
            (IntegerCharacter.inclusion (offDiagonalSectionsAction f (p + 1) F)
              (IntegerCharacter.permutationSign (p + 1)) a))
          sorry
      map_zero' := by
        apply (cancel_epi (offDiagonalToKoszul f p)).1
        simp only [Abelian.comp_epiDesc, comp_zero, map_zero]
      map_add' := by
        intro a b
        apply (cancel_epi (offDiagonalToKoszul f p)).1
        erw [Preadditive.comp_add]
        simp only [Abelian.comp_epiDesc, map_add] }

/-- For a surjective étale separated morphism, Hom from the exterior power of
extension by zero is the group of sign-semi-invariant off-diagonal sections. -/
noncomputable def homKoszul_antiInvariants {U X : AlgebraicSpace S} (f : U ⟶ X)
    [Etale f] [Surjective f] [Separated f] (p : ℕ)
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) :
    (preadditiveYoneda.obj F).obj (op ((koszulComplex f).X p)) ≅
      IntegerCharacter.invariants (offDiagonalSectionsAction f (p + 1) F) (IntegerCharacter.permutationSign (p + 1)) where
  hom := homKoszul_antiInvariantsHom f p F
  inv := homKoszul_antiInvariantsInv f p F
  hom_inv_id := by
    apply AddCommGrpCat.ext
    intro φ
    apply (cancel_epi (offDiagonalToKoszul f p)).1
    change offDiagonalToKoszul f p ≫ Abelian.epiDesc _ _ _ =
      offDiagonalToKoszul f p ≫ φ
    rw [Abelian.comp_epiDesc]
    exact ((abelianExtensionByZero_adjunction
      (offDiagonalToBase f (p + 1))).homEquiv _ _).symm_apply_apply _
  inv_hom_id := by
    apply AddCommGrpCat.ext
    intro a
    apply Subtype.ext
    change (offDiagonalGlobalSectionsIso f (p + 1) F).hom
      (offDiagonalToKoszul f p ≫ Abelian.epiDesc _ _ _) = a.val
    rw [Abelian.comp_epiDesc]
    exact ((abelianExtensionByZero_adjunction
      (offDiagonalToBase f (p + 1))).homEquiv _ _).apply_symm_apply _

/-- The forward map of `homKoszul_antiInvariants` is `homKoszul_antiInvariantsHom`. -/
theorem homKoszul_antiInvariants_hom {U X : AlgebraicSpace S} (f : U ⟶ X)
    [Etale f] [Surjective f] [Separated f] (p : ℕ)
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) :
    (homKoszul_antiInvariants f p F).hom = homKoszul_antiInvariantsHom f p F :=
  rfl

/-- Functoriality of the Hom identification in the abelian sheaf `F`. -/
theorem homKoszul_antiInvariants_natural {U X : AlgebraicSpace S} (f : U ⟶ X)
    [Etale f] [Surjective f] [Separated f] (p : ℕ)
    {F G : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}} (φ : F ⟶ G) :
    (preadditiveYoneda.map φ).app (op ((koszulComplex f).X p)) ≫
        (homKoszul_antiInvariants f p G).hom =
      (homKoszul_antiInvariants f p F).hom ≫ offDiagonalAntiInvariantsMap f (p + 1) φ :=
  by
    apply AddCommGrpCat.ext
    intro a
    apply Subtype.ext
    change (abelianExtensionByZero_adjunction (offDiagonalToBase f (p + 1))).homEquiv _ G
        (offDiagonalToKoszul f p ≫ (a ≫ φ)) =
      (abelianExtensionByZero_adjunction (offDiagonalToBase f (p + 1))).homEquiv _ F
        (offDiagonalToKoszul f p ≫ a) ≫
          (etaleRestrictionSheaf (offDiagonalToBase f (p + 1)) AddCommGrpCat.{u + 1}).map φ
    rw [← Category.assoc]
    exact (abelianExtensionByZero_adjunction
      (offDiagonalToBase f (p + 1))).homEquiv_naturality_right _ _

end AlgebraicGeometry.AlgebraicSpace
