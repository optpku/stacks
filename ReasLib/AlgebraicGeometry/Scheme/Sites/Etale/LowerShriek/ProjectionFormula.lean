module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Sites.Monoidal
public import Mathlib.CategoryTheory.Sites.Point.Monoidal
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.InverseImageStalk
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.LocallyQuasiFinite.Module

/-!
# Projection comparison for compact-support direct image of modules

The canonical morphism
`can : f_! F ⊗ G ⟶ f_!(F ⊗ f⁻¹ G)`
of étale sheaves of `Λ`-modules, constructed from the pure-tensor rule
`(Z, s) ⊗ t ↦ (Z, s ⊗ f⁻¹ t)` on compactly supported sections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
open CategoryTheory.GrothendieckTopology.Point
open AlgebraicGeometry AlgebraicGeometry.Scheme
open TopologicalSpace TensorProduct
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale
namespace FiniteSupport

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f]
variable (Λ : Type u) [CommRing Λ]
variable [X.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [Y.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback f).op.HasLeftKanExtension P]
variable [(X.smallEtaleTopology.W (A := ModuleCat.{u} Λ)).IsMonoidal]
variable [(Y.smallEtaleTopology.W (A := ModuleCat.{u} Λ)).IsMonoidal]

/-- The morphism of small-étale `X`-schemes from an open of `X_V` to `X_V`. -/
def ambientHom {V : Y.Etale} (U : (baseChangeScheme f V).Opens) :
    mk (U.ι ≫ baseChangeToSource f V) ⟶ (smallEtalePullback f).obj V :=
  MorphismProperty.Over.homMk U.ι sorry

/-- The underlying scheme morphism of `ambientHom` is the open immersion of the
ambient open. -/
theorem ambientHom_left {V : Y.Etale} (U : (baseChangeScheme f V).Opens) :
    (ambientHom f U).left = U.ι :=
  rfl

/-- The image of a section of `G` on `V` in `f⁻¹ G` on an open of `X_V`. -/
def inverseImageSection (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
    {V : Y.Etale} (U : (baseChangeScheme f V).Opens)
    (t : G.1.obj (op V)) :
    (((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
          Y.smallEtaleTopology X.smallEtaleTopology).obj G).1.obj
      (op (mk (U.ι ≫ baseChangeToSource f V))) :=
  ((((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
          Y.smallEtaleTopology X.smallEtaleTopology).obj G).1.map
      (ambientHom f U).op).hom
    (((((smallEtalePullback f).sheafAdjunctionContinuous (ModuleCat.{u} Λ)
            Y.smallEtaleTopology X.smallEtaleTopology).unit.app G).hom.app
        (op V)).hom t)

/-- Inverse-image sections are obtained from the unit of
`sheafAdjunctionContinuous` followed by restriction along `ambientHom`. -/
theorem inverseImageSection_eq (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
    {V : Y.Etale} (U : (baseChangeScheme f V).Opens)
    (t : G.1.obj (op V)) :
    inverseImageSection f Λ G U t =
      ((((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
              Y.smallEtaleTopology X.smallEtaleTopology).obj G).1.map
          (ambientHom f U).op).hom
        (((((smallEtalePullback f).sheafAdjunctionContinuous (ModuleCat.{u} Λ)
                Y.smallEtaleTopology X.smallEtaleTopology).unit.app G).hom.app
            (op V)).hom t) :=
  rfl

section InverseImageGerms

omit [LocallyQuasiFinite f]
  [X.smallEtaleTopology.HasSheafCompose
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
  [Y.smallEtaleTopology.HasSheafCompose
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
  [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
  [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
  [(X.smallEtaleTopology.W (A := ModuleCat.{u} Λ)).IsMonoidal]
  [(Y.smallEtaleTopology.W (A := ModuleCat.{u} Λ)).IsMonoidal]

omit [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)] in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the skyscraper adjunction unit at a pointed neighbourhood gives its germ. -/
lemma inverseImageSection_skyscraper_unit (p : X.smallEtaleTopology.Point)
    (G : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (V : X.Etale) (l : p.fiber.obj V) :
    (p.skyscraperSheafAdjunction.unit.app G).hom.app (op V) ≫ Pi.π _ l =
      p.toPresheafFiber V l G.1 := by
  exact (p.skyscraperPresheafHomEquiv_app_π
    (𝟙 (p.presheafFiber.obj G.1)) V l).trans (Category.comp_id _)

set_option backward.isDefEq.respectTransparency false in
/-- The pullback unit has the prescribed germ under the fixed inverse-image stalk comparison. -/
lemma inverseImageSection_unit_germ (xbar : GeometricPoint X)
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
    (V : Y.Etale)
    (l : (GeometricPoint.toSmallEtalePoint xbar).fiber.obj
      ((smallEtalePullback f).obj V)) :
    (((smallEtalePullback f).sheafAdjunctionContinuous (ModuleCat.{u} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology).unit.app G).hom.app (op V) ≫
      (GeometricPoint.toSmallEtalePoint xbar).toPresheafFiber
        ((smallEtalePullback f).obj V) l
        (((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
          Y.smallEtaleTopology X.smallEtaleTopology).obj G).1 ≫
      (smallEtaleInverseImage_stalkIsoWithCoefficients f xbar (ModuleCat.{u} Λ) G).hom =
    (GeometricPoint.toSmallEtalePoint (smallEtaleInverseImage_imagePoint f xbar)).toPresheafFiber
      V ((smallEtalePullback_fiberIso f xbar.K xbar.hom).hom.app V l) G.1 := by
  let p := GeometricPoint.toSmallEtalePoint xbar
  let q := p.comapOfMorphismOfSites (J := Y.smallEtaleTopology)
    (h_small := smallEtalePullback_fiber_initiallySmall f xbar.K xbar.hom)
    (smallEtalePullback f)
  let K := ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
    Y.smallEtaleTopology X.smallEtaleTopology).obj G
  let a := (smallEtalePullback f).sheafAdjunctionContinuous (ModuleCat.{u} Λ)
    Y.smallEtaleTopology X.smallEtaleTopology
  let e := p.sheafFiberComapIsoOfMorphismOfSites (J := Y.smallEtaleTopology)
    (h_small := smallEtalePullback_fiber_initiallySmall f xbar.K xbar.hom)
    (smallEtalePullback f) (ModuleCat.{u} Λ)
  have h := unit_conjugateEquiv_symm q.skyscraperSheafAdjunction
    (a.comp p.skyscraperSheafAdjunction) (𝟙 _) G
  change q.skyscraperSheafAdjunction.unit.app G ≫ 𝟙 _ =
    (a.comp p.skyscraperSheafAdjunction).unit.app G ≫
      (p.skyscraperSheafFunctor ⋙
        (smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} Λ)
          Y.smallEtaleTopology X.smallEtaleTopology).map (e.inv.app G) at h
  rw [Category.comp_id, Adjunction.comp_unit_app] at h
  have h' := congrArg (fun k => k.hom.app (op V) ≫ Pi.π _ l) h
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc] at h'
  change (q.skyscraperSheafAdjunction.unit.app G).hom.app (op V) ≫ Pi.π _ l =
    (a.unit.app G).hom.app (op V) ≫
      (p.skyscraperSheafAdjunction.unit.app K).hom.app
        (op ((smallEtalePullback f).obj V)) ≫
      (p.skyscraperPresheafFunctor.map (e.inv.app G)).app
        (op ((smallEtalePullback f).obj V)) ≫ Pi.π _ l at h'
  have hπ : (p.skyscraperPresheafFunctor.map (e.inv.app G)).app
      (op ((smallEtalePullback f).obj V)) ≫ Pi.π _ l =
      Pi.π _ l ≫ e.inv.app G := by
    exact Pi.map_π (fun _ : p.fiber.obj ((smallEtalePullback f).obj V) ↦ e.inv.app G) l
  erw [hπ] at h'
  erw [inverseImageSection_skyscraper_unit Λ q G V l] at h'
  have hp := congrArg
    (fun k => (a.unit.app G).hom.app (op V) ≫ k ≫ e.inv.app G)
    (inverseImageSection_skyscraper_unit Λ p K ((smallEtalePullback f).obj V) l)
  simp only [Category.assoc] at hp
  have hg := h'.trans hp
  let C := smallEtaleInverseImage_comapStalkIsoWithCoefficients
    f xbar (ModuleCat.{u} Λ) G
  have hc : q.toPresheafFiber V l G.1 ≫ C.hom =
      (GeometricPoint.toSmallEtalePoint (smallEtaleInverseImage_imagePoint f xbar)).toPresheafFiber
        V ((smallEtalePullback_fiberIso f xbar.K xbar.hom).hom.app V l) G.1 := by
    change q.toPresheafFiber V l G.1 ≫ q.presheafFiberDesc _ _ = _
    simp only [GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc] <;> rfl
  have hh := congrArg (fun k => k ≫ C.hom) hg
  simp only [Category.assoc] at hh
  exact hh.symm.trans hc

set_option backward.isDefEq.respectTransparency false in
/-- Identify the image of a same-field fibre point with the base point, leaving each underlying lift unchanged. -/
def inverseImageSection_imageFiberIso (ybar : GeometricPoint Y) (x : GeometricPoint.Fiber f ybar) :
    (GeometricPoint.toSmallEtalePoint (smallEtaleInverseImage_imagePoint f x.point)).fiber ≅
      (GeometricPoint.toSmallEtalePoint ybar).fiber :=
  NatIso.ofComponents (fun V =>
    { hom := TypeCat.ofHom (fun l => Over.homMk l.left ((Over.w l).trans x.fac))
      inv := TypeCat.ofHom (fun l => Over.homMk l.left ((Over.w l).trans x.fac.symm))
      hom_inv_id := by ext l; rfl
      inv_hom_id := by ext l; rfl })
    (by
      intro V W g
      apply ConcreteCategory.hom_ext
      intro l
      apply Over.OverMorphism.ext
      rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The explicit point maps in both directions induce the same-field stalk identification. -/
def inverseImageSection_imageStalkIso (ybar : GeometricPoint Y) (x : GeometricPoint.Fiber f ybar)
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (GeometricPoint.toSmallEtalePoint (smallEtaleInverseImage_imagePoint f x.point)).sheafFiber.obj G ≅
      (GeometricPoint.toSmallEtalePoint ybar).sheafFiber.obj G := by
  let a : GeometricPoint.toSmallEtalePoint ybar ⟶
      GeometricPoint.toSmallEtalePoint (smallEtaleInverseImage_imagePoint f x.point) :=
    ⟨(inverseImageSection_imageFiberIso f ybar x).hom⟩
  let b : GeometricPoint.toSmallEtalePoint (smallEtaleInverseImage_imagePoint f x.point) ⟶
      GeometricPoint.toSmallEtalePoint ybar := ⟨(inverseImageSection_imageFiberIso f ybar x).inv⟩
  have hab : b ≫ a = 𝟙 _ := by
    apply GrothendieckTopology.Point.Hom.ext
    exact (inverseImageSection_imageFiberIso f ybar x).hom_inv_id
  have hba : a ≫ b = 𝟙 _ := by
    apply GrothendieckTopology.Point.Hom.ext
    exact (inverseImageSection_imageFiberIso f ybar x).inv_hom_id
  exact
    { hom := a.sheafFiber.app G
      inv := b.sheafFiber.app G
      hom_inv_id := by
        have h := congrArg (fun t => t.app G) ((Hom.sheafFiber_comp b a).symm.trans
          (by rw [hab, Hom.sheafFiber_id]))
        exact h
      inv_hom_id := by
        have h := congrArg (fun t => t.app G) ((Hom.sheafFiber_comp a b).symm.trans
          (by rw [hba, Hom.sheafFiber_id]))
        exact h }

set_option backward.isDefEq.respectTransparency false in
/-- The fixed coefficient inverse-image stalk comparison followed by the identification supplied by `Fiber.fac`. -/
def inverseImageSection_stalkIso (ybar : GeometricPoint Y) (x : GeometricPoint.Fiber f ybar)
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (GeometricPoint.toSmallEtalePoint x.point).sheafFiber.obj
      (((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
        Y.smallEtaleTopology X.smallEtaleTopology).obj G) ≅
      (GeometricPoint.toSmallEtalePoint ybar).sheafFiber.obj G :=
  smallEtaleInverseImage_stalkIsoWithCoefficients f x.point (ModuleCat.{u} Λ) G ≪≫
    inverseImageSection_imageStalkIso f Λ ybar x G


set_option backward.isDefEq.respectTransparency false in
/-- Restricting a pullback-unit section to an ambient open gives the original base germ under the fixed stalk comparison. -/
lemma inverseImageSection_germ
    (ybar : GeometricPoint Y) (x : GeometricPoint.Fiber f ybar)
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
    {V : Y.Etale} (U : (baseChangeScheme f V).Opens)
    (l : (GeometricPoint.toSmallEtalePoint x.point).fiber.obj
      (AlgebraicGeometry.Scheme.Etale.mk
        (U.ι ≫ baseChangeToSource f V)))
    (v : (GeometricPoint.toSmallEtalePoint ybar).fiber.obj V)
    (hl : l.left ≫ U.ι ≫ baseChangeToBase f V = v.left)
    (t : G.1.obj (op V)) :
    (inverseImageSection_stalkIso f Λ ybar x G).hom
      ((GeometricPoint.toSmallEtalePoint x.point).toPresheafFiber _ l
        (((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
          Y.smallEtaleTopology X.smallEtaleTopology).obj G).1
        (FiniteSupport.inverseImageSection f Λ G U t)) =
      (GeometricPoint.toSmallEtalePoint ybar).toPresheafFiber V v G.1 t := by
  let p := GeometricPoint.toSmallEtalePoint x.point
  let K := ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
    Y.smallEtaleTopology X.smallEtaleTopology).obj G
  let l' := p.fiber.map (FiniteSupport.ambientHom f U) l
  have hr := p.toPresheafFiber_w_apply (FiniteSupport.ambientHom f U) l K.1
    ((((smallEtalePullback f).sheafAdjunctionContinuous (ModuleCat.{u} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology).unit.app G).hom.app (op V) t)
  change (inverseImageSection_stalkIso f Λ ybar x G).hom
    (p.toPresheafFiber _ l K.1
      (K.1.map (FiniteSupport.ambientHom f U).op
        ((((smallEtalePullback f).sheafAdjunctionContinuous (ModuleCat.{u} Λ)
          Y.smallEtaleTopology X.smallEtaleTopology).unit.app G).hom.app (op V) t))) = _
  rw [hr]
  have hu := ConcreteCategory.congr_hom (inverseImageSection_unit_germ f Λ x.point G V l') t
  simp only [ConcreteCategory.comp_apply] at hu
  change (inverseImageSection_imageStalkIso f Λ ybar x G).hom
    ((smallEtaleInverseImage_stalkIsoWithCoefficients f x.point (ModuleCat.{u} Λ) G).hom
      (p.toPresheafFiber _ l' K.1 _)) = _
  erw [hu]
  let z := (smallEtalePullback_fiberIso f x.point.K x.point.hom).hom.app V l'
  have hz : (inverseImageSection_imageFiberIso f ybar x).hom.app V z = v := by
    apply Over.OverMorphism.ext
    change (l.left ≫ U.ι) ≫ baseChangeToBase f V = v.left
    simpa only [Category.assoc] using hl
  change ((GeometricPoint.toSmallEtalePoint
    (smallEtaleInverseImage_imagePoint f x.point)).toPresheafFiber V z G.1 ≫
      (inverseImageSection_imageStalkIso f Λ ybar x G).hom) t = _
  change ((GeometricPoint.toSmallEtalePoint
    (smallEtaleInverseImage_imagePoint f x.point)).toPresheafFiber V z G.1 ≫
      (GeometricPoint.toSmallEtalePoint
        (smallEtaleInverseImage_imagePoint f x.point)).presheafFiberDesc _ _) t = _
  simp only [GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc]
  change (GeometricPoint.toSmallEtalePoint ybar).toPresheafFiber V
    ((inverseImageSection_imageFiberIso f ybar x).hom.app V z) G.1 t = _
  rw [hz]


end InverseImageGerms

section

omit [Y.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
  [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
  [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
  [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
    (smallEtalePullback f).op.HasLeftKanExtension P]
  [(Y.smallEtaleTopology.W (A := ModuleCat.{u} Λ)).IsMonoidal]

omit [X.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})] in
/-- Tensoring sections of module sheaves commutes with restriction. -/
theorem moduleTensorSectionHom_naturality
    (F K : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    {U W : X.Etale} (g : W ⟶ U) :
    (F.1.map g.op ⊗ₘ K.1.map g.op) ≫
        Sheaf.moduleTensorSectionHom Λ F K (op W) =
      Sheaf.moduleTensorSectionHom Λ F K (op U) ≫ (F ⊗ K).1.map g.op := by
  let L := presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)
  let ψ : F.1 ⊗ K.1 ⟶ (F ⊗ K).1 :=
    (sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{u} Λ)).unit.app
      (F.1 ⊗ K.1) ≫
    (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).map
      ((Functor.Monoidal.μIso L F.1 K.1).inv ≫
        ((sheafificationAdjunction X.smallEtaleTopology
            (ModuleCat.{u} Λ)).counit.app F ⊗ₘ
          (sheafificationAdjunction X.smallEtaleTopology
            (ModuleCat.{u} Λ)).counit.app K))
  exact ψ.naturality g.op

/-- The inverse representative of a tensor section restricts both factors on
the same constructed chart. This is an equality of actual sections. -/
theorem inverseSupportTerm_tensor_sec [LocallyOfFiniteType f]
    (F K : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (ybar : GeometricPoint Y) (x : GeometricPoint.Fiber f ybar)
    (U : X.Etale) (u : (GeometricPoint.toSmallEtalePoint x.point).fiber.obj U)
    (s : F.1.obj (op U)) (t : K.1.obj (op U)) :
    (inverseSupportTerm f ybar (etaleModuleForget Λ (F ⊗ K)) x U u
      ((Sheaf.moduleTensorSectionHom Λ F K (op U)).hom (s ⊗ₜ[Λ] t))).sec =
      (Sheaf.moduleTensorSectionHom Λ F K
        (op (mk ((inverseAmbientOpen f ybar x U u).ι ≫
          baseChangeToSource f (inverseBaseEtale f ybar x U u))))).hom
        ((F.1.map (inverseAmbientToU f ybar x U u).op).hom s ⊗ₜ[Λ]
          (K.1.map (inverseAmbientToU f ybar x U u).op).hom t) := by
  rw [inverseSupportTerm_sec]
  exact (ConcreteCategory.congr_hom
    (moduleTensorSectionHom_naturality Λ F K (inverseAmbientToU f ybar x U u))
    (s ⊗ₜ[Λ] t)).symm

end

set_option backward.isDefEq.respectTransparency false in
/-- The bilinear comparison `H_Z(F) ⊗ G(V) ⟶ H_Z(F ⊗ f⁻¹ G)` on pure tensors
`(s, t) ↦ s ⊗ f⁻¹ t`. -/
def moduleSectionsTensor
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) {V : Y.Etale}
    (A : Admissible f V) :
    moduleSections f Λ F A ⊗ G.1.obj (op V) ⟶
      moduleSections f Λ
        (F ⊗ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
            Y.smallEtaleTopology X.smallEtaleTopology).obj G) A :=
  ModuleCat.ofHom <| TensorProduct.lift <|
    LinearMap.mk₂ Λ
      (fun σ t ↦
        ⟨(CategoryTheory.Sheaf.moduleTensorSectionHom Λ F
              (((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
                  Y.smallEtaleTopology X.smallEtaleTopology).obj G)
              (op (mk (A.ambient.ι ≫ baseChangeToSource f V)))).hom
          (σ.1 ⊗ₜ inverseImageSection f Λ G A.ambient t), sorry⟩)
      (by
        intro s s' t
        apply Subtype.ext
        let K := ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
          Y.smallEtaleTopology X.smallEtaleTopology).obj G
        let L := Sheaf.moduleTensorSectionHom Λ F K
          (op (mk (A.ambient.ι ≫ baseChangeToSource f V)))
        let k := inverseImageSection f Λ G A.ambient t
        change L.hom ((s.1 + s'.1) ⊗ₜ[Λ] k) =
          L.hom (s.1 ⊗ₜ[Λ] k) + L.hom (s'.1 ⊗ₜ[Λ] k)
        rw [TensorProduct.add_tmul, map_add])
      (by
        intro r s t
        apply Subtype.ext
        let K := ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
          Y.smallEtaleTopology X.smallEtaleTopology).obj G
        let L := Sheaf.moduleTensorSectionHom Λ F K
          (op (mk (A.ambient.ι ≫ baseChangeToSource f V)))
        let k := inverseImageSection f Λ G A.ambient t
        change L.hom ((r • s.1) ⊗ₜ[Λ] k) = r • L.hom (s.1 ⊗ₜ[Λ] k)
        rw [← TensorProduct.smul_tmul', map_smul])
      (by
        intro s t t'
        apply Subtype.ext
        let K := ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
          Y.smallEtaleTopology X.smallEtaleTopology).obj G
        let L := Sheaf.moduleTensorSectionHom Λ F K
          (op (mk (A.ambient.ι ≫ baseChangeToSource f V)))
        let I := (K.1.map (ambientHom f A.ambient).op).hom.comp
          ((((smallEtalePullback f).sheafAdjunctionContinuous (ModuleCat.{u} Λ)
            Y.smallEtaleTopology X.smallEtaleTopology).unit.app G).hom.app (op V)).hom
        change L.hom (s.1 ⊗ₜ[Λ] I (t + t')) =
          L.hom (s.1 ⊗ₜ[Λ] I t) + L.hom (s.1 ⊗ₜ[Λ] I t')
        rw [map_add, TensorProduct.tmul_add, map_add])
      (by
        intro r s t
        apply Subtype.ext
        let K := ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
          Y.smallEtaleTopology X.smallEtaleTopology).obj G
        let L := Sheaf.moduleTensorSectionHom Λ F K
          (op (mk (A.ambient.ι ≫ baseChangeToSource f V)))
        let I := (K.1.map (ambientHom f A.ambient).op).hom.comp
          ((((smallEtalePullback f).sheafAdjunctionContinuous (ModuleCat.{u} Λ)
            Y.smallEtaleTopology X.smallEtaleTopology).unit.app G).hom.app (op V)).hom
        change L.hom (s.1 ⊗ₜ[Λ] I (r • t)) = r • L.hom (s.1 ⊗ₜ[Λ] I t)
        erw [map_smul, TensorProduct.tmul_smul, map_smul])

/-- The supported-section comparison has the prescribed pure-tensor value. -/
theorem moduleSectionsTensor_tmul
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) {V : Y.Etale}
    (A : Admissible f V) (s : moduleSections f Λ F A) (t : G.1.obj (op V)) :
    ((moduleSectionsTensor f Λ F G A).hom (s ⊗ₜ[Λ] t)).1 =
      (CategoryTheory.Sheaf.moduleTensorSectionHom Λ F
        (((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
          Y.smallEtaleTopology X.smallEtaleTopology).obj G)
        (op (mk (A.ambient.ι ≫ baseChangeToSource f V)))).hom
          (s.1 ⊗ₜ[Λ] inverseImageSection f Λ G A.ambient t) := by
  rfl

/-- The cocone on `Z ↦ H_Z(F)` whose component at an admissible support `Z`
sends a supported section `s` to the class of `(Z, s ⊗ f⁻¹ t)`. -/
def moduleTensorCocone
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) (V : Y.Etale)
    (t : G.1.obj (op V)) :
    Cocone (moduleDiagram f Λ F V) where
  pt := colimit (moduleDiagram f Λ
    (F ⊗ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
        Y.smallEtaleTopology X.smallEtaleTopology).obj G) V)
  ι :=
    { app := fun A ↦
        ModuleCat.ofHom
            ((moduleSectionsTensor f Λ F G A).hom ∘ₗ
              (TensorProduct.mk Λ (moduleSections f Λ F A)
                (G.1.obj (op V))).flip t) ≫
          colimit.ι (moduleDiagram f Λ
            (F ⊗ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
                Y.smallEtaleTopology X.smallEtaleTopology).obj G) V) A
      naturality := sorry }

set_option backward.isDefEq.respectTransparency false in
/-- The component at `V` of the presheaf-level projection comparison, induced by
the bilinear rule sending the class of `(Z, s) ⊗ t` to the class of
`(Z, s ⊗ f⁻¹ t)`. -/
def projectionPresheafApp
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) (V : Y.Etale) :
    colimit (moduleDiagram f Λ F V) ⊗ G.1.obj (op V) ⟶
      colimit (moduleDiagram f Λ
        (F ⊗ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
            Y.smallEtaleTopology X.smallEtaleTopology).obj G) V) :=
  let H := F ⊗ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
    Y.smallEtaleTopology X.smallEtaleTopology).obj G
  let D := moduleDiagram f Λ H V
  let k : G.1.obj (op V) → (colimit (moduleDiagram f Λ F V) ⟶ colimit D) :=
    fun t ↦ colimit.desc _ (moduleTensorCocone f Λ F G V t)
  have hk (t : G.1.obj (op V)) (A : Admissible f V)
      (σ : moduleSections f Λ F A) :
      (colimit.ι (moduleDiagram f Λ F V) A ≫ k t).hom σ =
        (colimit.ι D A).hom ((moduleSectionsTensor f Λ F G A).hom (σ ⊗ₜ[Λ] t)) := by
    exact ConcreteCategory.congr_hom
      (colimit.ι_desc (moduleTensorCocone f Λ F G V t) A) σ
  ModuleCat.ofHom <| TensorProduct.lift <|
    LinearMap.mk₂ Λ (fun σ t ↦ (k t).hom σ)
      (by
        intro s s' t
        exact map_add _ s s')
      (by
        intro r s t
        exact map_smul _ r s)
      (by
        intro s t t'
        have h : k (t + t') = k t + k t' := by
          apply colimit.hom_ext
          intro A
          rw [Preadditive.comp_add]
          apply ConcreteCategory.hom_ext
          intro σ
          change (colimit.ι (moduleDiagram f Λ F V) A ≫ k (t + t')).hom σ =
            (colimit.ι (moduleDiagram f Λ F V) A ≫ k t).hom σ +
              (colimit.ι (moduleDiagram f Λ F V) A ≫ k t').hom σ
          rw [hk, hk, hk, TensorProduct.tmul_add, map_add, map_add]
        exact ConcreteCategory.congr_hom h s)
      (by
        intro r s t
        have h : k (r • t) = r • k t := by
          apply colimit.hom_ext
          intro A
          rw [Linear.comp_smul]
          apply ConcreteCategory.hom_ext
          intro σ
          change (colimit.ι (moduleDiagram f Λ F V) A ≫ k (r • t)).hom σ =
            r • (colimit.ι (moduleDiagram f Λ F V) A ≫ k t).hom σ
          rw [hk, hk, TensorProduct.tmul_smul, map_smul, map_smul]
        exact ConcreteCategory.congr_hom h s)

/-- The colimit comparison retains the same support on pure tensors. -/
theorem projectionPresheafApp_ι_tmul
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) (V : Y.Etale)
    (A : Admissible f V) (s : moduleSections f Λ F A) (t : G.1.obj (op V)) :
    (projectionPresheafApp f Λ F G V).hom
      ((colimit.ι (moduleDiagram f Λ F V) A).hom s ⊗ₜ[Λ] t) =
    (colimit.ι (moduleDiagram f Λ
      (F ⊗ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
        Y.smallEtaleTopology X.smallEtaleTopology).obj G) V) A).hom
      ((moduleSectionsTensor f Λ F G A).hom (s ⊗ₜ[Λ] t)) := by
  change (colimit.desc (moduleDiagram f Λ F V)
    (moduleTensorCocone f Λ F G V t)).hom
      ((colimit.ι (moduleDiagram f Λ F V) A).hom s) = _
  have h := congrArg (fun k ↦ k.hom s)
    (colimit.ι_desc (moduleTensorCocone f Λ F G V t) A)
  exact h

end FiniteSupport

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f]
variable (Λ : Type u) [CommRing Λ]
variable [X.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [Y.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback f).op.HasLeftKanExtension P]
variable [(X.smallEtaleTopology.W (A := ModuleCat.{u} Λ)).IsMonoidal]
variable [(Y.smallEtaleTopology.W (A := ModuleCat.{u} Λ)).IsMonoidal]

/-- The presheaf-level comparison
`f_{p!} F ⊗_{p,Λ} G ⟶ f_{p!}(F ⊗ f⁻¹ G)`. -/
def lowerShriekProjectionPresheafHom
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (lowerShriekModulePresheaf f Λ).obj F ⊗ G.1 ⟶
      (lowerShriekModulePresheaf f Λ).obj
        (F ⊗ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
            Y.smallEtaleTopology X.smallEtaleTopology).obj G) where
  app V := FiniteSupport.projectionPresheafApp f Λ F G V.unop
  naturality := sorry

/-- The component of the presheaf-level projection comparison at `V` is
`projectionPresheafApp`. -/
theorem lowerShriekProjectionPresheafHom_app
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) (V : Y.Etale) :
    (lowerShriekProjectionPresheafHom f Λ F G).app (op V) =
      FiniteSupport.projectionPresheafApp f Λ F G V :=
  rfl

/-- The sheaf-level comparison morphism
`can : f_! F ⊗_Λ G ⟶ f_!(F ⊗_Λ f⁻¹ G)`. -/
def lowerShriekProjectionHom
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (lowerShriekModule f Λ).obj F ⊗ G ⟶
      (lowerShriekModule f Λ).obj
        (F ⊗ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
            Y.smallEtaleTopology X.smallEtaleTopology).obj G) :=
  ((lowerShriekModule f Λ).obj F ◁
      (asIso ((sheafificationAdjunction Y.smallEtaleTopology
              (ModuleCat.{u} Λ)).counit.app G)).inv) ≫
    Functor.LaxMonoidal.μ
        (presheafToSheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
        ((lowerShriekModulePresheaf f Λ).obj F) G.1 ≫
    (presheafToSheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)).map
      (lowerShriekProjectionPresheafHom f Λ F G)

/-- The sheaf-level comparison is obtained from the unit/counit of sheafification
and the presheaf-level pure-tensor rule. -/
theorem lowerShriekProjectionHom_def
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :
    lowerShriekProjectionHom f Λ F G =
      ((lowerShriekModule f Λ).obj F ◁
          (asIso ((sheafificationAdjunction Y.smallEtaleTopology
                  (ModuleCat.{u} Λ)).counit.app G)).inv) ≫
        Functor.LaxMonoidal.μ
          (presheafToSheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
          ((lowerShriekModulePresheaf f Λ).obj F) G.1 ≫
        (presheafToSheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)).map
          (lowerShriekProjectionPresheafHom f Λ F G) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The sheafification of the presheaf comparison is the actual comparison,
after the canonical counit identification of `G`. -/
theorem lowerShriekProjectionHom_sheafification
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :
    ((lowerShriekModule f Λ).obj F ◁
        (sheafificationAdjunction Y.smallEtaleTopology
          (ModuleCat.{u} Λ)).counit.app G) ≫
      lowerShriekProjectionHom f Λ F G =
    Functor.LaxMonoidal.μ
        (presheafToSheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
        ((lowerShriekModulePresheaf f Λ).obj F) G.1 ≫
      (presheafToSheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)).map
        (lowerShriekProjectionPresheafHom f Λ F G) := by
  simp [lowerShriekProjectionHom, ← Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The unit of sheafification transports the presheaf rule to the actual
sheaf comparison. This equality is before passing to geometric stalks. -/
theorem lowerShriekProjectionHom_sheafification_unit
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :
    let P := (lowerShriekModulePresheaf f Λ).obj F ⊗ G.1
    let L := presheafToSheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)
    let U := sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)
    let η := (sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{u} Λ)).unit
    η.app P ≫ U.map
      ((Functor.Monoidal.μIso L ((lowerShriekModulePresheaf f Λ).obj F) G.1).inv ≫
        ((lowerShriekModule f Λ).obj F ◁
          (sheafificationAdjunction Y.smallEtaleTopology
            (ModuleCat.{u} Λ)).counit.app G) ≫
        lowerShriekProjectionHom f Λ F G) =
      lowerShriekProjectionPresheafHom f Λ F G ≫
        η.app ((lowerShriekModulePresheaf f Λ).obj
          (F ⊗ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
            Y.smallEtaleTopology X.smallEtaleTopology).obj G)) := by
  dsimp only
  rw [lowerShriekProjectionHom_sheafification]
  simpa [Functor.Monoidal.μIso_inv] using
    ((sheafificationAdjunction Y.smallEtaleTopology
    (ModuleCat.{u} Λ)).unit.naturality
      (lowerShriekProjectionPresheafHom f Λ F G)).symm

set_option backward.isDefEq.respectTransparency false in
/-- On actual sheaf stalks the projection comparison is the sheafification of
the presheaf pure-tensor map, using the canonical stalk tensor product. -/
theorem lowerShriekProjectionHom_stalk_sheafification
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) (ybar : GeometricPoint Y) :
    let P := (lowerShriekModulePresheaf f Λ).obj F
    let H := F ⊗ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology).obj G
    let Q := (lowerShriekModulePresheaf f Λ).obj H
    let Φ := GeometricPoint.toSmallEtalePoint ybar
    let e := Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)
    (e.inv.app P ⊗ₘ 𝟙 (Φ.sheafFiber.obj G)) ≫
      Functor.LaxMonoidal.μ Φ.sheafFiber ((lowerShriekModule f Λ).obj F) G ≫
      Φ.sheafFiber.map (lowerShriekProjectionHom f Λ F G) =
    Functor.LaxMonoidal.μ Φ.presheafFiber P G.1 ≫
      Φ.presheafFiber.map (lowerShriekProjectionPresheafHom f Λ F G) ≫ e.inv.app Q := by
  let P := (lowerShriekModulePresheaf f Λ).obj F
  let L := presheafToSheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)
  let Φ := GeometricPoint.toSmallEtalePoint ybar
  let e := Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)
  let c := (sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{u} Λ)).counit
  have hG : e.inv.app G.1 ≫ Φ.sheafFiber.map (c.app G) = 𝟙 _ := by
    change Φ.presheafFiber.map (toSheafify Y.smallEtaleTopology G.1) ≫
      Φ.presheafFiber.map (c.app G).hom = 𝟙 _
    have ht : toSheafify Y.smallEtaleTopology G.1 ≫ (c.app G).hom = 𝟙 G.1 :=
      (sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{u} Λ)).right_triangle_components G
    rw [← Functor.map_comp, ht]
    exact Φ.presheafFiber.map_id G.1
  have hn : (𝟙 (Φ.sheafFiber.obj (L.obj P)) ⊗ₘ Φ.sheafFiber.map (c.app G)) ≫
      Functor.LaxMonoidal.μ Φ.sheafFiber (L.obj P) G =
    Functor.LaxMonoidal.μ Φ.sheafFiber (L.obj P) (L.obj G.1) ≫
      Φ.sheafFiber.map (L.obj P ◁ c.app G) := by
    have hn' := Functor.LaxMonoidal.μ_natural Φ.sheafFiber (𝟙 (L.obj P)) (c.app G)
    change (Φ.sheafFiber.map (𝟙 (L.obj P)) ⊗ₘ Φ.sheafFiber.map (c.app G)) ≫
        Functor.LaxMonoidal.μ Φ.sheafFiber (L.obj P) G =
      Functor.LaxMonoidal.μ Φ.sheafFiber (L.obj P) (L.obj G.1) ≫
        Φ.sheafFiber.map (𝟙 (L.obj P) ⊗ₘ c.app G) at hn'
    erw [Φ.sheafFiber.map_id] at hn'
    simpa only [id_tensorHom] using hn'
  have hcan : Φ.sheafFiber.map (L.obj P ◁ c.app G) ≫
      Φ.sheafFiber.map (lowerShriekProjectionHom f Λ F G) =
    Φ.sheafFiber.map (Functor.Monoidal.μIso L P G.1).hom ≫
      Φ.sheafFiber.map (L.map (lowerShriekProjectionPresheafHom f Λ F G)) := by
    have hh := congrArg (fun k ↦ Φ.sheafFiber.map k)
      (lowerShriekProjectionHom_sheafification f Λ F G)
    change Φ.sheafFiber.map
        ((L.obj P ◁ c.app G) ≫ lowerShriekProjectionHom f Λ F G) =
      Φ.sheafFiber.map ((Functor.Monoidal.μIso L P G.1).hom ≫
        L.map (lowerShriekProjectionPresheafHom f Λ F G)) at hh
    simp only [Functor.map_comp] at hh
    exact hh
  have he := NatTrans.IsMonoidal.tensor (τ := e.inv) P G.1
  change Functor.LaxMonoidal.μ Φ.presheafFiber P G.1 ≫ e.inv.app (P ⊗ G.1) =
    (e.inv.app P ⊗ₘ e.inv.app G.1) ≫
      Functor.LaxMonoidal.μ Φ.sheafFiber (L.obj P) (L.obj G.1) ≫
      Φ.sheafFiber.map (Functor.Monoidal.μIso L P G.1).hom at he
  dsimp only
  change (e.inv.app P ⊗ₘ 𝟙 (Φ.sheafFiber.obj G)) ≫
    Functor.LaxMonoidal.μ Φ.sheafFiber (L.obj P) G ≫
      Φ.sheafFiber.map (lowerShriekProjectionHom f Λ F G) = _
  calc
    _ = ((e.inv.app P ⊗ₘ e.inv.app G.1) ≫
          (𝟙 (Φ.sheafFiber.obj (L.obj P)) ⊗ₘ Φ.sheafFiber.map (c.app G))) ≫
        Functor.LaxMonoidal.μ Φ.sheafFiber (L.obj P) G ≫
          Φ.sheafFiber.map (lowerShriekProjectionHom f Λ F G) := by
      erw [tensorHom_comp_tensorHom, Category.comp_id, hG]
      rfl
    _ = ((e.inv.app P ⊗ₘ e.inv.app G.1) ≫
          Functor.LaxMonoidal.μ Φ.sheafFiber (L.obj P) (L.obj G.1) ≫
          Φ.sheafFiber.map (Functor.Monoidal.μIso L P G.1).hom) ≫
        Φ.sheafFiber.map (L.map (lowerShriekProjectionPresheafHom f Λ F G)) := by
      simp only [Category.assoc]
      rw [reassoc_of% hn, hcan]
    _ = (Functor.LaxMonoidal.μ Φ.presheafFiber P G.1 ≫ e.inv.app (P ⊗ G.1)) ≫
        Φ.sheafFiber.map (L.map (lowerShriekProjectionPresheafHom f Λ F G)) := by
      rw [he]
    _ = _ := by
      rw [Category.assoc]
      exact congrArg (fun k ↦ Functor.LaxMonoidal.μ Φ.presheafFiber P G.1 ≫ k)
        (e.inv.naturality (lowerShriekProjectionPresheafHom f Λ F G)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Supported pure tensors give the prescribed germ in the actual sheaf stalk
after the monoidal sheafification map. This does not identify a single fibre
summand with a supported-section representative. -/
theorem lowerShriekProjectionHom_sheafification_germ
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
    (ybar : GeometricPoint Y) (V : Y.Etale)
    (v : (GeometricPoint.toSmallEtalePoint ybar).fiber.obj V)
    (A : FiniteSupport.Admissible f V)
    (s : FiniteSupport.moduleSections f Λ F A) (t : G.1.obj (op V)) :
    let P := (lowerShriekModulePresheaf f Λ).obj F ⊗ G.1
    let H := F ⊗ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology).obj G
    let Q := (lowerShriekModulePresheaf f Λ).obj H
    let L := presheafToSheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)
    let η := (sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{u} Λ)).unit
    let Φ := GeometricPoint.toSmallEtalePoint ybar
    (Φ.sheafFiber.map (lowerShriekProjectionHom f Λ F G)).hom
      ((Φ.toPresheafFiber V v ((lowerShriekModule f Λ).obj F ⊗ G).1).hom
        (((η.app P ≫ (sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)).map
          ((Functor.Monoidal.μIso L ((lowerShriekModulePresheaf f Λ).obj F) G.1).inv ≫
            ((lowerShriekModule f Λ).obj F ◁
              (sheafificationAdjunction Y.smallEtaleTopology
                (ModuleCat.{u} Λ)).counit.app G))).app (op V)).hom
          ((colimit.ι (FiniteSupport.moduleDiagram f Λ F V) A).hom s ⊗ₜ[Λ] t))) =
      (Φ.toPresheafFiber V v (L.obj Q).1).hom
        (((η.app Q).app (op V)).hom
          ((colimit.ι (FiniteSupport.moduleDiagram f Λ H V) A).hom
            ((FiniteSupport.moduleSectionsTensor f Λ F G A).hom (s ⊗ₜ[Λ] t)))) := by
  dsimp only
  change ((GeometricPoint.toSmallEtalePoint ybar).toPresheafFiber V v
      ((lowerShriekModule f Λ).obj F ⊗ G).1 ≫
    (GeometricPoint.toSmallEtalePoint ybar).presheafFiber.map
      (lowerShriekProjectionHom f Λ F G).hom).hom _ = _
  rw [(GeometricPoint.toSmallEtalePoint ybar).toPresheafFiber_naturality
    (lowerShriekProjectionHom f Λ F G).hom V v]
  simp only [Functor.map_comp, Category.assoc, NatTrans.comp_app,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  have h := congrArg (fun k ↦ (k.app (op V)).hom
    ((colimit.ι (FiniteSupport.moduleDiagram f Λ F V) A).hom s ⊗ₜ[Λ] t))
    (lowerShriekProjectionHom_sheafification_unit f Λ F G)
  simp only [Functor.map_comp, Category.assoc, NatTrans.comp_app,
    ModuleCat.hom_comp, LinearMap.comp_apply] at h
  dsimp only [sheafToPresheaf, ObjectProperty.ι, inducedFunctor] at h ⊢
  erw [h]
  rw [lowerShriekProjectionPresheafHom_app]
  erw [FiniteSupport.projectionPresheafApp_ι_tmul f Λ F G V A s t]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The actual stalk map on a pure tensor of supported-section germs. The
input uses the canonical monoidal structure of the sheaf fibre functor. -/
theorem lowerShriekProjectionHom_stalk_supported_tmul
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
    (ybar : GeometricPoint Y) (V : Y.Etale)
    (v : (GeometricPoint.toSmallEtalePoint ybar).fiber.obj V)
    (A : FiniteSupport.Admissible f V)
    (s : FiniteSupport.moduleSections f Λ F A) (t : G.1.obj (op V)) :
    let P := (lowerShriekModulePresheaf f Λ).obj F
    let H := F ⊗ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology).obj G
    let Q := (lowerShriekModulePresheaf f Λ).obj H
    let Φ := GeometricPoint.toSmallEtalePoint ybar
    (Φ.sheafFiber.map (lowerShriekProjectionHom f Λ F G)).hom
      ((Functor.LaxMonoidal.μ Φ.sheafFiber ((lowerShriekModule f Λ).obj F) G).hom
        (((Φ.toPresheafFiber V v ((lowerShriekModule f Λ).obj F).1).hom
          (((toSheafify Y.smallEtaleTopology P).app (op V)).hom
            ((colimit.ι (FiniteSupport.moduleDiagram f Λ F V) A).hom s))) ⊗ₜ[Λ]
          (Φ.toPresheafFiber V v G.1).hom t)) =
    (Φ.toPresheafFiber V v ((lowerShriekModule f Λ).obj H).1).hom
      (((toSheafify Y.smallEtaleTopology Q).app (op V)).hom
        ((colimit.ι (FiniteSupport.moduleDiagram f Λ H V) A).hom
          ((FiniteSupport.moduleSectionsTensor f Λ F G A).hom (s ⊗ₜ[Λ] t)))) := by
  let P := (lowerShriekModulePresheaf f Λ).obj F
  let H := F ⊗ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
    Y.smallEtaleTopology X.smallEtaleTopology).obj G
  let Q := (lowerShriekModulePresheaf f Λ).obj H
  let Φ := GeometricPoint.toSmallEtalePoint ybar
  let e := Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)
  let q := (colimit.ι (FiniteSupport.moduleDiagram f Λ F V) A).hom s
  let r := (colimit.ι (FiniteSupport.moduleDiagram f Λ H V) A).hom
    ((FiniteSupport.moduleSectionsTensor f Λ F G A).hom (s ⊗ₜ[Λ] t))
  have h := ConcreteCategory.congr_hom
    (lowerShriekProjectionHom_stalk_sheafification f Λ F G ybar)
    ((Φ.toPresheafFiber V v P).hom q ⊗ₜ[Λ] (Φ.toPresheafFiber V v G.1).hom t)
  change (Φ.sheafFiber.map (lowerShriekProjectionHom f Λ F G)).hom
      ((Functor.LaxMonoidal.μ Φ.sheafFiber ((lowerShriekModule f Λ).obj F) G).hom
        ((e.inv.app P).hom ((Φ.toPresheafFiber V v P).hom q) ⊗ₜ[Λ]
          (Φ.toPresheafFiber V v G.1).hom t)) =
    (e.inv.app Q).hom ((Φ.presheafFiber.map
      (lowerShriekProjectionPresheafHom f Λ F G)).hom
      ((Functor.LaxMonoidal.μ Φ.presheafFiber P G.1).hom
        ((Φ.toPresheafFiber V v P).hom q ⊗ₜ[Λ]
          (Φ.toPresheafFiber V v G.1).hom t))) at h
  have hp := ConcreteCategory.congr_hom
    (Φ.tensorHom_comp_toPresheafFiber_μ V v P G.1) (q ⊗ₜ[Λ] t)
  change (Functor.LaxMonoidal.μ Φ.presheafFiber P G.1).hom
      ((Φ.toPresheafFiber V v P).hom q ⊗ₜ[Λ]
        (Φ.toPresheafFiber V v G.1).hom t) =
    (Φ.toPresheafFiber V v (P ⊗ G.1)).hom (q ⊗ₜ[Λ] t) at hp
  rw [hp] at h
  have hc := ConcreteCategory.congr_hom
    (Φ.toPresheafFiber_naturality (lowerShriekProjectionPresheafHom f Λ F G) V v)
    (q ⊗ₜ[Λ] t)
  simp only [ConcreteCategory.comp_apply] at hc
  rw [lowerShriekProjectionPresheafHom_app] at hc
  have hq := FiniteSupport.projectionPresheafApp_ι_tmul f Λ F G V A s t
  change (FiniteSupport.projectionPresheafApp f Λ F G V).hom (q ⊗ₜ[Λ] t) = r at hq
  erw [hq] at hc
  erw [hc] at h
  have hηP := ConcreteCategory.congr_hom
    (Φ.toPresheafFiber_naturality (toSheafify Y.smallEtaleTopology P) V v) q
  change (e.inv.app P).hom ((Φ.toPresheafFiber V v P).hom q) =
    (Φ.toPresheafFiber V v ((lowerShriekModule f Λ).obj F).1).hom
      (((toSheafify Y.smallEtaleTopology P).app (op V)).hom q) at hηP
  have hηQ := ConcreteCategory.congr_hom
    (Φ.toPresheafFiber_naturality (toSheafify Y.smallEtaleTopology Q) V v) r
  change (e.inv.app Q).hom ((Φ.toPresheafFiber V v Q).hom r) =
    (Φ.toPresheafFiber V v ((lowerShriekModule f Λ).obj H).1).hom
      (((toSheafify Y.smallEtaleTopology Q).app (op V)).hom r) at hηQ
  erw [hηP, hηQ] at h
  exact h

section StalkSummands

variable [LocallyOfFiniteType f]
variable [Y.smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]

set_option backward.isDefEq.respectTransparency false in
/-- On every fibre summand, `can` sends `germ(s) ⊗ germ(t)` to the actual
compact-support sheaf germ represented by `s ⊗ f⁻¹t` on the same finite chart. -/
theorem lowerShriekProjectionHom_stalk_summand_tmul
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
    (ybar : GeometricPoint Y) (x : GeometricPoint.Fiber f ybar)
    (U : X.Etale) (u : (GeometricPoint.toSmallEtalePoint x.point).fiber.obj U)
    (s : F.1.obj (op U))
    (t : G.1.obj (op (inverseBaseEtale f ybar x U u))) :
    let V := inverseBaseEtale f ybar x U u
    let v := inverseBaseLift f ybar x U u
    let A := FiniteSupport.Admissible.ofTerm f
      (inverseSupportTerm f ybar (etaleModuleForget Λ F) x U u s)
    let σ := FiniteSupport.inverseModuleSection f Λ ybar F x U u s
    let H := F ⊗ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology).obj G
    let Φ := GeometricPoint.toSmallEtalePoint ybar
    (Φ.sheafFiber.map (lowerShriekProjectionHom f Λ F G)).hom
      ((Functor.LaxMonoidal.μ Φ.sheafFiber ((lowerShriekModule f Λ).obj F) G).hom
        (((Sigma.ι (fun x : GeometricPoint.Fiber f ybar ↦
            (GeometricPoint.toSmallEtalePoint x.point).sheafFiber.obj F) x ≫
              (lowerShriekModuleStalkIso f Λ ybar F).inv).hom
            (((GeometricPoint.toSmallEtalePoint x.point).toPresheafFiber U u F.1).hom s)) ⊗ₜ[Λ]
          (Φ.toPresheafFiber V v G.1).hom t)) =
    (Φ.toPresheafFiber V v ((lowerShriekModule f Λ).obj H).1).hom
      (((toSheafify Y.smallEtaleTopology ((lowerShriekModulePresheaf f Λ).obj H)).app
        (op V)).hom ((colimit.ι (FiniteSupport.moduleDiagram f Λ H V) A).hom
          ((FiniteSupport.moduleSectionsTensor f Λ F G A).hom (σ ⊗ₜ[Λ] t)))) := by
  dsimp only
  rw [lowerShriekModuleStalkIso_summand_module_germ]
  exact lowerShriekProjectionHom_stalk_supported_tmul f Λ F G ybar
    (inverseBaseEtale f ybar x U u) (inverseBaseLift f ybar x U u) _ _ t

set_option backward.isDefEq.respectTransparency false in
/-- The summand pure-tensor rule on any pointed refinement of its inverse
support chart, with the prescribed restriction of the supported section. -/
theorem lowerShriekProjectionHom_stalk_summand_tmul_of_refinement
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
    (ybar : GeometricPoint Y) (x : GeometricPoint.Fiber f ybar)
    (U : X.Etale) (u : (GeometricPoint.toSmallEtalePoint x.point).fiber.obj U)
    (s : F.1.obj (op U)) (W : Y.Etale)
    (w : (GeometricPoint.toSmallEtalePoint ybar).fiber.obj W)
    (a : W ⟶ inverseBaseEtale f ybar x U u)
    (ha : (GeometricPoint.toSmallEtalePoint ybar).fiber.map a w =
      inverseBaseLift f ybar x U u) (t : G.1.obj (op W)) :
    let A₀ := FiniteSupport.Admissible.ofTerm f
      (inverseSupportTerm f ybar (etaleModuleForget Λ F) x U u s)
    let A := FiniteSupport.Admissible.pullback f a A₀
    let σ := ((FiniteSupport.moduleRestriction f Λ F a).app A₀).hom
      (FiniteSupport.inverseModuleSection f Λ ybar F x U u s)
    let H := F ⊗ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology).obj G
    let Φ := GeometricPoint.toSmallEtalePoint ybar
    (Φ.sheafFiber.map (lowerShriekProjectionHom f Λ F G)).hom
      ((Functor.LaxMonoidal.μ Φ.sheafFiber ((lowerShriekModule f Λ).obj F) G).hom
        (((Sigma.ι (fun x : GeometricPoint.Fiber f ybar ↦
            (GeometricPoint.toSmallEtalePoint x.point).sheafFiber.obj F) x ≫
              (lowerShriekModuleStalkIso f Λ ybar F).inv).hom
            (((GeometricPoint.toSmallEtalePoint x.point).toPresheafFiber U u F.1).hom s)) ⊗ₜ[Λ]
          (Φ.toPresheafFiber W w G.1).hom t)) =
    (lowerShriekModuleSectionToStalk f Λ ybar H W w A).hom
      ((FiniteSupport.moduleSectionsTensor f Λ F G A).hom (σ ⊗ₜ[Λ] t)) := by
  dsimp only
  erw [lowerShriekModuleStalkIso_summand_module_germ_refinement
    f Λ ybar F x U u s W w a ha]
  exact lowerShriekProjectionHom_stalk_supported_tmul f Λ F G ybar W w _ _ t

omit [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}] in
/-- Every target neighbourhood has a common pointed refinement with the
explicit inverse support chart of any fibre summand. -/
theorem lowerShriekProjectionHom_stalk_commonRefinement
    (ybar : GeometricPoint Y) (x : GeometricPoint.Fiber f ybar)
    (U : X.Etale) (u : (GeometricPoint.toSmallEtalePoint x.point).fiber.obj U)
    (V : Y.Etale) (v : (GeometricPoint.toSmallEtalePoint ybar).fiber.obj V) :
    ∃ (W : Y.Etale) (w : (GeometricPoint.toSmallEtalePoint ybar).fiber.obj W)
      (a : W ⟶ inverseBaseEtale f ybar x U u) (b : W ⟶ V),
      (GeometricPoint.toSmallEtalePoint ybar).fiber.map a w = inverseBaseLift f ybar x U u ∧
      (GeometricPoint.toSmallEtalePoint ybar).fiber.map b w = v := by
  obtain ⟨W, a, b, _⟩ := IsCofilteredOrEmpty.cone_objs
    (Functor.elementsMk (GeometricPoint.toSmallEtalePoint ybar).fiber
      (inverseBaseEtale f ybar x U u) (inverseBaseLift f ybar x U u))
    (Functor.elementsMk (GeometricPoint.toSmallEtalePoint ybar).fiber V v)
  exact ⟨W.1, W.2, a.1, b.1, a.2, b.2⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual summand formula for arbitrary neighbourhood representatives
of both germs, after a common pointed refinement. -/
theorem lowerShriekProjectionHom_stalk_summand_tmul_of_commonRefinement
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
    (ybar : GeometricPoint Y) (x : GeometricPoint.Fiber f ybar)
    (U : X.Etale) (u : (GeometricPoint.toSmallEtalePoint x.point).fiber.obj U)
    (s : F.1.obj (op U)) (V : Y.Etale)
    (v : (GeometricPoint.toSmallEtalePoint ybar).fiber.obj V) (t : G.1.obj (op V))
    (W : Y.Etale) (w : (GeometricPoint.toSmallEtalePoint ybar).fiber.obj W)
    (a : W ⟶ inverseBaseEtale f ybar x U u) (b : W ⟶ V)
    (ha : (GeometricPoint.toSmallEtalePoint ybar).fiber.map a w =
      inverseBaseLift f ybar x U u)
    (hb : (GeometricPoint.toSmallEtalePoint ybar).fiber.map b w = v) :
    let A₀ := FiniteSupport.Admissible.ofTerm f
      (inverseSupportTerm f ybar (etaleModuleForget Λ F) x U u s)
    let A := FiniteSupport.Admissible.pullback f a A₀
    let σ := ((FiniteSupport.moduleRestriction f Λ F a).app A₀).hom
      (FiniteSupport.inverseModuleSection f Λ ybar F x U u s)
    let t' := (G.1.map b.op).hom t
    let H := F ⊗ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology).obj G
    let Φ := GeometricPoint.toSmallEtalePoint ybar
    (Φ.sheafFiber.map (lowerShriekProjectionHom f Λ F G)).hom
      ((Functor.LaxMonoidal.μ Φ.sheafFiber ((lowerShriekModule f Λ).obj F) G).hom
        (((Sigma.ι (fun x : GeometricPoint.Fiber f ybar ↦
            (GeometricPoint.toSmallEtalePoint x.point).sheafFiber.obj F) x ≫
              (lowerShriekModuleStalkIso f Λ ybar F).inv).hom
            (((GeometricPoint.toSmallEtalePoint x.point).toPresheafFiber U u F.1).hom s)) ⊗ₜ[Λ]
          (Φ.toPresheafFiber V v G.1).hom t)) =
    (lowerShriekModuleSectionToStalk f Λ ybar H W w A).hom
      ((FiniteSupport.moduleSectionsTensor f Λ F G A).hom (σ ⊗ₜ[Λ] t')) := by
  have h := lowerShriekProjectionHom_stalk_summand_tmul_of_refinement
    f Λ F G ybar x U u s W w a ha ((G.1.map b.op).hom t)
  have ht := (GeometricPoint.toSmallEtalePoint ybar).toPresheafFiber_w_apply b w G.1 t
  rw [hb] at ht
  dsimp only at h ⊢
  erw [ht] at h
  exact h

/-- Every pair of section germs in a fibre summand satisfies the actual
sheaf-stalk pure-tensor rule on a common pointed refinement. The support and
section on the right are the prescribed restrictions of the inverse chart. -/
theorem lowerShriekProjectionHom_stalk_summand_tmul_germs
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
    (ybar : GeometricPoint Y) (x : GeometricPoint.Fiber f ybar)
    (U : X.Etale) (u : (GeometricPoint.toSmallEtalePoint x.point).fiber.obj U)
    (s : F.1.obj (op U)) (V : Y.Etale)
    (v : (GeometricPoint.toSmallEtalePoint ybar).fiber.obj V) (t : G.1.obj (op V)) :
    ∃ (W : Y.Etale) (w : (GeometricPoint.toSmallEtalePoint ybar).fiber.obj W)
      (a : W ⟶ inverseBaseEtale f ybar x U u) (b : W ⟶ V),
      (GeometricPoint.toSmallEtalePoint ybar).fiber.map a w = inverseBaseLift f ybar x U u ∧
      (GeometricPoint.toSmallEtalePoint ybar).fiber.map b w = v ∧
      let A₀ := FiniteSupport.Admissible.ofTerm f
        (inverseSupportTerm f ybar (etaleModuleForget Λ F) x U u s)
      let A := FiniteSupport.Admissible.pullback f a A₀
      let σ := ((FiniteSupport.moduleRestriction f Λ F a).app A₀).hom
        (FiniteSupport.inverseModuleSection f Λ ybar F x U u s)
      let H := F ⊗ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
        Y.smallEtaleTopology X.smallEtaleTopology).obj G
      let Φ := GeometricPoint.toSmallEtalePoint ybar
      (Φ.sheafFiber.map (lowerShriekProjectionHom f Λ F G)).hom
        ((Functor.LaxMonoidal.μ Φ.sheafFiber ((lowerShriekModule f Λ).obj F) G).hom
          (((Sigma.ι (fun x : GeometricPoint.Fiber f ybar ↦
              (GeometricPoint.toSmallEtalePoint x.point).sheafFiber.obj F) x ≫
                (lowerShriekModuleStalkIso f Λ ybar F).inv).hom
              (((GeometricPoint.toSmallEtalePoint x.point).toPresheafFiber U u F.1).hom s)) ⊗ₜ[Λ]
            (Φ.toPresheafFiber V v G.1).hom t)) =
      (lowerShriekModuleSectionToStalk f Λ ybar H W w A).hom
        ((FiniteSupport.moduleSectionsTensor f Λ F G A).hom
          (σ ⊗ₜ[Λ] (G.1.map b.op).hom t)) := by
  obtain ⟨W, w, a, b, ha, hb⟩ :=
    lowerShriekProjectionHom_stalk_commonRefinement f ybar x U u V v
  exact ⟨W, w, a, b, ha, hb,
    lowerShriekProjectionHom_stalk_summand_tmul_of_commonRefinement
      f Λ F G ybar x U u s V v t W w a b ha hb⟩

set_option backward.isDefEq.respectTransparency false in
/-- The target comparison of the summand tensor formula is exactly the
original supported-section germ sum, through the actual module stalk. -/
theorem lowerShriekProjectionHom_stalk_summand_tmul_comparison
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
    (ybar : GeometricPoint Y) (x : GeometricPoint.Fiber f ybar)
    (U : X.Etale) (u : (GeometricPoint.toSmallEtalePoint x.point).fiber.obj U)
    (s : F.1.obj (op U))
    (t : G.1.obj (op (inverseBaseEtale f ybar x U u))) :
    let V := inverseBaseEtale f ybar x U u
    let v := inverseBaseLift f ybar x U u
    let A := FiniteSupport.Admissible.ofTerm f
      (inverseSupportTerm f ybar (etaleModuleForget Λ F) x U u s)
    let σ := FiniteSupport.inverseModuleSection f Λ ybar F x U u s
    let H := F ⊗ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology).obj G
    let τ := (FiniteSupport.moduleSectionsTensor f Λ F G A).hom (σ ⊗ₜ[Λ] t)
    let Φ := GeometricPoint.toSmallEtalePoint ybar
    ((forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).map
        (lowerShriekModuleStalkComparison f Λ ybar H) ≫
        (moduleStalkCoproductForgetIso f Λ ybar H).hom)
      ((Φ.sheafFiber.map (lowerShriekProjectionHom f Λ F G)).hom
        ((Functor.LaxMonoidal.μ Φ.sheafFiber ((lowerShriekModule f Λ).obj F) G).hom
          (((Sigma.ι (fun x : GeometricPoint.Fiber f ybar ↦
              (GeometricPoint.toSmallEtalePoint x.point).sheafFiber.obj F) x ≫
                (lowerShriekModuleStalkIso f Λ ybar F).inv).hom
              (((GeometricPoint.toSmallEtalePoint x.point).toPresheafFiber U u F.1).hom s)) ⊗ₜ[Λ]
            (Φ.toPresheafFiber V v G.1).hom t))) =
    supportToCoproduct f ybar (etaleModuleForget Λ H) v A
      ((FiniteSupport.moduleSections_forget f Λ H A).hom τ) := by
  dsimp only
  erw [lowerShriekProjectionHom_stalk_summand_tmul f Λ F G ybar x U u s t]
  let H := F ⊗ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
    Y.smallEtaleTopology X.smallEtaleTopology).obj G
  let t₀ := inverseSupportTerm f ybar (etaleModuleForget Λ F) x U u s
  let A := FiniteSupport.Admissible.ofTerm f t₀
  let τ := (FiniteSupport.moduleSectionsTensor f Λ F G A).hom
    (FiniteSupport.inverseModuleSection f Λ ybar F x U u s ⊗ₜ[Λ] t)
  exact lowerShriekModuleStalkComparison_section_germ f Λ ybar H
    (inverseBaseLift f ybar x U u) (FiniteSupport.moduleTermOfSection f Λ H t₀ τ)

end StalkSummands

open GeometricPoint

section StalkComparison

variable [LocallyOfFiniteType f]
variable [Y.smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]

/-- The fixed tensor and inverse-image stalk identifications on a fibre summand. -/
def lowerShriekProjectionStalkSummandIso
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
    (ybar : GeometricPoint Y) (x : Fiber f ybar) :
    (toSmallEtalePoint x.point).sheafFiber.obj
      (F ⊗ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
        Y.smallEtaleTopology X.smallEtaleTopology).obj G) ≅
      (toSmallEtalePoint x.point).sheafFiber.obj F ⊗
        (toSmallEtalePoint ybar).sheafFiber.obj G :=
  Sheaf.moduleTensorStalkIso Λ (toSmallEtalePoint x.point) F _ ≪≫
    (Iso.refl _ ⊗ᵢ FiniteSupport.inverseImageSection_stalkIso f Λ ybar x G)

set_option backward.isDefEq.respectTransparency false in
/-- The original supported pure-tensor rule commutes with the finite sum of the fixed section germs. -/
lemma lowerShriekProjectionHom_support_comparison
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
    (ybar : GeometricPoint Y) (V : Y.Etale)
    (v : (toSmallEtalePoint ybar).fiber.obj V)
    (A : FiniteSupport.Admissible f V)
    (s : FiniteSupport.moduleSections f Λ F A) (t : G.1.obj (op V)) :
    let H := F ⊗ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology).obj G
    (Sigma.mapIso (lowerShriekProjectionStalkSummandIso f Λ F G ybar)).hom
      ((moduleSupportToCoproduct f Λ ybar H v A).hom
        ((FiniteSupport.moduleSectionsTensor f Λ F G A).hom (s ⊗ₜ[Λ] t))) =
    (Sheaf.moduleTensorCoproductIso
      (fun x : Fiber f ybar ↦ (toSmallEtalePoint x.point).sheafFiber.obj F)
      ((toSmallEtalePoint ybar).sheafFiber.obj G)).hom
      ((moduleSupportToCoproduct f Λ ybar F v A).hom s ⊗ₜ[Λ]
        (toSmallEtalePoint ybar).toPresheafFiber V v G.1 t) := by
  classical
  dsimp only
  rw [moduleSupportToCoproduct_apply, moduleSupportToCoproduct_apply]
  simp only [map_sum, TensorProduct.sum_tmul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Sheaf.moduleTensorCoproductIso_tmul]
  let H := F ⊗ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
    Y.smallEtaleTopology X.smallEtaleTopology).obj G
  let τ := (FiniteSupport.moduleSectionsTensor f Λ F G A).hom (s ⊗ₜ[Λ] t)
  let z : ((toSmallEtalePoint x.1.point).sheafFiber
      (A := ModuleCat.{u} Λ)).obj H :=
    ((toSmallEtalePoint x.1.point).toPresheafFiber
    (supportGermEtale f A) (supportGermLift f ybar v A x) H.1).hom τ.1
  have hι := ConcreteCategory.congr_hom
    (Sigma.ι_mapIso_hom (lowerShriekProjectionStalkSummandIso f Λ F G ybar) x.1) z
  change (Sigma.mapIso (lowerShriekProjectionStalkSummandIso f Λ F G ybar)).hom
    ((Sigma.ι (fun x : Fiber f ybar ↦
      (toSmallEtalePoint x.point).sheafFiber.obj H) x.1).hom z) = _
  simp only [ConcreteCategory.comp_apply] at hι
  erw [hι]
  congr 1
  change (𝟙 _ ⊗ₘ (FiniteSupport.inverseImageSection_stalkIso f Λ ybar x.1 G).hom).hom
    ((Sheaf.moduleTensorStalkIso Λ (toSmallEtalePoint x.1.point) F _).hom
      ((toSmallEtalePoint x.1.point).toPresheafFiber _
        (supportGermLift f ybar v A x) H.1 τ.1)) = _
  rw [FiniteSupport.moduleSectionsTensor_tmul]
  have ht := Sheaf.moduleTensorStalkIso_germ Λ (toSmallEtalePoint x.1.point) F
    (((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology).obj G)
    (supportGermEtale f A) (supportGermLift f ybar v A x) s.1
    (FiniteSupport.inverseImageSection f Λ G A.ambient t)
  erw [ht]
  simp only [ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply]
  congr 1
  refine FiniteSupport.inverseImageSection_germ f Λ ybar x.1 G A.ambient
    (supportGermLift f ybar v A x) v ?_ t
  exact supportGermLift_toBase f ybar v A x

set_option backward.isDefEq.respectTransparency false in
/-- The colimit projection arrow commutes with the fixed linear presheaf-stalk comparisons. -/
lemma lowerShriekProjectionHom_presheaf_stalk_comparison
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
    (ybar : GeometricPoint Y) :
    let P := (lowerShriekModulePresheaf f Λ).obj F
    let H := F ⊗ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology).obj G
    let p := toSmallEtalePoint ybar
    p.presheafFiber.map (lowerShriekProjectionPresheafHom f Λ F G) ≫
      modulePresheafStalkComparison f Λ ybar H ≫
      (Sigma.mapIso (lowerShriekProjectionStalkSummandIso f Λ F G ybar)).hom =
    (Sheaf.moduleTensorPresheafStalkIso Λ p P G.1).hom ≫
      (modulePresheafStalkComparison f Λ ybar F ⊗ₘ 𝟙 (p.sheafFiber.obj G)) ≫
      (Sheaf.moduleTensorCoproductIso
        (fun x : Fiber f ybar ↦ (toSmallEtalePoint x.point).sheafFiber.obj F)
        (p.sheafFiber.obj G)).hom := by
  dsimp only
  let p := toSmallEtalePoint ybar
  let P := (lowerShriekModulePresheaf f Λ).obj F
  let H := F ⊗ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
    Y.smallEtaleTopology X.smallEtaleTopology).obj G
  apply p.presheafFiber_hom_ext
  intro V v
  rw [p.toPresheafFiber_naturality_assoc]
  rw [lowerShriekProjectionPresheafHom_app]
  letI : PreservesColimits (tensorRight (G.1.obj (op V))) :=
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight _)
  apply (isColimitOfPreserves (tensorRight (G.1.obj (op V)))
    (colimit.isColimit (FiniteSupport.moduleDiagram f Λ F V))).hom_ext
  intro A
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro s t
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  change (Sigma.mapIso (lowerShriekProjectionStalkSummandIso f Λ F G ybar)).hom
    ((modulePresheafStalkComparison f Λ ybar H).hom
      (p.toPresheafFiber V v ((lowerShriekModulePresheaf f Λ).obj H)
        ((FiniteSupport.projectionPresheafApp f Λ F G V).hom
          ((colimit.ι (FiniteSupport.moduleDiagram f Λ F V) A).hom s ⊗ₜ[Λ] t)))) =
    (Sheaf.moduleTensorCoproductIso
      (fun x : Fiber f ybar ↦ (toSmallEtalePoint x.point).sheafFiber.obj F)
      (p.sheafFiber.obj G)).hom
      ((modulePresheafStalkComparison f Λ ybar F ⊗ₘ 𝟙 (p.sheafFiber.obj G)).hom
        ((Sheaf.moduleTensorPresheafStalkIso Λ p P G.1).hom
          (p.toPresheafFiber V v (P ⊗ G.1)
            ((colimit.ι (FiniteSupport.moduleDiagram f Λ F V) A).hom s ⊗ₜ[Λ] t))))
  rw [FiniteSupport.projectionPresheafApp_ι_tmul]
  erw [Sheaf.moduleTensorPresheafStalkIso_germ]
  simp only [ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply]
  have hF := ConcreteCategory.congr_hom
    (modulePresheafStalkComparison_ι f Λ ybar F v A) s
  have hH := ConcreteCategory.congr_hom
    (modulePresheafStalkComparison_ι f Λ ybar H v A)
    ((FiniteSupport.moduleSectionsTensor f Λ F G A).hom (s ⊗ₜ[Λ] t))
  simp only [ConcreteCategory.comp_apply] at hF hH
  erw [hF, hH]
  exact lowerShriekProjectionHom_support_comparison f Λ F G ybar V v A s t

set_option backward.isDefEq.respectTransparency false in
/-- The original projection arrow fits into the fixed stalk square with the actual tensor-coproduct isomorphism. -/
lemma lowerShriekProjectionHom_stalk_comparison
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
    (ybar : GeometricPoint Y) :
    let H := F ⊗ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology).obj G
    let p := toSmallEtalePoint ybar
    p.sheafFiber.map (lowerShriekProjectionHom f Λ F G) ≫
      (lowerShriekModuleStalkIso f Λ ybar H).hom ≫
      (Sigma.mapIso (lowerShriekProjectionStalkSummandIso f Λ F G ybar)).hom =
    (Sheaf.moduleTensorStalkIso Λ p ((lowerShriekModule f Λ).obj F) G).hom ≫
      ((lowerShriekModuleStalkIso f Λ ybar F).hom ⊗ₘ 𝟙 (p.sheafFiber.obj G)) ≫
      (Sheaf.moduleTensorCoproductIso
        (fun x : Fiber f ybar ↦ (toSmallEtalePoint x.point).sheafFiber.obj F)
        (p.sheafFiber.obj G)).hom := by
  letI : ∀ M : ModuleCat.{u} Λ, PreservesColimits (tensorRight M) := fun M ↦
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M)
  let p := toSmallEtalePoint ybar
  let P := (lowerShriekModulePresheaf f Λ).obj F
  let H := F ⊗ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
    Y.smallEtaleTopology X.smallEtaleTopology).obj G
  let Q := (lowerShriekModulePresheaf f Λ).obj H
  let e := p.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)
  have hF : e.inv.app P ≫ (lowerShriekModuleStalkIso f Λ ybar F).hom =
      modulePresheafStalkComparison f Λ ybar F := by
    rw [lowerShriekModuleStalkIso_hom, lowerShriekModuleStalkComparison_eq,
      Iso.inv_hom_id_app_assoc]
  have hH : e.inv.app Q ≫ (lowerShriekModuleStalkIso f Λ ybar H).hom =
      modulePresheafStalkComparison f Λ ybar H := by
    rw [lowerShriekModuleStalkIso_hom, lowerShriekModuleStalkComparison_eq,
      Iso.inv_hom_id_app_assoc]
  apply (cancel_epi ((e.inv.app P ⊗ₘ 𝟙 (p.sheafFiber.obj G)) ≫
    (Sheaf.moduleTensorStalkIso Λ p ((lowerShriekModule f Λ).obj F) G).inv)).1
  simp only [Category.assoc]
  change (e.inv.app P ⊗ₘ 𝟙 (p.sheafFiber.obj G)) ≫
    Functor.LaxMonoidal.μ p.sheafFiber ((lowerShriekModule f Λ).obj F) G ≫
      p.sheafFiber.map (lowerShriekProjectionHom f Λ F G) ≫
      (lowerShriekModuleStalkIso f Λ ybar H).hom ≫
      (Sigma.mapIso (lowerShriekProjectionStalkSummandIso f Λ F G ybar)).hom = _
  rw [reassoc_of% (lowerShriekProjectionHom_stalk_sheafification f Λ F G ybar)]
  rw [reassoc_of% hH, lowerShriekProjectionHom_presheaf_stalk_comparison]
  simp only [Sheaf.moduleTensorStalkIso, Sheaf.moduleTensorPresheafStalkIso,
    Iso.symm_hom, Iso.symm_inv, Functor.Monoidal.μIso_hom,
    Functor.Monoidal.μIso_inv, Functor.Monoidal.μ_δ_assoc]
  erw [Functor.Monoidal.μ_δ_assoc p.sheafFiber ((lowerShriekModule f Λ).obj F) G]
  erw [tensorHom_comp_tensorHom_assoc, hF, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- On each direct-sum injection and every pure tensor, the fixed stalk square sends the original arrow to that tensor in the specified summand. -/
lemma lowerShriekProjectionHom_stalk_summand_tmul_fixed
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
    (ybar : GeometricPoint Y) (x : Fiber f ybar)
    (s : ((toSmallEtalePoint x.point).sheafFiber.obj F : ModuleCat.{u} Λ))
    (t : ((toSmallEtalePoint ybar).sheafFiber.obj G : ModuleCat.{u} Λ)) :
    let H := F ⊗ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology).obj G
    let p := toSmallEtalePoint ybar
    ((lowerShriekModuleStalkIso f Λ ybar H).hom ≫
        (Sigma.mapIso (lowerShriekProjectionStalkSummandIso f Λ F G ybar)).hom).hom
      ((p.sheafFiber.map (lowerShriekProjectionHom f Λ F G)).hom
        ((Sheaf.moduleTensorStalkIso Λ p ((lowerShriekModule f Λ).obj F) G).inv.hom
          (((Sigma.ι (fun x : Fiber f ybar ↦
              (toSmallEtalePoint x.point).sheafFiber.obj F) x ≫
                (lowerShriekModuleStalkIso f Λ ybar F).inv).hom s) ⊗ₜ[Λ] t))) =
      (Sigma.ι (fun x : Fiber f ybar ↦
        (toSmallEtalePoint x.point).sheafFiber.obj F ⊗ p.sheafFiber.obj G) x).hom
        (s ⊗ₜ[Λ] t) := by
  let p := toSmallEtalePoint ybar
  let eF := lowerShriekModuleStalkIso f Λ ybar F
  let eT := Sheaf.moduleTensorStalkIso Λ p ((lowerShriekModule f Λ).obj F) G
  let a := (Sigma.ι (fun x : Fiber f ybar ↦
    (toSmallEtalePoint x.point).sheafFiber.obj F) x).hom s
  have h := ConcreteCategory.congr_hom (lowerShriekProjectionHom_stalk_comparison f Λ F G ybar)
    (eT.inv.hom (eF.inv.hom a ⊗ₜ[Λ] t))
  simp only [ConcreteCategory.comp_apply] at h
  have hT := ConcreteCategory.congr_hom eT.inv_hom_id (eF.inv.hom a ⊗ₜ[Λ] t)
  have hF := ConcreteCategory.congr_hom eF.inv_hom_id a
  simp only [ConcreteCategory.comp_apply] at hT hF
  erw [hT] at h
  simp only [ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply] at h
  erw [hF, Sheaf.moduleTensorCoproductIso_tmul] at h
  exact h


end StalkComparison

omit [Y.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
  [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}] in
/-- The comparison `can` is an isomorphism of étale sheaves of `Λ`-modules. -/
instance lowerShriekProjectionHom_isIso [LocallyOfFiniteType f]
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :
    IsIso (lowerShriekProjectionHom f Λ F G) := by
  let U := forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}
  letI : U.IsRightAdjoint := by
    change (ModuleCat.restrictScalars (Int.castRingHom Λ) ⋙
      forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).IsRightAdjoint
    infer_instance
  letI : Y.smallEtaleTopology.HasSheafCompose U :=
    CategoryTheory.hasSheafCompose_of_preservesLimitsOfSize
      (J := Y.smallEtaleTopology) (F := U)
  letI : HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u} :=
    Functor.IsDenseSubsite.hasSheafify_of_isEquivalence
      (AffineEtale.topology Y) Y.smallEtaleTopology (AffineEtale.Spec Y)
  letI : U.IsLeftAdjoint :=
    isLeftAdjoint_of_preservesColimits_of_isSeparating
      (isSeparator_separator (ModuleCat.{u} Λ)) U
  letI : Y.smallEtaleTopology.PreservesSheafification U := inferInstance
  rw [((GeometricPoint.isConservativeFamily_toSmallEtalePoint Y).jointlyReflectIsomorphisms
    (ModuleCat.{u} Λ)).isIso_iff]
  rintro ⟨p, hp⟩
  obtain ⟨ybar, rfl⟩ := (ObjectProperty.ofObj_iff _ _).1 hp
  let H := F ⊗ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
    Y.smallEtaleTopology X.smallEtaleTopology).obj G
  let R := lowerShriekModuleStalkIso f Λ ybar H ≪≫
    Sigma.mapIso (lowerShriekProjectionStalkSummandIso f Λ F G ybar)
  let L := Sheaf.moduleTensorStalkIso Λ (toSmallEtalePoint ybar)
      ((lowerShriekModule f Λ).obj F) G ≪≫
    (lowerShriekModuleStalkIso f Λ ybar F ⊗ᵢ Iso.refl _) ≪≫
    Sheaf.moduleTensorCoproductIso
      (fun x : Fiber f ybar ↦ (toSmallEtalePoint x.point).sheafFiber.obj F)
      ((toSmallEtalePoint ybar).sheafFiber.obj G)
  have h : (toSmallEtalePoint ybar).sheafFiber.map
      (lowerShriekProjectionHom f Λ F G) ≫ R.hom = L.hom :=
    lowerShriekProjectionHom_stalk_comparison f Λ F G ybar
  haveI : IsIso ((toSmallEtalePoint ybar).sheafFiber.map
      (lowerShriekProjectionHom f Λ F G) ≫ R.hom) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right _ R.hom

/-- The comparison `can` is natural in the sheaves `F` and `G`. -/
theorem lowerShriekProjectionHom_natural [LocallyOfFiniteType f]
    {F F' : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)}
    {G G' : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)}
    (α : F ⟶ F') (β : G ⟶ G') :
    ((lowerShriekModule f Λ).map α ⊗ₘ β) ≫
        lowerShriekProjectionHom f Λ F' G' =
      lowerShriekProjectionHom f Λ F G ≫
        (lowerShriekModule f Λ).map
          (α ⊗ₘ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
              Y.smallEtaleTopology X.smallEtaleTopology).map β) :=
  sorry

/-- The canonical compact-support projection comparison is an isomorphism for a locally
quasi-finite morphism of schemes that is locally of finite type. -/
def lowerShriekProjectionIso [LocallyOfFiniteType f]
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (lowerShriekModule f Λ).obj F ⊗ G ≅
      (lowerShriekModule f Λ).obj
        (F ⊗ ((smallEtalePullback f).sheafPullback (ModuleCat.{u} Λ)
            Y.smallEtaleTopology X.smallEtaleTopology).obj G) :=
  asIso (lowerShriekProjectionHom f Λ F G)

/-- The forward map of the compact-support projection isomorphism is the canonical
comparison `can`. -/
theorem lowerShriekProjectionIso_hom [LocallyOfFiniteType f]
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (lowerShriekProjectionIso f Λ F G).hom =
      lowerShriekProjectionHom f Λ F G :=
  rfl

end AlgebraicGeometry.Scheme.Etale

end
