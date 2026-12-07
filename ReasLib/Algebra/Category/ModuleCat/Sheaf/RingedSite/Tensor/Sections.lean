module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationMonoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSiteTensorUnit
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Internal
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Pure tensor sections on a ringed site

The tensor product of module sheaves is a sheafification rather than an objectwise tensor
product.  This file owns the canonical map from two local sections to a local section of the
tensor product, obtained from the sheafification unit and its monoidal comparison.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u v w

set_option backward.isDefEq.respectTransparency false

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable (𝒪 : Sheaf J CommRingCat.{w})

/-- The canonical presheaf map from the pointwise tensor product to the sheaf tensor
product, before evaluation on pure tensors. -/
noncomputable def tensorSectionComparison
    (F G : ringedSiteModuleCategory.{u, v, w, w} J 𝒪) :
    PresheafOfModules.Monoidal.tensorObj F.val G.val ⟶ (tensorObj F G).val :=
  moduleSheafificationUnitToVal 𝒪
      (PresheafOfModules.Monoidal.tensorObj F.val G.val) ≫
    (ModuleSheafification.tensorObjIso 𝒪 F G).inv.val

/-- Every tensor section is locally represented by an actual pointwise tensor. -/
theorem tensorSectionComparison_locallySurjective
    (F G : ringedSiteModuleCategory.{u, v, w, w} J 𝒪) :
    Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf (ringSheaf J 𝒪).obj).map
        (tensorSectionComparison 𝒪 F G)) := by
  let P := PresheafOfModules.Monoidal.tensorObj F.val G.val
  letI : Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf (ringSheaf J 𝒪).obj).map
        ((moduleSheafificationUnit 𝒪).app P)) := by
    change Presheaf.IsLocallySurjective J (toSheafify J P.presheaf)
    infer_instance
  letI : IsIso (ModuleSheafification.tensorObjIso 𝒪 F G).inv.val :=
    ((SheafOfModules.forget (ringSheaf J 𝒪)).mapIso
      (ModuleSheafification.tensorObjIso 𝒪 F G)).isIso_inv
  unfold tensorSectionComparison moduleSheafificationUnitToVal
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

/-- The pure tensor of two local sections of module sheaves on a commutative ringed site. -/
@[stacks 03L6 "pure tensor of local module-sheaf sections"]
noncomputable def tensorSection
    {F G : ringedSiteModuleCategory.{u, v, w, w} J 𝒪} (U : Cᵒᵖ)
    (x : F.val.obj U) (y : G.val.obj U) :
    (tensorObj F G).val.obj U :=
  (ModuleSheafification.tensorObjIso 𝒪 F G).inv.val.app U
    ((moduleSheafificationUnitToVal 𝒪
      (PresheafOfModules.Monoidal.tensorObj F.val G.val)).app U (x ⊗ₜ y))

/-- Every section of a sheaf tensor product is a finite sum of pure tensors on a
covering sieve, through the actual section comparison (not an objectwise-surjectivity claim). -/
theorem tensorSection_locally_sum
    (F G : ringedSiteModuleCategory.{u, v, w, w} J 𝒪) (U : Cᵒᵖ)
    (t : (tensorObj F G).val.obj U) :
    ∃ S : Sieve U.unop, S ∈ J U.unop ∧
      ∀ ⦃V : C⦄ (i : V ⟶ U.unop), S i →
        ∃ l : Finset (F.val.obj (Opposite.op V) × G.val.obj (Opposite.op V)),
          (tensorObj F G).val.map i.op t =
            ∑ p ∈ l, tensorSection 𝒪 (Opposite.op V) p.1 p.2 := by
  classical
  let q := tensorSectionComparison 𝒪 F G
  letI : Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf _).map q) :=
    tensorSectionComparison_locallySurjective 𝒪 F G
  refine ⟨Presheaf.imageSieve ((PresheafOfModules.toPresheaf _).map q) t,
    Presheaf.imageSieve_mem (U := U) J ((PresheafOfModules.toPresheaf _).map q) t, ?_⟩
  rintro V i ⟨x, hx⟩
  change q.app (Opposite.op V) x = (tensorObj F G).val.map i.op t at hx
  obtain ⟨l, hl⟩ := TensorProduct.exists_finset x
  refine ⟨l, ?_⟩
  rw [← hx, hl, map_sum]
  rfl

/-- Pure tensor sections are additive in the right argument. -/
theorem tensorSection_add_right
    {F G : ringedSiteModuleCategory.{u, v, w, w} J 𝒪} (U : Cᵒᵖ)
    (x : F.val.obj U) (y y' : G.val.obj U) :
    tensorSection 𝒪 U x (y + y') =
      tensorSection 𝒪 U x y + tensorSection 𝒪 U x y' := by
  unfold tensorSection
  rw (config := { transparency := .all }) [TensorProduct.tmul_add, map_add, map_add]

/-- Pure tensor sections are linear in the right argument. -/
theorem tensorSection_smul_right
    {F G : ringedSiteModuleCategory.{u, v, w, w} J 𝒪} (U : Cᵒᵖ)
    (x : F.val.obj U) (r : 𝒪.obj.obj U) (y : G.val.obj U) :
    tensorSection 𝒪 U x (r • y) =
      (RingHom.id (𝒪.obj.obj U)) r • tensorSection 𝒪 U x y := by
  let f : TensorProduct (𝒪.obj.obj U) (F.val.obj U) (G.val.obj U) →ₗ[𝒪.obj.obj U]
      (tensorObj F G).val.obj U :=
    ((ModuleSheafification.tensorObjIso 𝒪 F G).inv.val.app U).hom.comp
      ((moduleSheafificationUnitToVal 𝒪
        (PresheafOfModules.Monoidal.tensorObj F.val G.val)).app U).hom
  change f (x ⊗ₜ[𝒪.obj.obj U] (r • y)) = r • f (x ⊗ₜ[𝒪.obj.obj U] y)
  rw [TensorProduct.tmul_smul, map_smul]

/-- Right-linear pure tensoring by a fixed local section. -/
noncomputable def tensorSectionRight
    {F G : ringedSiteModuleCategory.{u, v, w, w} J 𝒪} (U : Cᵒᵖ) (x : F.val.obj U) :
    G.val.obj U →ₗ[𝒪.obj.obj U] (tensorObj F G).val.obj U where
  toFun := tensorSection 𝒪 U x
  map_add' := tensorSection_add_right 𝒪 U x
  map_smul' := tensorSection_smul_right (F := F) (G := G) 𝒪 U x

/-- Right-linear pure tensoring is additive in its fixed left argument. -/
theorem tensorSectionRight_add
    {F G : ringedSiteModuleCategory.{u, v, w, w} J 𝒪} (U : Cᵒᵖ)
    (x x' : F.val.obj U) :
    tensorSectionRight (G := G) 𝒪 U (x + x') =
      tensorSectionRight (G := G) 𝒪 U x +
        tensorSectionRight (G := G) 𝒪 U x' := by
  ext y
  change tensorSection 𝒪 U (x + x') y = _
  unfold tensorSection
  rw (config := { transparency := .all }) [TensorProduct.add_tmul, map_add, map_add]
  rfl

/-- Right-linear pure tensoring is linear in its fixed left argument. -/
theorem tensorSectionRight_smul
    {F G : ringedSiteModuleCategory.{u, v, w, w} J 𝒪} (U : Cᵒᵖ)
    (r : 𝒪.obj.obj U) (x : F.val.obj U) :
    tensorSectionRight (G := G) 𝒪 U (r • x) =
      r • tensorSectionRight (G := G) 𝒪 U x := by
  ext y
  let f : TensorProduct (𝒪.obj.obj U) (F.val.obj U) (G.val.obj U) →ₗ[𝒪.obj.obj U]
      (tensorObj F G).val.obj U :=
    ((ModuleSheafification.tensorObjIso 𝒪 F G).inv.val.app U).hom.comp
      ((moduleSheafificationUnitToVal 𝒪
        (PresheafOfModules.Monoidal.tensorObj F.val G.val)).app U).hom
  change f ((r • x) ⊗ₜ[𝒪.obj.obj U] y) = r • f (x ⊗ₜ[𝒪.obj.obj U] y)
  rw (config := { transparency := .all }) [← TensorProduct.smul_tmul', map_smul]

/-- The canonical bilinear map from two local section modules to sections of their tensor
product sheaf. -/
@[stacks 03L6 "bilinear pure-tensor map on local sections"]
noncomputable def tensorSectionLinear
    (F G : ringedSiteModuleCategory.{u, v, w, w} J 𝒪) (U : Cᵒᵖ) :
    F.val.obj U →ₗ[𝒪.obj.obj U]
      G.val.obj U →ₗ[𝒪.obj.obj U] (tensorObj F G).val.obj U where
  toFun := tensorSectionRight (G := G) 𝒪 U
  map_add' := tensorSectionRight_add (G := G) 𝒪 U
  map_smul' := tensorSectionRight_smul (G := G) 𝒪 U

/-- The bilinear pure-tensor map evaluates to `tensorSection`. -/
@[simp]
theorem tensorSectionLinear_apply
    (F G : ringedSiteModuleCategory.{u, v, w, w} J 𝒪) (U : Cᵒᵖ)
    (x : F.val.obj U) (y : G.val.obj U) :
    tensorSectionLinear 𝒪 F G U x y = tensorSection 𝒪 U x y := rfl

/-- Pure tensor sections commute with restriction maps. -/
theorem tensorSection_map
    {F G : ringedSiteModuleCategory.{u, v, w, w} J 𝒪} {U V : Cᵒᵖ} (i : U ⟶ V)
    (x : F.val.obj U) (y : G.val.obj U) :
    ((tensorObj F G).val.map i).hom (tensorSection 𝒪 U x y) =
      tensorSection 𝒪 V ((F.val.map i).hom x) ((G.val.map i).hom y) := by
  let a := moduleSheafificationUnitToVal 𝒪
    (PresheafOfModules.Monoidal.tensorObj F.val G.val)
  let b := (ModuleSheafification.tensorObjIso 𝒪 F G).inv.val
  exact (PresheafOfModules.naturality_apply b i _).symm.trans
    (congrArg (fun m ↦ b.app V m)
      ((PresheafOfModules.naturality_apply a i _).symm.trans
        (congrArg (fun m ↦ a.app V m)
          (PresheafOfModules.Monoidal.tensorObj_map_tmul i x y))))

/-- Maps out of a sheaf tensor product are determined by pure local tensors. -/
theorem tensorSection_hom_ext
    {F G H : ringedSiteModuleCategory.{u, v, w, w} J 𝒪}
    {f g : tensorObj F G ⟶ H}
    (h : ∀ U (x : F.val.obj U) (y : G.val.obj U),
      f.val.app U (tensorSection 𝒪 U x y) =
        g.val.app U (tensorSection 𝒪 U x y)) : f = g := by
  let e := ModuleSheafification.tensorObjIso 𝒪 F G
  apply (cancel_epi e.inv).mp
  apply (moduleSheafificationHomEquiv 𝒪 _ H).injective
  rw [moduleSheafificationHomEquiv_apply, moduleSheafificationHomEquiv_apply]
  ext U : 1
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  exact h U x y

/-- Threefold sheaf tensor morphisms are determined by iterated pure local tensors.
The inner tensor is locally a sum of pure tensors; it need not be so globally. -/
theorem tensorSection_triple_hom_ext
    {F G H K : ringedSiteModuleCategory.{u, v, w, w} J 𝒪}
    {f g : tensorObj (tensorObj F G) H ⟶ K}
    (h : ∀ U (x : F.val.obj U) (y : G.val.obj U) (z : H.val.obj U),
      f.val.app U (tensorSection 𝒪 U (tensorSection 𝒪 U x y) z) =
        g.val.app U (tensorSection 𝒪 U (tensorSection 𝒪 U x y) z)) : f = g := by
  apply tensorSection_hom_ext 𝒪
  intro U t z
  let q := tensorSectionComparison 𝒪 F G
  letI : PresheafOfModules.IsLocallySurjective J q :=
    tensorSectionComparison_locallySurjective 𝒪 F G
  apply K.isSheaf.isSeparated _ _
    (Presheaf.imageSieve_mem J ((PresheafOfModules.toPresheaf _).map q) t)
  rintro V a ⟨s, hs⟩
  change q.app (Opposite.op V) s = (tensorObj F G).val.map a.op t at hs
  change K.val.map a.op (f.val.app U (tensorSection 𝒪 U t z)) =
    K.val.map a.op (g.val.app U (tensorSection 𝒪 U t z))
  rw [← PresheafOfModules.naturality_apply, ← PresheafOfModules.naturality_apply,
    tensorSection_map, ← hs]
  let z' := H.val.map a.op z
  let f' : TensorProduct (𝒪.obj.obj (Opposite.op V))
      (F.val.obj (Opposite.op V)) (G.val.obj (Opposite.op V)) →ₗ[𝒪.obj.obj (Opposite.op V)]
      K.val.obj (Opposite.op V) := (f.val.app (Opposite.op V)).hom.comp
    (((tensorSectionLinear 𝒪 (tensorObj F G) H (Opposite.op V)).flip z').comp
      (q.app (Opposite.op V)).hom)
  let g' : TensorProduct (𝒪.obj.obj (Opposite.op V))
      (F.val.obj (Opposite.op V)) (G.val.obj (Opposite.op V)) →ₗ[𝒪.obj.obj (Opposite.op V)]
      K.val.obj (Opposite.op V) := (g.val.app (Opposite.op V)).hom.comp
    (((tensorSectionLinear 𝒪 (tensorObj F G) H (Opposite.op V)).flip z').comp
      (q.app (Opposite.op V)).hom)
  have he : f' = g' := by
    apply TensorProduct.ext
    ext x y
    exact h (Opposite.op V) x y z'
  exact DFunLike.congr_fun he s

variable [J.HasSheafCompose (CategoryTheory.forget RingCat.{w})]

/-- The morphism of underlying type-valued sheaves sending a pair of sections to their
pure tensor. -/
noncomputable def tensorSectionUnderlying
    (F G : ringedSiteModuleCategory.{u, v, w, w} J 𝒪) :
    (Sheaf.InternalModule.ToInternal.underlying (ringSheaf J 𝒪)).obj F ⊗
      (Sheaf.InternalModule.ToInternal.underlying (ringSheaf J 𝒪)).obj G ⟶
      (Sheaf.InternalModule.ToInternal.underlying (ringSheaf J 𝒪)).obj (tensorObj F G) where
  hom :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦ tensorSection 𝒪 U p.1 p.2
      naturality := by
        intro U V i
        apply ConcreteCategory.hom_ext
        intro p
        exact (tensorSection_map 𝒪 i p.1 p.2).symm }

omit [J.HasSheafCompose (CategoryTheory.forget RingCat.{w})]

private noncomputable def sectionAdjunction :
    moduleSheafification 𝒪 ⊣ SheafOfModules.forget (ringSheaf J 𝒪) :=
  (moduleSheafificationAdjunction 𝒪).ofNatIsoRight (ValRestriction.natIso 𝒪).symm

private noncomputable local instance sectionLaxMonoidal :
    (SheafOfModules.forget (ringSheaf J 𝒪)).LaxMonoidal :=
  (sectionAdjunction 𝒪).rightAdjointLaxMonoidal

private theorem tensorSectionComparison_eq_μ
    (F G : ringedSiteModuleCategory.{u, v, w, w} J 𝒪) :
    tensorSectionComparison 𝒪 F G =
      Functor.LaxMonoidal.μ (SheafOfModules.forget (ringSheaf J 𝒪)) F G := by
  ext U t
  rfl

private theorem tensorSection_eq_μ
    {F G : ringedSiteModuleCategory.{u, v, w, w} J 𝒪} (U : Cᵒᵖ)
    (x : F.val.obj U) (y : G.val.obj U) :
    tensorSection 𝒪 U x y =
      (Functor.LaxMonoidal.μ (SheafOfModules.forget (ringSheaf J 𝒪)) F G).app U
        (x ⊗ₜ[𝒪.obj.obj U] y) := by
  exact congrArg (fun f ↦ f.app U (x ⊗ₜ[𝒪.obj.obj U] y))
    (tensorSectionComparison_eq_μ 𝒪 F G)

/-- Pure tensor sections are natural in both module-sheaf arguments. -/
theorem tensorSection_naturality
    {F F' G G' : ringedSiteModuleCategory.{u, v, w, w} J 𝒪}
    (f : F ⟶ F') (g : G ⟶ G') (U : Cᵒᵖ)
    (x : F.val.obj U) (y : G.val.obj U) :
    (((tensorHom f g).val.app U).hom) (tensorSection 𝒪 U x y) =
      tensorSection 𝒪 U (((f.val.app U).hom) x) (((g.val.app U).hom) y) := by
  have h := congrArg (fun k ↦ k.app U (x ⊗ₜ[𝒪.obj.obj U] y))
    (Functor.LaxMonoidal.μ_natural (SheafOfModules.forget (ringSheaf J 𝒪)) f g)
  simp only [tensorSection_eq_μ]
  exact h.symm

/-- The monoidal associator identifies the two iterated pure tensor sections. -/
theorem tensorSection_assoc
    {F G H : ringedSiteModuleCategory.{u, v, w, w} J 𝒪} (U : Cᵒᵖ)
    (x : F.val.obj U) (y : G.val.obj U) (z : H.val.obj U) :
    ((((α_ F G H).hom).val.app U).hom)
        (tensorSection 𝒪 U (tensorSection 𝒪 U x y) z) =
      tensorSection 𝒪 U x (tensorSection 𝒪 U y z) := by
  have h := congrArg (fun k ↦ k.app U ((x ⊗ₜ[𝒪.obj.obj U] y) ⊗ₜ[𝒪.obj.obj U] z))
    (Functor.LaxMonoidal.associativity (SheafOfModules.forget (ringSheaf J 𝒪)) F G H)
  simp only [tensorSection_eq_μ]
  exact h

/-- The symmetric braiding swaps the factors of a pure tensor section. -/
theorem tensorSection_braiding
    {F G : ringedSiteModuleCategory.{u, v, w, w} J 𝒪} (U : Cᵒᵖ)
    (x : F.val.obj U) (y : G.val.obj U) :
    ((((β_ F G).hom).val.app U).hom) (tensorSection 𝒪 U x y) =
      tensorSection 𝒪 U y x := by
  let a := sectionAdjunction 𝒪
  let S := moduleSheafification 𝒪
  let V := SheafOfModules.forget (ringSheaf J 𝒪)
  letI : S.Braided :=
    inferInstanceAs (Localization.Monoidal.toMonoidalCategory
      (PresheafOfModules.sheafification (𝟙 (ringSheaf J 𝒪).obj))
      (Tensor.weakEquivalences 𝒪) (Iso.refl _)).Braided
  have hb : Functor.LaxMonoidal.μ V F G ≫ V.map (β_ F G).hom =
      (β_ (V.obj F) (V.obj G)).hom ≫ Functor.LaxMonoidal.μ V G F := by
    change a.homEquiv _ _ _ ≫ V.map (β_ F G).hom =
      (β_ (V.obj F) (V.obj G)).hom ≫ a.homEquiv _ _ _
    rw [← a.homEquiv_naturality_right, ← a.homEquiv_naturality_left]
    congr 1
    rw [Functor.map_braiding S]
    simp only [Category.assoc]
    rw (config := { transparency := .all }) [Functor.Monoidal.μ_δ_assoc,
      BraidedCategory.braiding_naturality]
  have h := congrArg (fun k ↦ k.app U (x ⊗ₜ[𝒪.obj.obj U] y)) hb
  simp only [tensorSection_eq_μ]
  exact h

set_option maxHeartbeats 800000 in
/-- The lax unit on underlying presheaves is the structure-module normalization. -/
private theorem section_ε_comp_unitIso_inv :
    Functor.LaxMonoidal.ε (SheafOfModules.forget (ringSheaf J 𝒪)) ≫
      (unitIsoTensorUnit (J := J) (𝒪 := 𝒪)).inv.val = 𝟙 _ := by
  let a := sectionAdjunction 𝒪
  let S := moduleSheafification 𝒪
  let V := SheafOfModules.forget (ringSheaf J 𝒪)
  have hc : a.counit.app (unitModule J 𝒪) =
      (PresheafOfModules.sheafificationAdjunction
        (𝟙 (ringSheaf J 𝒪).obj)).counit.app (unitModule J 𝒪) := by
    change S.map ((ValRestriction.natIso 𝒪).hom.app (unitModule J 𝒪)) ≫ _ = _
    have hi : (ValRestriction.natIso 𝒪).hom.app (unitModule J 𝒪) = 𝟙 _ := by
      ext U
      rfl
    rw [hi, S.map_id, Category.id_comp]
  change (a.unit.app _ ≫ V.map (Functor.OplaxMonoidal.η S)) ≫
    V.map (Functor.LaxMonoidal.ε S ≫
      (PresheafOfModules.sheafificationAdjunction
        (𝟙 (ringSheaf J 𝒪).obj)).counit.app (unitModule J 𝒪)) = _
  rw [← hc, V.map_comp]
  simp only [Category.assoc]
  rw [← V.map_comp_assoc, Functor.Monoidal.η_ε,
    V.map_id, Category.id_comp]
  exact a.right_triangle_components (unitModule J 𝒪)

/-- The right unitor on a pure section with a structure-module factor is scalar action. -/
theorem tensorSection_rightUnitor
    {F : ringedSiteModuleCategory.{u, v, w, w} J 𝒪} (U : Cᵒᵖ)
    (x : F.val.obj U) (r : 𝒪.obj.obj U) :
    (ρ_ F).hom.val.app U
      (tensorSection 𝒪 U x ((unitIsoTensorUnit (J := J) (𝒪 := 𝒪)).hom.val.app U r)) =
      r • x := by
  have he : (Functor.LaxMonoidal.ε (SheafOfModules.forget (ringSheaf J 𝒪))).app U r =
      (unitIsoTensorUnit (J := J) (𝒪 := 𝒪)).hom.val.app U r := by
    have h := congrArg (fun k ↦ k.app U r) (section_ε_comp_unitIso_inv 𝒪)
    have h' := congrArg ((unitIsoTensorUnit (J := J) (𝒪 := 𝒪)).hom.val.app U) h
    let q := (Functor.LaxMonoidal.ε (SheafOfModules.forget (ringSheaf J 𝒪))).app U r
    have hh := congrArg (fun k ↦ k.val.app U q)
      (unitIsoTensorUnit (J := J) (𝒪 := 𝒪)).inv_hom_id
    exact hh.symm.trans h'
  have h := congrArg (fun k ↦ k.app U (x ⊗ₜ[𝒪.obj.obj U] r))
    (Functor.LaxMonoidal.right_unitality (SheafOfModules.forget (ringSheaf J 𝒪)) F)
  rw [tensorSection_eq_μ, ← he]
  exact h.symm

/-- The left unitor on a pure section with a structure-module factor is scalar action. -/
theorem tensorSection_leftUnitor
    {F : ringedSiteModuleCategory.{u, v, w, w} J 𝒪} (U : Cᵒᵖ)
    (r : 𝒪.obj.obj U) (x : F.val.obj U) :
    (λ_ F).hom.val.app U
      (tensorSection 𝒪 U
        ((unitIsoTensorUnit (J := J) (𝒪 := 𝒪)).hom.val.app U r) x) = r • x := by
  rw [← braiding_rightUnitor]
  change (ρ_ F).hom.val.app U
    ((β_ (𝟙_ _) F).hom.val.app U (tensorSection 𝒪 U _ x)) = _
  rw [tensorSection_braiding, tensorSection_rightUnitor]

/-- Inserting the normalized unit section computes the inverse right unitor. -/
theorem tensorSection_rightUnitor_inv
    {F : ringedSiteModuleCategory.{u, v, w, w} J 𝒪} (U : Cᵒᵖ)
    (x : F.val.obj U) :
    (ρ_ F).inv.val.app U x =
      tensorSection 𝒪 U x
        ((unitIsoTensorUnit (J := J) (𝒪 := 𝒪)).hom.val.app U (1 : 𝒪.obj.obj U)) := by
  let e := (SheafOfModules.evaluation (ringSheaf J 𝒪) U).mapIso (ρ_ F)
  letI : IsIso ((ρ_ F).hom.val.app U) := e.isIso_hom
  apply (ModuleCat.mono_iff_injective ((ρ_ F).hom.val.app U)).mp (inferInstance)
  rw [tensorSection_rightUnitor, one_smul]
  exact congrArg (fun k ↦ k.val.app U x) (ρ_ F).inv_hom_id

end SheafOfModules.RingedSite
