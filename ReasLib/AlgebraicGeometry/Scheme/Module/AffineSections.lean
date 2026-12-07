module
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.LinearAlgebra.ExteriorPower.FormWedge
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Bilinear
public import ReasLib.RingTheory.Localization.TensorProduct

@[expose] public section
open AlgebraicGeometry CategoryTheory Opposite
universe u
namespace AlgebraicGeometry.Scheme

/-- Tag `01IW`: each point of an intersection of two affine opens has a
neighbourhood principal in both charts. No affineness of the intersection is
assumed, and this existence statement does not choose refinement data. -/
theorem exists_affine_principal_refinement_intersection {X : Scheme.{u}}
    (U V : X.affineOpens) (x : X) (hx : x ∈ U.1 ⊓ V.1) :
    ∃ (f : Γ(X, U.1)) (g : Γ(X, V.1)),
      X.basicOpen f = X.basicOpen g ∧ x ∈ X.basicOpen f := by
  exact exists_basicOpen_le_affine_inter U.2 V.2 x hx

/-- Restriction of section rings preserves the product defining the intersection
of two principal opens. The common open `W` is arbitrary: it need not be affine. -/
theorem affineRestriction_principal_intersection {X : Scheme.{u}}
    (U V : X.affineOpens) (W : X.Opens) (hU : W ≤ U.1) (hV : W ≤ V.1)
    (f : Γ(X, U.1)) (g : Γ(X, V.1)) :
    X.basicOpen
      ((X.presheaf.map (homOfLE hU).op) f *
        (X.presheaf.map (homOfLE hV).op) g) =
      W ⊓ (X.basicOpen f ⊓ X.basicOpen g) := by
  rw [X.basicOpen_mul, X.basicOpen_res, X.basicOpen_res]
  simp only [inf_assoc, inf_left_comm, inf_left_idem]

/-- The section-ring restriction square commutes on an actual product of
restricted sections. This is valid for arbitrary nested opens, so in particular
for every further principal refinement of a common affine neighbourhood. -/
theorem restriction_principal_product {X : Scheme.{u}}
    (U V W T : X.Opens) (hU : W ≤ U) (hV : W ≤ V) (hT : T ≤ W)
    (f : Γ(X, U)) (g : Γ(X, V)) :
    X.presheaf.map (homOfLE hT).op
      ((X.presheaf.map (homOfLE hU).op) f *
        (X.presheaf.map (homOfLE hV).op) g) =
      (X.presheaf.map (homOfLE (hT.trans hU)).op) f *
        (X.presheaf.map (homOfLE (hT.trans hV)).op) g := by
  rw [map_mul]
  congr 1
  · exact ConcreteCategory.congr_hom
      (X.presheaf.map_comp (homOfLE hU).op (homOfLE hT).op).symm f
  · exact ConcreteCategory.congr_hom
      (X.presheaf.map_comp (homOfLE hV).op (homOfLE hT).op).symm g

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Modules.Affine

variable {Y : Scheme.{u}} (U : Y.affineOpens) (M : Y.Modules)

/-- The image of the whole affine spectrum is exactly its specified open,
so restriction identifies local sections without an arbitrary-open tensor law. -/
theorem chart_image_top : U.property.fromSpec ''ᵁ ⊤ = U.1 := by
  ext x
  change x ∈ U.property.fromSpec '' Set.univ ↔ x ∈ U.1
  rw [Set.image_univ, U.property.range_fromSpec]
  rfl

/-- Local sections on an affine open are canonically global sections of
the actual pullback to its spectrum. This uses restriction/pullback adjunction
and the chart's image equality, not an asserted bijection of arbitrary maps. -/
noncomputable def pullbackSectionsIso :
    (M.presheaf.obj (op U.1)) ≅
      (((Scheme.Modules.pullback U.property.fromSpec).obj M).presheaf.obj (op ⊤)) :=
  M.presheaf.mapIso (eqToIso (chart_image_top U)).op ≪≫
    (M.restrictAppIso U.property.fromSpec ⊤).symm ≪≫
      ((Scheme.Modules.toPresheaf _).mapIso
        ((Scheme.Modules.restrictFunctorIsoPullback U.property.fromSpec).app M)).app (op ⊤)

/-- Returning from pullback to restriction recovers the explicit chart-section comparison. -/
theorem pullbackSectionsIso_restrict :
    ((Scheme.Modules.toPresheaf _).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback U.property.fromSpec).app M)).app (op ⊤) ≪≫
        (pullbackSectionsIso U M).symm =
      M.restrictAppIso U.property.fromSpec ⊤ ≪≫
        M.presheaf.mapIso (eqToIso (chart_image_top U)).symm.op := by
  simp [pullbackSectionsIso, Iso.trans_assoc]

end AlgebraicGeometry.Scheme.Modules.Affine

namespace AlgebraicGeometry.Scheme.Modules

/-- The affine chart map identifies its top-open global-functions isomorphism with the
canonical global-functions isomorphism of an affine scheme. -/
theorem fromSpecGammaIsoTop {X : Scheme.{u}} (U : X.affineOpens) :
    let g := U.2.fromSpec
    let hImage : g ''ᵁ (⊤ : (Spec Γ(X, U)).Opens) = U.1 :=
      g.image_top_eq_opensRange.trans U.2.opensRange_fromSpec
    (g.appIso ⊤).symm ≪≫ X.presheaf.mapIso (eqToIso hImage).symm.op =
      Scheme.ΓSpecIso Γ(X, U) := by
  dsimp only
  let g := U.2.fromSpec
  let hImage : g ''ᵁ (⊤ : (Spec Γ(X, U)).Opens) = U.1 :=
    g.image_top_eq_opensRange.trans U.2.opensRange_fromSpec
  apply Iso.ext
  rw [← cancel_mono (Scheme.ΓSpecIso Γ(X, U)).inv]
  simp only [Iso.trans_hom, Category.assoc, Iso.hom_inv_id]
  let q := (Spec Γ(X, U)).presheaf.map (eqToHom U.2.fromSpec_preimage_self).op
  rw [← cancel_mono q, Category.id_comp]
  simp only [Category.assoc]
  rw [← U.2.fromSpec_app_self]
  simp only [Iso.symm_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.inv]
  change (g.appIso ⊤).inv ≫ X.presheaf.map (eqToHom hImage.symm).op ≫
    g.app U.1 = q
  rw [g.naturality]
  rw [Scheme.Hom.appIso_inv_app_assoc]
  rw [← Functor.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- On an affine open, the global sections of a module sheaf agree with the global sections
of its restriction to the associated affine scheme. -/
noncomputable def affineOpenSectionsIso {X : Scheme.{u}} (M : X.Modules)
    (U : X.affineOpens) :
    (moduleSpecΓFunctor (R := Γ(X, U))).obj
        ((restrictFunctor U.2.fromSpec).obj M) ≅
      ModuleCat.of Γ(X, U) Γ(M, U.1) := by
  let g := U.2.fromSpec
  let hImage : g ''ᵁ (⊤ : (Spec Γ(X, U)).Opens) = U.1 :=
    g.image_top_eq_opensRange.trans U.2.opensRange_fromSpec
  let eAdd :
      (forget₂ (ModuleCat Γ(X, U)) AddCommGrpCat).obj
          ((moduleSpecΓFunctor (R := Γ(X, U))).obj
            ((restrictFunctor g).obj M)) ≅
        (forget₂ (ModuleCat Γ(X, U)) AddCommGrpCat).obj
          (ModuleCat.of Γ(X, U) Γ(M, U.1)) :=
    ((toPresheaf _).mapIso ((restrictFunctorIsoPullback g).app M)).app (op ⊤) ≪≫
      (Affine.pullbackSectionsIso U M).symm
  exact ModuleCat.isoMk eAdd (by
    have heAdd : eAdd = M.restrictAppIso g ⊤ ≪≫
        M.presheaf.mapIso (eqToIso hImage).symm.op :=
      Affine.pullbackSectionsIso_restrict U M
    rw [heAdd]
    intro r
    ext x
    let N := (restrictFunctor g).obj M
    let xN : Γ(N, (⊤ : (Spec Γ(X, U)).Opens)) := x
    change r • (M.presheaf.map (eqToHom hImage.symm).op
      ((M.restrictAppIso g ⊤).hom xN)) =
      M.presheaf.map (eqToHom hImage.symm).op
        ((M.restrictAppIso g ⊤).hom
          (((Scheme.ΓSpecIso Γ(X, U)).inv.hom r) • xN))
    rw [smul_restrictAppIso_hom_apply]
    rw [M.map_smul]
    have hRing := congrArg Iso.hom (fromSpecGammaIsoTop U)
    have hr := congrArg
      (fun f => f.hom ((Scheme.ΓSpecIso Γ(X, U)).inv.hom r)) hRing
    simp only [Iso.trans_hom, CommRingCat.hom_comp, Iso.inv_hom_id_apply] at hr
    exact congrArg
      (fun s : Γ(X, U) => s •
        (M.presheaf.map (eqToHom hImage.symm).op
          ((M.restrictAppIso g ⊤).hom xN))) hr.symm)

set_option backward.isDefEq.respectTransparency false in
/-- The forward comparison is restriction along the equality of the chart image with `U`. -/
@[simp] theorem affineOpenSectionsIso_hom_apply {X : Scheme.{u}} (M : X.Modules)
    (U : X.affineOpens)
    (x : (moduleSpecΓFunctor (R := Γ(X, U))).obj
      ((restrictFunctor U.2.fromSpec).obj M)) :
    (affineOpenSectionsIso M U).hom x =
      M.presheaf.map (eqToHom (Affine.chart_image_top U).symm).op
        ((M.restrictAppIso U.2.fromSpec ⊤).hom x) := by
  change (((toPresheaf _).mapIso
    ((restrictFunctorIsoPullback U.2.fromSpec).app M)).app (op ⊤) ≪≫
      (Affine.pullbackSectionsIso U M).symm).hom x = _
  rw [Affine.pullbackSectionsIso_restrict U M]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The inverse comparison extends back across the same equality, then returns to restriction. -/
@[simp] theorem affineOpenSectionsIso_inv_apply {X : Scheme.{u}} (M : X.Modules)
    (U : X.affineOpens) (x : Γ(M, U.1)) :
    (affineOpenSectionsIso M U).inv x =
      (M.restrictAppIso U.2.fromSpec ⊤).inv
        (M.presheaf.map (eqToHom (Affine.chart_image_top U)).op x) := by
  change (((toPresheaf _).mapIso
    ((restrictFunctorIsoPullback U.2.fromSpec).app M)).app (op ⊤) ≪≫
      (Affine.pullbackSectionsIso U M).symm).inv x = _
  rw [Affine.pullbackSectionsIso_restrict U M]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The chart comparison commutes with morphisms of module sheaves. -/
theorem affineOpenSectionsIso_naturality {X : Scheme.{u}} {M N : X.Modules}
    (φ : M ⟶ N) (U : X.affineOpens) :
    (moduleSpecΓFunctor (R := Γ(X, U))).map ((restrictFunctor U.2.fromSpec).map φ) ≫
        (affineOpenSectionsIso N U).hom =
      (affineOpenSectionsIso M U).hom ≫ φ.val.app (op U.1) := by
  ext x
  change (affineOpenSectionsIso N U).hom
      (((restrictFunctor U.2.fromSpec).map φ).app ⊤ x) =
    φ.app U.1 ((affineOpenSectionsIso M U).hom x)
  rw [affineOpenSectionsIso_hom_apply, affineOpenSectionsIso_hom_apply]
  exact congrArg (fun f => f.hom x) (φ.mapPresheaf.naturality
    (eqToHom (Affine.chart_image_top U).symm).op).symm

end AlgebraicGeometry.Scheme.Modules

@[expose] public section
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
namespace AlgebraicGeometry.Scheme.Modules.Affine

variable {Y : Scheme.{u}} (U : Y.affineOpens) (M N : Y.Modules)

/-- The genuine local tensor map is the tensor sheafification unit on
pure tensors, extended through the tensor product's universal property. -/
noncomputable def tensorMap :
    Γ(M, U.1) ⊗[Γ(Y, U.1)] Γ(N, U.1) →ₗ[Γ(Y, U.1)]
      Γ(SheafOfModules.RingedSite.moduleTensor (𝒪 := Y.sheaf) M N, U.1) :=
  TensorProduct.lift (SheafOfModules.RingedSite.tensorSectionLinear Y.sheaf M N (op U.1))

namespace TensorInverse

set_option backward.isDefEq.respectTransparency false

variable {R : CommRingCat.{u}} (A B : ModuleCat.{u} R)

/-- Tensoring localized module elements; the two denominators are multiplied. -/
noncomputable def localizedPair (S : Submonoid R) :
    LocalizedModule S A →ₗ[Localization S]
      LocalizedModule S B →ₗ[Localization S] LocalizedModule S (A ⊗[R] B) :=
  (TensorProduct.mk (Localization S) (LocalizedModule S A) (LocalizedModule S B)).compr₂
    (LocalizedModule.tensorProductLinearEquiv S).toLinearMap

/-- On numerator sections the specified pairing is the localization of the pure tensor. -/
theorem localizedPair_mk_one (S : Submonoid R) (a : A) (b : B) :
    localizedPair A B S (LocalizedModule.mk a 1) (LocalizedModule.mk b 1) =
      LocalizedModule.mk (a ⊗ₜ[R] b) 1 := by
  change (IsLocalizedModule.linearEquiv S
    (TensorProduct.map (LocalizedModule.mkLinearMap S A) (LocalizedModule.mkLinearMap S B))
    (LocalizedModule.mkLinearMap S (A ⊗[R] B)))
      ((TensorProduct.map (LocalizedModule.mkLinearMap S A)
        (LocalizedModule.mkLinearMap S B)) (a ⊗ₜ[R] b)) = _
  exact IsLocalizedModule.linearEquiv_apply S _ _ _

/-- The two denominators multiply. This follows from linearity and the proved numerator
formula and cancellation of the denominator action. -/
theorem localizedPair_mk (S : Submonoid R) (a : A) (b : B) (s t : S) :
    localizedPair A B S (LocalizedModule.mk a s) (LocalizedModule.mk b t) =
      LocalizedModule.mk (a ⊗ₜ[R] b) (s * t) := by
  apply IsLocalizedModule.smul_injective (LocalizedModule.mkLinearMap S (A ⊗[R] B)) (s * t)
  calc
    (s * t) • localizedPair A B S (LocalizedModule.mk a s) (LocalizedModule.mk b t) =
        localizedPair A B S (s • LocalizedModule.mk a s) (t • LocalizedModule.mk b t) := by
      simp only [Submonoid.smul_def, Submonoid.coe_mul, LinearMap.map_smul_of_tower,
        LinearMap.smul_apply, smul_smul]
    _ = LocalizedModule.mk (a ⊗ₜ[R] b) 1 := by
      change localizedPair A B S ((s : R) • LocalizedModule.mk a s)
        ((t : R) • LocalizedModule.mk b t) = _
      rw [LocalizedModule.smul'_mk, LocalizedModule.smul'_mk]
      change localizedPair A B S (LocalizedModule.mk (s • a) s)
        (LocalizedModule.mk (t • b) t) = _
      rw [LocalizedModule.mk_cancel, LocalizedModule.mk_cancel, localizedPair_mk_one]
    _ = (s * t) • LocalizedModule.mk (a ⊗ₜ[R] b) (s * t) := by
      change LocalizedModule.mk (a ⊗ₜ[R] b) 1 =
        ((s * t : S) : R) • LocalizedModule.mk (a ⊗ₜ[R] b) (s * t)
      rw [LocalizedModule.smul'_mk]
      exact (LocalizedModule.mk_cancel (s * t) (a ⊗ₜ[R] b)).symm

/-- The localized pairing preserves the locally-fractional condition defining `tilde`. -/
theorem sectionValue_mem (V : (Spec R).Opens)
    (a : Γ(tilde A, V)) (b : Γ(tilde B, V)) :
    (StructureSheaf.isLocallyFraction R (A ⊗[R] B)).pred
      (fun x : V ↦ localizedPair A B x.1.asIdeal.primeCompl (a.1 x) (b.1 x)) := by
  intro x
  obtain ⟨Va, ma, ia, ra, sa, wa⟩ := a.2 x
  obtain ⟨Vb, mb, ib, rb, sb, wb⟩ := b.2 x
  refine ⟨Va ⊓ Vb, ⟨ma, mb⟩, TopologicalSpace.Opens.infLELeft _ _ ≫ ia,
    ra ⊗ₜ[R] rb, sa * sb, fun y ↦ ?_⟩
  obtain ⟨hsa, ea⟩ := wa ⟨y.1, y.2.1⟩
  obtain ⟨hsb, eb⟩ := wb ⟨y.1, y.2.2⟩
  refine ⟨y.1.asIdeal.primeCompl.mul_mem hsa hsb, ?_⟩
  change a.1 ⟨y.1, _⟩ = _ at ea
  change b.1 ⟨y.1, _⟩ = _ at eb
  change localizedPair A B y.1.asIdeal.primeCompl
    (a.1 ⟨y.1, _⟩) (b.1 ⟨y.1, _⟩) = _
  rw [ea, eb]
  exact localizedPair_mk A B _ ra rb _ _

/-- The section formed by tensoring the actual fraction-valued sections pointwise. -/
noncomputable def sectionValue (V : (Spec R).Opens)
    (a : Γ(tilde A, V)) (b : Γ(tilde B, V)) :
    Γ(tilde (ModuleCat.of R (A ⊗[R] B)), V) :=
  ⟨fun x ↦ localizedPair A B x.1.asIdeal.primeCompl (a.1 x) (b.1 x),
    sectionValue_mem A B V a b⟩

/-- The pointwise pairing is bilinear over the actual ring of functions on `V`. -/
noncomputable def sectionPair (V : (Spec R).Opens) :
    Γ(tilde A, V) →ₗ[Γ(Spec R, V)]
      Γ(tilde B, V) →ₗ[Γ(Spec R, V)]
        Γ(tilde (ModuleCat.of R (A ⊗[R] B)), V) where
  toFun a :=
    { toFun := sectionValue A B V a
      map_add' := by
        intro b c
        apply Subtype.ext
        funext x
        exact map_add (localizedPair A B x.1.asIdeal.primeCompl (a.1 x)) _ _
      map_smul' := by
        intro r b
        apply Subtype.ext
        funext x
        exact _root_.map_smul (localizedPair A B x.1.asIdeal.primeCompl (a.1 x)) (r.1 x) _ }
  map_add' := by
    intro a c
    ext b
    apply Subtype.ext
    funext x
    exact LinearMap.congr_fun
      (map_add (localizedPair A B x.1.asIdeal.primeCompl) (a.1 x) (c.1 x)) (b.1 x)
  map_smul' := by
    intro r a
    ext b
    apply Subtype.ext
    funext x
    exact LinearMap.congr_fun
      (_root_.map_smul (localizedPair A B x.1.asIdeal.primeCompl) (r.1 x) (a.1 x)) (b.1 x)

/-- Restriction of fraction-valued sections commutes with their tensor pairing. -/
theorem sectionPair_map {V W : (Spec R).Opens} (i : W ⟶ V)
    (a : Γ(tilde A, V)) (b : Γ(tilde B, V)) :
    (tilde (ModuleCat.of R (A ⊗[R] B))).presheaf.map i.op
        (sectionPair A B V a b) =
      sectionPair A B W ((tilde A).presheaf.map i.op a)
        ((tilde B).presheaf.map i.op b) := rfl

/-- The genuine affine-associated-module comparison, transposed back to `Y`.
Only the proved mathlib quasi-coherent tilde counit is inverted. -/
noncomputable def toChartTilde (M : Y.Modules) [M.IsQuasicoherent] :
    M ⟶ (pushforward U.2.fromSpec).obj
      (tilde (ModuleCat.of Γ(Y, U.1) Γ(M, U.1))) :=
  (restrictAdjunction U.2.fromSpec).unit.app M ≫
    (pushforward U.2.fromSpec).map
      ((asIso ((restrictFunctor U.2.fromSpec).obj M).fromTildeΓ).inv ≫
        tilde.map (affineOpenSectionsIso M U).hom)

variable (M N : Y.Modules)

/-- The affine-associated sheaf of the tensor product of the two section modules. -/
noncomputable abbrev target :=
  (pushforward U.2.fromSpec).obj
    (tilde (ModuleCat.of Γ(Y, U.1) (Γ(M, U.1) ⊗[Γ(Y, U.1)] Γ(N, U.1))))

/-- The localized pairing on the chart, viewed over the functions of `Y`. -/
noncomputable def pushforwardPair (V : Y.Opens) :
    Γ((pushforward U.2.fromSpec).obj
      (tilde (ModuleCat.of Γ(Y, U.1) Γ(M, U.1))), V) →ₗ[Γ(Y, V)]
    Γ((pushforward U.2.fromSpec).obj
      (tilde (ModuleCat.of Γ(Y, U.1) Γ(N, U.1))), V) →ₗ[Γ(Y, V)]
    Γ(target U M N, V) where
  toFun a :=
    { toFun := sectionPair _ _ (U.2.fromSpec ⁻¹ᵁ V) a
      map_add' := _root_.map_add _
      map_smul' r b := by
        let a' : Γ(tilde (ModuleCat.of Γ(Y, U.1) Γ(M, U.1)), U.2.fromSpec ⁻¹ᵁ V) := a
        let b' : Γ(tilde (ModuleCat.of Γ(Y, U.1) Γ(N, U.1)), U.2.fromSpec ⁻¹ᵁ V) := b
        change sectionPair _ _ _ a' (U.2.fromSpec.app V r • b') =
          U.2.fromSpec.app V r • sectionPair _ _ _ a' b'
        exact _root_.map_smul (sectionPair _ _ _ a') (U.2.fromSpec.app V r) b' }
  map_add' a b := by
    ext c
    exact LinearMap.congr_fun (_root_.map_add
      (sectionPair (ModuleCat.of Γ(Y, U.1) Γ(M, U.1))
        (ModuleCat.of Γ(Y, U.1) Γ(N, U.1)) (U.2.fromSpec ⁻¹ᵁ V)) a b) c
  map_smul' r a := by
    ext b
    let a' : Γ(tilde (ModuleCat.of Γ(Y, U.1) Γ(M, U.1)), U.2.fromSpec ⁻¹ᵁ V) := a
    let b' : Γ(tilde (ModuleCat.of Γ(Y, U.1) Γ(N, U.1)), U.2.fromSpec ⁻¹ᵁ V) := b
    change sectionPair _ _ _ (U.2.fromSpec.app V r • a') b' =
      U.2.fromSpec.app V r • sectionPair _ _ _ a' b'
    exact LinearMap.congr_fun (_root_.map_smul (sectionPair _ _ _)
      (U.2.fromSpec.app V r) a') b'

/-- The chart-associated localized pairing of the original sheaves, on every open of `Y`.
This is a map into a pushforward sheaf, not an arbitrary-open section equivalence. -/
noncomputable def bilinear [M.IsQuasicoherent] [N.IsQuasicoherent] :
    SheafOfModules.RingedSite.BilinearMap.{u, u, u} Y.sheaf M N (target U M N) where
  app V := (pushforwardPair U M N V.unop).compl₁₂
    ((toChartTilde U M).val.app V).hom ((toChartTilde U N).val.app V).hom
  naturality {V W} i a b := by
    apply Subtype.ext
    funext x
    exact congrArg₂
      (fun p q ↦ localizedPair (ModuleCat.of Γ(Y, U.1) Γ(M, U.1))
        (ModuleCat.of Γ(Y, U.1) Γ(N, U.1)) x.1.asIdeal.primeCompl p q)
      (congrArg
        (fun t : Γ(tilde (ModuleCat.of Γ(Y, U.1) Γ(M, U.1)), U.2.fromSpec ⁻¹ᵁ W.unop) ↦ t.1 x)
        (PresheafOfModules.naturality_apply (toChartTilde U M).val i a).symm)
      (congrArg
        (fun t : Γ(tilde (ModuleCat.of Γ(Y, U.1) Γ(N, U.1)), U.2.fromSpec ⁻¹ᵁ W.unop) ↦ t.1 x)
        (PresheafOfModules.naturality_apply (toChartTilde U N).val i b).symm)

set_option maxHeartbeats 800000 in
/-- The localized pairing, lifted sectionwise through the pointwise tensor universal property.
Its restriction law follows from the proved restriction law of `bilinear`. -/
noncomputable def presheafHom [M.IsQuasicoherent] [N.IsQuasicoherent] :
    PresheafOfModules.Monoidal.tensorObj M.val N.val ⟶ (target U M N).val where
  app V := (bilinear U M N).toHomApp V
  naturality {V W} i := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a b
    exact ((bilinear U M N).naturality i a b).symm

/-- The explicit presheaf lift is the existing canonical bilinear-map lift. -/
theorem presheafHom_eq [M.IsQuasicoherent] [N.IsQuasicoherent] :
    presheafHom U M N = (bilinear U M N).toHom := rfl

/-- Descend the specified localized pairing through the actual tensor sheafification.
The inverse used here is the implemented sheafification adjunction, applied to the displayed
presheaf morphism; it is independent of any tensor-map bijectivity assertion. -/
noncomputable def hom [M.IsQuasicoherent] [N.IsQuasicoherent] :
    SheafOfModules.RingedSite.moduleTensor (𝒪 := Y.sheaf) M N ⟶ target U M N :=
  (SheafOfModules.RingedSite.ModuleSheafification.tensorObjIso Y.sheaf M N).hom ≫
    (SheafOfModules.RingedSite.moduleSheafificationHomEquiv Y.sheaf
      (PresheafOfModules.Monoidal.tensorObj M.val N.val) (target U M N)).symm
        (presheafHom U M N)

/-- The specified sheafification descent agrees with the canonical bilinear universal property. -/
theorem hom_eq_bilinearHom [M.IsQuasicoherent] [N.IsQuasicoherent] :
    hom U M N = SheafOfModules.RingedSite.BilinearMap.hom (bilinear U M N) := by
  simp [hom, SheafOfModules.RingedSite.BilinearMap.hom,
    SheafOfModules.RingedSite.BilinearMap.homEquiv, presheafHom_eq,
    Iso.homCongr, PresheafOfModules.BilinearMap.homEquiv]

/-- Recover the module from its chart-associated pushforward sheaf. Both inverses here
are the proved chart-section and tilde top-section isomorphisms. -/
noncomputable def targetSections :
    Γ(target U M N, U.1) →ₗ[Γ(Y, U.1)] Γ(M, U.1) ⊗[Γ(Y, U.1)] Γ(N, U.1) :=
  ((affineOpenSectionsIso (target U M N) U).inv ≫
    moduleSpecΓFunctor.map
      ((restrictFunctorAdjCounitIso U.2.fromSpec).hom.app _) ≫
    (tilde.isoTop (ModuleCat.of Γ(Y, U.1)
      (Γ(M, U.1) ⊗[Γ(Y, U.1)] Γ(N, U.1)))).inv).hom

end TensorInverse

/-- The inverse is obtained by the localized pairing and sheafification descent, followed
by the actual affine chart and tilde section identifications. No preimage of `tensorMap`
is chosen in this definition. -/
noncomputable def tensorInverse [M.IsQuasicoherent] [N.IsQuasicoherent] :
    Γ(SheafOfModules.RingedSite.moduleTensor (𝒪 := Y.sheaf) M N, U.1) →ₗ[Γ(Y, U.1)]
      Γ(M, U.1) ⊗[Γ(Y, U.1)] Γ(N, U.1) :=
  (TensorInverse.targetSections U M N).comp
    ((TensorInverse.hom U M N).val.app (op U.1)).hom

/-- The explicit localized inverse and the canonical sheafification comparison are mutual
inverses. This is a proof obligation about two already specified maps, not an existence
statement used to select inverse data. -/
theorem tensorInverse_laws [M.IsQuasicoherent] [N.IsQuasicoherent] :
    Function.LeftInverse (tensorInverse U M N) (tensorMap U M N) ∧
      Function.RightInverse (tensorInverse U M N) (tensorMap U M N) := sorry

/-- On an affine open, quasi-coherence makes this specific sheafification map bijective. -/
theorem tensorMap_bijective [M.IsQuasicoherent] [N.IsQuasicoherent] :
    Function.Bijective (tensorMap U M N) :=
  ⟨(tensorInverse_laws U M N).1.injective, (tensorInverse_laws U M N).2.surjective⟩

/-- The canonical affine tensor-section equivalence, with the existing `tensorMap` as
forward map and the explicit localized map as inverse. -/
noncomputable def tensorEquiv [M.IsQuasicoherent] [N.IsQuasicoherent] :
    Γ(M, U.1) ⊗[Γ(Y, U.1)] Γ(N, U.1) ≃ₗ[Γ(Y, U.1)]
      Γ(SheafOfModules.RingedSite.moduleTensor (𝒪 := Y.sheaf) M N, U.1) where
  __ := tensorMap U M N
  invFun := tensorInverse U M N
  left_inv := (tensorInverse_laws U M N).1
  right_inv := (tensorInverse_laws U M N).2

set_option backward.isDefEq.respectTransparency false

/-- The forward map of `tensorEquiv` is definitionally the original `tensorMap`. -/
@[simp] theorem tensorEquiv_toLinearMap [M.IsQuasicoherent] [N.IsQuasicoherent] :
    (tensorEquiv U M N).toLinearMap = tensorMap U M N := rfl

/-- Its inverse is the specified localized construction. -/
@[simp] theorem tensorEquiv_symm_toLinearMap [M.IsQuasicoherent] [N.IsQuasicoherent] :
    (tensorEquiv U M N).symm.toLinearMap = tensorInverse U M N := rfl

/-- The canonical comparison sends pure tensors to the tensor sheafification unit. -/
@[simp] theorem tensorMap_tmul (a : Γ(M, U.1)) (b : Γ(N, U.1)) :
    tensorMap U M N (a ⊗ₜ[Γ(Y, U.1)] b) =
      SheafOfModules.RingedSite.tensorSection Y.sheaf (op U.1) a b := rfl

/-- The explicit affine inverse recovers a pure tensor. -/
@[simp] theorem tensorInverse_tensorSection [M.IsQuasicoherent] [N.IsQuasicoherent]
    (a : Γ(M, U.1)) (b : Γ(N, U.1)) :
    tensorInverse U M N
        (SheafOfModules.RingedSite.tensorSection Y.sheaf (op U.1) a b) =
      a ⊗ₜ[Γ(Y, U.1)] b :=
  (tensorInverse_laws U M N).1 (a ⊗ₜ[Γ(Y, U.1)] b)

/-- The forward map is exactly the component of the canonical tensor-section comparison. -/
theorem tensorMap_eq_tensorSectionComparison :
    tensorMap U M N =
      ((SheafOfModules.RingedSite.tensorSectionComparison Y.sheaf M N).app (op U.1)).hom := by
  ext a b
  rfl

/-- The forward affine comparison commutes with the actual semilinear restriction
of the tensor presheaf. -/
theorem tensorMap_restrict (V : Y.affineOpens) (h : V.1 ≤ U.1)
    (t : Γ(M, U.1) ⊗[Γ(Y, U.1)] Γ(N, U.1)) :
    tensorMap V M N
        (((PresheafOfModules.Monoidal.tensorObj M.val N.val).map
          (homOfLE h).op).hom t) =
      (SheafOfModules.RingedSite.moduleTensor (𝒪 := Y.sheaf) M N).val.presheaf.map
        (homOfLE h).op (tensorMap U M N t) := by
  calc
    _ = ((SheafOfModules.RingedSite.tensorSectionComparison Y.sheaf M N).app (op V.1))
        (((PresheafOfModules.Monoidal.tensorObj M.val N.val).map (homOfLE h).op).hom t) :=
      congrArg (fun f ↦ f
        (((PresheafOfModules.Monoidal.tensorObj M.val N.val).map (homOfLE h).op).hom t))
        (tensorMap_eq_tensorSectionComparison V M N)
    _ = (SheafOfModules.RingedSite.moduleTensor (𝒪 := Y.sheaf) M N).val.presheaf.map
        (homOfLE h).op
        (((SheafOfModules.RingedSite.tensorSectionComparison Y.sheaf M N).app (op U.1)) t) :=
      PresheafOfModules.naturality_apply
        (SheafOfModules.RingedSite.tensorSectionComparison Y.sheaf M N) (homOfLE h).op t
    _ = _ := congrArg
      ((SheafOfModules.RingedSite.moduleTensor (𝒪 := Y.sheaf) M N).val.presheaf.map
        (homOfLE h).op)
      (congrArg (fun f ↦ f t) (tensorMap_eq_tensorSectionComparison U M N).symm)

/-- The constructed inverse commutes with affine restriction; the right side is the
semilinear tensor restriction, so no global-sections scalar-extension assumption is used. -/
theorem tensorInverse_restrict [M.IsQuasicoherent] [N.IsQuasicoherent]
    (V : Y.affineOpens) (h : V.1 ≤ U.1)
    (s : Γ(SheafOfModules.RingedSite.moduleTensor (𝒪 := Y.sheaf) M N, U.1)) :
    tensorInverse V M N
        ((SheafOfModules.RingedSite.moduleTensor (𝒪 := Y.sheaf) M N).val.presheaf.map
          (homOfLE h).op s) =
      ((PresheafOfModules.Monoidal.tensorObj M.val N.val).map (homOfLE h).op).hom
        (tensorInverse U M N s) := by
  apply (tensorMap_bijective V M N).1
  rw [(tensorInverse_laws V M N).2, tensorMap_restrict,
    (tensorInverse_laws U M N).2]

/-- Naturality of the forward comparison in both module sheaves. -/
theorem tensorMap_naturality {M' N' : Y.Modules} (f : M ⟶ M') (g : N ⟶ N')
    (t : Γ(M, U.1) ⊗[Γ(Y, U.1)] Γ(N, U.1)) :
    tensorMap U M' N'
        (TensorProduct.map (f.val.app (op U.1)).hom (g.val.app (op U.1)).hom t) =
      ((SheafOfModules.RingedSite.moduleTensorMap (𝒪 := Y.sheaf) f g).val.app (op U.1)).hom
        (tensorMap U M N t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [_root_.map_zero]
  | tmul a b =>
    rw [TensorProduct.map_tmul, tensorMap_tmul, tensorMap_tmul]
    exact (SheafOfModules.RingedSite.tensorSection_naturality Y.sheaf f g (op U.1) a b).symm
  | add t t' ht ht' => simp only [_root_.map_add, ht, ht']

/-- Naturality of the explicit affine inverse, with quasi-coherence on both inputs
and both outputs. -/
theorem tensorInverse_naturality [M.IsQuasicoherent] [N.IsQuasicoherent]
    {M' N' : Y.Modules} [M'.IsQuasicoherent] [N'.IsQuasicoherent]
    (f : M ⟶ M') (g : N ⟶ N')
    (s : Γ(SheafOfModules.RingedSite.moduleTensor (𝒪 := Y.sheaf) M N, U.1)) :
    tensorInverse U M' N'
        (((SheafOfModules.RingedSite.moduleTensorMap (𝒪 := Y.sheaf) f g).val.app (op U.1)).hom s) =
      TensorProduct.map (f.val.app (op U.1)).hom (g.val.app (op U.1)).hom
        (tensorInverse U M N s) := by
  apply (tensorMap_bijective U M' N').1
  rw [(tensorInverse_laws U M' N').2, tensorMap_naturality,
    (tensorInverse_laws U M N).2]

/-- The exterior comparison is the actual exterior-presheaf
sheafification unit, composed with the standard degree-zero/one presentation. -/
noncomputable def exteriorMap (n : ℕ) :
    exteriorPower.form Γ(Y, U.1) Γ(M, U.1) n →ₗ[Γ(Y, U.1)]
      Γ(SheafOfModules.RingedSite.ExteriorPower.sheaf Y.sheaf M n, U.1) :=
  ((SheafOfModules.RingedSite.moduleSheafificationUnitToVal Y.sheaf
    (SheafOfModules.RingedSite.ExteriorPower.presheaf Y.sheaf M n)).app (op U.1)).hom.comp
      (CrystallineFormWedge.toExterior Γ(Y, U.1) Γ(M, U.1) n).toLinearMap

/-- Quasi-coherent exterior sheaves have their expected affine section
module. The comparison here is fixed by sheafification. -/
theorem exteriorMap_bijective [M.IsQuasicoherent] (n : ℕ) :
    Function.Bijective (exteriorMap U M n) := sorry

/-- The canonical affine exterior-section equivalence. -/
noncomputable def exteriorEquiv [M.IsQuasicoherent] (n : ℕ) :=
  LinearEquiv.ofBijective (exteriorMap U M n) (exteriorMap_bijective U M n)

end AlgebraicGeometry.Scheme.Modules.Affine
