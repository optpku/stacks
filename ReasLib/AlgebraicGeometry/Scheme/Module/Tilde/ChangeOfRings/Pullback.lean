module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.ChangeOfRings.GlobalSections
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Algebra.Homology.Additive

/-!
# Pullback in affine change of rings

Pullback along an affine spectrum map is compared with extension of scalars.  This leaf is
independent of quasicoherent pushforward infrastructure.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.tilde.ChangeOfRings.Pullback

/-- The composite adjunction for affine tilde sheafification followed by pullback. -/
@[stacks 01I9 "tilde-pullback composite adjunction"]
noncomputable def adjunction
    {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map φ) ⊣
      Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor (R := R) :=
  (tilde.adjunction (R := R)).comp (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))

/-- The composite adjunction for extension of scalars followed by affine tilde sheafification. -/
@[stacks 01I9 "extension-of-scalars tilde adjunction"]
noncomputable def extendAdjunction
    {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    ModuleCat.extendScalars φ.hom ⋙ tilde.functor S ⊣
      moduleSpecΓFunctor (R := S) ⋙ ModuleCat.restrictScalars φ.hom :=
  (ModuleCat.extendRestrictScalarsAdj φ.hom).comp (tilde.adjunction (R := S))

/-- The pullback adjunction transported to the restriction-of-scalars right adjoint. -/
@[stacks 01I9 "transported tilde-pullback adjunction"]
noncomputable def restrictAdjunction
    {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map φ) ⊣
      moduleSpecΓFunctor (R := S) ⋙ ModuleCat.restrictScalars φ.hom :=
  (adjunction φ).ofNatIsoRight (ModuleSpecΓ.pushforwardIso φ)

/-- Pullback along `Spec.map φ` canonically commutes with affine tilde sheafification and
extension of scalars. -/
@[stacks 01I9 "pullback"]
noncomputable def iso
    {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map φ) ≅
      ModuleCat.extendScalars φ.hom ⋙ tilde.functor S :=
  (restrictAdjunction φ).leftAdjointUniq (extendAdjunction φ)

/-- Extension of scalars followed by affine tilde sheafification preserves zero morphisms. -/
instance extendTilde_preservesZeroMorphisms
    {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    (ModuleCat.extendScalars.{u, u, u} φ.hom ⋙ tilde.functor S).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_iso (iso φ)

/-- Pullback of complexes of affine tilde sheaves agrees with extension of scalars
followed by degreewise tilde sheafification. -/
noncomputable def mapHomologicalComplexIso
    {R S : CommRingCat.{u}} (φ : R ⟶ S) {ι : Type*} (c : ComplexShape ι) :
    (tilde.functor R).mapHomologicalComplex c ⋙
        (Scheme.Modules.pullback (Spec.map φ)).mapHomologicalComplex c ≅
      (ModuleCat.extendScalars.{u, u, u} φ.hom).mapHomologicalComplex c ⋙
        (tilde.functor S).mapHomologicalComplex c :=
  @NatIso.mapHomologicalComplex _ _ _ _ _ _ _ _ _
    (inferInstance : (tilde.functor R ⋙
      Scheme.Modules.pullback (Spec.map φ)).PreservesZeroMorphisms)
    (extendTilde_preservesZeroMorphisms φ) (iso φ) c

/-- The hom component of `iso` is the mate of the extension-of-scalars unit. -/
@[simp, stacks 01I9 "pullback change-of-rings hom mate"]
theorem hom_app_homEquiv
    {R S : CommRingCat.{u}} (φ : R ⟶ S) (M : ModuleCat R) :
    (restrictAdjunction φ).homEquiv _ _ ((iso φ).hom.app M) =
      (extendAdjunction φ).unit.app M := by
  exact Adjunction.homEquiv_leftAdjointUniq_hom_app
    (restrictAdjunction φ) (extendAdjunction φ) M

/-- The inverse component of `iso` is the mate of the transported pullback unit. -/
@[simp, stacks 01I9 "pullback change-of-rings inverse mate"]
theorem inv_app_homEquiv
    {R S : CommRingCat.{u}} (φ : R ⟶ S) (M : ModuleCat R) :
    (extendAdjunction φ).homEquiv _ _ ((iso φ).inv.app M) =
      (restrictAdjunction φ).unit.app M := by
  exact Adjunction.homEquiv_leftAdjointUniq_hom_app
    (extendAdjunction φ) (restrictAdjunction φ) M

set_option backward.isDefEq.respectTransparency false in
/-- Global sections of affine pullback, with inverse obtained from the tilde counit. -/
noncomputable def sectionsIso {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (F : (Spec R).Modules) [F.IsQuasicoherent] :
    (ModuleCat.extendScalars φ.hom).obj ((moduleSpecΓFunctor (R := R)).obj F) ≅
      (moduleSpecΓFunctor (R := S)).obj ((Scheme.Modules.pullback (Spec.map φ)).obj F) := by
  letI : IsIso F.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent F
  exact (tilde.toTildeΓNatIso (R := S)).app _ ≪≫
    ((moduleSpecΓFunctor (R := S)).mapIso
      ((iso φ).app ((moduleSpecΓFunctor (R := R)).obj F))).symm ≪≫
    (moduleSpecΓFunctor (R := S)).mapIso
      ((Scheme.Modules.pullback (Spec.map φ)).mapIso (asIso F.fromTildeΓ))

set_option backward.isDefEq.respectTransparency false in
/-- A unit-mate identity extends across the tilde counit by the triangle identity.
Keeping this calculation abstract avoids reducing the implementation of affine sections. -/
private theorem unit_of_mate
    {C₀ C₁ C₂ C₃ : Type*} [Category C₀] [Category C₁] [Category C₂] [Category C₃]
    {L : C₀ ⥤ C₁} {G : C₁ ⥤ C₀} {P : C₁ ⥤ C₂} {Q : C₂ ⥤ C₁}
    {H : C₂ ⥤ C₃} {K : C₃ ⥤ C₀}
    (a : L ⊣ G) (b : P ⊣ Q) (z : Q ⋙ G ≅ H ⋙ K) (F : C₁) (N : C₃)
    (u : G.obj F ⟶ K.obj N) (v : N ⟶ H.obj (P.obj (L.obj (G.obj F))))
    (h : u ≫ K.map v = a.unit.app (G.obj F) ≫
      G.map (b.unit.app (L.obj (G.obj F))) ≫ z.hom.app (P.obj (L.obj (G.obj F)))) :
    u ≫ K.map (v ≫ H.map (P.map (a.counit.app F))) =
      G.map (b.unit.app F) ≫ z.hom.app (P.obj F) := by
  erw [K.map_comp, ← Category.assoc, h]
  simp only [Category.assoc]
  erw [← z.hom.naturality (P.map (a.counit.app F))]
  simp only [Functor.comp_map]
  erw [← G.map_comp_assoc, ← b.unit.naturality (a.counit.app F)]
  simp only [Functor.id_map, G.map_comp, ← Category.assoc]
  erw [a.right_triangle_components, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The affine section isomorphism is the mate of the actual pullback unit. -/
theorem sectionsIso_unit {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (F : (Spec R).Modules) [F.IsQuasicoherent] :
    (ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app
        ((moduleSpecΓFunctor (R := R)).obj F) ≫
      (ModuleCat.restrictScalars φ.hom).map (sectionsIso φ F).hom =
    (moduleSpecΓFunctor (R := R)).map
        ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app F) ≫
      (ModuleSpecΓ.pushforwardIso φ).hom.app
        ((Scheme.Modules.pullback (Spec.map φ)).obj F) := by
  let G := moduleSpecΓFunctor (R := R)
  let H := moduleSpecΓFunctor (R := S)
  let P := Scheme.Modules.pullback (Spec.map φ)
  let Q := Scheme.Modules.pushforward (Spec.map φ)
  let E := ModuleCat.extendScalars φ.hom
  let D := ModuleCat.restrictScalars φ.hom
  let a := tilde.adjunction (R := R)
  let b := Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)
  let c := ModuleCat.extendRestrictScalarsAdj φ.hom
  let d := tilde.adjunction (R := S)
  let z := ModuleSpecΓ.pushforwardIso φ
  have h := inv_app_homEquiv φ (G.obj F)
  rw [Adjunction.homEquiv_unit] at h
  change (c.comp d).unit.app (G.obj F) ≫ D.map (H.map ((iso φ).inv.app (G.obj F))) =
    (a.comp b).unit.app (G.obj F) ≫ z.hom.app (P.obj ((tilde.functor R).obj (G.obj F))) at h
  rw [Adjunction.comp_unit_app, Adjunction.comp_unit_app] at h
  let v := d.unit.app (E.obj (G.obj F)) ≫ H.map ((iso φ).inv.app (G.obj F))
  have hv : c.unit.app (G.obj F) ≫ D.map v =
      a.unit.app (G.obj F) ≫ G.map (b.unit.app ((tilde.functor R).obj (G.obj F))) ≫
        z.hom.app (P.obj ((tilde.functor R).obj (G.obj F))) := by
    dsimp only [v]
    rw [D.map_comp, ← Category.assoc]
    exact h
  have ht := unit_of_mate a b z F (E.obj (G.obj F)) (c.unit.app (G.obj F)) v hv
  simpa only [sectionsIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Functor.mapIso_inv, Iso.app_hom, Iso.app_inv, asIso_hom, Category.assoc,
    v, d, tilde.adjunction, c, a, G, H, P, Q, E, D, b, z,
    Functor.id_obj, Functor.comp_obj, Scheme.Modules.fromTildeΓNatTrans,
    ModuleCat.extendScalars] using ht

set_option backward.isDefEq.respectTransparency false in
/-- On the extension-of-scalars generator the affine comparison is pullback of sections. -/
@[simp] theorem sectionsIso_hom_one_tmul {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (F : (Spec R).Modules) [F.IsQuasicoherent]
    (m : (moduleSpecΓFunctor (R := R)).obj F) :
    (sectionsIso φ F).hom
      ((ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app _ m) =
      (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app F).app ⊤) m := by
  exact ConcreteCategory.congr_hom (sectionsIso_unit φ F) m

end AlgebraicGeometry.tilde.ChangeOfRings.Pullback
