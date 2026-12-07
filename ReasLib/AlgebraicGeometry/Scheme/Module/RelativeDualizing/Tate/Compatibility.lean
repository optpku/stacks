module

public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.Determinant
public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.Determinant.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing.TraceSection
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.Flat

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme.Hom.Tate

open PerfectDerived.TorNegOneZero
open scoped AlgebraicGeometry Algebra.DualModule TensorProduct TensorProduct.Right

/-- The finite/open model on an affine part of an open base change. The map to the
new target is the fixed tensor-product map, rather than a chosen identification. -/
def affineBaseChangePresentation
    {A B A' B' : CommRingCat.{u}} {φ : A ⟶ B} {ψ : A' ⟶ B'}
    (P : Algebra.RelativeDualizingModule.Presentation φ)
    (a : A ⟶ A') (b : B ⟶ B') (comm : φ ≫ b = a ≫ ψ)
    (hopen : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (P.restrictionTarget a b comm)))) :
    Algebra.RelativeDualizingModule.Presentation ψ :=
  letI := P.toFinite.hom.toAlgebra
  letI := a.hom.toAlgebra
  { finiteModel := CommRingCat.of (A' ⊗[A] P.finiteModel)
    toFinite := CommRingCat.ofHom (algebraMap A' _)
    toTarget := CommRingCat.ofHom (P.restrictionTarget a b comm)
    fac := P.restriction_fac a b comm
    finite := P.restriction_finite a
    openImmersion := hopen }

/-- A presentation of the pullback of a relative dualizing sheaf as a relative dualizing
sheaf on an open pullback square, anchored by the ring-level base-change formula. -/
structure DualizingPullback.{v}
    {X' X Y' Y : Scheme.{v}}
    (b : Y' ⟶ Y) (f' : Y' ⟶ X') (f : Y ⟶ X) (a : X' ⟶ X)
    (sq : CommSq b f' f a) [IsOpenImmersion (pullback.lift b f' sq.w)]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [IsLocallyNoetherian X'] [IsLocallyNoetherian Y']
    [LocallyQuasiFinite f] [Syntomic f]
    [LocallyQuasiFinite f'] [Syntomic f']
    (W : f.RelativeDualizingSheaf) where
  /-- The relative dualizing sheaf structure on the pulled-back module. -/
  model : f'.RelativeDualizingSheaf
  /-- Its underlying module is the pullback of the source relative dualizing module. -/
  module_eq : model.module.obj = (Scheme.Modules.pullback b).obj W.module.obj
  /-- On every affine part of the square, pullback is the finite-dual base-change
  formula φ ↦ (s ⊗ c ↦ s · a(φ(c))), followed by restriction to the new target.
  Values on these tensor generators determine the entire affine identification. -/
  affine_baseChange : ∀ (U : X.affineOpens) (V : Y.affineOpens)
    (hVU : V ≤ f ⁻¹ᵁ U)
    (U' : X'.affineOpens) (V' : Y'.affineOpens) (hV'U' : V' ≤ f' ⁻¹ᵁ U')
    (ha : U' ≤ a ⁻¹ᵁ U) (hb : V' ≤ b ⁻¹ᵁ V)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU))
    (comm : f.appLE U V hVU ≫ b.appLE V V' hb =
      a.appLE U U' ha ≫ f'.appLE U' V' hV'U')
    (hopen : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (P.restrictionTarget (a.appLE U U' ha) (b.appLE V V' hb) comm)))),
    letI := P.toFinite.hom.toAlgebra
    letI := P.toTarget.hom.toAlgebra
    letI := (a.appLE U U' ha).hom.toAlgebra
    let Q := affineBaseChangePresentation P (a.appLE U U' ha) (b.appLE V V' hb) comm hopen
    letI := (algebraMap Γ(X', U') (Γ(X', U') ⊗[Γ(X, U)] P.finiteModel)).toAlgebra
    letI : Algebra (Γ(X', U') ⊗[Γ(X, U)] P.finiteModel) Γ(Y', V') :=
      (P.restrictionTarget (a.appLE U U' ha) (b.appLE V V' hb) comm).toAlgebra
    ∀ (l : Module.Dual Γ(X, U) P.finiteModel) (x : Γ(Y, V)),
      (model.sectionIso U' V' hV'U' Q).hom
        ((eqToIso module_eq.symm).hom.val.app (Opposite.op V'.1)
          (((Scheme.Modules.pullback b).obj W.module.obj).val.map (homOfLE hb).op
            (((Scheme.Modules.pullbackPushforwardAdjunction b).unit.app W.module.obj).val.app
              (Opposite.op V.1) ((W.sectionIso U V hVU P).inv (l ⊗ₜ[P.finiteModel] x))))) =
        (Algebra.RelativeDualizingModule.Presentation.baseChangeFunctional
          Γ(X, U) Γ(X', U') P.finiteModel l) ⊗ₜ[Γ(X', U') ⊗[Γ(X, U)] P.finiteModel]
            (b.appLE V V' hb).hom x
  /-- Pullback of a trace section is a trace section in the presented affine model. -/
  pullback_trace : ∀ (τ : (W.module.obj).sections), W.IsTraceSection τ →
    model.IsTraceSection
      (SheafOfModules.sectionsMap (eqToIso module_eq.symm).hom
        (RingedSpace.Hom.pullbackSections b.toShHom τ))

namespace DualizingPullback

/-- Construct a presented relative-dualizing pullback from its full affine model and the
identification of its underlying module, anchored by finite-dual base change. -/
def of
    {X' X Y' Y : Scheme.{u}}
    (b : Y' ⟶ Y) (f' : Y' ⟶ X') (f : Y ⟶ X) (a : X' ⟶ X)
    (sq : CommSq b f' f a) [IsOpenImmersion (pullback.lift b f' sq.w)]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [IsLocallyNoetherian X'] [IsLocallyNoetherian Y']
    [LocallyQuasiFinite f] [Syntomic f]
    [LocallyQuasiFinite f'] [Syntomic f']
    (W : f.RelativeDualizingSheaf) (model : f'.RelativeDualizingSheaf)
    (module_eq : model.module.obj = (Scheme.Modules.pullback b).obj W.module.obj)
    (affine_baseChange : ∀ (U : X.affineOpens) (V : Y.affineOpens)
    (hVU : V ≤ f ⁻¹ᵁ U)
    (U' : X'.affineOpens) (V' : Y'.affineOpens) (hV'U' : V' ≤ f' ⁻¹ᵁ U')
    (ha : U' ≤ a ⁻¹ᵁ U) (hb : V' ≤ b ⁻¹ᵁ V)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU))
    (comm : f.appLE U V hVU ≫ b.appLE V V' hb =
      a.appLE U U' ha ≫ f'.appLE U' V' hV'U')
    (hopen : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (P.restrictionTarget (a.appLE U U' ha) (b.appLE V V' hb) comm)))),
    letI := P.toFinite.hom.toAlgebra
    letI := P.toTarget.hom.toAlgebra
    letI := (a.appLE U U' ha).hom.toAlgebra
    let Q := affineBaseChangePresentation P (a.appLE U U' ha) (b.appLE V V' hb) comm hopen
    letI := (algebraMap Γ(X', U') (Γ(X', U') ⊗[Γ(X, U)] P.finiteModel)).toAlgebra
    letI : Algebra (Γ(X', U') ⊗[Γ(X, U)] P.finiteModel) Γ(Y', V') :=
      (P.restrictionTarget (a.appLE U U' ha) (b.appLE V V' hb) comm).toAlgebra
    ∀ (l : Module.Dual Γ(X, U) P.finiteModel) (x : Γ(Y, V)),
      (model.sectionIso U' V' hV'U' Q).hom
        ((eqToIso module_eq.symm).hom.val.app (Opposite.op V'.1)
          (((Scheme.Modules.pullback b).obj W.module.obj).val.map (homOfLE hb).op
            (((Scheme.Modules.pullbackPushforwardAdjunction b).unit.app W.module.obj).val.app
              (Opposite.op V.1) ((W.sectionIso U V hVU P).inv (l ⊗ₜ[P.finiteModel] x))))) =
        (Algebra.RelativeDualizingModule.Presentation.baseChangeFunctional
          Γ(X, U) Γ(X', U') P.finiteModel l) ⊗ₜ[Γ(X', U') ⊗[Γ(X, U)] P.finiteModel]
            (b.appLE V V' hb).hom x)
    (pullback_trace : ∀ (τ : (W.module.obj).sections), W.IsTraceSection τ →
      model.IsTraceSection
        (SheafOfModules.sectionsMap (eqToIso module_eq.symm).hom
          (RingedSpace.Hom.pullbackSections b.toShHom τ))) :
    DualizingPullback b f' f a sq W :=
  ⟨model, module_eq, affine_baseChange, pullback_trace⟩

/-- The canonical module isomorphism underlying a presented relative-dualizing pullback. -/
def moduleIso
    {X' X Y' Y : Scheme.{u}}
    {b : Y' ⟶ Y} {f' : Y' ⟶ X'} {f : Y ⟶ X} {a : X' ⟶ X}
    {sq : CommSq b f' f a} [IsOpenImmersion (pullback.lift b f' sq.w)]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [IsLocallyNoetherian X'] [IsLocallyNoetherian Y']
    [LocallyQuasiFinite f] [Syntomic f]
    [LocallyQuasiFinite f'] [Syntomic f']
    {W : f.RelativeDualizingSheaf} (B : DualizingPullback b f' f a sq W) :
    (Scheme.Modules.pullback b).obj W.module.obj ≅ (B.model.module).obj :=
  eqToIso B.module_eq.symm

/-- The module comparison of a presented pullback is induced by its underlying equality. -/
theorem moduleIso_eq
    {X' X Y' Y : Scheme.{u}}
    {b : Y' ⟶ Y} {f' : Y' ⟶ X'} {f : Y ⟶ X} {a : X' ⟶ X}
    {sq : CommSq b f' f a} [IsOpenImmersion (pullback.lift b f' sq.w)]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [IsLocallyNoetherian X'] [IsLocallyNoetherian Y']
    [LocallyQuasiFinite f] [Syntomic f]
    [LocallyQuasiFinite f'] [Syntomic f']
    {W : f.RelativeDualizingSheaf} (B : DualizingPullback b f' f a sq W) :
    B.moduleIso = eqToIso B.module_eq.symm := rfl

/-- Relative dualizing sheaves admit a presentation on every open pullback square whose
affine charts are given by finite-dual base change and whose trace section is pulled back. -/
theorem nonempty
    {X' X Y' Y : Scheme.{u}}
    (b : Y' ⟶ Y) (f' : Y' ⟶ X') (f : Y ⟶ X) (a : X' ⟶ X)
    (sq : CommSq b f' f a) [IsOpenImmersion (pullback.lift b f' sq.w)]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [IsLocallyNoetherian X'] [IsLocallyNoetherian Y']
    [LocallyQuasiFinite f] [Syntomic f]
    [LocallyQuasiFinite f'] [Syntomic f']
    (W : f.RelativeDualizingSheaf) :
    Nonempty (DualizingPullback b f' f a sq W) := sorry

end DualizingPullback

/-- A relative-dualizing base-change isomorphism is canonical when, after the presented
pullback identification, it preserves every affine identification and restriction transition. -/
def IsDualizingBaseChangeIso
    {X' X Y' Y : Scheme.{u}}
    {b : Y' ⟶ Y} {f' : Y' ⟶ X'} {f : Y ⟶ X} {a : X' ⟶ X}
    {sq : CommSq b f' f a} [IsOpenImmersion (pullback.lift b f' sq.w)]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [IsLocallyNoetherian X'] [IsLocallyNoetherian Y']
    [LocallyQuasiFinite f] [Syntomic f]
    [LocallyQuasiFinite f'] [Syntomic f']
    {W : f.RelativeDualizingSheaf} (B : DualizingPullback b f' f a sq W)
    (W' : f'.RelativeDualizingSheaf)
    (eω : (Scheme.Modules.pullback b).obj W.module.obj ≅ W'.module.obj) : Prop :=
  RelativeDualizingSheaf.Compatible f' B.model W' (B.moduleIso.symm ≪≫ eω)

/-- Canonical relative-dualizing base-change isomorphisms are exactly those compatible with
all affine presentation identifications and restriction transitions. -/
theorem isDualizingBaseChangeIso_iff
    {X' X Y' Y : Scheme.{u}}
    {b : Y' ⟶ Y} {f' : Y' ⟶ X'} {f : Y ⟶ X} {a : X' ⟶ X}
    {sq : CommSq b f' f a} [IsOpenImmersion (pullback.lift b f' sq.w)]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [IsLocallyNoetherian X'] [IsLocallyNoetherian Y']
    [LocallyQuasiFinite f] [Syntomic f]
    [LocallyQuasiFinite f'] [Syntomic f']
    {W : f.RelativeDualizingSheaf} (B : DualizingPullback b f' f a sq W)
    (W' : f'.RelativeDualizingSheaf)
    (eω : (Scheme.Modules.pullback b).obj W.module.obj ≅ W'.module.obj) :
    IsDualizingBaseChangeIso B W' eω ↔
      RelativeDualizingSheaf.Compatible f' B.model W' (B.moduleIso.symm ≪≫ eω) := Iff.rfl

/-- A presented relative-dualizing pullback has a unique comparison with any other relative
dualizing sheaf that is compatible with all affine presentation data. -/
theorem existsUniqueDualizingBaseChangeIso
    {X' X Y' Y : Scheme.{u}}
    {b : Y' ⟶ Y} {f' : Y' ⟶ X'} {f : Y ⟶ X} {a : X' ⟶ X}
    {sq : CommSq b f' f a} [IsOpenImmersion (pullback.lift b f' sq.w)]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [IsLocallyNoetherian X'] [IsLocallyNoetherian Y']
    [LocallyQuasiFinite f] [Syntomic f]
    [LocallyQuasiFinite f'] [Syntomic f']
    {W : f.RelativeDualizingSheaf} (B : DualizingPullback b f' f a sq W)
    (W' : f'.RelativeDualizingSheaf) :
    ∃! eω : (Scheme.Modules.pullback b).obj W.module.obj ≅ W'.module.obj,
      IsDualizingBaseChangeIso B W' eω := sorry

/-- A canonical presentation-compatible dualizing comparison carries the pulled-back trace
section to the target trace section. -/
theorem IsDualizingBaseChangeIso.maps_trace
    {X' X Y' Y : Scheme.{u}}
    {b : Y' ⟶ Y} {f' : Y' ⟶ X'} {f : Y ⟶ X} {a : X' ⟶ X}
    {sq : CommSq b f' f a} [IsOpenImmersion (pullback.lift b f' sq.w)]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [IsLocallyNoetherian X'] [IsLocallyNoetherian Y']
    [LocallyQuasiFinite f] [Syntomic f]
    [LocallyQuasiFinite f'] [Syntomic f']
    {W : f.RelativeDualizingSheaf} (B : DualizingPullback b f' f a sq W)
    (W' : f'.RelativeDualizingSheaf)
    (τ : (W.module.obj).sections) (τ' : (W'.module.obj).sections)
    (hτ : W.IsTraceSection τ) (hτ' : W'.IsTraceSection τ')
    (eω : (Scheme.Modules.pullback b).obj W.module.obj ≅ W'.module.obj)
    (heω : IsDualizingBaseChangeIso B W' eω) :
    SheafOfModules.sectionsMap eω.hom
      (RingedSpace.Hom.pullbackSections b.toShHom τ) = τ' := by
  apply RelativeDualizingSheaf.IsTraceSection.eq W' ?_ hτ'
  have h := B.pullback_trace τ hτ
  change B.model.IsTraceSection
    (SheafOfModules.sectionsMap B.moduleIso.hom
      (RingedSpace.Hom.pullbackSections b.toShHom τ)) at h
  have hmap := RelativeDualizingSheaf.IsTraceSection.map h
    (B.moduleIso.symm ≪≫ eω) heω
  have hcomp : B.moduleIso.hom ≫ (B.moduleIso.symm ≪≫ eω).hom = eω.hom := by
    change B.moduleIso.hom ≫ (B.moduleIso.inv ≫ eω.hom) = eω.hom
    rw [← Category.assoc, B.moduleIso.hom_inv_id, Category.id_comp]
  have hs := congrArg
    (fun g ↦ SheafOfModules.sectionsMap g (RingedSpace.Hom.pullbackSections b.toShHom τ))
    hcomp
  exact Eq.mp (congrArg (fun s ↦ W'.IsTraceSection s) hs) hmap

end Scheme.Hom.Tate
end AlgebraicGeometry
