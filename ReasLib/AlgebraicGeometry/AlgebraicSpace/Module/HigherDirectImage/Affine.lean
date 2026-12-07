module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine.Locality
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.HigherDirectImage.EtaleBaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeComparison.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.SpacesEtale
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Equivalence
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.Affine

/-!
# Higher direct images along affine morphisms

Positive-degree higher direct images of quasi-coherent modules along affine morphisms vanish.
The degreewise comparison with ordinary pushforward in degree zero has specified maps in
both directions: the usual derived-functor comparison in degree zero, and zero maps in
positive degrees. In particular, its inverse data do not require selecting an isomorphism
from a vanishing statement.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

noncomputable section

universe u

-- Local instance justification (defeq pin): `HasInjectiveResolutions` and `higherDirectImage` pin the Abelian-induced `Preadditive`/`HasZeroMorphisms` instances for defeq of `higherDirectImage`.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- Compute a higher direct image on any specified injective resolution. -/
def higherDirectImageResolutionIso (f : X ⟶ Y)
    [Abelian X.Modules] [Abelian Y.Modules] [HasInjectiveResolutions X.Modules]
    (ℱ : X.Modules) (I : InjectiveResolution ℱ) (i : ℕ) :
    higherDirectImage f ℱ i ≅
      (HomologicalComplex.homologyFunctor Y.Modules (ComplexShape.up ℕ) i).obj
        (((pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) :=
  I.isoRightDerivedObj (pushforward f) i

/-- The resolution comparison retains the specified cochain map on higher direct images. -/
theorem higherDirectImageResolutionIso_hom_naturality (f : X ⟶ Y)
    [Abelian X.Modules] [Abelian Y.Modules] [HasInjectiveResolutions X.Modules]
    {ℱ 𝒢 : X.Modules} (φ : ℱ ⟶ 𝒢) (I : InjectiveResolution ℱ)
    (J : InjectiveResolution 𝒢) (ψ : I.cocomplex ⟶ J.cocomplex)
    (hψ : I.ι.f 0 ≫ ψ.f 0 = φ ≫ J.ι.f 0) (i : ℕ) :
    higherDirectImageMap f φ i ≫ (higherDirectImageResolutionIso f 𝒢 J i).hom =
      (higherDirectImageResolutionIso f ℱ I i).hom ≫
        ((pushforward f).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
          HomologicalComplex.homologyFunctor Y.Modules (ComplexShape.up ℕ) i).map ψ :=
  InjectiveResolution.isoRightDerivedObj_hom_naturality φ I J ψ hψ (pushforward f) i

/-- Degree zero of higher direct image is ordinary pushforward. No affineness or
quasi-coherence hypothesis is needed. -/
def higherDirectImageZeroIso (f : X ⟶ Y)
    [Abelian X.Modules] [Abelian Y.Modules] [HasInjectiveResolutions X.Modules]
    (ℱ : X.Modules) : higherDirectImage f ℱ 0 ≅ (pushforward f).obj ℱ :=
  (pushforward f).rightDerivedZeroIsoSelf.app ℱ

/-- The inverse in degree zero is the specified derived-functor comparison. -/
@[simp] theorem higherDirectImageZeroIso_inv (f : X ⟶ Y)
    [Abelian X.Modules] [Abelian Y.Modules] [HasInjectiveResolutions X.Modules]
    (ℱ : X.Modules) :
    (higherDirectImageZeroIso f ℱ).inv = (pushforward f).toRightDerivedZero.app ℱ := rfl

/-- Ordinary pushforward placed in degree zero, with zero in positive degrees. -/
def pushforwardInDegree (f : X ⟶ Y) [Abelian Y.Modules] (i : ℕ) :
    X.Modules ⥤ Y.Modules :=
  match i with
  | 0 => pushforward f
  | _ + 1 => (Functor.const X.Modules).obj (0 : Y.Modules)

/-- The degreewise comparison from higher direct image to ordinary pushforward in degree
zero. Its positive-degree components are the unique maps to zero. -/
def higherDirectImageComparison (f : X ⟶ Y)
    [Abelian X.Modules] [Abelian Y.Modules] [HasInjectiveResolutions X.Modules]
    (ℱ : X.Modules) (i : ℕ) :
    higherDirectImage f ℱ i ⟶ (pushforwardInDegree f i).obj ℱ :=
  match i with
  | 0 => (higherDirectImageZeroIso f ℱ).hom
  | _ + 1 => 0

/-- The specified reverse comparison: the derived-functor unit in degree zero and the
zero map in every positive degree. It is inverse to `higherDirectImageComparison` for
quasi-coherent coefficients along an affine morphism. The map itself needs neither
hypothesis and is constructed without a vanishing or invertibility certificate. -/
def higherDirectImageInverse (f : X ⟶ Y)
    [Abelian X.Modules] [Abelian Y.Modules] [HasInjectiveResolutions X.Modules]
    (ℱ : X.Modules) (i : ℕ) :
    (pushforwardInDegree f i).obj ℱ ⟶ higherDirectImage f ℱ i :=
  match i with
  | 0 => (pushforward f).toRightDerivedZero.app ℱ
  | _ + 1 => 0

@[simp] theorem higherDirectImageComparison_zero (f : X ⟶ Y)
    [Abelian X.Modules] [Abelian Y.Modules] [HasInjectiveResolutions X.Modules]
    (ℱ : X.Modules) :
    higherDirectImageComparison f ℱ 0 = (higherDirectImageZeroIso f ℱ).hom := rfl

@[simp] theorem higherDirectImageInverse_zero (f : X ⟶ Y)
    [Abelian X.Modules] [Abelian Y.Modules] [HasInjectiveResolutions X.Modules]
    (ℱ : X.Modules) :
    higherDirectImageInverse f ℱ 0 = (pushforward f).toRightDerivedZero.app ℱ := rfl

@[simp] theorem higherDirectImageComparison_succ (f : X ⟶ Y)
    [Abelian X.Modules] [Abelian Y.Modules] [HasInjectiveResolutions X.Modules]
    (ℱ : X.Modules) (i : ℕ) : higherDirectImageComparison f ℱ (i + 1) = 0 := rfl

@[simp] theorem higherDirectImageInverse_succ (f : X ⟶ Y)
    [Abelian X.Modules] [Abelian Y.Modules] [HasInjectiveResolutions X.Modules]
    (ℱ : X.Modules) (i : ℕ) : higherDirectImageInverse f ℱ (i + 1) = 0 := rfl

/-- The forward comparison commutes with coefficient morphisms in every degree. -/
theorem higherDirectImageComparison_naturality (f : X ⟶ Y)
    [Abelian X.Modules] [Abelian Y.Modules] [HasInjectiveResolutions X.Modules]
    {ℱ 𝒢 : X.Modules} (φ : ℱ ⟶ 𝒢) (i : ℕ) :
    higherDirectImageMap f φ i ≫ higherDirectImageComparison f 𝒢 i =
      higherDirectImageComparison f ℱ i ≫ (pushforwardInDegree f i).map φ := by
  cases i with
  | zero => exact (pushforward f).rightDerivedZeroIsoSelf.hom.naturality φ
  | succ i => exact (isZero_zero Y.Modules).eq_of_tgt _ _

/-- The reverse comparison commutes with coefficient morphisms in every degree. -/
theorem higherDirectImageInverse_naturality (f : X ⟶ Y)
    [Abelian X.Modules] [Abelian Y.Modules] [HasInjectiveResolutions X.Modules]
    {ℱ 𝒢 : X.Modules} (φ : ℱ ⟶ 𝒢) (i : ℕ) :
    (pushforwardInDegree f i).map φ ≫ higherDirectImageInverse f 𝒢 i =
      higherDirectImageInverse f ℱ i ≫ higherDirectImageMap f φ i := by
  cases i with
  | zero => exact (pushforward f).toRightDerivedZero.naturality φ
  | succ i => exact (isZero_zero Y.Modules).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
/-- Affine vanishing on represented schemes, transported through the native small étale
comparison. Essential surjectivity is eliminated only into this proposition. -/
theorem higherDirectImage_isZero_of_isAffineHom {U V : Over S}
    (h : U ⟶ V) [IsAffineHom h.left]
    [HasInjectiveResolutions (ofOver U).Modules]
    (M : (ofOver U).Modules) [M.IsQuasicoherent] (i : ℕ) (hi : 0 < i) :
    IsZero (higherDirectImage (ofOverMap h) M i) := by
  letI : HasInjectiveResolutions U.left.Modules :=
    SheafOfModules.LargeSite.injectiveResolutions _ U.left.ringCatSheaf
  let N := (SchemeEtaleModules.toScheme U).obj M
  have hN : ((SchemeEtaleModules.fromScheme U).obj N).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent _).prop_of_iso
      ((SchemeEtaleModules.equivalence U).unitIso.app M)
      (inferInstance : M.IsQuasicoherent)
  haveI : N.IsQuasicoherent := (SchemeEtaleModules.isQuasicoherent_iff N).mp hN
  obtain ⟨F, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (Scheme.AssociatedModule.smallFunctor .etale U.left) ⟨N, inferInstance⟩
  let eM : (SchemeEtaleModules.fromScheme U).obj
      (Scheme.AssociatedModule.small .etale U.left F.obj) ≅ M :=
    (SchemeEtaleModules.fromScheme U).mapIso
        ((SheafOfModules.isQuasicoherent _).ι.mapIso e) ≪≫
      (SchemeEtaleModules.equivalence U).unitIso.symm.app M
  let H := RingedSpace.Hom.higherDirectImageModule h.left.toShHom F.obj i
  have hH : IsZero H :=
    Scheme.higherDirectImageModule_isZero_of_isAffineHom h.left F.obj i hi
  let Q : Scheme.QCoh V.left := ⟨H, inferInstance⟩
  have hQ : IsZero Q := IsZero.of_full_of_faithful_of_isZero
    (Scheme.QCoh.inclusion V.left) Q hH
  have hSmall : IsZero (Scheme.AssociatedModule.smallCarrierUniverseLift .etale V.left H) :=
    (Scheme.Etale.Small.ModuleUniverseComparison.carrierLift V.left).map_isZero
      ((SheafOfModules.isQuasicoherent _).ι.map_isZero
        ((Scheme.AssociatedModule.smallFunctor .etale V.left).map_isZero hQ))
  obtain ⟨c⟩ := Scheme.AssociatedModule.higherDirectImage_isomorphic_smallEtale
    h.left F.obj i
  have hLift : IsZero ((Scheme.Etale.Small.ModuleUniverseComparison.carrierLift V.left).obj
      ((SchemeEtaleModules.toScheme V).obj (higherDirectImage (ofOverMap h) M i))) :=
    hSmall.of_iso
      ((Scheme.Etale.Small.ModuleUniverseComparison.carrierLift V.left).mapIso
          ((SchemeEtaleModules.toScheme V).mapIso
            ((higherDirectImageFunctor (ofOverMap h) i).mapIso eM.symm)) ≪≫
        SchemeEtaleModules.nativeAssociatedCarrierHigherDirectImageIsoResolution h i F.obj
          (injectiveResolution _) ≪≫ c)
  have hNative : IsZero ((SchemeEtaleModules.toScheme V).obj
      (higherDirectImage (ofOverMap h) M i)) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    ext A x
    have hx := congrArg (fun a ↦ (a.val.app A).hom (ULift.up x))
      (hLift.eq_of_src (𝟙 _) 0)
    exact ULift.up_injective hx
  exact IsZero.of_full_of_faithful_of_isZero (SchemeEtaleModules.toScheme V) _ hNative

set_option backward.isDefEq.respectTransparency false in
/-- Positive-degree higher direct images of a quasi-coherent module along an affine morphism of
algebraic spaces vanish. This is checked on every étale scheme chart by represented base
change and the affine vanishing theorem for schemes. -/
theorem higherDirectImage_isZero_of_affine (f : X ⟶ Y) [Affine f]
    [Abelian X.Modules] [Abelian Y.Modules] [HasInjectiveResolutions X.Modules]
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] (i : ℕ) (hi : 0 < i) :
    IsZero (higherDirectImage f ℱ i) := by
  let ha := ((Affine.iff_representableAffine f).mp inferInstance).2
  have hchart (V : smallEtaleSite Y) :
      IsZero ((@restrictFunctor S (ofOver V.left) Y V.hom V.prop).obj
        (higherDirectImage f ℱ i)) := by
    letI : Etale (X := ofOver V.left) (Y := Y) V.hom := V.prop
    let hr := ha.rep
    haveI : IsAffineHom (hr.snd V.hom).left := ha.property_snd V.hom
    have hz := higherDirectImage_isZero_of_isAffineHom (hr.snd V.hom)
      (restrict ℱ (representablePullbackFst hr V.hom)) i hi
    exact hz.of_iso (higherDirectImageEtaleBaseChangeIso
      (representablePullback_isPullback hr V.hom) ℱ i)
  haveI : IsIso (0 : higherDirectImage f ℱ i ⟶ higherDirectImage f ℱ i) := by
    apply isIso_of_chart_pullback (X := Y)
    intro V
    letI : Etale (X := ofOver V.left) (Y := Y) V.hom := V.prop
    have hz := (hchart V).of_iso
      (restrictIsoPullback (X := ofOver V.left) (Y := Y)
        (higherDirectImage f ℱ i) V.hom).symm
    exact hz.isIso hz _
  exact IsZero.of_mono_zero (higherDirectImage f ℱ i) (higherDirectImage f ℱ i)

/-- Along an affine morphism the two specified comparisons compose to the identity on
higher direct image. Positive degrees use affine quasi-coherent vanishing. -/
@[simp] theorem higherDirectImageComparison_inverse (f : X ⟶ Y) [Affine f]
    [Abelian X.Modules] [Abelian Y.Modules] [HasInjectiveResolutions X.Modules]
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] (i : ℕ) :
    higherDirectImageComparison f ℱ i ≫ higherDirectImageInverse f ℱ i =
      𝟙 (higherDirectImage f ℱ i) := by
  cases i with
  | zero => exact (higherDirectImageZeroIso f ℱ).hom_inv_id
  | succ i =>
    exact (higherDirectImage_isZero_of_affine f ℱ (i + 1) (Nat.succ_pos i)).eq_of_src _ _

/-- The reverse composite is the identity on ordinary pushforward in degree zero and
on zero in positive degrees, for every module and every morphism. -/
@[simp] theorem higherDirectImageInverse_comparison (f : X ⟶ Y)
    [Abelian X.Modules] [Abelian Y.Modules] [HasInjectiveResolutions X.Modules]
    (ℱ : X.Modules) (i : ℕ) :
    higherDirectImageInverse f ℱ i ≫ higherDirectImageComparison f ℱ i =
      𝟙 ((pushforwardInDegree f i).obj ℱ) := by
  cases i with
  | zero => exact (higherDirectImageZeroIso f ℱ).inv_hom_id
  | succ i => exact (isZero_zero Y.Modules).eq_of_src _ _

/-- The degreewise affine identification `R⁰f_*ℱ ≅ f_*ℱ` and `Rⁱf_*ℱ ≅ 0` for `i > 0`.
Both maps are specified before proving their inverse laws. This is a degreewise statement;
it does not replace the Leray comparison for a further cohomology functor. -/
def higherDirectImageAffineIso (f : X ⟶ Y) [Affine f]
    [Abelian X.Modules] [Abelian Y.Modules] [HasInjectiveResolutions X.Modules]
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] (i : ℕ) :
    higherDirectImage f ℱ i ≅ (pushforwardInDegree f i).obj ℱ where
  hom := higherDirectImageComparison f ℱ i
  inv := higherDirectImageInverse f ℱ i
  hom_inv_id := higherDirectImageComparison_inverse f ℱ i
  inv_hom_id := higherDirectImageInverse_comparison f ℱ i

end AlgebraicGeometry.AlgebraicSpace.Modules
