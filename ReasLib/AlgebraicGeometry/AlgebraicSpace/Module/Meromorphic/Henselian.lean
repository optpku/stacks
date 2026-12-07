module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSheafSpace
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.HenselianLocalRing.Henselization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.HenselianLocalRing.Spectrum
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.MeromorphicFunction.Pullback.Criteria
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.RegularPullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RationalFunction.HenselianFraction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.MeromorphicFunction.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.Prime
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyOfFiniteType.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Fiber.LocallyNoetherian.OfScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteComponents.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.WeaklyAssociatedPoints.Reduced
public import ReasLib.RingTheory.Henselian.Henselization.Reduced


/-! # Henselian presentations of meromorphic sections -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory PresheafOfModules
open scoped nonZeroDivisors

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S} [IsDecent X]

namespace MeromorphicSection

/-- The specified map on lifted chart sections is the coprojection of the
colimit defining the henselian local ring. No ring isomorphism is selected. -/
def chartSectionsToHenselian (x : Points X) (U : EtaleNeighborhood.Elementary X x) :
    (commStructureSheafLift X).obj.obj (op U.obj.toSite) →+* henselianLocalRing X x :=
  (henselianLocalRing.ι X x U).comp ULift.ringEquiv.toRingHom

/-- The specified comparison computes as the elementary-neighbourhood
coprojection on an actual section. -/
theorem chartSectionsToHenselian_apply (x : Points X)
    (U : EtaleNeighborhood.Elementary X x)
    (a : (commStructureSheafLift X).obj.obj (op U.obj.toSite)) :
    chartSectionsToHenselian x U a = henselianLocalRing.ι X x U a.down := rfl

/-- The fixed comparison commutes with restriction along pointed refinements. -/
theorem chartSectionsToHenselian_naturality (x : Points X)
    {U V : EtaleNeighborhood.Elementary X x} (f : U ⟶ V)
    (a : (commStructureSheafLift X).obj.obj (op V.obj.toSite)) :
    chartSectionsToHenselian x U
        (((commStructureSheafLift X).obj.map
          (EtaleNeighborhood.Elementary.Hom.toSiteHom f).op).hom a) =
      chartSectionsToHenselian x V a := by
  exact RingHom.congr_fun (henselianLocalRing.ι_naturality X x f) a.down

/-- Every regular denominator on an affine chart remains a nonzerodivisor
under the specified colimit coprojection. -/
theorem chartSectionsToHenselian_regular (x : Points X)
    (U : EtaleNeighborhood.Elementary X x) [IsAffine U.obj.scheme] :
    (regularStructureSections X).obj (op U.obj.toSite) ≤
      Submonoid.comap (chartSectionsToHenselian x U)
        (nonZeroDivisors (henselianLocalRing X x)) := by
  intro b hb
  apply henselianLocalRing.ι_maps_nonZeroDivisors U
  exact (mem_regularStructureSections_iff_down_mem_nonZeroDivisors
    (U := ⟨U.obj.toSite, (show IsAffine U.obj.scheme from inferInstance)⟩) b).mp hb

/-- Localization of the specified coprojection, with regularity proved for
all denominators rather than postulated for a selected representative. -/
def chartLocalizationToHenselian (x : Points X)
    (U : EtaleNeighborhood.Elementary X x) [IsAffine U.obj.scheme] :
    (regularStructureSections X).localizationPresheaf.obj (op U.obj.toSite) →+*
      FractionRing (henselianLocalRing X x) :=
  IsLocalization.map _ (chartSectionsToHenselian x U)
    (chartSectionsToHenselian_regular x U)

/-- Henselian coefficients of an actual localized chart section in a supplied
trivialization. The chart, the section, and the trivialization are explicit;
the scalar comparison is the fixed colimit coprojection. -/
def henselianCoefficientOnChart (x : Points X)
    (U : EtaleNeighborhood.Elementary X x) [IsAffine U.obj.scheme]
    (L : X.Modules)
    (e : (Modules.liftModule L).val.obj (op U.obj.toSite) ≃ₗ[(commStructureSheafLift X).obj.obj (op U.obj.toSite)]
      (commStructureSheafLift X).obj.obj (op U.obj.toSite))
    (z : LocalizedModule ((regularStructureSections X).obj (op U.obj.toSite))
      ((Modules.liftModule L).val.obj (op U.obj.toSite))) :
    FractionRing (henselianLocalRing X x) :=
  chartLocalizationToHenselian x U (chartCoefficient X L (op U.obj.toSite) e z)

/-- The constructed fraction has the coefficient numerator and the image of
the actual regular denominator under the defining coprojection. -/
theorem henselianCoefficientOnChart_mk (x : Points X)
    (U : EtaleNeighborhood.Elementary X x) [IsAffine U.obj.scheme]
    (L : X.Modules)
    (e : (Modules.liftModule L).val.obj (op U.obj.toSite) ≃ₗ[(commStructureSheafLift X).obj.obj (op U.obj.toSite)]
      (commStructureSheafLift X).obj.obj (op U.obj.toSite))
    (m : (Modules.liftModule L).val.obj (op U.obj.toSite))
    (b : (regularStructureSections X).obj (op U.obj.toSite)) :
    henselianCoefficientOnChart x U L e (LocalizedModule.mk m b) =
      IsLocalization.mk' (M := nonZeroDivisors (henselianLocalRing X x))
        (FractionRing (henselianLocalRing X x)) (chartSectionsToHenselian x U (e m))
        ⟨chartSectionsToHenselian x U b,
          chartSectionsToHenselian_regular x U b.property⟩ := by
  exact IsLocalization.map_mk' (chartSectionsToHenselian_regular x U) _ _

/-- The henselian coefficient changes by the image of the inverse unit
when the chosen generator is multiplied by a unit. -/
theorem henselianCoefficientOnChart_changeGenerator (x : Points X)
    (U : EtaleNeighborhood.Elementary X x) [IsAffine U.obj.scheme]
    (L : X.Modules)
    (t t' : (Modules.liftModule L).val.obj (op U.obj.toSite))
    (e e' : (Modules.liftModule L).val.obj (op U.obj.toSite) ≃ₗ[(commStructureSheafLift X).obj.obj (op U.obj.toSite)]
      (commStructureSheafLift X).obj.obj (op U.obj.toSite))
    (ht : e t = 1) (ht' : e' t' = 1)
    (v : ((commStructureSheafLift X).obj.obj (op U.obj.toSite))ˣ)
    (hv : t' = (v : (commStructureSheafLift X).obj.obj (op U.obj.toSite)) • t)
    (z : LocalizedModule ((regularStructureSections X).obj (op U.obj.toSite))
      ((Modules.liftModule L).val.obj (op U.obj.toSite))) :
    henselianCoefficientOnChart x U L e' z =
      algebraMap _ (FractionRing (henselianLocalRing X x))
        (chartSectionsToHenselian x U ↑(v⁻¹)) *
          henselianCoefficientOnChart x U L e z := by
  unfold henselianCoefficientOnChart
  rw [chartCoefficient_changeGenerator X L (op U.obj.toSite) t t' e e' ht ht' v hv,
    map_mul]
  congr 1
  exact IsLocalization.map_eq (chartSectionsToHenselian_regular x U) _

section SpecCoefficients

variable (R : Type u) [CommRing R] (a : Spec (CommRingCat.of R) ⟶ S)

/-- The specified coordinates on the identity chart of `Spec R`: forget the universe lift,
then use `ΓSpecIso`. In particular no ring isomorphism is supplied by the caller. -/
def specSectionsEquiv : (commStructureSheafLift (ofOver (Over.mk a))).obj.obj (op (smallEtaleSite.id (Over.mk a))) ≃+* R :=
  (ULift.ringEquiv : ULift.{u + 1} Γ(Spec (CommRingCat.of R), ⊤) ≃+*
    Γ(Spec (CommRingCat.of R), ⊤)).trans
      (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv

/-- Coordinates on actual structure sections are the canonical affine coordinates. -/
theorem specSectionsEquiv_apply (r : (commStructureSheafLift (ofOver (Over.mk a))).obj.obj (op (smallEtaleSite.id (Over.mk a)))) :
    specSectionsEquiv R a r = (Scheme.ΓSpecIso (CommRingCat.of R)).hom r.down := rfl

/-- A denominator regular on the identity chart is a nonzerodivisor in `R`. -/
theorem specSectionsEquiv_regular (b : (regularStructureSections (ofOver (Over.mk a))).obj (op (smallEtaleSite.id (Over.mk a)))) :
    specSectionsEquiv R a b ∈ nonZeroDivisors R := by
  have hb := (mem_regularStructureSections_iff_mem_nonZeroDivisors
    (U := ⟨smallEtaleSite.id (Over.mk a),
      (show IsAffine (Spec (CommRingCat.of R)) from inferInstance)⟩) b).mp b.property
  apply mem_nonZeroDivisors_of_injective
    (f := (specSectionsEquiv R a).symm) (specSectionsEquiv R a).symm.injective
  simpa only [RingEquiv.symm_apply_apply] using hb

/-- Localize the canonical affine coordinates, retaining every actual denominator. -/
def specLocalizationToFractionRing :
    (regularStructureSections (ofOver (Over.mk a))).localizationPresheaf.obj (op (smallEtaleSite.id (Over.mk a))) →+* FractionRing R :=
  IsLocalization.map (FractionRing R) (T := nonZeroDivisors R)
    (specSectionsEquiv R a).toRingHom
    (fun b hb => specSectionsEquiv_regular R a ⟨b, hb⟩)

variable (L : (ofOver (Over.mk a)).Modules)
    (e : (Modules.liftModule L).val.obj (op (smallEtaleSite.id (Over.mk a))) ≃ₗ[(commStructureSheafLift (ofOver (Over.mk a))).obj.obj (op (smallEtaleSite.id (Over.mk a)))]
      (commStructureSheafLift (ofOver (Over.mk a))).obj.obj (op (smallEtaleSite.id (Over.mk a))))

/-- The explicit coefficient fraction of `m / b` in a supplied module trivialization.
The scalar coordinates and the proof of regularity both come from the actual `Spec R`. -/
def coefficientFraction (m : (Modules.liftModule L).val.obj (op (smallEtaleSite.id (Over.mk a))))
    (b : (regularStructureSections (ofOver (Over.mk a))).obj (op (smallEtaleSite.id (Over.mk a)))) : FractionRing R :=
  IsLocalization.mk' (FractionRing R) (specSectionsEquiv R a (e m))
    ⟨specSectionsEquiv R a b, specSectionsEquiv_regular R a b⟩

/-- The coefficient of an actual localized section, descended through the localization
quotient. This definition requires neither a representative choice nor an existence theorem. -/
def localizedCoefficient
    (z : LocalizedModule ((regularStructureSections (ofOver (Over.mk a))).obj (op (smallEtaleSite.id (Over.mk a))))
      ((Modules.liftModule L).val.obj (op (smallEtaleSite.id (Over.mk a))))) : FractionRing R :=
  specLocalizationToFractionRing R a (chartCoefficient (ofOver (Over.mk a)) L (op (smallEtaleSite.id (Over.mk a))) e z)

/-- The quotient construction computes by the displayed numerator and denominator. -/
theorem localizedCoefficient_mk (m : (Modules.liftModule L).val.obj (op (smallEtaleSite.id (Over.mk a))))
    (b : (regularStructureSections (ofOver (Over.mk a))).obj (op (smallEtaleSite.id (Over.mk a)))) :
    localizedCoefficient R a L e (LocalizedModule.mk m b) =
      coefficientFraction R a L e m b := by
  exact IsLocalization.map_mk' (T := nonZeroDivisors R)
    (g := (specSectionsEquiv R a).toRingHom)
    (fun b hb => specSectionsEquiv_regular R a ⟨b, hb⟩) _ _

/-- Equivalent fraction representatives have the same coefficient in the fixed affine
coordinates. This is equality in the localized module, before sheafification. -/
theorem coefficientFraction_wd
    (p q : (Modules.liftModule L).val.obj (op (smallEtaleSite.id (Over.mk a))) × (regularStructureSections (ofOver (Over.mk a))).obj (op (smallEtaleSite.id (Over.mk a))))
    (h : p ≈ q) :
    coefficientFraction R a L e p.1 p.2 = coefficientFraction R a L e q.1 q.2 := by
  rw [← localizedCoefficient_mk, ← localizedCoefficient_mk]
  exact congrArg (localizedCoefficient R a L e) (LocalizedModule.mk_eq.mpr h)

/-- Multiplying a chosen generator by a unit multiplies its coefficient by the inverse unit
in these same canonical affine coordinates. -/
theorem localizedCoefficient_changeGenerator
    (t t' : (Modules.liftModule L).val.obj (op (smallEtaleSite.id (Over.mk a))))
    (e' : (Modules.liftModule L).val.obj (op (smallEtaleSite.id (Over.mk a))) ≃ₗ[(commStructureSheafLift (ofOver (Over.mk a))).obj.obj (op (smallEtaleSite.id (Over.mk a)))]
      (commStructureSheafLift (ofOver (Over.mk a))).obj.obj (op (smallEtaleSite.id (Over.mk a))))
    (ht : e t = 1) (ht' : e' t' = 1)
    (v : ((commStructureSheafLift (ofOver (Over.mk a))).obj.obj (op (smallEtaleSite.id (Over.mk a))))ˣ)
    (hv : t' = (v : (commStructureSheafLift (ofOver (Over.mk a))).obj.obj (op (smallEtaleSite.id (Over.mk a)))) • t)
    (z : LocalizedModule ((regularStructureSections (ofOver (Over.mk a))).obj (op (smallEtaleSite.id (Over.mk a))))
      ((Modules.liftModule L).val.obj (op (smallEtaleSite.id (Over.mk a))))) :
    localizedCoefficient R a L e' z =
      algebraMap R (FractionRing R) (specSectionsEquiv R a ↑(v⁻¹)) *
        localizedCoefficient R a L e z := by
  unfold localizedCoefficient
  rw [chartCoefficient_changeGenerator (ofOver (Over.mk a)) L (op (smallEtaleSite.id (Over.mk a))) t t' e e' ht ht' v hv, map_mul]
  congr 1
  exact IsLocalization.map_eq (T := nonZeroDivisors R)
    (g := (specSectionsEquiv R a).toRingHom)
    (fun b hb => specSectionsEquiv_regular R a ⟨b, hb⟩) _

end SpecCoefficients

section HenselianPulledCoefficients

variable (x : Points X) (N : EtaleNeighborhood X x)
    (hN : IsAffine N.scheme ∧ Points.mapOfOver N.hom ⁻¹' {x} = {N.point} ∧ N.IsElementary)
    (R : Type u) [CommRing R] [Algebra (N.scheme.presheaf.stalk N.point) R]
    [IsHenselizationOf (N.scheme.presheaf.stalk N.point) R]

/-- The actual identity affine chart on the supplied henselization. -/
abbrev henselianIdentityChart : affineEtaleSite (henselizationSpace X x N hN R) :=
  ⟨smallEtaleSite.id (henselizationOver X x N hN R), by
    change IsAffine (Spec (CommRingCat.of R))
    infer_instance⟩

/-- The actual inverse image of the module on the supplied henselization. -/
abbrev henselianPulledModule (L : X.Modules) :=
  (Modules.pullback (fromHenselization X x N hN R)).obj L

/-- Pullback along the specified flat henselization morphism, using the actual
meromorphic-section pullback. -/
def henselianPulledSection {L : X.Modules} (s : meromorphicSections X L) :
    meromorphicSections (henselizationSpace X x N hN R)
      (henselianPulledModule x N hN R L) :=
  @MeromorphicConstruction.Pullback.pullback S _ X (fromHenselization X x N hN R)
    (@instPullbacksMeromorphicFunctionsDefined_of_flat S _ X _
      (@Henselization.flat_fromNeighborhood S X N.toOver N.hom N.toSite.prop
        N.point R _ _ _)) L s

/-- The unit on this identity chart is bijective. The henselization need only
be reduced, not integral; all finiteness conditions are derived internally. -/
theorem henselianIdentityChart_toSheafify_bijective
    [IsLocallyNoetherian X] [IsReduced X] (L : X.Modules) :
    Function.Bijective (affineMeromorphicSection_toSheafify
      (henselizationSpace X x N hN R) (henselianPulledModule x N hN R L)
      (henselianIdentityChart x N hN R)) := by
  letI : Etale N.hom := N.toSite.prop
  have hNét : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf N.hom :=
    (SmallEtale.etale_iff N.hom).mp inferInstance
  letI : IsLocallyNoetherian (ofOver N.toOver) :=
    LocallyOfFiniteType.isLocallyNoetherian N.hom
  letI : AlgebraicGeometry.IsLocallyNoetherian N.scheme :=
    (isLocallyNoetherian_ofOver_iff N.toOver).mp inferInstance
  letI : AlgebraicGeometry.IsReduced N.scheme :=
    (isReduced_iff_forallEtale X).mp inferInstance N.toOver N.hom hNét
  letI : IsNoetherianRing R :=
    IsHenselizationOf.isNoetherianRing (R := N.scheme.presheaf.stalk N.point)
  letI : _root_.IsReduced R :=
    (IsHenselizationOf.isReduced_iff (R := N.scheme.presheaf.stalk N.point)).mp inferInstance
  letI : AlgebraicGeometry.IsLocallyNoetherian (henselizationOver X x N hN R).left := by
    change AlgebraicGeometry.IsLocallyNoetherian (Spec (CommRingCat.of R))
    infer_instance
  letI : AlgebraicGeometry.IsReduced (henselizationOver X x N hN R).left := by
    change AlgebraicGeometry.IsReduced (Spec (CommRingCat.of R))
    infer_instance
  letI : IsLocallyNoetherian (henselizationSpace X x N hN R) :=
    instIsLocallyNoetherian_ofOver (henselizationOver X x N hN R)
  letI : IsReduced (henselizationSpace X x N hN R) :=
    instIsReduced_ofOver (henselizationOver X x N hN R)
  exact affineMeromorphicSection_toSheafify_bijective _
    (by rw [weakAss_eq_codimZeroPoints]) _ _

/-- A representative means equality with the actual pulled section after the
specified sheafification unit, on the identity chart itself. -/
def IsPulledSectionRepresentative {L : X.Modules} (s : meromorphicSections X L)
    (z : meromorphicSectionObj (henselizationSpace X x N hN R)
      (henselianPulledModule x N hN R L) (op (henselianIdentityChart x N hN R).obj)) : Prop :=
  (CategoryTheory.toSheafify (smallEtaleTopology (henselizationSpace X x N hN R))
    (meromorphicSectionPresheaf (henselizationSpace X x N hN R)
      (henselianPulledModule x N hN R L)).presheaf).app
        (op (henselianIdentityChart x N hN R).obj) z =
    sections.eval (henselianPulledSection x N hN R s)
      (op (henselianIdentityChart x N hN R).obj)

/-- Surjectivity produces a global localized class, rather than just
representatives on a covering sieve. -/
theorem henselianPulledSection_localizedRepresentative_exists
    [IsLocallyNoetherian X] [IsReduced X] {L : X.Modules}
    (s : meromorphicSections X L) :
    ∃ z, IsPulledSectionRepresentative x N hN R s z := by
  exact (henselianIdentityChart_toSheafify_bijective x N hN R L).surjective
    (sections.eval (henselianPulledSection x N hN R s)
      (op (henselianIdentityChart x N hN R).obj))

/-- Uniqueness is for classes in the localized module, not numerator/denominator pairs. -/
theorem isPulledSectionRepresentative_unique
    [IsLocallyNoetherian X] [IsReduced X] {L : X.Modules}
    (s : meromorphicSections X L) {z w}
    (hz : IsPulledSectionRepresentative x N hN R s z)
    (hw : IsPulledSectionRepresentative x N hN R s w) : z = w := by
  exact (henselianIdentityChart_toSheafify_bijective x N hN R L).injective
    (hz.trans hw.symm)

/-- The actual pulled section has exactly one global localization class. -/
theorem henselianPulledSection_localizedRepresentative_existsUnique
    [IsLocallyNoetherian X] [IsReduced X] {L : X.Modules}
    (s : meromorphicSections X L) :
    ∃! z, IsPulledSectionRepresentative x N hN R s z := by
  obtain ⟨z, hz⟩ := henselianPulledSection_localizedRepresentative_exists x N hN R s
  exact ⟨z, hz, fun w hw ↦ isPulledSectionRepresentative_unique x N hN R s hw hz⟩

/-- The inverse is the unique inverse of the specified actual unit; no
representative or arbitrary isomorphism is supplied by the caller. -/
def henselianIdentityChart_toSheafifyIso
    [IsLocallyNoetherian X] [IsReduced X] (L : X.Modules) :
    meromorphicSectionObj (henselizationSpace X x N hN R)
        (henselianPulledModule x N hN R L) (op (henselianIdentityChart x N hN R).obj) ≅
      (ModuleCat.restrictScalars
        ((sheafificationRingMap (smallEtaleTopology (henselizationSpace X x N hN R))
          (regularStructureSections (henselizationSpace X x N hN R)).localizationPresheaf).app
            (op (henselianIdentityChart x N hN R).obj)).hom).obj
        ((meromorphicSectionSheaf (henselizationSpace X x N hN R)
          (henselianPulledModule x N hN R L)).val.obj
            (op (henselianIdentityChart x N hN R).obj)) := by
  let f := affineMeromorphicSection_toSheafify (henselizationSpace X x N hN R)
    (henselianPulledModule x N hN R L) (henselianIdentityChart x N hN R)
  letI : IsIso f := (ConcreteCategory.isIso_iff_bijective f).mpr
    (henselianIdentityChart_toSheafify_bijective x N hN R L)
  exact asIso f

/-- Automatic global localization class of the actual pulled section. -/
def henselianPulledSection_localizedSection
    [IsLocallyNoetherian X] [IsReduced X] {L : X.Modules}
    (s : meromorphicSections X L) :
    meromorphicSectionObj (henselizationSpace X x N hN R)
      (henselianPulledModule x N hN R L) (op (henselianIdentityChart x N hN R).obj) :=
  (henselianIdentityChart_toSheafifyIso x N hN R L).inv
    (sections.eval (henselianPulledSection x N hN R s)
      (op (henselianIdentityChart x N hN R).obj))

/-- The automatic class maps back to the actual pulled section. -/
theorem henselianPulledSection_localizedSection_spec
    [IsLocallyNoetherian X] [IsReduced X] {L : X.Modules}
    (s : meromorphicSections X L) :
    IsPulledSectionRepresentative x N hN R s
      (henselianPulledSection_localizedSection x N hN R s) := by
  exact congrArg (fun f ↦ f.hom
    (sections.eval (henselianPulledSection x N hN R s)
      (op (henselianIdentityChart x N hN R).obj)))
    (henselianIdentityChart_toSheafifyIso x N hN R L).inv_hom_id

variable [IsLocallyNoetherian X] [IsReduced X] (L : X.Modules)
    (e : (Modules.liftModule (henselianPulledModule x N hN R L)).val.obj
        (op (henselianIdentityChart x N hN R).obj) ≃ₗ[(commStructureSheafLift (henselizationSpace X x N hN R)).obj.obj
            (op (henselianIdentityChart x N hN R).obj)]
      (commStructureSheafLift (henselizationSpace X x N hN R)).obj.obj
        (op (henselianIdentityChart x N hN R).obj))

/-- Coefficient of the actual pulled section in a supplied trivialization.
The global localized class is obtained automatically from the actual unit. -/
def henselianPulledCoefficient (s : meromorphicSections X L) : FractionRing R :=
  localizedCoefficient R (henselizationOver X x N hN R).hom
    (henselianPulledModule x N hN R L) e
    (henselianPulledSection_localizedSection x N hN R s)

/-- Any representative of the same actual sheaf section computes the automatic coefficient. -/
theorem henselianPulledCoefficient_eq_of_representative (s : meromorphicSections X L)
    (z : meromorphicSectionObj (henselizationSpace X x N hN R)
      (henselianPulledModule x N hN R L) (op (henselianIdentityChart x N hN R).obj))
    (hz : IsPulledSectionRepresentative x N hN R s z) :
    henselianPulledCoefficient x N hN R L e s =
      localizedCoefficient R (henselizationOver X x N hN R).hom
        (henselianPulledModule x N hN R L) e z := by
  unfold henselianPulledCoefficient
  rw [isPulledSectionRepresentative_unique x N hN R s
    (henselianPulledSection_localizedSection_spec x N hN R s) hz]

/-- Reconstruction in a supplied generator, together with the explicit global
coefficient fraction. The existential pairs are only a Prop-level API. -/
theorem henselianPulledCoefficient_reconstruction (s : meromorphicSections X L)
    (t : (Modules.liftModule (henselianPulledModule x N hN R L)).val.obj
      (op (henselianIdentityChart x N hN R).obj)) (ht : e t = 1) :
    ∃ m b, henselianPulledCoefficient x N hN R L e s =
        coefficientFraction R (henselizationOver X x N hN R).hom
          (henselianPulledModule x N hN R L) e m b ∧
      IsPulledSectionRepresentative x N hN R s (LocalizedModule.mk (e m • t) b) := by
  have hz := henselianPulledSection_localizedSection_spec x N hN R s
  unfold henselianPulledCoefficient
  generalize henselianPulledSection_localizedSection x N hN R s = z at hz ⊢
  induction z using LocalizedModule.induction_on with
  | h m b =>
    refine ⟨m, b, localizedCoefficient_mk _ _ _ _ _ _, ?_⟩
    rw [← chartCoefficient_section (henselizationSpace X x N hN R)
      (henselianPulledModule x N hN R L) (op (henselianIdentityChart x N hN R).obj)
      t e ht m b]
    exact hz

/-- Rescaling the generator multiplies the automatic coefficient by the image
of the inverse unit in the fixed affine coordinates. -/
theorem henselianPulledCoefficient_changeGenerator (s : meromorphicSections X L)
    (t t' : (Modules.liftModule (henselianPulledModule x N hN R L)).val.obj
      (op (henselianIdentityChart x N hN R).obj))
    (e' : (Modules.liftModule (henselianPulledModule x N hN R L)).val.obj
        (op (henselianIdentityChart x N hN R).obj) ≃ₗ[(commStructureSheafLift (henselizationSpace X x N hN R)).obj.obj
            (op (henselianIdentityChart x N hN R).obj)]
      (commStructureSheafLift (henselizationSpace X x N hN R)).obj.obj
        (op (henselianIdentityChart x N hN R).obj))
    (ht : e t = 1) (ht' : e' t' = 1)
    (v : ((commStructureSheafLift (henselizationSpace X x N hN R)).obj.obj
      (op (henselianIdentityChart x N hN R).obj))ˣ)
    (hv : t' = (v : (commStructureSheafLift (henselizationSpace X x N hN R)).obj.obj
      (op (henselianIdentityChart x N hN R).obj)) • t) :
    henselianPulledCoefficient x N hN R L e' s =
      algebraMap R (FractionRing R)
        (specSectionsEquiv R (henselizationOver X x N hN R).hom
          (↑(v⁻¹) : (commStructureSheafLift (henselizationSpace X x N hN R)).obj.obj
            (op (henselianIdentityChart x N hN R).obj))) *
      henselianPulledCoefficient x N hN R L e s := by
  exact localizedCoefficient_changeGenerator R (henselizationOver X x N hN R).hom
    (henselianPulledModule x N hN R L) e t t' e' ht ht' v hv _

end HenselianPulledCoefficients

/-- Regularity of the pulled germ for a supplied affine elementary neighbourhood and henselization. -/
def IsRegularAtWith {L : X.Modules} (s : meromorphicSections X L) (x : Points X) (N : EtaleNeighborhood X x)
    (hN : IsAffine N.scheme ∧ Points.mapOfOver N.hom ⁻¹' {x} = {N.point} ∧ N.IsElementary)
    (R : Type u) [CommRing R] [Algebra (N.scheme.presheaf.stalk N.point) R]
    [IsHenselizationOf (N.scheme.presheaf.stalk N.point) R] : Prop :=
  let Y := henselizationSpace X x N hN R
  let Lx := (Modules.pullback (fromHenselization X x N hN R)).obj L
  let U := op (smallEtaleSite.id (henselizationOver X x N hN R))
  ∃ t : (Modules.liftModule Lx).val.obj U,
    (CategoryTheory.toSheafify (smallEtaleTopology Y)
        (meromorphicSectionPresheaf Y Lx).presheaf).app U (LocalizedModule.mk t 1) =
      sections.eval (@MeromorphicConstruction.Pullback.pullback S _ X (fromHenselization X x N hN R)
        (@instPullbacksMeromorphicFunctionsDefined_of_flat S _ X _
          (@Henselization.flat_fromNeighborhood S X N.toOver N.hom N.toSite.prop N.point R _ _ _)) L s) U

/-- A meromorphic section is regular at a point if its pullback is regular in a
henselian presentation at that point. -/
def IsRegularAt {L : X.Modules} (s : meromorphicSections X L) (x : Points X) : Prop :=
  ∃ (N : EtaleNeighborhood X x)
      (hN : IsAffine N.scheme ∧ Points.mapOfOver N.hom ⁻¹' {x} = {N.point} ∧ N.IsElementary)
      (R : Type u) (ring : CommRing R) (alg : Algebra (N.scheme.presheaf.stalk N.point) R)
      (henselian : IsHenselizationOf (N.scheme.presheaf.stalk N.point) R),
      IsRegularAtWith s x N hN R

/-- Regularity at a point is witnessed by a supplied henselian presentation. -/
theorem isRegularAt_iff {L : X.Modules} (s : meromorphicSections X L) (x : Points X) :
    IsRegularAt s x ↔ ∃ (N : EtaleNeighborhood X x)
      (hN : IsAffine N.scheme ∧ Points.mapOfOver N.hom ⁻¹' {x} = {N.point} ∧ N.IsElementary)
      (R : Type u) (ring : CommRing R) (alg : Algebra (N.scheme.presheaf.stalk N.point) R)
      (henselian : IsHenselizationOf (N.scheme.presheaf.stalk N.point) R),
      IsRegularAtWith s x N hN R := sorry

/-- The henselian local ring identifies with the structure sections on the identity
étale chart of any supplied henselization. -/
theorem nonempty_henselianLocalRing_equiv_identitySections (x : Points X)
    (N : EtaleNeighborhood X x)
    (hN : IsAffine N.scheme ∧ Points.mapOfOver N.hom ⁻¹' {x} = {N.point} ∧ N.IsElementary)
    (R : Type u) [CommRing R] [Algebra (N.scheme.presheaf.stalk N.point) R]
    [IsHenselizationOf (N.scheme.presheaf.stalk N.point) R] :
    Nonempty (henselianLocalRing X x ≃+*
      (commStructureSheafLift (henselizationSpace X x N hN R)).obj.obj
        (op (smallEtaleSite.id (henselizationOver X x N hN R)))) := sorry

/-- A nonzerodivisor ratio presents the pulled germ relative to a spanning generator
in the supplied henselian coordinates. -/
def IsRatioOfPulledGermWith {L : X.Modules} [isInvertibleObject L]
    (s : meromorphicSections X L) (Z : PrimeDivisor X)
    (f : FractionRing (henselianLocalRing X Z.genericPoint))
    (N : EtaleNeighborhood X Z.genericPoint)
    (hN : IsAffine N.scheme ∧ Points.mapOfOver N.hom ⁻¹' {Z.genericPoint} = {N.point} ∧ N.IsElementary)
    (R : Type u) [CommRing R] [Algebra (N.scheme.presheaf.stalk N.point) R]
    [IsHenselizationOf (N.scheme.presheaf.stalk N.point) R] : Prop :=
  let ξ := Z.genericPoint
  let Y := henselizationSpace X ξ N hN R
  let Lx := (Modules.pullback (fromHenselization X ξ N hN R)).obj L
  let U := op (smallEtaleSite.id (henselizationOver X ξ N hN R))
  let A := henselianLocalRing X ξ
  let Asections := (commStructureSheafLift Y).obj.obj U
  ∃ (t : (Modules.liftModule Lx).val.obj U) (a b : A)
    (hb : b ∈ nonZeroDivisors A) (e : A ≃+* Asections)
    (hreg : e b ∈ (regularStructureSections Y).obj U),
    a ∈ nonZeroDivisors A ∧ Submodule.span Asections {t} = ⊤ ∧
      f = IsLocalization.mk' (FractionRing A) a ⟨b, hb⟩ ∧
        (CategoryTheory.toSheafify (smallEtaleTopology Y)
            (meromorphicSectionPresheaf Y Lx).presheaf).app U
          (LocalizedModule.mk (e a • t) ⟨e b, hreg⟩) =
          sections.eval (@MeromorphicConstruction.Pullback.pullback S _ X (fromHenselization X ξ N hN R)
        (@instPullbacksMeromorphicFunctionsDefined_of_flat S _ X _
          (@Henselization.flat_fromNeighborhood S X N.toOver N.hom N.toSite.prop N.point R _ _ _)) L s) U


/-- A fraction presents a meromorphic germ when it does so in a henselian presentation. -/
def IsRatioOfPulledGerm {L : X.Modules} [isInvertibleObject L]
    (s : meromorphicSections X L) (Z : PrimeDivisor X)
    (f : FractionRing (henselianLocalRing X Z.genericPoint)) : Prop :=
  ∃ (N : EtaleNeighborhood X Z.genericPoint)
      (hN : IsAffine N.scheme ∧ Points.mapOfOver N.hom ⁻¹' {Z.genericPoint} = {N.point} ∧ N.IsElementary)
      (R : Type u) (ring : CommRing R) (alg : Algebra (N.scheme.presheaf.stalk N.point) R)
      (henselian : IsHenselizationOf (N.scheme.presheaf.stalk N.point) R),
      IsRatioOfPulledGermWith s Z f N hN R

/-- A ratio of a pulled germ has a supplied henselian presentation. -/
theorem isRatioOfPulledGerm_iff {L : X.Modules} [isInvertibleObject L]
    (s : meromorphicSections X L) (Z : PrimeDivisor X)
    (f : FractionRing (henselianLocalRing X Z.genericPoint)) :
    IsRatioOfPulledGerm s Z f ↔ ∃ (N : EtaleNeighborhood X Z.genericPoint)
      (hN : IsAffine N.scheme ∧ Points.mapOfOver N.hom ⁻¹' {Z.genericPoint} = {N.point} ∧ N.IsElementary)
      (R : Type u) (ring : CommRing R) (alg : Algebra (N.scheme.presheaf.stalk N.point) R)
      (henselian : IsHenselizationOf (N.scheme.presheaf.stalk N.point) R),
      IsRatioOfPulledGermWith s Z f N hN R := sorry

/-- The ratio `s / s_ξ` in `Q(O_{X,ξ}^h)`, obtained by choice among fractions
presenting the pulled germ relative to a generator of `c_ξ^* L`. Downstream
users should rely on `henselianFraction_spec` rather than inspect the witness. -/
def henselianFraction {L : X.Modules} [isInvertibleObject L]
    (s : meromorphicSections X L) (hs : IsRegularMeromorphicSection X L s)
    (Z : PrimeDivisor X) : FractionRing (henselianLocalRing X Z.genericPoint) :=
  let _ := hs
  Classical.epsilon fun f : FractionRing (henselianLocalRing X Z.genericPoint) ↦
    IsRatioOfPulledGerm s Z f

/-- The constructed henselian fraction is a ratio presenting the pulled germ. -/
theorem henselianFraction_spec [IsLocallyNoetherian X] [IsIntegral X]
    {L : X.Modules} [isInvertibleObject L]
    (s : meromorphicSections X L) (hs : IsRegularMeromorphicSection X L s)
    (Z : PrimeDivisor X) :
    IsRatioOfPulledGerm s Z (henselianFraction s hs Z) := sorry

end MeromorphicSection

end AlgebraicGeometry.AlgebraicSpace
