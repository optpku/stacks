module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.CanonicalExtensionBaseChange
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

/- Lemma 52.16.9 (1): flat affine base change preserves canonical extension of a coherent
formal module from the inverse-image open to the ambient affine scheme. -/
@[stacks 0EIS] #check
  (AlgebraicGeometry.Scheme.CoherentFormalModules.canonicallyExtends_flatBaseChange :
    ∀ {A : Type u} [CommRing A] [IsNoetherianRing A]
      {A' : Type u} [CommRing A'] [Algebra A A'] [Module.Flat A A']
    (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι))
    (pullbackX : CoherentFormalModules S.X
        (Scheme.idealSheafDataOfIdealOnSpec S.I) ⥤
      CoherentFormalModules (S.baseChangeSpec A') (S.baseChangeIdealSheaf A'))
    (h_pullbackX : Scheme.IsCoherentFormalModulesPullbackFunctor (S.baseChangeMap A')
      (Scheme.idealSheafDataOfIdealOnSpec S.I) pullbackX)
    (pullbackU : CoherentFormalModules S.U.toScheme
        ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) ⥤
      CoherentFormalModules (S.baseChangeOpen A').toScheme
        (((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι).comap
          (S.baseChangeOpenMap A')))
    (h_pullbackU : Scheme.IsCoherentFormalModulesPullbackFunctor (S.baseChangeOpenMap A')
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) pullbackU)
    (h_extends : CanonicallyExtends S F),
    CanonicallyExtendsTo (S.baseChangeIdealSheaf A')
      (sectionsModuleProObject (S.baseChangeOpen A') (pullbackU.obj F)))

/- Lemma 52.16.9 (2): the pullback of a chosen canonical extension from
Lemma 52.16.8 realizes the canonical extension after flat affine base change. -/
@[stacks 0EIS] #check
  (AlgebraicGeometry.Scheme.CoherentFormalModules.canonicalExtension_flatBaseChange :
    ∀ {A : Type u} [CommRing A] [IsNoetherianRing A]
      {A' : Type u} [CommRing A'] [Algebra A A'] [Module.Flat A A']
    (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι))
    (pullbackX : CoherentFormalModules S.X
        (Scheme.idealSheafDataOfIdealOnSpec S.I) ⥤
      CoherentFormalModules (S.baseChangeSpec A') (S.baseChangeIdealSheaf A'))
    (h_pullbackX : Scheme.IsCoherentFormalModulesPullbackFunctor (S.baseChangeMap A')
      (Scheme.idealSheafDataOfIdealOnSpec S.I) pullbackX)
    (pullbackU : CoherentFormalModules S.U.toScheme
        ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) ⥤
      CoherentFormalModules (S.baseChangeOpen A').toScheme
        (((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι).comap
          (S.baseChangeOpenMap A')))
    (h_pullbackU : Scheme.IsCoherentFormalModulesPullbackFunctor (S.baseChangeOpenMap A')
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) pullbackU)
    (G : CoherentFormalModules S.X (Scheme.idealSheafDataOfIdealOnSpec S.I))
    (e : (proFunctor (Scheme.idealSheafDataOfIdealOnSpec S.I)).obj G ≅
      sectionsProObject S F),
    IsIso (canonicalExtension_flatBaseChange_hom
      (A' := A') S F pullbackX h_pullbackX pullbackU h_pullbackU G e))

/- The canonical forward comparison is defined without flatness; the flat case above
certifies invertibility of exactly this arrow. -/
@[stacks 0EIS "canonical forward comparison"] #check
  (AlgebraicGeometry.Scheme.CoherentFormalModules.canonicalExtension_flatBaseChange_hom :
    ∀ {A : Type u} [CommRing A] [IsNoetherianRing A]
      {A' : Type u} [CommRing A'] [Algebra A A']
    (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι))
    (pullbackX : CoherentFormalModules S.X
        (Scheme.idealSheafDataOfIdealOnSpec S.I) ⥤
      CoherentFormalModules (S.baseChangeSpec A') (S.baseChangeIdealSheaf A'))
    (h_pullbackX : Scheme.IsCoherentFormalModulesPullbackFunctor (S.baseChangeMap A')
      (Scheme.idealSheafDataOfIdealOnSpec S.I) pullbackX)
    (pullbackU : CoherentFormalModules S.U.toScheme
        ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) ⥤
      CoherentFormalModules (S.baseChangeOpen A').toScheme
        (((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι).comap
          (S.baseChangeOpenMap A')))
    (h_pullbackU : Scheme.IsCoherentFormalModulesPullbackFunctor (S.baseChangeOpenMap A')
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) pullbackU)
    (G : CoherentFormalModules S.X (Scheme.idealSheafDataOfIdealOnSpec S.I))
    (e : (proFunctor (Scheme.idealSheafDataOfIdealOnSpec S.I)).obj G ≅
      sectionsProObject S F),
    (moduleProFunctor (S.baseChangeIdealSheaf A')).obj (pullbackX.obj G) ⟶
      sectionsModuleProObject (S.baseChangeOpen A') (pullbackU.obj F))

/- This specification fixes the direction and the dependence on the supplied realization. -/
@[stacks 0EIS "comparison specification"] #check
  (AlgebraicGeometry.Scheme.CoherentFormalModules.canonicalExtension_flatBaseChange_hom_spec :
    ∀ {A : Type u} [CommRing A] [IsNoetherianRing A]
      {A' : Type u} [CommRing A'] [Algebra A A']
    (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι))
    (pullbackX : CoherentFormalModules S.X
        (Scheme.idealSheafDataOfIdealOnSpec S.I) ⥤
      CoherentFormalModules (S.baseChangeSpec A') (S.baseChangeIdealSheaf A'))
    (h_pullbackX : Scheme.IsCoherentFormalModulesPullbackFunctor (S.baseChangeMap A')
      (Scheme.idealSheafDataOfIdealOnSpec S.I) pullbackX)
    (pullbackU : CoherentFormalModules S.U.toScheme
        ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) ⥤
      CoherentFormalModules (S.baseChangeOpen A').toScheme
        (((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι).comap
          (S.baseChangeOpenMap A')))
    (h_pullbackU : Scheme.IsCoherentFormalModulesPullbackFunctor (S.baseChangeOpenMap A')
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι) pullbackU)
    (G : CoherentFormalModules S.X (Scheme.idealSheafDataOfIdealOnSpec S.I))
    (e : (proFunctor (Scheme.idealSheafDataOfIdealOnSpec S.I)).obj G ≅
      sectionsProObject S F),
    canonicalExtension_flatBaseChange_hom
        (A' := A') S F pullbackX h_pullbackX pullbackU h_pullbackU G e =
      (canonicalExtensionPullbackIso (A' := A') S F pullbackX h_pullbackX G e).hom ≫
        (Pro.lim.{u + 1, u, 0, 0} ℕᵒᵖ).map
          (sectionsBaseChangeStageComparison (A' := A') S F pullbackU h_pullbackU))

end AlgebraicGeometry.Scheme.CoherentFormalModules
