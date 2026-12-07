module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.Topology.KrullDimension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Generated
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.Presheaf
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.SupportDimensionZero
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.StructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Modification
public import ReasLib.AlgebraicGeometry.Scheme.Normal
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum
public import ReasLib.RingTheory.Normal.Local
public import ReasLib.RingTheory.Normal.Nagata
public import ReasLib.Topology.Sheaf.Cohomology.Restriction

@[expose] public section

open AlgebraicGeometry CategoryTheory
open TopCat.Sheaf
open TopCat.Sheaf.Cohomology

universe u

namespace AlgebraicGeometry.IsModification

/-- For modifications of a normal surface over a two-dimensional normal local base,
the degree-one structure-sheaf cohomology fits into a short exact sequence with the
global sections of the first higher direct image. The first arrow is pullback along `g`,
followed by the canonical coefficient map `g^* 𝒪_X ⟶ 𝒪_X'` and transport along the
commutative square. The second arrow is the Leray edge map: on the cohomology
presheaf it is the sheafification unit followed by the canonical higher-direct-image
comparison. Both descriptions use the existing canonical owners without choosing
maps or comparison isomorphisms from existence theorems. -/
theorem structureSheafH1_shortExact
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [_root_.IsNormalRing A]
    (h_dimension : ringKrullDim A = 2) {X' X : Scheme.{u}}
    (f' : X' ⟶ Spec (.of A)) (f : X ⟶ Spec (.of A))
    [IsModification f'] [IsModification f] (g : X' ⟶ X)
    (sq : CommSq g f' f (𝟙 (Spec (.of A)))) (hX : X.isNormal) :
    ∃ (i : Scheme.Hom.cohomology f (SheafOfModules.unit X.ringCatSheaf) 1 ⟶
        Scheme.Hom.cohomology f' (SheafOfModules.unit X'.ringCatSheaf) 1)
      (p : Scheme.Hom.cohomology f' (SheafOfModules.unit X'.ringCatSheaf) 1 ⟶
        Scheme.Hom.cohomology f
          (RingedSpace.Hom.higherDirectImageModule g.toShHom
            (SheafOfModules.unit X'.ringCatSheaf) 1) 0)
      (zero : i ≫ p = 0),
      (ShortComplex.mk i p zero).ShortExact ∧
        (∀ ξ, i.hom ξ =
          (eqToHom (congrArg
            (fun k : X' ⟶ Spec (.of A) =>
              Scheme.Hom.cohomology k (SheafOfModules.unit X'.ringCatSheaf) 1)
            (show g ≫ f = f' from by simpa using sq.w))).hom
            (((Scheme.Hom.cohomologyFunctor (g ≫ f) 1).map
              (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom)).hom
              (Scheme.Hom.cohomologyPullback f g
                (SheafOfModules.unit X.ringCatSheaf) 1 ξ))) ∧
        (let F := SheafOfModules.forget X'.ringCatSheaf
         let E := PresheafOfModules.evaluation X'.ringCatSheaf.obj (Opposite.op ⊤)
         let H := (F.rightDerived 1).obj (SheafOfModules.unit X'.ringCatSheaf)
         let P := (PresheafOfModules.pushforward g.toRingCatSheafHom.hom).obj H
         let η := (PresheafOfModules.sheafificationAdjunction
           (𝟙 X.ringCatSheaf.obj)).unit.app P
         let c := (RingedSite.Hom.HigherDirectImage.Presheaf.objIso
           (RingedSpace.opensRingedSiteHom g.toShHom)
           (SheafOfModules.unit X'.ringCatSheaf) 1).hom
         let R₁ := RingedSpace.Hom.higherDirectImageModule g.toShHom
           (SheafOfModules.unit X'.ringCatSheaf) 1
         ∀ ξ,
           ((Functor.rightDerivedZeroIsoSelf
             (RingedSpace.moduleSectionsEvaluationFunctor X.toRingedSpace ⊤)).hom.app R₁).hom (p.hom ξ) =
             (c.val.app (Opposite.op ⊤)).hom
               ((η.app (Opposite.op ⊤)).hom
                 ((H.presheaf.map (homOfLE le_top).op).hom
                   ((Functor.RightDerived.postcompObjIso F E 1
                     (SheafOfModules.unit X'.ringCatSheaf)).hom.hom ξ)))) := sorry

/-- For modifications of a normal surface over a two-dimensional normal local base,
the support of the first higher direct image of the source structure sheaf has
topological Krull dimension at most zero. -/
theorem higherDirectImageOne_structureSheaf_supportDimension_le_zero
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [_root_.IsNormalRing A]
    (h_dimension : ringKrullDim A = 2) {X' X : Scheme.{u}}
    (f' : X' ⟶ Spec (.of A)) (f : X ⟶ Spec (.of A))
    [IsModification f'] [IsModification f] (g : X' ⟶ X)
    (sq : CommSq g f' f (𝟙 (Spec (.of A)))) (hX : X.isNormal) :
    topologicalKrullDim
      (Scheme.Modules.moduleSupport
        (RingedSpace.Hom.higherDirectImageModule g.toShHom
          (SheafOfModules.unit X'.ringCatSheaf) 1)) ≤ 0 := sorry

/-- For modifications of a normal surface over a two-dimensional normal local base,
the first higher direct image of the source structure sheaf is generated by global
sections. -/
theorem higherDirectImageOne_structureSheaf_isGloballyGenerated
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [_root_.IsNormalRing A]
    (h_dimension : ringKrullDim A = 2) {X' X : Scheme.{u}}
    (f' : X' ⟶ Spec (.of A)) (f : X ⟶ Spec (.of A))
    [IsModification f'] [IsModification f] (g : X' ⟶ X)
    (sq : CommSq g f' f (𝟙 (Spec (.of A)))) (hX : X.isNormal) :
    SheafOfModules.IsGloballyGenerated
      (RingedSpace.Hom.higherDirectImageModule g.toShHom
        (SheafOfModules.unit X'.ringCatSheaf) 1) := sorry

/-- For a normal modification over a two-dimensional normal Nagata local base,
morphisms from the residue field shifted by `-1` to the derived pushforward of the
structure sheaf form a subsingleton, with the pushforward viewed in the derived
category of base modules via affine global sections. -/
theorem homResidueFieldShift_negOne_subsingleton
    (A : Type u) [CommRing A] [IsLocalRing A] [NagataRing A] [_root_.IsNormalRing A]
    (h_dimension : ringKrullDim A = 2) {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) [IsModification f] (r : ℕ)
    (C : Fin r ≃ irreducibleComponents (f.fiber (IsLocalRing.closedPoint A)))
    (hX : X.isNormal) :
    Subsingleton
      ((ModuleCat.single0 (ModuleCat.of A (IsLocalRing.ResidueField A)))⟦(-1 : ℤ)⟧ ⟶
        (Scheme.DerivedQCoh.affineGlobalSections (CommRingCat.of A)).obj
          ((Scheme.DerivedQCoh.pushforwardCohomologyIn f).obj
            (Scheme.DerivedQCoh.structureSheaf X))) := sorry

/-- For a normal surface modification over a two-dimensional normal Nagata local base,
the degree-one global structure-sheaf cohomology restricts monomorphically to the
inverse image of the punctured spectrum. -/
theorem structureSheafH1_globalRestriction_mono
    (A : Type u) [CommRing A] [IsLocalRing A] [NagataRing A] [_root_.IsNormalRing A]
    (h_dimension : ringKrullDim A = 2) {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) [IsModification f] (r : ℕ)
    (C : Fin r ≃ irreducibleComponents (f.fiber (IsLocalRing.closedPoint A)))
    (hX : X.isNormal) :
    Mono (globalRestriction
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj
        (SheafOfModules.unit X.ringCatSheaf)) 1
      (f ⁻¹ᵁ PuncturedSpectrum.puncturedOpen A)) := sorry

end AlgebraicGeometry.IsModification
