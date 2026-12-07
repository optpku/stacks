module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Presentation
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.PartialGradedMap

/-!
# Twist-compatible maps of projective spectra

This leaf packages the morphism induced on a natural open domain by a graded ring map together
with comparisons of chosen integral twists.  The small specification lemmas are intentionally
public: downstream construction of composition, base-change, and projective-bundle maps should
not need to unfold the owner structure.

-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open HomogeneousLocalization
open Scheme.Modules

noncomputable section

universe u

namespace AlgebraicGeometry

section

variable {A B sigma tau : Type u} [CommRing A] [SetLike sigma A] [AddSubgroupClass sigma A]
  [CommRing B] [SetLike tau B] [AddSubgroupClass tau B]
  {calA : Nat -> sigma} {calB : Nat -> tau} [GradedRing calA] [GradedRing calB]

/-- A map between projective spectra induced by a graded ring map, equipped with comparison maps
on chosen actual twists and the source-level compatibility conditions they satisfy. -/
structure ProjMap
    (PcalA : ProjTwistPresentation calA)
    (PcalB : ProjTwistPresentation calB)
    (psi : calA →+*ᵍ calB) where
  /-- The map from the natural open domain to the source projective spectrum. -/
  map : (projMapDomain psi).toScheme ⟶ Proj calA
  /-- The degreewise comparison map between the pullback source twist and restricted target twist. -/
  theta :
    forall d : Int,
      (Scheme.Modules.pullback map).obj (PcalA.actualTwist d) ⟶
        (Scheme.Modules.pullback (projMapDomain psi).ι).obj (PcalB.actualTwist d)
  /-- The section comparison square commutes in every nonnegative degree. -/
  degree_commutes :
    forall d : Nat,
      PcalA.actualSectionMap d ≫ globalSectionsPullback map (PcalA.actualTwist d) ≫
          globalSectionsMap (theta d) =
        AddCommGrpCat.ofHom (psi.gradedAddHom d) ≫
          PcalB.actualSectionMap d ≫
            globalSectionsPullback (projMapDomain psi).ι (PcalB.actualTwist d)
  /-- The comparison in degree zero preserves the fixed unit sections. -/
  theta_map_one :
    forall U : ((projMapDomain psi).toScheme.Opens)ᵒᵖ,
      (((theta 0).val.app U).hom) (PcalA.actualOne map U) =
        PcalB.actualOne (projMapDomain psi).ι U
  /-- The comparison maps respect the fixed graded multiplications on sections. -/
  theta_map_mul :
    forall (U : ((projMapDomain psi).toScheme.Opens)ᵒᵖ) (a b : Int)
      (x : pulledBackProjTwistSection PcalA psi map a U)
      (y : pulledBackProjTwistSection PcalA psi map b U),
      (((theta (a + b)).val.app U).hom) (PcalA.actualMul map U a b x y) =
        PcalB.actualMul (projMapDomain psi).ι U a b
          ((((theta a).val.app U).hom) x)
          ((((theta b).val.app U).hom) y)
  /-- Pullback of every positive homogeneous basic open has the expected target basic open. -/
  preimage_basicOpen :
    forall {f : A} {d : Nat}, 0 < d -> f ∈ calA d ->
      (projMapDomain psi).ι ''ᵁ (map ⁻¹ᵁ Proj.basicOpen calA f) = Proj.basicOpen calB (psi f)
  /-- On a basic open, the map agrees with the affine map induced by homogeneous localization. -/
  basicOpenIsoSpec_inv_comp :
    forall {f : A} {d : Nat} (hd : 0 < d) (hf : f ∈ calA d),
      (Proj.basicOpenIsoSpec calB (psi f) (psi.2 hf) hd).inv ≫
          (Proj calB).homOfLE (basicOpen_le_projMapDomain psi hd hf) ≫
            map =
        Spec.map (CommRingCat.ofHom (Away.map psi f)) ≫
          Proj.awayι calA f hf hd

namespace ProjMap

/-- The twist-comparison clauses, stated directly on a candidate map and comparison family. -/
abbrev projMapThetaCompatibility
    (PcalA : ProjTwistPresentation calA)
    (PcalB : ProjTwistPresentation calB)
    (psi : calA →+*ᵍ calB)
    (map : (projMapDomain psi).toScheme ⟶ Proj calA)
    (theta :
      forall d : Int,
        (Scheme.Modules.pullback map).obj (PcalA.actualTwist d) ⟶
          (Scheme.Modules.pullback (projMapDomain psi).ι).obj (PcalB.actualTwist d)) : Prop :=
  (forall d : Nat,
      PcalA.actualSectionMap d ≫ globalSectionsPullback map (PcalA.actualTwist d) ≫
          globalSectionsMap (theta d) =
        AddCommGrpCat.ofHom (psi.gradedAddHom d) ≫
          PcalB.actualSectionMap d ≫
            globalSectionsPullback (projMapDomain psi).ι (PcalB.actualTwist d)) /\
    (forall U : ((projMapDomain psi).toScheme.Opens)ᵒᵖ,
        (((theta 0).val.app U).hom) (PcalA.actualOne map U) =
          PcalB.actualOne (projMapDomain psi).ι U) /\
    forall (U : ((projMapDomain psi).toScheme.Opens)ᵒᵖ) (a b : Int)
      (x : pulledBackProjTwistSection PcalA psi map a U)
      (y : pulledBackProjTwistSection PcalA psi map b U),
      (((theta (a + b)).val.app U).hom) (PcalA.actualMul map U a b x y) =
        PcalB.actualMul (projMapDomain psi).ι U a b
          ((((theta a).val.app U).hom) x)
          ((((theta b).val.app U).hom) y)

/-- The basic-open clauses, stated directly on a candidate map. -/
abbrev projMapBasicOpenCompatibility
    (psi : calA →+*ᵍ calB)
    (map : (projMapDomain psi).toScheme ⟶ Proj calA) : Prop :=
  (forall {f : A} {d : Nat}, 0 < d -> f ∈ calA d ->
      (projMapDomain psi).ι ''ᵁ (map ⁻¹ᵁ Proj.basicOpen calA f) = Proj.basicOpen calB (psi f)) /\
    forall {f : A} {d : Nat} (hd : 0 < d) (hf : f ∈ calA d),
      (Proj.basicOpenIsoSpec calB (psi f) (psi.2 hf) hd).inv ≫
          (Proj calB).homOfLE (basicOpen_le_projMapDomain psi hd hf) ≫
            map =
        Spec.map (CommRingCat.ofHom (Away.map psi f)) ≫
          Proj.awayι calA f hf hd

/-- The complete twist-comparison package carried by a `ProjMap`. -/
theorem theta_compatibility_spec
    {PcalA : ProjTwistPresentation calA}
    {PcalB : ProjTwistPresentation calB}
    {psi : calA →+*ᵍ calB}
    (hProj : ProjMap PcalA PcalB psi) :
    projMapThetaCompatibility PcalA PcalB psi hProj.map hProj.theta :=
  ⟨hProj.degree_commutes, hProj.theta_map_one, hProj.theta_map_mul⟩

/-- The two basic-open compatibility clauses carried by a `ProjMap`. -/
theorem basicOpen_spec
    {PcalA : ProjTwistPresentation calA}
    {PcalB : ProjTwistPresentation calB}
    {psi : calA →+*ᵍ calB}
    (hProj : ProjMap PcalA PcalB psi) :
    projMapBasicOpenCompatibility psi hProj.map :=
  ⟨hProj.preimage_basicOpen, hProj.basicOpenIsoSpec_inv_comp⟩

end ProjMap

/-- A graded ring map induces a comparison between two supplied universal presentations.
For the construction on the actual Serre sheaves without a presentation hypothesis, use
`serreProjMap`. This presentation-based API remains available for existing chosen models. -/
noncomputable def projMap
    (PcalA : ProjTwistPresentation calA)
    (PcalB : ProjTwistPresentation calB)
    (psi : calA →+*ᵍ calB) :
    ProjMap PcalA PcalB psi where
  map := projMapMap psi
  theta := projMapTheta PcalA PcalB psi
  degree_commutes :=
    PcalA.presentationMap_degree_commutes PcalB.twistAlgebra psi
  theta_map_one := PcalA.presentationMap_map_one PcalB.twistAlgebra psi
  theta_map_mul := PcalA.presentationMap_map_mul PcalB.twistAlgebra psi
  preimage_basicOpen := projMapMap_preimage_basicOpen psi
  basicOpenIsoSpec_inv_comp := projMapMap_basicOpenIsoSpec_inv_comp psi

namespace ProjMap

/-- Every twist-compatible projective-spectrum map with the prescribed local formulas is the
canonical map associated to its graded ring homomorphism. -/
theorem eq_projMap
    {PcalA : ProjTwistPresentation calA}
    {PcalB : ProjTwistPresentation calB}
    {psi : calA →+*ᵍ calB}
    (hProj : ProjMap PcalA PcalB psi) :
    hProj = projMap PcalA PcalB psi := by
  cases hProj with
  | mk map theta hdegree hone hmul hopen hlocal =>
    have hmap : map = projMapMap psi := projMapMap_unique psi map hlocal
    subst map
    have htheta : theta = projMapTheta PcalA PcalB psi :=
      PcalA.presentationMap_unique PcalB.twistAlgebra psi theta hdegree hone hmul
    cases htheta
    rfl

end ProjMap


end

section Serre

variable {A B : Type u} [CommRing A] [CommRing B]
  {calA : Nat → Submodule ℤ A} {calB : Nat → Submodule ℤ B}
  [GradedAlgebra calA] [GradedAlgebra calB]

/-- The data in Stacks 01MY, using the associated sheaves of the shifted regular module.
The grading is represented by its canonical integer submodules. No presentation or choice of twist algebra is an input. -/
structure SerreProjMap (psi : calA →+*ᵍ calB) where
  /-- The scheme morphism on the natural domain. -/
  map : (projMapDomain psi).toScheme ⟶ Proj calA
  /-- The comparison is a morphism of the actual pulled-back integral Serre algebras. -/
  theta :
    Scheme.Modules.GradedAlgebra.pullback map
        (Proj.AssociatedModule.CanonicalAlgebra.algebra calA) ⟶
      Scheme.Modules.GradedAlgebra.pullback (projMapDomain psi).ι
        (Proj.AssociatedModule.CanonicalAlgebra.algebra calB)

/-- The adjoints of the fraction maps preserve the canonical pulled-back unit and products. -/
theorem serreProjMapTheta_laws (psi : calA →+*ᵍ calB) :
    (∀ U : ((projMapDomain psi).toScheme.Opens)ᵒᵖ,
      (((Proj.AssociatedModule.GradedMap.partialHom psi 0).val.app U).hom)
        (Scheme.Modules.GradedAlgebra.pullbackOne (projMapMap psi)
          (Proj.AssociatedModule.CanonicalAlgebra.algebra calA) U) =
        Scheme.Modules.GradedAlgebra.pullbackOne (projMapDomain psi).ι
          (Proj.AssociatedModule.CanonicalAlgebra.algebra calB) U) ∧
    ∀ (U : ((projMapDomain psi).toScheme.Opens)ᵒᵖ) (a b : Int)
      (x : ((Scheme.Modules.pullback (projMapMap psi)).obj
        (Proj.AssociatedModule.twistingSheaf calA a)).val.obj U)
      (y : ((Scheme.Modules.pullback (projMapMap psi)).obj
        (Proj.AssociatedModule.twistingSheaf calA b)).val.obj U),
      (((Proj.AssociatedModule.GradedMap.partialHom psi (a + b)).val.app U).hom)
        (Scheme.Modules.GradedAlgebra.pullbackMul (projMapMap psi)
          (Proj.AssociatedModule.CanonicalAlgebra.algebra calA) U a b x y) =
        Scheme.Modules.GradedAlgebra.pullbackMul (projMapDomain psi).ι
          (Proj.AssociatedModule.CanonicalAlgebra.algebra calB) U a b
            ((((Proj.AssociatedModule.GradedMap.partialHom psi a).val.app U).hom) x)
            ((((Proj.AssociatedModule.GradedMap.partialHom psi b).val.app U).hom) y) := sorry

/-- The canonical map and integral Serre comparison from Stacks 01MY. The scheme map is glued
from homogeneous-localization maps, and each comparison is adjoint to the explicit map
`a/s ↦ psi(a)/psi(s)` on locally represented sections. -/
def serreProjMap (psi : calA →+*ᵍ calB) : SerreProjMap psi where
  map := projMapMap psi
  theta :=
    { hom := Proj.AssociatedModule.GradedMap.partialHom psi
      map_one := (serreProjMapTheta_laws psi).1
      map_mul := (serreProjMapTheta_laws psi).2 }

namespace SerreProjMap

/-- The local comparison to any supplied localization target, on the actual homogeneous
localized module defining the source Serre twist. The target carries the canonical Serre
algebra and sections, but need not carry a universal presentation. This interface records
the underlying function of the local comparison. -/
def localTargetMap (psi : calA →+*ᵍ calB) (target : ProjTwistAlgebra calB)
    {d : Nat} (f : calA d) (hd : 0 < d) (n : Int) :
    Proj.AssociatedModule.away calA
        (Proj.AssociatedModule.GradedMap.regularShift calA n) f →
      (target.algebra.obj n).val.obj (Opposite.op (Proj.basicOpen calB (psi (f : A)))) :=
  fun z ↦ Proj.AssociatedModule.GradedMap.localTargetComparison psi target f hd n z

/-- A homogeneous representative in the actual source localization is sent to
`s(psi a) * t^m`, where `t` is the fixed unique inverse section. -/
theorem localTargetMap_formula (psi : calA →+*ᵍ calB) (target : ProjTwistAlgebra calB)
    {d : Nat} (f : calA d) (hd : 0 < d) (n : Int)
    (z : Proj.AssociatedModule.away calA
      (Proj.AssociatedModule.GradedMap.regularShift calA n) f)
    {k : Nat} (a : calA k) (m : Nat)
    (hdeg : (k : Int) + -((m : Int) * (d : Int)) = n)
    (hz : (z : LocalizedModule (Submonoid.powers (f : A)) A) =
      LocalizedModule.mk (a : A) (Submonoid.pow (f : A) m)) :
    HEq (localTargetMap psi target f hd n z)
      (Proj.AssociatedModule.GradedMap.targetFractionValue psi target f hd a m) := by
  unfold localTargetMap
  rw [hz]
  exact Proj.AssociatedModule.GradedMap.localTargetComparison_mk psi target f hd n a m hdeg


/-- The degree component is adjoint to the actual map of locally represented fraction
sections. This is a computation rule for the constructed data, not an existence specification. -/
theorem theta_adjoint_app (psi : calA →+*ᵍ calB) (n : Int) (U : (Proj calA).Opens)
    (s : (Proj.AssociatedModule.twistingSheaf calA n).val.obj (Opposite.op U)) :
    ((((Scheme.Modules.pullbackPushforwardAdjunction (projMapMap psi)).homEquiv _ _)
      ((serreProjMap psi).theta.hom n ≫
        (Scheme.Modules.restrictFunctorIsoPullback (projMapDomain psi).ι).inv.app
          (Proj.AssociatedModule.twistingSheaf calB n))).val.app (Opposite.op U)).hom s =
      Proj.AssociatedModule.GradedMap.partialSectionMap psi n U s :=
  Proj.AssociatedModule.GradedMap.partialHom_spec psi n U s

/-- The two characterizing clauses of Stacks 01MY: the homogeneous-section square and the
homogeneous-localization formulas on all positive basic opens. -/
def IsCanonical {psi : calA →+*ᵍ calB} (c : SerreProjMap psi) : Prop :=
  (∀ d : Nat,
    ProjTwistAlgebra.canonicalSectionMap calA d ≫
        globalSectionsPullback c.map
          (Proj.AssociatedModule.twistingSheaf calA d) ≫
        globalSectionsMap (c.theta.hom d) =
      AddCommGrpCat.ofHom (psi.gradedAddHom d) ≫
        ProjTwistAlgebra.canonicalSectionMap calB d ≫
        globalSectionsPullback (projMapDomain psi).ι
          (Proj.AssociatedModule.twistingSheaf calB d)) ∧
    ProjMap.projMapBasicOpenCompatibility psi c.map

/-- The explicit Serre comparison sends every homogeneous global section to its image under
the graded ring map. -/
theorem serreProjMap_degree_commutes (psi : calA →+*ᵍ calB) (d : Nat) :
    ProjTwistAlgebra.canonicalSectionMap calA d ≫
        globalSectionsPullback (serreProjMap psi).map
          (Proj.AssociatedModule.twistingSheaf calA d) ≫
        globalSectionsMap ((serreProjMap psi).theta.hom d) =
      AddCommGrpCat.ofHom (psi.gradedAddHom d) ≫
        ProjTwistAlgebra.canonicalSectionMap calB d ≫
        globalSectionsPullback (projMapDomain psi).ι
          (Proj.AssociatedModule.twistingSheaf calB d) := sorry

/-- The constructed morphism and actual Serre comparison satisfy both source clauses. -/
theorem serreProjMap_isCanonical (psi : calA →+*ᵍ calB) :
    (serreProjMap psi).IsCanonical :=
  ⟨serreProjMap_degree_commutes psi,
    projMapMap_preimage_basicOpen psi, projMapMap_basicOpenIsoSpec_inv_comp psi⟩

/-- The section squares and localization formulas uniquely determine the entire Serre datum. -/
theorem eq_serreProjMap {psi : calA →+*ᵍ calB} (c : SerreProjMap psi)
    (hc : c.IsCanonical) : c = serreProjMap psi := sorry

/-- The fraction construction supplies the unique datum characterized by Stacks 01MY. -/
theorem existsUnique (psi : calA →+*ᵍ calB) :
    ∃! c : SerreProjMap psi, c.IsCanonical :=
  ⟨serreProjMap psi, serreProjMap_isCanonical psi, fun c hc ↦ eq_serreProjMap c hc⟩

end SerreProjMap

end Serre

end AlgebraicGeometry
