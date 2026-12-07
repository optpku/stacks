module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.AffineOpenBaseChange

/-!
# Composition of twist-compatible maps of projective spectra

This leaf gives the domain, morphism, and twist-comparison computations for composition of
`ProjMap`s.  It is deliberately separate from construction of a single map so users can import
only the composition/naturality API.
-/

@[expose] public section

open CategoryTheory
open HomogeneousIdeal
open HomogeneousLocalization

noncomputable section

universe u

namespace AlgebraicGeometry

section

variable {A B C sigma tau omega : Type u} [CommRing A] [SetLike sigma A] [AddSubgroupClass sigma A]
  [CommRing B] [SetLike tau B] [AddSubgroupClass tau B]
  [CommRing C] [SetLike omega C] [AddSubgroupClass omega C]
  {calA : Nat -> sigma} {calB : Nat -> tau} {calC : Nat -> omega}
  [GradedRing calA] [GradedRing calB] [GradedRing calC]
  {PcalA : ProjTwistPresentation calA}
  {PcalB : ProjTwistPresentation calB}
  {PcalC : ProjTwistPresentation calC}
  {phi : calA →+*ᵍ calB} {psi : calB →+*ᵍ calC}

namespace ProjMap

/-- The image-open realization of the pullback of the domain of `phi` along a `ProjMap` for
`psi`. -/
@[stacks 01MZ]
abbrev compDomain
    (phi : calA →+*ᵍ calB)
    (hpsi : ProjMap PcalB PcalC psi) : (Proj calC).Opens :=
  (projMapDomain psi).ι ''ᵁ (hpsi.map ⁻¹ᵁ projMapDomain phi)

/-- The restricted composite map on the concrete image-open domain. -/
@[stacks 01MZ]
abbrev compMapOnCompDomain
    (hphi : ProjMap PcalA PcalB phi)
    (hpsi : ProjMap PcalB PcalC psi) :
    (compDomain phi hpsi).toScheme ⟶ Proj calA :=
  ((projMapDomain psi).ι.isoImage (hpsi.map ⁻¹ᵁ projMapDomain phi)).inv ≫
    Scheme.Hom.resLE hpsi.map (projMapDomain phi) (hpsi.map ⁻¹ᵁ projMapDomain phi) le_rfl ≫
      hphi.map

/-- The intermediate twist on the concrete composite domain. -/
@[stacks 01MZ]
abbrev compMiddleTwistOnCompDomain
    (phi : calA →+*ᵍ calB)
    (hpsi : ProjMap PcalB PcalC psi)
    (n : Int) :
    (compDomain phi hpsi).toScheme.Modules :=
  (Scheme.Modules.pullback ((projMapDomain psi).ι.isoImage (hpsi.map ⁻¹ᵁ projMapDomain phi)).inv).obj
      ((Scheme.Modules.pullback
        (Scheme.Hom.resLE hpsi.map (projMapDomain phi) (hpsi.map ⁻¹ᵁ projMapDomain phi) le_rfl)).obj
      ((Scheme.Modules.pullback (projMapDomain phi).ι).obj (PcalB.actualTwist n)))

/-- The intermediate twist transported to an identified copy of the composite domain. -/
abbrev compMiddleTwist
    (phi : calA →+*ᵍ calB)
    (hpsi : ProjMap PcalB PcalC psi)
    {U : (Proj calC).Opens}
    (hdomain : U = compDomain phi hpsi)
    (n : Int) :
    U.toScheme.Modules :=
  (Scheme.Modules.pullback
      (eqToHom (congrArg (fun V : (Proj calC).Opens => V.toScheme) hdomain))).obj
    (compMiddleTwistOnCompDomain phi hpsi n)

/-- The pullback of the first twist comparison to the concrete composite domain. -/
@[stacks 01MZ]
abbrev compPullbackThetaOnCompDomain
    (hphi : ProjMap PcalA PcalB phi)
    (hpsi : ProjMap PcalB PcalC psi)
    (n : Int) :
    (Scheme.Modules.pullback (compMapOnCompDomain hphi hpsi)).obj (PcalA.actualTwist n) ⟶
      compMiddleTwistOnCompDomain phi hpsi n :=
  ((Scheme.Modules.pullbackComp
      (((projMapDomain psi).ι.isoImage (hpsi.map ⁻¹ᵁ projMapDomain phi)).inv ≫
        Scheme.Hom.resLE hpsi.map (projMapDomain phi) (hpsi.map ⁻¹ᵁ projMapDomain phi) le_rfl)
      hphi.map).inv.app (PcalA.actualTwist n)) ≫
    (Scheme.Modules.pullback
        (((projMapDomain psi).ι.isoImage (hpsi.map ⁻¹ᵁ projMapDomain phi)).inv ≫
          Scheme.Hom.resLE hpsi.map (projMapDomain phi) (hpsi.map ⁻¹ᵁ projMapDomain phi) le_rfl)).map
      (hphi.theta n) ≫
    ((Scheme.Modules.pullbackComp
        ((projMapDomain psi).ι.isoImage (hpsi.map ⁻¹ᵁ projMapDomain phi)).inv
        (Scheme.Hom.resLE hpsi.map (projMapDomain phi) (hpsi.map ⁻¹ᵁ projMapDomain phi) le_rfl)).inv.app
      ((Scheme.Modules.pullback (projMapDomain phi).ι).obj (PcalB.actualTwist n)))

/-- The image-open inclusion used in the composite-domain construction. -/
theorem compDomain_isoImage_inv_ι
    (phi : calA →+*ᵍ calB)
    (hpsi : ProjMap PcalB PcalC psi) :
    (((projMapDomain psi).ι.isoImage (hpsi.map ⁻¹ᵁ projMapDomain phi)).inv ≫
        (hpsi.map ⁻¹ᵁ projMapDomain phi).ι) ≫
      (projMapDomain psi).ι =
    (compDomain phi hpsi).ι := sorry

/-- The second twist comparison on the concrete composite domain. -/
@[stacks 01MZ]
abbrev compThetaPsiOnCompDomain
    (phi : calA →+*ᵍ calB)
    (hpsi : ProjMap PcalB PcalC psi)
    (h_image_inclusion :
      (((projMapDomain psi).ι.isoImage (hpsi.map ⁻¹ᵁ projMapDomain phi)).inv ≫
          (hpsi.map ⁻¹ᵁ projMapDomain phi).ι) ≫
        (projMapDomain psi).ι =
      (compDomain phi hpsi).ι)
    (n : Int) :
    compMiddleTwistOnCompDomain phi hpsi n ⟶
      (Scheme.Modules.pullback (compDomain phi hpsi).ι).obj (PcalC.actualTwist n) :=
  let preimageOpen := hpsi.map ⁻¹ᵁ projMapDomain phi
  let imageIso : (compDomain phi hpsi).toScheme ⟶ preimageOpen.toScheme :=
    ((projMapDomain psi).ι.isoImage preimageOpen).inv
  let restrictedMap : preimageOpen.toScheme ⟶ (projMapDomain phi).toScheme :=
    Scheme.Hom.resLE hpsi.map (projMapDomain phi) preimageOpen le_rfl
  let sourceRestrict :
      (Scheme.Modules.pullback restrictedMap).obj
          ((Scheme.Modules.pullback (projMapDomain phi).ι).obj (PcalB.actualTwist n)) ⟶
        ((Scheme.Modules.pullback hpsi.map).obj (PcalB.actualTwist n)).restrict preimageOpen.ι :=
    ((Scheme.Modules.pullbackComp restrictedMap (projMapDomain phi).ι).hom.app
      (PcalB.actualTwist n)) ≫
      ((Scheme.Modules.pullbackCongr
          (Scheme.Hom.resLE_comp_ι hpsi.map le_rfl)).hom.app (PcalB.actualTwist n)) ≫
      ((Scheme.Modules.pullbackComp preimageOpen.ι hpsi.map).inv.app (PcalB.actualTwist n)) ≫
      ((Scheme.Modules.restrictFunctorIsoPullback preimageOpen.ι).inv.app
        ((Scheme.Modules.pullback hpsi.map).obj (PcalB.actualTwist n)))
  let thetaToRestrict :
      (Scheme.Modules.pullback hpsi.map).obj (PcalB.actualTwist n) ⟶
        (PcalC.actualTwist n).restrict (projMapDomain psi).ι :=
    hpsi.theta n ≫
      ((Scheme.Modules.restrictFunctorIsoPullback (projMapDomain psi).ι).inv.app
        (PcalC.actualTwist n))
  (Scheme.Modules.pullback imageIso).map sourceRestrict ≫
    (Scheme.Modules.pullback imageIso).map
      ((Scheme.Modules.restrictFunctor preimageOpen.ι).map thetaToRestrict) ≫
    ((Scheme.Modules.restrictFunctorIsoPullback imageIso).inv.app
      (((PcalC.actualTwist n).restrict (projMapDomain psi).ι).restrict preimageOpen.ι)) ≫
    ((Scheme.Modules.restrictFunctorComp imageIso preimageOpen.ι).inv.app
      ((PcalC.actualTwist n).restrict (projMapDomain psi).ι)) ≫
    ((Scheme.Modules.restrictFunctorComp
        (imageIso ≫ preimageOpen.ι)
        (projMapDomain psi).ι).inv.app (PcalC.actualTwist n)) ≫
    ((Scheme.Modules.restrictFunctorCongr
        h_image_inclusion).hom.app (PcalC.actualTwist n)) ≫
    ((Scheme.Modules.restrictFunctorIsoPullback (compDomain phi hpsi).ι).hom.app
      (PcalC.actualTwist n))

end ProjMap

/-- The domain of a composite graded map is the pullback of the first domain along the map
induced by the second graded map. -/
@[stacks 01MZ]
theorem projMapDomain_comp
    (hpsi : ProjMap PcalB PcalC psi) :
    projMapDomain (psi.comp phi) = ProjMap.compDomain phi hpsi := sorry

namespace ProjMap

/-- Transport of the image-open inclusion to the actual domain of the composite graded map. -/
theorem compDomain_transport_ι
    (hpsi : ProjMap PcalB PcalC psi)
    (h_domain : projMapDomain (psi.comp phi) = compDomain phi hpsi) :
    eqToHom (congrArg (fun U : (Proj calC).Opens => U.toScheme) h_domain) ≫
        (compDomain phi hpsi).ι =
      (projMapDomain (psi.comp phi)).ι := sorry

/-- The second twist comparison transported to the actual domain of the composite map. -/
@[stacks 01MZ]
abbrev compThetaPsi
    (phi : calA →+*ᵍ calB)
    (hpsi : ProjMap PcalB PcalC psi)
    (h_domain : projMapDomain (psi.comp phi) = compDomain phi hpsi)
    (h_image_inclusion :
      (((projMapDomain psi).ι.isoImage (hpsi.map ⁻¹ᵁ projMapDomain phi)).inv ≫
          (hpsi.map ⁻¹ᵁ projMapDomain phi).ι) ≫
        (projMapDomain psi).ι =
      (compDomain phi hpsi).ι)
    (h_domain_inclusion :
      eqToHom (congrArg (fun U : (Proj calC).Opens => U.toScheme) h_domain) ≫
          (compDomain phi hpsi).ι =
        (projMapDomain (psi.comp phi)).ι)
    (n : Int) :
    compMiddleTwist phi hpsi h_domain n ⟶
      (Scheme.Modules.pullback (projMapDomain (psi.comp phi)).ι).obj (PcalC.actualTwist n) :=
  (Scheme.Modules.pullback
      (eqToHom (congrArg (fun U : (Proj calC).Opens => U.toScheme) h_domain))).map
    (compThetaPsiOnCompDomain phi hpsi h_image_inclusion n) ≫
    ((Scheme.Modules.pullbackComp
        (eqToHom (congrArg (fun U : (Proj calC).Opens => U.toScheme) h_domain))
        (compDomain phi hpsi).ι).hom.app (PcalC.actualTwist n)) ≫
    ((Scheme.Modules.pullbackCongr h_domain_inclusion).hom.app
      (PcalC.actualTwist n))

/-- The composite map on the actual domain of the composite graded map. -/
@[stacks 01MZ]
abbrev compMap
    (hphi : ProjMap PcalA PcalB phi)
    (hpsi : ProjMap PcalB PcalC psi)
    (h_domain : projMapDomain (psi.comp phi) = compDomain phi hpsi) :
    (projMapDomain (psi.comp phi)).toScheme ⟶ Proj calA :=
  eqToHom (congrArg (fun U : (Proj calC).Opens => U.toScheme) h_domain) ≫
    compMapOnCompDomain hphi hpsi

/-- The pullback of the first twist comparison on the actual composite domain. -/
@[stacks 01MZ]
abbrev compPullbackTheta
    (hphi : ProjMap PcalA PcalB phi)
    (hpsi : ProjMap PcalB PcalC psi)
    (h_domain : projMapDomain (psi.comp phi) = compDomain phi hpsi)
    (n : Int) :
    (Scheme.Modules.pullback (compMap hphi hpsi h_domain)).obj (PcalA.actualTwist n) ⟶
      compMiddleTwist phi hpsi h_domain n :=
  ((Scheme.Modules.pullbackComp
      (eqToHom (congrArg (fun U : (Proj calC).Opens => U.toScheme) h_domain))
      (compMapOnCompDomain hphi hpsi)).inv.app (PcalA.actualTwist n)) ≫
    (Scheme.Modules.pullback
        (eqToHom (congrArg (fun U : (Proj calC).Opens => U.toScheme) h_domain))).map
      (compPullbackThetaOnCompDomain hphi hpsi n)

/-- The composite degreewise twist comparison. -/
@[stacks 01MZ]
abbrev compTheta
    (hphi : ProjMap PcalA PcalB phi)
    (hpsi : ProjMap PcalB PcalC psi)
    (h_domain : projMapDomain (psi.comp phi) = compDomain phi hpsi)
    (h_image_inclusion :
      (((projMapDomain psi).ι.isoImage (hpsi.map ⁻¹ᵁ projMapDomain phi)).inv ≫
          (hpsi.map ⁻¹ᵁ projMapDomain phi).ι) ≫
        (projMapDomain psi).ι =
      (compDomain phi hpsi).ι)
    (h_domain_inclusion :
      eqToHom (congrArg (fun U : (Proj calC).Opens => U.toScheme) h_domain) ≫
          (compDomain phi hpsi).ι =
        (projMapDomain (psi.comp phi)).ι)
    (n : Int) :
    (Scheme.Modules.pullback (compMap hphi hpsi h_domain)).obj (PcalA.actualTwist n) ⟶
      (Scheme.Modules.pullback (projMapDomain (psi.comp phi)).ι).obj (PcalC.actualTwist n) :=
  compPullbackTheta hphi hpsi h_domain n ≫
    compThetaPsi phi hpsi h_domain h_image_inclusion h_domain_inclusion n

/-- The composite comparison maps preserve graded sections, units, and multiplication. -/
theorem comp_theta_compatibility
    (hphi : ProjMap PcalA PcalB phi)
    (hpsi : ProjMap PcalB PcalC psi)
    (h_domain : projMapDomain (psi.comp phi) = compDomain phi hpsi)
    (h_image_inclusion :
      (((projMapDomain psi).ι.isoImage (hpsi.map ⁻¹ᵁ projMapDomain phi)).inv ≫
          (hpsi.map ⁻¹ᵁ projMapDomain phi).ι) ≫
        (projMapDomain psi).ι =
      (compDomain phi hpsi).ι)
    (h_domain_inclusion :
      eqToHom (congrArg (fun U : (Proj calC).Opens => U.toScheme) h_domain) ≫
          (compDomain phi hpsi).ι =
        (projMapDomain (psi.comp phi)).ι) :
    projMapThetaCompatibility PcalA PcalC (psi.comp phi)
      (compMap hphi hpsi h_domain)
      (compTheta hphi hpsi h_domain h_image_inclusion h_domain_inclusion) := sorry

/-- The composite map has the expected inverse images and affine descriptions on basic opens. -/
theorem comp_basicOpen_compatibility
    (hphi : ProjMap PcalA PcalB phi)
    (hpsi : ProjMap PcalB PcalC psi)
    (h_domain : projMapDomain (psi.comp phi) = compDomain phi hpsi)
    (h_image_inclusion :
      (((projMapDomain psi).ι.isoImage (hpsi.map ⁻¹ᵁ projMapDomain phi)).inv ≫
          (hpsi.map ⁻¹ᵁ projMapDomain phi).ι) ≫
        (projMapDomain psi).ι =
      (compDomain phi hpsi).ι) :
    projMapBasicOpenCompatibility (psi.comp phi) (compMap hphi hpsi h_domain) := sorry

/-- The composition of two twist-compatible maps of projective spectra. -/
@[stacks 01MZ]
def comp
    (hphi : ProjMap PcalA PcalB phi)
    (hpsi : ProjMap PcalB PcalC psi)
    (h_domain : projMapDomain (psi.comp phi) = compDomain phi hpsi)
    (h_image_inclusion :
      (((projMapDomain psi).ι.isoImage (hpsi.map ⁻¹ᵁ projMapDomain phi)).inv ≫
          (hpsi.map ⁻¹ᵁ projMapDomain phi).ι) ≫
        (projMapDomain psi).ι =
      (compDomain phi hpsi).ι)
    (h_domain_inclusion :
      eqToHom (congrArg (fun U : (Proj calC).Opens => U.toScheme) h_domain) ≫
          (compDomain phi hpsi).ι =
        (projMapDomain (psi.comp phi)).ι) :
    ProjMap PcalA PcalC (psi.comp phi) where
  map := compMap hphi hpsi h_domain
  theta := compTheta hphi hpsi h_domain h_image_inclusion h_domain_inclusion
  degree_commutes :=
    (comp_theta_compatibility hphi hpsi h_domain h_image_inclusion h_domain_inclusion).1
  theta_map_one :=
    (comp_theta_compatibility hphi hpsi h_domain h_image_inclusion h_domain_inclusion).2.1
  theta_map_mul :=
    (comp_theta_compatibility hphi hpsi h_domain h_image_inclusion h_domain_inclusion).2.2
  preimage_basicOpen :=
    (comp_basicOpen_compatibility hphi hpsi h_domain h_image_inclusion).1
  basicOpenIsoSpec_inv_comp :=
    (comp_basicOpen_compatibility hphi hpsi h_domain h_image_inclusion).2

end ProjMap

/-- The canonical projective-spectrum map of a composite graded map is the restricted
composition of the two canonical projective-spectrum maps. -/
@[stacks 01MZ]
theorem projMap_comp :
    (h_domain : projMapDomain (psi.comp phi) =
      ProjMap.compDomain phi (projMap PcalB PcalC psi)) →
    (projMap PcalA PcalC (psi.comp phi)).map =
      ProjMap.compMap (projMap PcalA PcalB phi) (projMap PcalB PcalC psi) h_domain := sorry

/-- The canonical twist comparison of a composite graded map is the pullback of the first
canonical comparison followed by the second canonical comparison. -/
@[stacks 01MZ]
theorem projMap_theta_comp :
    (h_domain : projMapDomain (psi.comp phi) =
      ProjMap.compDomain phi (projMap PcalB PcalC psi)) →
    (h_image_inclusion :
      (((projMapDomain psi).ι.isoImage
          ((projMap PcalB PcalC psi).map ⁻¹ᵁ projMapDomain phi)).inv ≫
          ((projMap PcalB PcalC psi).map ⁻¹ᵁ projMapDomain phi).ι) ≫
        (projMapDomain psi).ι =
      (ProjMap.compDomain phi (projMap PcalB PcalC psi)).ι) →
    (h_domain_inclusion :
      eqToHom (congrArg (fun U : (Proj calC).Opens => U.toScheme) h_domain) ≫
          (ProjMap.compDomain phi (projMap PcalB PcalC psi)).ι =
        (projMapDomain (psi.comp phi)).ι) →
    forall n : Int,
      (projMap PcalA PcalC (psi.comp phi)).theta n =
        ((Scheme.Modules.pullbackCongr (projMap_comp h_domain)).hom.app
          (PcalA.actualTwist n)) ≫
          ProjMap.compTheta (projMap PcalA PcalB phi) (projMap PcalB PcalC psi)
            h_domain h_image_inclusion h_domain_inclusion n := sorry

end

section FullDomain

variable {A B C σ τ ω : Type u}
variable [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
variable [CommRing C] [SetLike ω C] [AddSubgroupClass ω C]
variable {calA : ℕ → σ} {calB : ℕ → τ} {calC : ℕ → ω}
variable [GradedRing calA] [GradedRing calB] [GradedRing calC]

/-- Equal graded maps induce equal full-domain geometric maps, independently of domain proofs. -/
theorem projMapOnTarget_congr {φ ψ : calA →+*ᵍ calB} (h : φ = ψ)
    (hφ : projMapDomain φ = ⊤) (hψ : projMapDomain ψ = ⊤) :
    projMapOnTarget φ (projMapMap φ) hφ = projMapOnTarget ψ (projMapMap ψ) hψ := by
  subst ψ
  rfl

/-- Full-domain maps compose by the actual homogeneous-localization formulas.
No twist presentation is part of this geometric interface. -/
theorem projMapOnTarget_comp
    (φ : calA →+*ᵍ calB) (ψ : calB →+*ᵍ calC)
    (hφ : projMapDomain φ = ⊤) (hψ : projMapDomain ψ = ⊤)
    (hcomp : projMapDomain (ψ.comp φ) = ⊤) :
    projMapOnTarget (ψ.comp φ) (projMapMap (ψ.comp φ)) hcomp =
      projMapOnTarget ψ (projMapMap ψ) hψ ≫ projMapOnTarget φ (projMapMap φ) hφ := by
  have hmap : (projMapDomain (ψ.comp φ)).ι ≫
      (projMapOnTarget ψ (projMapMap ψ) hψ ≫
        projMapOnTarget φ (projMapMap φ) hφ) = projMapMap (ψ.comp φ) := by
    apply projMapMap_unique
    intro f d hd hf
    rw [Scheme.homOfLE_ι_assoc]
    change Proj.awayι calC (ψ (φ f)) (ψ.map_mem (φ.map_mem hf)) hd ≫
      projMapOnTarget ψ (projMapMap ψ) hψ ≫
        projMapOnTarget φ (projMapMap φ) hφ = _
    erw [← (ProjMap.standardChart_isPullback ψ hψ (φ.map_mem hf) hd).w_assoc,
      ← (ProjMap.standardChart_isPullback φ hφ hf hd).w,
      ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
      HomogeneousLocalization.Away.map_comp φ ψ f]
    rfl
  rw [projMapOnTarget, ← hmap]
  simp only [← Category.assoc, projMapDomainTopInclusion_comp_ι, Category.id_comp]

/-- Surjectivity in each positive homogeneous degree gives a full natural domain. -/
theorem projMapDomain_eq_top_of_graded_surjective (φ : calA →+*ᵍ calB)
    (hsurj : ∀ n, Function.Surjective (φ.gradedAddHom n)) :
    projMapDomain φ = ⊤ := by
  apply top_unique
  intro p _
  by_contra hp
  apply p.not_irrelevant_le
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro n hn x hx
  obtain ⟨a, ha⟩ := hsurj n ⟨x, hx⟩
  by_contra hmem
  apply hp
  exact TopologicalSpace.Opens.mem_iSup.mpr
    ⟨⟨a, n, hn, a.property⟩, by
      change φ a ∉ p.asHomogeneousIdeal.toIdeal
      have ha' : φ a = x := congrArg Subtype.val ha
      rw [ha']
      exact hmem⟩

/-- The original glued map agrees with mathlib's map whenever the latter has full domain. -/
theorem projMapOnTarget_eq_map (φ : calA →+*ᵍ calB)
    (hTop : projMapDomain φ = ⊤)
    (hφ : HomogeneousIdeal.irrelevant calB ≤ (HomogeneousIdeal.irrelevant calA).map φ) :
    projMapOnTarget φ (projMapMap φ) hTop = Proj.map φ hφ := by
  have hm : (projMapDomain φ).ι ≫ Proj.map φ hφ = projMapMap φ := by
    apply projMapMap_unique
    intro f d hd hf
    rw [Scheme.homOfLE_ι_assoc]
    exact Proj.awayι_comp_map φ hφ hd f hf
  rw [projMapOnTarget, ← hm, ← Category.assoc,
    projMapDomainTopInclusion_comp_ι, Category.id_comp]

/-- The full-domain identity map is the identity morphism of the original Proj. -/
@[simp]
theorem projMapOnTarget_id (hTop : projMapDomain (GradedRingHom.id calA) = ⊤) :
    projMapOnTarget (GradedRingHom.id calA) (projMapMap (GradedRingHom.id calA)) hTop =
      𝟙 (Proj calA) := by
  rw [projMapOnTarget_eq_map _ hTop (by simp), Proj.map_id]

/-- An invertible graded ring map with surjective homogeneous parts induces an isomorphism
of the actual projective spectra. The inverse is used only inside this property proof. -/
theorem projMapOnTarget_isIso_of_bijective (φ : calA →+*ᵍ calB)
    (hbij : Function.Bijective φ)
    (hsurj : ∀ n, Function.Surjective (φ.gradedAddHom n))
    (hTop : projMapDomain φ = ⊤) :
    IsIso (projMapOnTarget φ (projMapMap φ) hTop) := by
  let e := RingEquiv.ofBijective φ.toRingHom hbij
  let ψ : calB →+*ᵍ calA :=
    { toRingHom := e.symm.toRingHom
      map_mem := by
        intro n x hx
        obtain ⟨a, ha⟩ := hsurj n ⟨x, hx⟩
        have ha' : e a = x := congrArg Subtype.val ha
        change e.symm x ∈ calA n
        rw [← ha', e.symm_apply_apply]
        exact a.property }
  have hψφ : ψ.comp φ = GradedRingHom.id calA := by
    apply GradedRingHom.ext
    exact e.symm_apply_apply
  have hφψ : φ.comp ψ = GradedRingHom.id calB := by
    apply GradedRingHom.ext
    exact e.apply_symm_apply
  have hψsurj : ∀ n, Function.Surjective (ψ.gradedAddHom n) := by
    intro n x
    exact ⟨⟨φ x, φ.map_mem x.property⟩, Subtype.ext (e.symm_apply_apply x)⟩
  have hψ := projMapDomain_eq_top_of_graded_surjective ψ hψsurj
  have hIdA := projMapDomain_eq_top_of_graded_surjective (GradedRingHom.id calA)
    (fun _ ↦ Function.surjective_id)
  have hIdB := projMapDomain_eq_top_of_graded_surjective (GradedRingHom.id calB)
    (fun _ ↦ Function.surjective_id)
  refine ⟨⟨projMapOnTarget ψ (projMapMap ψ) hψ, ?_, ?_⟩⟩
  · have hcomp : projMapDomain (φ.comp ψ) = ⊤ := hφψ.symm ▸ hIdB
    rw [← projMapOnTarget_comp ψ φ hψ hTop hcomp]
    exact (projMapOnTarget_congr hφψ hcomp hIdB).trans (projMapOnTarget_id hIdB)
  · have hcomp : projMapDomain (ψ.comp φ) = ⊤ := hψφ.symm ▸ hIdA
    rw [← projMapOnTarget_comp φ ψ hTop hψ hcomp]
    exact (projMapOnTarget_congr hψφ hcomp hIdA).trans (projMapOnTarget_id hIdA)

/-- A full natural domain has an invertible inclusion into the original Proj. -/
theorem projMapDomain_ι_isIso (φ : calA →+*ᵍ calB) (hTop : projMapDomain φ = ⊤) :
    IsIso (projMapDomain φ).ι := by
  let j := (projMapDomain φ).ι
  let k := projMapDomainTopInclusion φ hTop
  have hkj : k ≫ j = 𝟙 _ := projMapDomainTopInclusion_comp_ι φ hTop
  have hjk : j ≫ k = 𝟙 _ := by
    apply (cancel_mono j).mp
    simp [Category.assoc, hkj]
  exact ⟨⟨k, hjk, hkj⟩⟩

/-- The full-domain transport restricts back to the original glued morphism. -/
@[reassoc]
theorem ι_comp_projMapOnTarget (φ : calA →+*ᵍ calB) (hTop : projMapDomain φ = ⊤) :
    (projMapDomain φ).ι ≫ projMapOnTarget φ (projMapMap φ) hTop = projMapMap φ := by
  let j := (projMapDomain φ).ι
  let k := projMapDomainTopInclusion φ hTop
  have hkj : k ≫ j = 𝟙 _ := projMapDomainTopInclusion_comp_ι φ hTop
  have hjk : j ≫ k = 𝟙 _ := by
    apply (cancel_mono j).mp
    simp [Category.assoc, hkj]
  change j ≫ (k ≫ projMapMap φ) = _
  rw [← Category.assoc, hjk, Category.id_comp]

/-- Homogeneous fraction maps preserve the specified degree-zero coefficient map. -/
theorem gradedMap_fromZeroRingHom (φ : calA →+*ᵍ calB) (f : A) :
    (HomogeneousLocalization.Away.map φ f).comp
        (HomogeneousLocalization.fromZeroRingHom calA (Submonoid.powers f)) =
      (HomogeneousLocalization.fromZeroRingHom calB (Submonoid.powers (φ f))).comp
        φ.gradedZeroRingHom := by
  apply RingHom.ext
  intro r
  apply HomogeneousLocalization.val_injective
  simp only [RingHom.comp_apply, HomogeneousLocalization.Away.map,
    HomogeneousLocalization.fromZeroRingHom, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk]
  congr 1
  apply Subtype.ext
  exact map_one φ

/-- The original full-domain Proj map commutes with its degree-zero structural maps. -/
@[reassoc]
theorem projMapOnTarget_toSpecZero (φ : calA →+*ᵍ calB) (hTop : projMapDomain φ = ⊤) :
    projMapOnTarget φ (projMapMap φ) hTop ≫ Proj.toSpecZero calA =
      Proj.toSpecZero calB ≫ Spec.map (CommRingCat.ofHom φ.gradedZeroRingHom) := by
  haveI : IsIso (projMapDomain φ).ι := projMapDomain_ι_isIso φ hTop
  apply (cancel_epi (projMapDomain φ).ι).mp
  rw [← Category.assoc, ι_comp_projMapOnTarget]
  apply (projMapOpenCover φ).hom_ext
  intro i
  change PositiveHomogeneous calA at i
  apply (cancel_epi (Proj.basicOpenIsoSpec calB (φ i.val)
    (φ.map_mem i.mem_degree) i.degree_pos).inv).mp
  change (Proj.basicOpenIsoSpec calB (φ i.val) (φ.map_mem i.mem_degree) i.degree_pos).inv ≫
      (Proj calB).homOfLE (basicOpen_le_projMapDomain φ i.degree_pos i.mem_degree) ≫
        projMapMap φ ≫ Proj.toSpecZero calA =
    (Proj.basicOpenIsoSpec calB (φ i.val) (φ.map_mem i.mem_degree) i.degree_pos).inv ≫
      (Proj calB).homOfLE (basicOpen_le_projMapDomain φ i.degree_pos i.mem_degree) ≫
        (projMapDomain φ).ι ≫ Proj.toSpecZero calB ≫ Spec.map (CommRingCat.ofHom φ.gradedZeroRingHom)
  rw [reassoc_of% (projMapMap_basicOpenIsoSpec_inv_comp φ i.degree_pos i.mem_degree),
    Scheme.homOfLE_ι_assoc]
  change Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map φ i.val)) ≫
      Proj.awayι calA i.val i.mem_degree i.degree_pos ≫ Proj.toSpecZero calA =
    Proj.awayι calB (φ i.val) (φ.map_mem i.mem_degree) i.degree_pos ≫
      Proj.toSpecZero calB ≫ Spec.map (CommRingCat.ofHom φ.gradedZeroRingHom)
  rw [Proj.awayι_toSpecZero, ← Category.assoc, Proj.awayι_toSpecZero]
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, gradedMap_fromZeroRingHom]

end FullDomain

namespace NatAffineOpenSectionProj

open Opposite SheafOfModules.RingedSite
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

/-- Nonnegative section algebras commute with affine-open base change whenever their actual
section comparisons are bijective. Neither integral grading nor twist presentations occur. -/
theorem isPullback_of_sectionBaseChange_bijective {S : Scheme.{u}}
    (𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf ℕ) [𝒜.IsCommutative]
    {U V : S.affineOpens} (h : U.1 ≤ V.1)
    (hbij : ∀ n, Function.Bijective (sectionBaseChange 𝒜 h n)) :
    let hTop := domain_eq_top_of_sectionBaseChange_surjective 𝒜 h (fun n _ ↦ (hbij n).2)
    IsPullback (projMapOnTarget (gradedRestriction 𝒜 h) (projMapMap (gradedRestriction 𝒜 h)) hTop)
      (toAffineOpen 𝒜 U) (toAffineOpen 𝒜 V) (S.homOfLE h) := by
  letI := (S.presheaf.map (homOfLE h).op).hom.toAlgebra
  let φ := baseChangeGradedHom 𝒜 h
  let ψ := tensorProductBaseChangePsi (R' := Γ(S, U.1)) (grading 𝒜 V.1)
  have hφsurj := fun n ↦ baseChangeGradedHom_graded_surjective 𝒜 h n (hbij n).2
  have hφ := projMapDomain_eq_top_of_graded_surjective φ hφsurj
  have hψ := projMapDomain_tensorProductBaseChange_eq_top (R' := Γ(S, U.1)) (grading 𝒜 V.1)
  have ht := domain_eq_top_of_sectionBaseChange_surjective 𝒜 h (fun n _ ↦ (hbij n).2)
  have he : φ.comp ψ = gradedRestriction 𝒜 h := baseChangeGradedHom_comp_psi 𝒜 h
  have hc : projMapDomain (φ.comp ψ) = ⊤ := he.symm ▸ ht
  have hcomp : projMapOnTarget φ (projMapMap φ) hφ ≫
      projMapOnTarget ψ (projMapMap ψ) hψ =
      projMapOnTarget (gradedRestriction 𝒜 h) (projMapMap (gradedRestriction 𝒜 h)) ht :=
    (projMapOnTarget_comp ψ φ hψ hφ hc).symm.trans (projMapOnTarget_congr he hc ht)
  haveI : IsIso (projMapOnTarget φ (projMapMap φ) hφ) :=
    projMapOnTarget_isIso_of_bijective φ (baseChangeRingHom_bijective 𝒜 h hbij) hφsurj hφ
  have hcoeff : projMapOnTarget φ (projMapMap φ) hφ ≫
      tensorProductBaseChangeProjToSpecBase (R' := Γ(S, U.1)) (grading 𝒜 V.1) =
      Proj.toSpecZero (grading 𝒜 U.1) ≫ Spec.map (CommRingCat.ofHom (baseToZero 𝒜 U.1)) := by
    rw [tensorProductBaseChangeProjToSpecBase, ← Category.assoc,
      projMapOnTarget_toSpecZero, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    apply Subtype.ext
    change baseChangeRingHom 𝒜 h (r ⊗ₜ (1 : sectionRing 𝒜 V.1)) =
      DirectSum.of (degree 𝒜 U.1) 0 (r • 𝒜.one (op U.1))
    rw [baseChangeRingHom_tmul, map_one]
    change r • DirectSum.of (degree 𝒜 U.1) 0 (𝒜.one (op U.1)) =
      DirectSum.of (degree 𝒜 U.1) 0 (r • 𝒜.one (op U.1))
    exact (DirectSum.of_smul (M := degree 𝒜 U.1) Γ(S, U.1) 0 r (𝒜.one (op U.1))).symm
  haveI : IsIso (projMapDomain ψ).ι := projMapDomain_ι_isIso ψ hψ
  have hs : IsPullback (projMapOnTarget ψ (projMapMap ψ) hψ)
      (tensorProductBaseChangeProjToSpecBase (R' := Γ(S, U.1)) (grading 𝒜 V.1))
      (projToSpecBase (grading 𝒜 V.1)) (Spec.map (S.presheaf.map (homOfLE h).op)) := by
    refine (tensorProductBaseChange_naturalSquare_isPullback
      (R' := Γ(S, U.1)) (grading 𝒜 V.1)).of_iso
      (asIso (projMapDomain ψ).ι) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simpa using (ι_comp_projMapOnTarget ψ hψ).symm
    · rfl
    · simp
    · rfl
  let e := asIso (projMapOnTarget φ (projMapMap φ) hφ)
  have hlocal : IsPullback
      (projMapOnTarget (gradedRestriction 𝒜 h) (projMapMap (gradedRestriction 𝒜 h)) ht)
      (Proj.toSpecZero (grading 𝒜 U.1) ≫ Spec.map (CommRingCat.ofHom (baseToZero 𝒜 U.1)))
      (projToSpecBase (grading 𝒜 V.1)) (Spec.map (S.presheaf.map (homOfLE h).op)) := by
    refine hs.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
    · apply (cancel_epi e.hom).mp
      simpa [e, ← Category.assoc] using hcomp
    · apply (cancel_epi e.hom).mp
      simpa [e, ← Category.assoc] using hcoeff
  have hu : Spec.map (S.presheaf.map (homOfLE h).op) ≫ V.2.isoSpec.inv =
      U.2.isoSpec.inv ≫ S.homOfLE h := by
    apply (cancel_mono V.1.ι).mp
    simpa only [Category.assoc, Scheme.homOfLE_ι, IsAffineOpen.isoSpec_inv_ι] using
      (V.2.map_fromSpec U.2 (homOfLE h).op)
  refine hlocal.of_iso (Iso.refl _) (Iso.refl _) U.2.isoSpec.symm V.2.isoSpec.symm
    (by simp) ?_ ?_ hu
  · rfl
  · simp only [projToSpecBase, algebraMap_zero_eq_baseToZero, toAffineOpen,
      Iso.symm_hom, Iso.refl_hom, Category.id_comp, Category.assoc]

end NatAffineOpenSectionProj

end AlgebraicGeometry
