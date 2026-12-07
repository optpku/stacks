module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Commutative
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Quasicoherent
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.ClosedImmersion
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.TensorProductBaseChange
public import Mathlib.Algebra.DirectSum.Algebra

/-!
# Affine-open base change for projective spectra

This file relates projective spectra of graded rings modelling the sections of a
quasi-coherent graded algebra sheaf on nested affine opens.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry

section TwistTransport

variable {A sigma : Type u} [CommRing A] [SetLike sigma A] [AddSubgroupClass sigma A]
variable {calA : Nat -> sigma} [GradedRing calA]

namespace ProjTwistPresentation

/-- Multiplication on the actual twists over a projective spectrum, transported through the
canonical identification of pullback along the identity. -/
noncomputable def mulOnSelf
    (P : ProjTwistPresentation calA)
    (W : ((Proj calA).Opens)ᵒᵖ) (a b : ℤ) :
    (P.actualTwist a).val.obj W →
      (P.actualTwist b).val.obj W →
        (P.actualTwist (a + b)).val.obj W :=
  fun x y ↦
    ((((Scheme.Modules.pullbackId (Proj calA)).hom.app
        (P.actualTwist (a + b))).val.app W).hom)
      (P.actualMul (𝟙 (Proj calA)) W a b
        ((((Scheme.Modules.pullbackId (Proj calA)).inv.app
            (P.actualTwist a)).val.app W).hom x)
        ((((Scheme.Modules.pullbackId (Proj calA)).inv.app
            (P.actualTwist b)).val.app W).hom y))

end ProjTwistPresentation

end TwistTransport

section MapTransport

variable {A B sigma tau : Type u}
variable [CommRing A] [SetLike sigma A] [AddSubgroupClass sigma A]
variable [CommRing B] [SetLike tau B] [AddSubgroupClass tau B]
variable {calA : Nat -> sigma} {calB : Nat -> tau} [GradedRing calA] [GradedRing calB]
variable {PcalA : ProjTwistPresentation calA} {PcalB : ProjTwistPresentation calB}
variable {psi : calA →+*ᵍ calB}

namespace ProjMap

/-- A comparison family on a full projective-spectrum map is compatible with multiplication
when it carries multiplication on pulled-back source twists to multiplication on target twists. -/
abbrev ThetaOnTargetMulCompatible
    (PcalA : ProjTwistPresentation calA)
    (PcalB : ProjTwistPresentation calB)
    (r : Proj calB ⟶ Proj calA)
    (theta : ∀ n : ℤ,
      (Scheme.Modules.pullback r).obj (PcalA.actualTwist n) ⟶ PcalB.actualTwist n) : Prop :=
  ∀ (W : ((Proj calB).Opens)ᵒᵖ) (a b : ℤ)
    (x : ((Scheme.Modules.pullback r).obj (PcalA.actualTwist a)).val.obj W)
    (y : ((Scheme.Modules.pullback r).obj (PcalA.actualTwist b)).val.obj W),
    (((theta (a + b)).val.app W).hom) (PcalA.actualMul r W a b x y) =
      PcalB.mulOnSelf W a b
        ((((theta a).val.app W).hom) x)
        ((((theta b).val.app W).hom) y)

/-- Transporting the theta family of a projective-spectrum map from a top natural domain to the
full target preserves multiplication. -/
theorem thetaOnTarget_mul
    (hProj : ProjMap PcalA PcalB psi)
    (hTop : projMapDomain psi = ⊤) :
    ThetaOnTargetMulCompatible PcalA PcalB
      (projMapOnTarget psi hProj.map hTop)
      (fun n ↦ projMapThetaOnTarget psi (PcalA.actualTwist n) (PcalB.actualTwist n)
        hProj.map (hProj.theta n) hTop (projMapDomainTopInclusion_comp_ι psi hTop)) := sorry

/-- The fraction chart is the actual inverse image chart for the full-domain map.
The identification uses the prescribed fraction formula and preimage of standard opens. -/
theorem standardChart_isPullback
    (psi : calA →+*ᵍ calB) (hTop : projMapDomain psi = ⊤)
    {f : A} {d : ℕ} (hf : f ∈ calA d) (hd : 0 < d) :
    IsPullback (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map psi f)))
      (Proj.awayι calB (psi f) (psi.map_mem hf) hd)
      (Proj.awayι calA f hf hd)
      (projMapOnTarget psi (projMapMap psi) hTop) := by
  let j := (projMapDomain psi).ι
  let k := projMapDomainTopInclusion psi hTop
  have hkj : k ≫ j = 𝟙 _ := projMapDomainTopInclusion_comp_ι psi hTop
  have hjk : j ≫ k = 𝟙 _ := by
    apply (cancel_mono j).mp
    simp [Category.assoc, hkj]
  have hchart : Proj.awayι calB (psi f) (psi.map_mem hf) hd ≫
      projMapOnTarget psi (projMapMap psi) hTop =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map psi f)) ≫
        Proj.awayι calA f hf hd := by
    have hi : (Proj.basicOpen calB (psi f)).ι ≫ k =
        (Proj calB).homOfLE (basicOpen_le_projMapDomain psi hd hf) := by
      apply (cancel_mono j).mp
      simp [Category.assoc, hkj, j]
    change (Proj.basicOpenIsoSpec calB (psi f) (psi.map_mem hf) hd).inv ≫
      ((Proj.basicOpen calB (psi f)).ι ≫ k) ≫ projMapMap psi = _
    rw [hi]
    exact projMapMap_basicOpenIsoSpec_inv_comp psi hd hf
  apply IsOpenImmersion.isPullback _ _ _ _ hchart
  rw [Proj.opensRange_awayι, Proj.opensRange_awayι]
  have hpre := projMapMap_preimage_basicOpen psi hd hf
  rw [← hpre]
  ext x
  change (projMapMap psi) (k x) ∈ Proj.basicOpen calA f ↔
    x ∈ j '' ((projMapMap psi) ⁻¹' (Proj.basicOpen calA f : Set _))
  constructor
  · intro hx
    exact ⟨k x, hx, congrArg (fun g : Proj calB ⟶ Proj calB => g x) hkj⟩
  · rintro ⟨y, hy, rfl⟩
    have he : k (j y) = y := congrArg (fun g => g y) hjk
    change (projMapMap psi) y ∈ Proj.basicOpen calA f at hy
    change (projMapMap psi) (k (j y)) ∈ Proj.basicOpen calA f
    rw [he]
    exact hy

end ProjMap

end MapTransport

namespace AffineOpenSectionProj


section SectionBaseChange

open scoped TensorProduct

variable {S : Scheme.{u}} {U U' : S.affineOpens}

/-- The coefficient algebra for restriction to a smaller affine open. -/
abbrev restrictionAlgebra (h : (U : S.Opens) ≤ (U' : S.Opens)) :
    Algebra (S.presheaf.obj (Opposite.op (U' : S.Opens)))
      (S.presheaf.obj (Opposite.op (U : S.Opens))) :=
  (S.presheaf.map (homOfLE h).op).hom.toAlgebra

variable (h : (U : S.Opens) ≤ (U' : S.Opens))
variable (𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf)

/-- Restriction of an actual section, with its target module made explicit. -/
def sectionRestriction (n : ℤ)
    (x : (𝒜.obj n).val.obj (Opposite.op (U' : S.Opens))) :
    (𝒜.obj n).val.obj (Opposite.op (U : S.Opens)) :=
  ((𝒜.obj n).val.map (homOfLE h).op).hom x

/-- Restriction of scalars for sections on the smaller affine open. -/
abbrev restrictionModule (n : ℤ) :
    Module (S.presheaf.obj (Opposite.op (U' : S.Opens)))
      ((𝒜.obj n).val.obj (Opposite.op (U : S.Opens))) :=
  Module.compHom _ (S.presheaf.map (homOfLE h).op).hom

/-- The actual restriction of homogeneous sections, viewed as a linear map over the
larger affine open's ring of functions. -/
def sectionRestrictionLinear (n : ℤ) :
    letI := restrictionModule h 𝒜 n
    (𝒜.obj n).val.obj (Opposite.op (U' : S.Opens)) →ₗ[
      S.presheaf.obj (Opposite.op (U' : S.Opens))]
      (𝒜.obj n).val.obj (Opposite.op (U : S.Opens)) := by
  letI := restrictionModule h 𝒜 n
  exact
    { toFun := ((𝒜.obj n).val.map (homOfLE h).op).hom
      map_add' := map_add _
      map_smul' := fun r x ↦ ((𝒜.obj n).val.map (homOfLE h).op).hom.map_smul r x }

/-- The canonical affine-section scalar-extension comparison. Its formula is
`r ⊗ x ↦ r • x|U`; no quasi-coherence or choice is used to construct it. -/
def sectionBaseChange (n : ℤ) :
    letI := restrictionAlgebra h
    (S.presheaf.obj (Opposite.op (U : S.Opens))) ⊗[
      S.presheaf.obj (Opposite.op (U' : S.Opens))]
      ((𝒜.obj n).val.obj (Opposite.op (U' : S.Opens))) →ₗ[
        S.presheaf.obj (Opposite.op (U : S.Opens))]
      (𝒜.obj n).val.obj (Opposite.op (U : S.Opens)) := by
  letI := restrictionAlgebra h
  letI := restrictionModule h 𝒜 n
  letI : IsScalarTower (S.presheaf.obj (Opposite.op (U' : S.Opens)))
      (S.presheaf.obj (Opposite.op (U : S.Opens)))
      ((𝒜.obj n).val.obj (Opposite.op (U : S.Opens))) :=
    IsScalarTower.of_compHom _ _ _
  exact (sectionRestrictionLinear h 𝒜 n).liftBaseChange _

@[simp]
theorem sectionBaseChange_tmul (n : ℤ)
    (r : S.presheaf.obj (Opposite.op (U : S.Opens)))
    (x : (𝒜.obj n).val.obj (Opposite.op (U' : S.Opens))) :
    letI := restrictionAlgebra h
    sectionBaseChange h 𝒜 n (r ⊗ₜ x) =
      r • sectionRestriction h 𝒜 n x := rfl

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison carries homogeneous products of pure tensors to the actual sheaf
multiplication. This compatibility holds before imposing quasi-coherence. -/
theorem sectionBaseChange_mul_tmul (n m : ℤ)
    (r s : S.presheaf.obj (Opposite.op (U : S.Opens)))
    (x : (𝒜.obj n).val.obj (Opposite.op (U' : S.Opens)))
    (y : (𝒜.obj m).val.obj (Opposite.op (U' : S.Opens))) :
    letI := restrictionAlgebra h
    sectionBaseChange h 𝒜 (n + m)
        ((r * s) ⊗ₜ 𝒜.mul (Opposite.op (U' : S.Opens)) n m x y) =
      𝒜.mul (Opposite.op (U : S.Opens)) n m
        (sectionBaseChange h 𝒜 n (r ⊗ₜ x))
        (sectionBaseChange h 𝒜 m (s ⊗ₜ y)) := by
  dsimp only [sectionBaseChange_tmul, sectionRestriction]
  rw [𝒜.map_mul, LinearMap.map_smul₂, map_smul, smul_smul]

/-- The explicit scalar-extension formula is compatible with successive affine restrictions.
Pure tensors generate the source, so this is also the computation rule for iterated comparison. -/
theorem sectionBaseChange_restrict_tmul {U'' : S.affineOpens}
    (h' : (U' : S.Opens) ≤ (U'' : S.Opens)) (n : ℤ)
    (r : S.presheaf.obj (Opposite.op (U : S.Opens)))
    (x : (𝒜.obj n).val.obj (Opposite.op (U'' : S.Opens))) :
    letI := restrictionAlgebra h'
    letI := restrictionAlgebra (h.trans h')
    sectionBaseChange (h.trans h') 𝒜 n (r ⊗ₜ x) =
      r • sectionRestriction h 𝒜 n
        (sectionBaseChange h' 𝒜 n (1 ⊗ₜ x)) := by
  simp only [sectionBaseChange_tmul, one_smul]
  congr 1
  change (𝒜.obj n).val.map ((homOfLE h').op ≫ (homOfLE h).op) x =
    (𝒜.obj n).val.map (homOfLE h).op ((𝒜.obj n).val.map (homOfLE h').op x)
  exact (𝒜.obj n).val.map_comp_apply _ _ x

/-- The affine quasi-coherent section theorem applied degree by degree. This obligation
concerns the specified comparison map, rather than an unspecified isomorphic object. -/
theorem sectionBaseChange_bijective (hqc : 𝒜.IsQuasicoherent) (n : ℤ) :
    Function.Bijective (sectionBaseChange h 𝒜 n) := sorry

end SectionBaseChange

section

variable {S : Scheme.{u}}
variable {U U' : S.affineOpens}
variable {A A' sigma tau : Type u}
variable [CommRing A] [SetLike sigma A] [AddSubgroupClass sigma A]
variable [CommRing A'] [SetLike tau A'] [AddSubgroupClass tau A']
variable (calA : ℕ → sigma) [GradedRing calA]
variable (calA' : ℕ → tau) [GradedRing calA']

/-- Degreewise additive identifications between affine-open sections of a graded algebra sheaf
and a graded ring model preserve the degree-zero unit and all homogeneous products. -/
abbrev IsAffineOpenSectionModel
    (𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf)
    (U : S.affineOpens)
    (model : ∀ d : ℕ,
      (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ calA d) : Prop :=
  model 0 (𝒜.one (Opposite.op (U : S.Opens))) =
      (1 : calA 0) ∧
    ∀ (d e : ℕ)
      (x : (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)))
      (y : (𝒜.obj (Int.ofNat e)).val.obj (Opposite.op (U : S.Opens))),
      HEq
        (𝒜.mul (Opposite.op (U : S.Opens)) (Int.ofNat d) (Int.ofNat e) x y)
        ((model (d + e)).symm
          ((SetLike.gMul calA).mul (model d x) (model e y)))

/-- A compatible affine-open section model carries the sheaf unit to the graded unit. -/
theorem IsAffineOpenSectionModel.one_eq
    (𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf)
    (U : S.affineOpens)
    (model : ∀ d : ℕ,
      (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ calA d)
    (hModel : IsAffineOpenSectionModel calA 𝒜 U model) :
    model 0 (𝒜.one (Opposite.op (U : S.Opens))) =
      (1 : calA 0) :=
  hModel.1

/-- A compatible affine-open section model carries homogeneous sheaf multiplication to the
graded multiplication of its model. -/
theorem IsAffineOpenSectionModel.mul_eq
    (𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf)
    (U : S.affineOpens)
    (model : ∀ d : ℕ,
      (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ calA d)
    (hModel : IsAffineOpenSectionModel calA 𝒜 U model)
    (d e : ℕ)
    (x : (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)))
    (y : (𝒜.obj (Int.ofNat e)).val.obj (Opposite.op (U : S.Opens))) :
    HEq
      (𝒜.mul (Opposite.op (U : S.Opens)) (Int.ofNat d) (Int.ofNat e) x y)
      ((model (d + e)).symm
        ((SetLike.gMul calA).mul (model d x) (model e y))) :=
  hModel.2 d e x y

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The scalar action on the chosen degree-zero unit satisfies the ring-homomorphism laws after
transport to an affine-open graded-ring model. -/
theorem degreeZeroStructureMap_spec
    (𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf)
    (U : S.affineOpens)
    (model : ∀ d : ℕ,
      (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ calA d)
    (hModel : IsAffineOpenSectionModel calA 𝒜 U model) :
    let f := fun r : S.presheaf.obj (Opposite.op (U : S.Opens)) ↦
      model 0 (r • 𝒜.one (Opposite.op (U : S.Opens)))
    f 0 = 0 ∧ f 1 = 1 ∧
      (∀ x y, f (x + y) = f x + f y) ∧
        ∀ x y, f (x * y) = f x * f y := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simpa using hModel.1
  · intro x y
    simp only [add_smul, map_add]
  · intro x y
    have hm := congrArg (model 0)
      (eq_of_heq (hModel.2 0 0
        (x • 𝒜.one (Opposite.op (U : S.Opens)))
        (y • 𝒜.one (Opposite.op (U : S.Opens)))))
    rw [AddEquiv.apply_symm_apply] at hm
    change model 0 (𝒜.mul _ 0 0 (x • 𝒜.one _) (y • 𝒜.one _)) =
      model 0 (x • 𝒜.one _) * model 0 (y • 𝒜.one _) at hm
    rw [LinearMap.map_smul₂,
      (𝒜.mul (Opposite.op (U : S.Opens)) 0 0 (𝒜.one _)).map_smul,
      eq_of_heq (𝒜.one_mul (Opposite.op (U : S.Opens)) 0 (𝒜.one _)), smul_smul] at hm
    exact hm


/-- The degree-zero structure homomorphism of an affine-open section model sends a function
`r` to the model of `r • 1`. -/
noncomputable def degreeZeroStructureMap
    (𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf)
    (U : S.affineOpens)
    (model : ∀ d : ℕ,
      (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ calA d)
    (hModel : IsAffineOpenSectionModel calA 𝒜 U model) :
    S.presheaf.obj (Opposite.op (U : S.Opens)) →+* calA 0 where
  toFun r := model 0 (r • 𝒜.one (Opposite.op (U : S.Opens)))
  map_zero' := (degreeZeroStructureMap_spec calA 𝒜 U model hModel).1
  map_one' := (degreeZeroStructureMap_spec calA 𝒜 U model hModel).2.1
  map_add' := (degreeZeroStructureMap_spec calA 𝒜 U model hModel).2.2.1
  map_mul' := (degreeZeroStructureMap_spec calA 𝒜 U model hModel).2.2.2

set_option backward.isDefEq.respectTransparency false in
/-- Scalar multiplication in the model is multiplication by the image of the function
in degree zero. Additive models alone do not supply this statement: `hModel` is essential. -/
theorem model_smul
    (𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf)
    (U : S.affineOpens)
    (model : ∀ d : ℕ,
      (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ calA d)
    (hModel : IsAffineOpenSectionModel calA 𝒜 U model)
    (d : ℕ) (r : S.presheaf.obj (Opposite.op (U : S.Opens)))
    (x : (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens))) :
    (model d (r • x) : A) =
      (degreeZeroStructureMap calA 𝒜 U model hModel r : A) * (model d x : A) := by
  have hunit := eq_of_heq (𝒜.mul_one (Opposite.op (U : S.Opens)) (Int.ofNat d) x)
  have hm := congrArg (fun z ↦ (model d z : A))
    (eq_of_heq (hModel.2 d 0 x (r • 𝒜.one (Opposite.op (U : S.Opens)))))
  simp only [Nat.add_zero, AddEquiv.apply_symm_apply] at hm
  change (model d (𝒜.mul (Opposite.op (U : S.Opens)) (Int.ofNat d) 0 x
      (r • 𝒜.one _)) : A) = (model d x : A) * (model 0 (r • 𝒜.one _) : A) at hm
  rw [(𝒜.mul (Opposite.op (U : S.Opens)) (Int.ofNat d) 0 x).map_smul, hunit] at hm
  simpa [degreeZeroStructureMap, mul_comm] using hm


/-- The scalar-extension comparison transported to the chosen additive section model.
The source uses actual sheaf sections, so no module structure is imposed on an arbitrary model. -/
def modelBaseChange
    (h : (U : S.Opens) ≤ (U' : S.Opens))
    (𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf)
    (model : ∀ d : ℕ,
      (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ calA d)
    (d : ℕ) :
    letI := restrictionAlgebra h
    (S.presheaf.obj (Opposite.op (U : S.Opens))) ⊗[
      S.presheaf.obj (Opposite.op (U' : S.Opens))]
      ((𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U' : S.Opens))) →+ calA d :=
  (model d).toAddMonoidHom.comp (sectionBaseChange h 𝒜 (Int.ofNat d)).toAddMonoidHom

/-- Transport to an additive section model preserves bijectivity of the specified map. -/
theorem modelBaseChange_bijective
    (h : (U : S.Opens) ≤ (U' : S.Opens))
    (𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf)
    (hqc : 𝒜.IsQuasicoherent)
    (model : ∀ d : ℕ,
      (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ calA d)
    (d : ℕ) : Function.Bijective (modelBaseChange calA h 𝒜 model d) :=
  (model d).bijective.comp (sectionBaseChange_bijective h 𝒜 hqc (Int.ofNat d))

/-- The structure morphism from the projective spectrum of an affine-open section model to the
affine open is induced by its canonical degree-zero structure homomorphism. -/
noncomputable def toAffineOpen
    (𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf)
    (U : S.affineOpens)
    (model : ∀ d : ℕ,
      (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ calA d)
    (hModel : IsAffineOpenSectionModel calA 𝒜 U model) :
    Proj calA ⟶ (U : S.Opens).toScheme :=
  Proj.toSpecZero calA ≫
    Spec.map (CommRingCat.ofHom (degreeZeroStructureMap calA 𝒜 U model hModel)) ≫
    U.2.isoSpec.inv

/-- The actual coefficient algebra on a section-model standard chart. -/
abbrev chartCoefficientAlgebra
    (𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf)
    (U : S.affineOpens)
    (model : ∀ d : ℕ,
      (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ calA d)
    (hModel : IsAffineOpenSectionModel calA 𝒜 U model) (f : A) :
    Algebra (S.presheaf.obj (Opposite.op (U : S.Opens)))
      (HomogeneousLocalization.Away calA f) :=
  ((HomogeneousLocalization.fromZeroRingHom calA (Submonoid.powers f)).comp
    (degreeZeroStructureMap calA 𝒜 U model hModel)).toAlgebra

section ChartComparison

variable (h : (U : S.Opens) ≤ (U' : S.Opens))
variable (𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf)
variable (model : ∀ d : ℕ,
  (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ calA d)
variable (model' : ∀ d : ℕ,
  (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U' : S.Opens)) ≃+ calA' d)
variable (hModel : IsAffineOpenSectionModel calA 𝒜 U model)
variable (hModel' : IsAffineOpenSectionModel calA' 𝒜 U' model')
variable (sectionRestrict : calA' →+*ᵍ calA)
variable (sectionRestrict_spec :
  ∀ d : ℕ, ∀ x : calA' d,
    model d ((((𝒜.obj (Int.ofNat d)).val.map (homOfLE h).op).hom)
      ((model' d).symm x)) = (sectionRestrict.gradedAddHom d) x)

include sectionRestrict_spec

/-- The specified restriction of graded models commutes with their function-ring maps. -/
theorem degreeZero_restrict
    (r : S.presheaf.obj (Opposite.op (U' : S.Opens))) :
    sectionRestrict.gradedAddHom 0 (degreeZeroStructureMap calA' 𝒜 U' model' hModel' r) =
      degreeZeroStructureMap calA 𝒜 U model hModel
        ((S.presheaf.map (homOfLE h).op).hom r) := by
  have hs := sectionRestrict_spec 0 (model' 0 (r • 𝒜.one (Opposite.op (U' : S.Opens))))
  rw [AddEquiv.symm_apply_apply] at hs
  change sectionRestrict.gradedAddHom 0 (model' 0 (r • 𝒜.one _)) =
    model 0 ((S.presheaf.map (homOfLE h).op).hom r • 𝒜.one _)
  rw [← hs]
  congr 1
  exact ((𝒜.obj 0).val.map_smul (homOfLE h).op r (𝒜.one _)).trans
    (congrArg (fun z : (𝒜.obj 0).val.obj (Opposite.op (U : S.Opens)) ↦
      (S.presheaf.map (homOfLE h).op).hom r • z)
      (𝒜.map_one (homOfLE h).op))

/-- Coefficient naturality survives passage to homogeneous fractions. -/
theorem chartCoefficient_naturality (f : A') :
    (HomogeneousLocalization.Away.map sectionRestrict f).comp
        ((HomogeneousLocalization.fromZeroRingHom calA' (Submonoid.powers f)).comp
          (degreeZeroStructureMap calA' 𝒜 U' model' hModel')) =
      ((HomogeneousLocalization.fromZeroRingHom calA (Submonoid.powers (sectionRestrict f))).comp
        (degreeZeroStructureMap calA 𝒜 U model hModel)).comp
          (S.presheaf.map (homOfLE h).op).hom := by
  apply RingHom.ext
  intro r
  apply HomogeneousLocalization.val_injective
  have hn := congrArg Subtype.val
    (degreeZero_restrict calA calA' h 𝒜 model model' hModel hModel'
      sectionRestrict sectionRestrict_spec r)
  simp only [RingHom.comp_apply, HomogeneousLocalization.Away.map,
    HomogeneousLocalization.fromZeroRingHom, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk]
  congr 1
  apply Subtype.ext
  change sectionRestrict (1 : A') = (1 : A)
  exact map_one sectionRestrict

/-- The actual tensor/fraction comparison for affine-open section models. -/
def chartBaseChange (f : A') :
    letI := restrictionAlgebra h
    letI := chartCoefficientAlgebra calA' 𝒜 U' model' hModel' f
    (S.presheaf.obj (Opposite.op (U : S.Opens))) ⊗[
      S.presheaf.obj (Opposite.op (U' : S.Opens))]
      (HomogeneousLocalization.Away calA' f) →+*
        HomogeneousLocalization.Away calA (sectionRestrict f) := by
  letI := restrictionAlgebra h
  letI := chartCoefficientAlgebra calA' 𝒜 U' model' hModel' f
  letI := chartCoefficientAlgebra calA 𝒜 U model hModel (sectionRestrict f)
  letI : Algebra (S.presheaf.obj (Opposite.op (U' : S.Opens)))
      (HomogeneousLocalization.Away calA (sectionRestrict f)) :=
    Algebra.restrictScalars _ (S.presheaf.obj (Opposite.op (U : S.Opens))) _
  letI : IsScalarTower (S.presheaf.obj (Opposite.op (U' : S.Opens)))
      (S.presheaf.obj (Opposite.op (U : S.Opens)))
      (HomogeneousLocalization.Away calA (sectionRestrict f)) :=
    IsScalarTower.of_algebraMap_eq' rfl
  exact (AlgHom.liftEquiv _ _ _ _
    { HomogeneousLocalization.Away.map sectionRestrict f with
      commutes' := fun r ↦ congrArg (fun k ↦ k r)
        (chartCoefficient_naturality calA calA' h 𝒜 model model' hModel hModel'
          sectionRestrict sectionRestrict_spec f) }).toRingHom

/-- On a pure tensor, the section-model chart comparison is scalar multiplication followed
by the specified homogeneous-fraction restriction. -/
theorem chartBaseChange_tmul (f : A')
    (r : S.presheaf.obj (Opposite.op (U : S.Opens)))
    (z : HomogeneousLocalization.Away calA' f) :
    letI := restrictionAlgebra h
    letI := chartCoefficientAlgebra calA' 𝒜 U' model' hModel' f
    chartBaseChange calA calA' h 𝒜 model model' hModel hModel'
        sectionRestrict sectionRestrict_spec f (r ⊗ₜ z) =
      (HomogeneousLocalization.fromZeroRingHom calA (Submonoid.powers (sectionRestrict f)))
        (degreeZeroStructureMap calA 𝒜 U model hModel r) *
          HomogeneousLocalization.Away.map sectionRestrict f z := rfl

/-- The chart comparison commutes with restriction to a standard-open overlap. This
identity on pure tensors determines the restriction compatibility of the comparison maps. -/
theorem chartBaseChange_awayMap {f g : A'} {d e : ℕ}
    (hf : f ∈ calA' d) (hg : g ∈ calA' e)
    (r : S.presheaf.obj (Opposite.op (U : S.Opens)))
    (z : HomogeneousLocalization.Away calA' f) :
    letI := restrictionAlgebra h
    letI := chartCoefficientAlgebra calA' 𝒜 U' model' hModel' f
    letI := chartCoefficientAlgebra calA' 𝒜 U' model' hModel' (f * g)
    HomogeneousLocalization.awayMap calA (sectionRestrict.map_mem hg)
        (map_mul sectionRestrict f g)
        (chartBaseChange calA calA' h 𝒜 model model' hModel hModel'
          sectionRestrict sectionRestrict_spec f (r ⊗ₜ z)) =
      chartBaseChange calA calA' h 𝒜 model model' hModel hModel'
        sectionRestrict sectionRestrict_spec (f * g)
        (r ⊗ₜ HomogeneousLocalization.awayMap calA' hg rfl z) := by
  rw [chartBaseChange_tmul, chartBaseChange_tmul,
    (HomogeneousLocalization.awayMap calA (sectionRestrict.map_mem hg)
      (map_mul sectionRestrict f g)).map_mul,
    HomogeneousLocalization.awayMap_fromZeroRingHom]
  congr 1
  have hnat :
      (HomogeneousLocalization.awayMap calA (sectionRestrict.map_mem hg)
        (map_mul sectionRestrict f g)).comp
          (HomogeneousLocalization.Away.map sectionRestrict f) =
        (HomogeneousLocalization.Away.map sectionRestrict (f * g)).comp
          (HomogeneousLocalization.awayMap calA' hg rfl) := by
    apply RingHom.ext
    intro t
    obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective calA' hf t
    apply HomogeneousLocalization.val_injective
    simp [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.awayMap_mk,
      map_mul, map_pow]
  exact congrArg (fun k ↦ k z) hnat

/-- Quasi-coherence makes the specified section-model tensor/fraction comparison invertible.
This is the only unproved input used to take its unique inverse (D1). -/
theorem chartBaseChange_isIso [𝒜.IsCommutative] (hqc : 𝒜.IsQuasicoherent)
    {f : A'} {d : ℕ} (hf : f ∈ calA' d) (hd : 0 < d) :
    IsIso (CommRingCat.ofHom
      (chartBaseChange calA calA' h 𝒜 model model' hModel hModel'
        sectionRestrict sectionRestrict_spec f)) := sorry

/-- The canonical chart-ring comparison as an isomorphism; its inverse is tied to the
specified forward comparison, rather than chosen from existence of some isomorphism. -/
def chartBaseChangeIso [𝒜.IsCommutative] (hqc : 𝒜.IsQuasicoherent)
    {f : A'} {d : ℕ} (hf : f ∈ calA' d) (hd : 0 < d) :
    letI := restrictionAlgebra h
    letI := chartCoefficientAlgebra calA' 𝒜 U' model' hModel' f
    CommRingCat.of ((S.presheaf.obj (Opposite.op (U : S.Opens))) ⊗[
      S.presheaf.obj (Opposite.op (U' : S.Opens))] (HomogeneousLocalization.Away calA' f)) ≅
      CommRingCat.of (HomogeneousLocalization.Away calA (sectionRestrict f)) :=
  letI := chartBaseChange_isIso calA calA' h 𝒜 model model' hModel hModel'
    sectionRestrict sectionRestrict_spec hqc hf hd
  asIso (CommRingCat.ofHom (chartBaseChange calA calA' h 𝒜 model model' hModel hModel'
    sectionRestrict sectionRestrict_spec f))

/-- Invertibility of the specified chart comparison gives the cartesian square on
spectra of chart rings. The two legs retain their original coefficient and fraction maps. -/
theorem chartBaseChange_spec_isPullback (f : A')
    (hChart : IsIso (CommRingCat.ofHom
      (chartBaseChange calA calA' h 𝒜 model model' hModel hModel'
        sectionRestrict sectionRestrict_spec f))) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map sectionRestrict f)))
      (Spec.map (CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom calA (Submonoid.powers (sectionRestrict f))).comp
          (degreeZeroStructureMap calA 𝒜 U model hModel))))
      (Spec.map (CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom calA' (Submonoid.powers f)).comp
          (degreeZeroStructureMap calA' 𝒜 U' model' hModel'))))
      (Spec.map (S.presheaf.map (homOfLE h).op)) := by
  letI := restrictionAlgebra h
  letI := chartCoefficientAlgebra calA' 𝒜 U' model' hModel' f
  letI := hChart
  have hp : IsPushout
      (S.presheaf.map (homOfLE h).op)
      (CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom calA' (Submonoid.powers f)).comp
          (degreeZeroStructureMap calA' 𝒜 U' model' hModel')))
      (CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom calA (Submonoid.powers (sectionRestrict f))).comp
          (degreeZeroStructureMap calA 𝒜 U model hModel)))
      (CommRingCat.ofHom (HomogeneousLocalization.Away.map sectionRestrict f)) :=
    (CommRingCat.isPushout_tensorProduct
    (S.presheaf.obj (Opposite.op (U' : S.Opens)))
    (S.presheaf.obj (Opposite.op (U : S.Opens)))
    (HomogeneousLocalization.Away calA' f)).of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (asIso (CommRingCat.ofHom (chartBaseChange calA calA' h 𝒜 model model' hModel hModel'
        sectionRestrict sectionRestrict_spec f))) (by rfl) (by rfl)
      (by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro r
        change chartBaseChange calA calA' h 𝒜 model model' hModel hModel'
          sectionRestrict sectionRestrict_spec f (r ⊗ₜ 1) = _
        rw [chartBaseChange_tmul, map_one, mul_one]
        rfl)
      (by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro z
        change chartBaseChange calA calA' h 𝒜 model model' hModel hModel'
          sectionRestrict sectionRestrict_spec f (1 ⊗ₜ z) = _
        rw [chartBaseChange_tmul, map_one, map_one, one_mul]
        rfl)
  exact (isPullback_SpecMap_of_isPushout _ _ _ _ hp).flip

end ChartComparison

/-- Quasi-coherent restriction between nested affine opens gives a graded map whose natural
projective-spectrum domain is the whole source projective spectrum. -/
theorem domain_eq_top
    (h : (U : S.Opens) ≤ (U' : S.Opens))
    (𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf)
    [𝒜.IsCommutative]
    (hqc : 𝒜.IsQuasicoherent)
    (model : ∀ d : ℕ,
      (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ calA d)
    (model' : ∀ d : ℕ,
      (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U' : S.Opens)) ≃+ calA' d)
    (hModel : IsAffineOpenSectionModel calA 𝒜 U model)
    (hModel' : IsAffineOpenSectionModel calA' 𝒜 U' model')
    (sectionRestrict : calA' →+*ᵍ calA)
    (sectionRestrict_spec :
      ∀ d : ℕ, ∀ x : calA' d,
        model d
            ((((𝒜.obj (Int.ofNat d)).val.map (homOfLE h).op).hom)
              ((model' d).symm x)) =
          (sectionRestrict.gradedAddHom d) x) :
    projMapDomain sectionRestrict = ⊤ := by
  letI := restrictionAlgebra h
  apply top_unique
  intro point _
  by_contra hpoint
  have hrestrict (d : ℕ) (hd : 0 < d) (x : calA' d) :
      sectionRestrict x ∈ point.asHomogeneousIdeal.toIdeal := by
    by_contra hmem
    exact hpoint (TopologicalSpace.Opens.mem_iSup.mpr
      ⟨⟨x, d, hd, x.property⟩, hmem⟩)
  apply point.not_irrelevant_le
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro d hd a ha
  change a ∈ point.asHomogeneousIdeal.toIdeal
  obtain ⟨t, ht⟩ := (modelBaseChange_bijective calA h 𝒜 hqc model d).2 ⟨a, ha⟩
  have hmem : (modelBaseChange calA h 𝒜 model d t : A) ∈
      point.asHomogeneousIdeal.toIdeal := by
    clear ht
    induction t using TensorProduct.induction_on with
    | zero => simpa using Ideal.zero_mem point.asHomogeneousIdeal.toIdeal
    | add x y hx hy =>
        simpa using Ideal.add_mem point.asHomogeneousIdeal.toIdeal hx hy
    | tmul r x =>
        change (model d (r • sectionRestriction h 𝒜 (Int.ofNat d) x) : A) ∈ _
        rw [model_smul calA 𝒜 U model hModel]
        apply Ideal.mul_mem_left
        have hs := congrArg Subtype.val (sectionRestrict_spec d (model' d x))
        simp only [AddEquiv.symm_apply_apply] at hs
        exact hs.symm ▸ hrestrict d hd (model' d x)
  simpa only [DirectSum.lof_eq_of, ht] using hmem

/-- On a standard-open pullback chart, invertibility of the specified tensor/fraction
comparison gives the local cartesian square. This named obligation includes identifying the
pullback cover with the fraction chart; it does not assume the global cartesian conclusion. -/
theorem isPullback_standardChart
    (h : (U : S.Opens) ≤ (U' : S.Opens))
    (𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf)
    [𝒜.IsCommutative]
    (hqc : 𝒜.IsQuasicoherent)
    (model : ∀ d : ℕ,
      (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ calA d)
    (model' : ∀ d : ℕ,
      (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U' : S.Opens)) ≃+ calA' d)
    (hModel : IsAffineOpenSectionModel calA 𝒜 U model)
    (hModel' : IsAffineOpenSectionModel calA' 𝒜 U' model')
    (sectionRestrict : calA' →+*ᵍ calA)
    (sectionRestrict_spec :
      ∀ d : ℕ, ∀ x : calA' d,
        model d
            ((((𝒜.obj (Int.ofNat d)).val.map (homOfLE h).op).hom)
              ((model' d).symm x)) =
          (sectionRestrict.gradedAddHom d) x)
    (i : (Proj.affineOpenCover calA').I₀)
    (hChart : IsIso (CommRingCat.ofHom
      (chartBaseChange calA calA' h 𝒜 model model' hModel hModel'
        sectionRestrict sectionRestrict_spec (i.2 : A')))) :
    let hTop := domain_eq_top calA calA' h 𝒜 hqc model model' hModel hModel'
      sectionRestrict sectionRestrict_spec
    let r := projMapOnTarget sectionRestrict (projMapMap sectionRestrict) hTop
    let cover := (Proj.affineOpenCover calA').openCover
    CategoryTheory.IsPullback
      (cover.pullbackHom r i)
      ((cover.pullback₁ r).f i ≫ toAffineOpen calA 𝒜 U model hModel)
      (cover.f i ≫ toAffineOpen calA' 𝒜 U' model' hModel')
      (S.homOfLE h) := by
  let hTop := domain_eq_top calA calA' h 𝒜 hqc model model' hModel hModel'
    sectionRestrict sectionRestrict_spec
  let r := projMapOnTarget sectionRestrict (projMapMap sectionRestrict) hTop
  let cover := (Proj.affineOpenCover calA').openCover
  have hp : IsPullback
      (Proj.awayι calA (sectionRestrict (i.2 : A'))
        (sectionRestrict.map_mem i.2.property) i.1.property)
      (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map sectionRestrict (i.2 : A'))))
      r (cover.f i) :=
    (ProjMap.standardChart_isPullback sectionRestrict hTop i.2.property i.1.property).flip
  have hu : Spec.map (S.presheaf.map (homOfLE h).op) ≫ U'.2.isoSpec.inv =
      U.2.isoSpec.inv ≫ S.homOfLE h := by
    apply (cancel_mono (U' : S.Opens).ι).mp
    simpa only [Category.assoc, Scheme.homOfLE_ι, IsAffineOpen.isoSpec_inv_ι] using
      (U'.2.map_fromSpec U.2 (homOfLE h).op)
  have hs := chartBaseChange_spec_isPullback calA calA' h 𝒜 model model'
    hModel hModel' sectionRestrict sectionRestrict_spec (i.2 : A') hChart
  have hlocal : IsPullback
      (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map sectionRestrict (i.2 : A'))))
      (Proj.awayι calA (sectionRestrict (i.2 : A'))
        (sectionRestrict.map_mem i.2.property) i.1.property ≫ toAffineOpen calA 𝒜 U model hModel)
      (cover.f i ≫ toAffineOpen calA' 𝒜 U' model' hModel') (S.homOfLE h) := by
    refine hs.of_iso (Iso.refl _) (Iso.refl _) U.2.isoSpec.symm U'.2.isoSpec.symm
      (by simp) ?_ ?_ hu
    · simp only [Iso.symm_hom, Iso.refl_hom, Category.id_comp, toAffineOpen,
        ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    · change _ = 𝟙 _ ≫ Proj.awayι calA' (i.2 : A') i.2.property i.1.property ≫ _
      simp only [Iso.symm_hom, Category.id_comp, toAffineOpen,
        ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let e := hp.isoPullback
  change IsPullback (Limits.pullback.snd r (cover.f i))
    (Limits.pullback.fst r (cover.f i) ≫ toAffineOpen calA 𝒜 U model hModel)
    (cover.f i ≫ toAffineOpen calA' 𝒜 U' model' hModel') (S.homOfLE h)
  refine hlocal.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · change _ ≫ 𝟙 _ = e.hom ≫ Limits.pullback.snd r (cover.f i)
    rw [Category.comp_id]
    exact hp.isoPullback_hom_snd.symm
  · change (_ ≫ toAffineOpen calA 𝒜 U model hModel) ≫ 𝟙 _ =
      e.hom ≫ Limits.pullback.fst r (cover.f i) ≫ toAffineOpen calA 𝒜 U model hModel
    rw [Category.comp_id, ← Category.assoc]
    exact congrArg (fun m => m ≫ toAffineOpen calA 𝒜 U model hModel)
      hp.isoPullback_hom_fst.symm
  · change (cover.f i ≫ toAffineOpen calA' 𝒜 U' model' hModel') ≫ 𝟙 _ =
      𝟙 _ ≫ (cover.f i ≫ toAffineOpen calA' 𝒜 U' model' hModel')
    simp
  · simp

/-- For nested affine opens, the projective spectra of compatible section-ring models form a
cartesian square over the corresponding open subschemes. -/
theorem isPullback
    (h : (U : S.Opens) ≤ (U' : S.Opens))
    (𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf)
    [𝒜.IsCommutative]
    (hqc : 𝒜.IsQuasicoherent)
    (model : ∀ d : ℕ,
      (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ calA d)
    (model' : ∀ d : ℕ,
      (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U' : S.Opens)) ≃+ calA' d)
    (hModel : IsAffineOpenSectionModel calA 𝒜 U model)
    (hModel' : IsAffineOpenSectionModel calA' 𝒜 U' model')
    (sectionRestrict : calA' →+*ᵍ calA)
    (sectionRestrict_spec :
      ∀ d : ℕ, ∀ x : calA' d,
        model d
            ((((𝒜.obj (Int.ofNat d)).val.map (homOfLE h).op).hom)
              ((model' d).symm x)) =
          (sectionRestrict.gradedAddHom d) x) :
    let hTop := domain_eq_top calA calA' h 𝒜 hqc model model' hModel hModel'
      sectionRestrict sectionRestrict_spec
    CategoryTheory.IsPullback
      (projMapOnTarget sectionRestrict (projMapMap sectionRestrict) hTop)
      (toAffineOpen calA 𝒜 U model hModel)
      (toAffineOpen calA' 𝒜 U' model' hModel')
      (S.homOfLE h) := by
  apply Scheme.isPullback_of_openCover _ _ _ _ (Proj.affineOpenCover calA').openCover
  intro i
  exact isPullback_standardChart calA calA' h 𝒜 hqc model model' hModel hModel'
    sectionRestrict sectionRestrict_spec i
    (chartBaseChange_isIso calA calA' h 𝒜 model model' hModel hModel'
      sectionRestrict sectionRestrict_spec hqc i.2.property i.1.property)

/-- The full-domain affine-section map commutes with the structure maps to the base.
This is the commutative square of the proved chartwise pullback theorem. -/
theorem map_over
    (h : (U : S.Opens) ≤ (U' : S.Opens))
    (𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf)
    [𝒜.IsCommutative]
    (hqc : 𝒜.IsQuasicoherent)
    (model : ∀ d : ℕ,
      (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ calA d)
    (model' : ∀ d : ℕ,
      (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U' : S.Opens)) ≃+ calA' d)
    (hModel : IsAffineOpenSectionModel calA 𝒜 U model)
    (hModel' : IsAffineOpenSectionModel calA' 𝒜 U' model')
    (sectionRestrict : calA' →+*ᵍ calA)
    (sectionRestrict_spec :
      ∀ d : ℕ, ∀ x : calA' d,
        model d
            ((((𝒜.obj (Int.ofNat d)).val.map (homOfLE h).op).hom)
              ((model' d).symm x)) =
          (sectionRestrict.gradedAddHom d) x) :
    let hTop := domain_eq_top calA calA' h 𝒜 hqc model model' hModel hModel'
      sectionRestrict sectionRestrict_spec
    projMapOnTarget sectionRestrict (projMapMap sectionRestrict) hTop ≫
        toAffineOpen calA' 𝒜 U' model' hModel' =
      toAffineOpen calA 𝒜 U model hModel ≫ S.homOfLE h :=
  (isPullback calA calA' h 𝒜 hqc model model' hModel hModel'
    sectionRestrict sectionRestrict_spec).w

/-- For nested affine opens, every transported comparison between corresponding integral twists
on the projective spectra of compatible section-ring models is an isomorphism. -/
theorem theta_isIso
    (h : (U : S.Opens) ≤ (U' : S.Opens))
    (𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf)
    [𝒜.IsCommutative]
    (hqc : 𝒜.IsQuasicoherent)
    (model : ∀ d : ℕ,
      (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ calA d)
    (model' : ∀ d : ℕ,
      (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U' : S.Opens)) ≃+ calA' d)
    (hModel : IsAffineOpenSectionModel calA 𝒜 U model)
    (hModel' : IsAffineOpenSectionModel calA' 𝒜 U' model')
    (PcalA : ProjTwistPresentation calA)
    (PcalA' : ProjTwistPresentation calA')
    (sectionRestrict : calA' →+*ᵍ calA)
    (sectionRestrict_spec :
      ∀ d : ℕ, ∀ x : calA' d,
        model d
            ((((𝒜.obj (Int.ofNat d)).val.map (homOfLE h).op).hom)
              ((model' d).symm x)) =
          (sectionRestrict.gradedAddHom d) x)
    (n : ℤ) :
    let hTop := domain_eq_top calA calA' h 𝒜 hqc model model' hModel hModel'
      sectionRestrict sectionRestrict_spec
    IsIso
      (projMapThetaOnTarget sectionRestrict (PcalA'.actualTwist n) (PcalA.actualTwist n)
        (projMap PcalA' PcalA sectionRestrict).map
        ((projMap PcalA' PcalA sectionRestrict).theta n) hTop
        (projMapDomainTopInclusion_comp_ι sectionRestrict hTop)) := sorry

/-- For nested affine opens, the transported comparison family between corresponding integral
twists on compatible section-ring models preserves multiplication. -/
theorem theta_mul
    (h : (U : S.Opens) ≤ (U' : S.Opens))
    (𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf)
    [𝒜.IsCommutative]
    (hqc : 𝒜.IsQuasicoherent)
    (model : ∀ d : ℕ,
      (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ calA d)
    (model' : ∀ d : ℕ,
      (𝒜.obj (Int.ofNat d)).val.obj (Opposite.op (U' : S.Opens)) ≃+ calA' d)
    (hModel : IsAffineOpenSectionModel calA 𝒜 U model)
    (hModel' : IsAffineOpenSectionModel calA' 𝒜 U' model')
    (PcalA : ProjTwistPresentation calA)
    (PcalA' : ProjTwistPresentation calA')
    (sectionRestrict : calA' →+*ᵍ calA)
    (sectionRestrict_spec :
      ∀ d : ℕ, ∀ x : calA' d,
        model d
            ((((𝒜.obj (Int.ofNat d)).val.map (homOfLE h).op).hom)
              ((model' d).symm x)) =
          (sectionRestrict.gradedAddHom d) x) :
    let hTop := domain_eq_top calA calA' h 𝒜 hqc model model' hModel hModel'
      sectionRestrict sectionRestrict_spec
    ProjMap.ThetaOnTargetMulCompatible PcalA' PcalA
      (projMapOnTarget sectionRestrict (projMap PcalA' PcalA sectionRestrict).map hTop)
      (fun n ↦ projMapThetaOnTarget sectionRestrict
        (PcalA'.actualTwist n) (PcalA.actualTwist n)
        (projMap PcalA' PcalA sectionRestrict).map
        ((projMap PcalA' PcalA sectionRestrict).theta n) hTop
        (projMapDomainTopInclusion_comp_ι sectionRestrict hTop)) :=
  ProjMap.thetaOnTarget_mul (projMap PcalA' PcalA sectionRestrict)
    (domain_eq_top calA calA' h 𝒜 hqc model model' hModel hModel'
      sectionRestrict sectionRestrict_spec)

end

end AffineOpenSectionProj

/-! ### Nonnegative section rings

This interface evaluates the nonnegative algebra itself.  It uses neither an integer extension
of that algebra nor a presentation of the twists on its projective spectrum.
-/

namespace NatAffineOpenSectionProj

set_option backward.isDefEq.respectTransparency false

open Opposite
open SheafOfModules.RingedSite
open scoped DirectSum

variable {S : Scheme.{u}} (𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf ℕ)

/-- The actual homogeneous sections over an open of the base. -/
abbrev degree (U : S.Opens) (n : ℕ) : Type u := (𝒜.obj n).val.obj (op U)

/-- The ring underlying the local Proj is the direct sum of actual sections. -/
abbrev sectionRing (U : S.Opens) : Type u := ⨁ n : ℕ, degree 𝒜 U n

instance sectionGOne (U : S.Opens) : GradedMonoid.GOne (degree 𝒜 U) where
  one := 𝒜.one (op U)

instance sectionGNonUnitalNonAssocSemiring (U : S.Opens) : DirectSum.GNonUnitalNonAssocSemiring (degree 𝒜 U) where
  mul := fun {n m} x y ↦ 𝒜.mul (op U) n m x y
  mul_zero := fun _ ↦ map_zero _
  zero_mul := fun {i j} b ↦ by
    exact congrArg (fun f : degree 𝒜 U j →ₗ[Γ(S, U)] degree 𝒜 U (i + j) ↦ f b)
      (map_zero (𝒜.mul (op U) i j))
  mul_add := fun _ _ _ ↦ map_add _ _ _
  add_mul := fun {i j} a b c ↦ by
    exact congrArg (fun f : degree 𝒜 U j →ₗ[Γ(S, U)] degree 𝒜 U (i + j) ↦ f c)
      (map_add (𝒜.mul (op U) i j) a b)

instance sectionGMonoid (U : S.Opens) : GradedMonoid.GMonoid (degree 𝒜 U) where
  toGMul := (sectionGNonUnitalNonAssocSemiring 𝒜 U).toGMul
  toGOne := sectionGOne 𝒜 U
  one_mul := by
    intro a
    exact Sigma.ext (zero_add _) (𝒜.one_mul (op U) _ a.2)
  mul_one := by
    intro a
    exact Sigma.ext (add_zero _) (𝒜.mul_one (op U) _ a.2)
  mul_assoc := fun a b c ↦ Sigma.ext (add_assoc _ _ _)
    (𝒜.mul_assoc (op U) _ _ _ a.2 b.2 c.2)

instance sectionGSemiring (U : S.Opens) : DirectSum.GSemiring (degree 𝒜 U) :=
  { (sectionGNonUnitalNonAssocSemiring 𝒜 U), (sectionGMonoid 𝒜 U) with
    natCast := fun n ↦ n • 𝒜.one (op U)
    natCast_zero := zero_nsmul _
    natCast_succ := fun n ↦ by
      change (n + 1) • 𝒜.one (op U) = n • 𝒜.one (op U) + 𝒜.one (op U)
      simp only [add_nsmul, one_nsmul] }

instance sectionGRing (U : S.Opens) : DirectSum.GRing (degree 𝒜 U) where
  toGSemiring := sectionGSemiring 𝒜 U
  intCast := fun z ↦ z • 𝒜.one (op U)
  intCast_ofNat := fun _ ↦ natCast_zsmul _ _
  intCast_negSucc_ofNat := fun n ↦ by
    change Int.negSucc n • 𝒜.one (op U) = -((n + 1) • 𝒜.one (op U))
    simp

instance (U : S.Opens) [𝒜.IsCommutative] :
    GradedMonoid.GCommMonoid (degree 𝒜 U) where
  toGMonoid := sectionGMonoid 𝒜 U
  mul_comm := fun a b ↦ Sigma.ext (add_comm _ _)
    (GradedAlgebraSheaf.IsCommutative.mul_comm (op U) _ _ a.2 b.2)

instance (U : S.Opens) [𝒜.IsCommutative] :
    DirectSum.GCommSemiring (degree 𝒜 U) :=
  { (inferInstance : DirectSum.GSemiring (degree 𝒜 U)),
    (inferInstance : GradedMonoid.GCommMonoid (degree 𝒜 U)) with }

instance (U : S.Opens) [𝒜.IsCommutative] : DirectSum.GCommRing (degree 𝒜 U) :=
  { (inferInstance : DirectSum.GRing (degree 𝒜 U)),
    (inferInstance : DirectSum.GCommSemiring (degree 𝒜 U)) with }

/-- The internal homogeneous summand is the range of the actual coordinate inclusion. -/
def grading (U : S.Opens) (n : ℕ) : Submodule Γ(S, U) (sectionRing 𝒜 U) :=
  (DirectSum.lof Γ(S, U) ℕ (degree 𝒜 U) n).range

/-- The inverse to the homogeneous inclusion reads the corresponding coordinate. -/
def gradeEquiv (U : S.Opens) (n : ℕ) : degree 𝒜 U n ≃+ grading 𝒜 U n where
  toFun x := ⟨DirectSum.of (degree 𝒜 U) n x, ⟨x, rfl⟩⟩
  invFun x := x.1 n
  left_inv := DirectSum.of_eq_same n
  right_inv := by
    rintro ⟨x, a, rfl⟩
    apply Subtype.ext
    exact congrArg (DirectSum.of (degree 𝒜 U) n) (DirectSum.of_eq_same n a)
  map_add' x y := Subtype.ext (map_add _ x y)

@[simp]
theorem gradeEquiv_apply (U : S.Opens) (n : ℕ) (x : degree 𝒜 U n) :
    (gradeEquiv 𝒜 U n x : sectionRing 𝒜 U) = DirectSum.of (degree 𝒜 U) n x := rfl

instance (U : S.Opens) : SetLike.GradedMonoid (grading 𝒜 U) where
  one_mem := ⟨𝒜.one (op U), rfl⟩
  mul_mem := by
    rintro n m x y ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨𝒜.mul (op U) n m a b, (DirectSum.of_mul_of a b).symm⟩

instance (U : S.Opens) : DirectSum.Decomposition (grading 𝒜 U) where
  decompose' := DirectSum.congrAddEquiv (gradeEquiv 𝒜 U)
  left_inv := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of n a => simp [DirectSum.congrAddEquiv, gradeEquiv, DirectSum.lof_eq_of]
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  right_inv := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of n a =>
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, rfl⟩ := ha
      simp [DirectSum.congrAddEquiv, gradeEquiv, DirectSum.lof_eq_of]
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

instance (U : S.Opens) : GradedRing (grading 𝒜 U) :=
  { (inferInstance : SetLike.GradedMonoid (grading 𝒜 U)),
    (inferInstance : DirectSum.Decomposition (grading 𝒜 U)) with }

/-- The local projective spectrum of the nonnegative section algebra. -/
def localProj [𝒜.IsCommutative] (U : S.Opens) : Scheme.{u} := Proj (grading 𝒜 U)

/-- The scalar map into degree zero sends a function to its multiple of the given unit. -/
def baseToZero (U : S.Opens) : Γ(S, U) →+* grading 𝒜 U 0 where
  toFun r := gradeEquiv 𝒜 U 0 (r • 𝒜.one (op U))
  map_zero' := by apply Subtype.ext; simp
  map_one' := by apply Subtype.ext; simp [one_smul]; rfl
  map_add' r s := by apply Subtype.ext; simp [add_smul]
  map_mul' r s := by
    apply Subtype.ext
    change DirectSum.of (degree 𝒜 U) 0 ((r * s) • 𝒜.one (op U)) =
      DirectSum.of (degree 𝒜 U) 0 (r • 𝒜.one (op U)) *
        DirectSum.of (degree 𝒜 U) 0 (s • 𝒜.one (op U))
    rw [DirectSum.of_mul_of]
    congr 1
    change (r * s) • 𝒜.one (op U) = 𝒜.mul (op U) 0 0
      (r • 𝒜.one (op U)) (s • 𝒜.one (op U))
    rw [LinearMap.map_smul₂, map_smul, eq_of_heq (𝒜.one_mul (op U) 0 _), smul_smul]

/-- Scalar multiplication on sections agrees with multiplication by the degree-zero unit map. -/
theorem of_smul (U : S.Opens) (n : ℕ) (r : Γ(S, U)) (x : degree 𝒜 U n) :
    DirectSum.of (degree 𝒜 U) n (r • x) =
      (baseToZero 𝒜 U r : sectionRing 𝒜 U) * DirectSum.of (degree 𝒜 U) n x := by
  change _ = DirectSum.of (degree 𝒜 U) 0 (r • 𝒜.one (op U)) * _
  rw [DirectSum.of_mul_of]
  change DirectSum.of (degree 𝒜 U) n (r • x) =
    DirectSum.of (degree 𝒜 U) (0 + n) (𝒜.mul (op U) 0 n (r • 𝒜.one (op U)) x)
  rw [LinearMap.map_smul₂]
  have hone : GradedMonoid.mk (0 + n) (𝒜.mul (op U) 0 n (𝒜.one (op U)) x) =
      GradedMonoid.mk n x := Sigma.ext (zero_add n) (𝒜.one_mul (op U) n x)
  exact (DirectSum.of_eq_of_gradedMonoid_eq
    (congrArg (fun a : GradedMonoid (degree 𝒜 U) ↦ GradedMonoid.mk a.1 (r • a.2)) hone)).symm

/-- The scalar action on actual sections agrees with the degree-zero function map. -/
instance sectionAlgebra (U : S.Opens) [𝒜.IsCommutative] :
    Algebra Γ(S, U) (sectionRing 𝒜 U) where
  smul := (· • ·)
  algebraMap := ((show grading 𝒜 U 0 →+* sectionRing 𝒜 U from
    { toFun := Subtype.val
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl })).comp (baseToZero 𝒜 U)
  commutes' r x := mul_comm _ _
  smul_def' r x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of n x =>
      change r • DirectSum.of (degree 𝒜 U) n x =
        (baseToZero 𝒜 U r : sectionRing 𝒜 U) * DirectSum.of (degree 𝒜 U) n x
      simpa only [DirectSum.of_smul] using of_smul 𝒜 U n r x
    | add x y hx hy => simp only [smul_add, mul_add, hx, hy]

/-- The algebra structure on the zero piece is the original function-times-unit map. -/
theorem algebraMap_zero_eq_baseToZero [𝒜.IsCommutative] (U : S.Opens) :
    algebraMap Γ(S, U) (grading 𝒜 U 0) = baseToZero 𝒜 U := by
  apply RingHom.ext
  intro r
  apply Subtype.ext
  rfl

/-- The structural map uses the actual base functions, without identifying them with degree zero. -/
def toAffineOpen [𝒜.IsCommutative] (U : S.affineOpens) :
    localProj 𝒜 U.1 ⟶ U.1.toScheme :=
  Proj.toSpecZero (grading 𝒜 U.1) ≫ Spec.map (CommRingCat.ofHom (baseToZero 𝒜 U.1)) ≫
    U.2.isoSpec.inv

/-- Restriction is applied to each direct-sum coordinate. -/
def restriction {U V : S.Opens} (h : U ≤ V) : sectionRing 𝒜 V →+* sectionRing 𝒜 U :=
  DirectSum.toSemiring
    (fun n ↦ (DirectSum.of (degree 𝒜 U) n).comp
      ((𝒜.obj n).val.map (homOfLE h).op).hom.toAddMonoidHom)
    (by
      change DirectSum.of (degree 𝒜 U) 0
        (((𝒜.obj 0).val.map (homOfLE h).op).hom (𝒜.one (op V))) =
          DirectSum.of (degree 𝒜 U) 0 (𝒜.one (op U))
      exact congrArg (DirectSum.of (degree 𝒜 U) 0) (𝒜.map_one (homOfLE h).op))
    (by
      intro n m x y
      change DirectSum.of (degree 𝒜 U) (n + m) _ =
        DirectSum.of (degree 𝒜 U) n _ * DirectSum.of (degree 𝒜 U) m _
      rw [DirectSum.of_mul_of]
      change DirectSum.of (degree 𝒜 U) (n + m)
        (((𝒜.obj (n + m)).val.map (homOfLE h).op).hom (𝒜.mul (op V) n m x y)) =
          DirectSum.of (degree 𝒜 U) (n + m)
            (𝒜.mul (op U) n m (((𝒜.obj n).val.map (homOfLE h).op).hom x)
              (((𝒜.obj m).val.map (homOfLE h).op).hom y))
      exact congrArg (DirectSum.of (degree 𝒜 U) (n + m))
        (𝒜.map_mul (homOfLE h).op n m x y))

@[simp]
theorem restriction_of {U V : S.Opens} (h : U ≤ V) (n : ℕ) (x : degree 𝒜 V n) :
    restriction 𝒜 h (DirectSum.of (degree 𝒜 V) n x) =
      DirectSum.of (degree 𝒜 U) n ((𝒜.obj n).val.map (homOfLE h).op x) :=
  DirectSum.toSemiring_of _ _ _ n x

/-- The actual ring restriction preserves every homogeneous piece. -/
def gradedRestriction {U V : S.Opens} (h : U ≤ V) : grading 𝒜 V →+*ᵍ grading 𝒜 U where
  toRingHom := restriction 𝒜 h
  map_mem := by
    rintro n x ⟨a, rfl⟩
    exact ⟨(𝒜.obj n).val.map (homOfLE h).op a, (restriction_of 𝒜 h n a).symm⟩

/-- Scalar extension of the actual nonnegative homogeneous sections.  The forward map
exists for every graded algebra sheaf and uses only its restriction maps. -/
def sectionBaseChange {U V : S.Opens} (h : U ≤ V) (n : ℕ) :
    letI := (S.presheaf.map (homOfLE h).op).hom.toAlgebra
    Γ(S, U) ⊗[Γ(S, V)] degree 𝒜 V n →ₗ[Γ(S, U)] degree 𝒜 U n := by
  letI := (S.presheaf.map (homOfLE h).op).hom.toAlgebra
  letI : Module Γ(S, V) (degree 𝒜 U n) :=
    Module.compHom _ (S.presheaf.map (homOfLE h).op).hom
  letI : IsScalarTower Γ(S, V) Γ(S, U) (degree 𝒜 U n) :=
    IsScalarTower.of_compHom _ _ _
  let f : degree 𝒜 V n →ₗ[Γ(S, V)] degree 𝒜 U n :=
    { toFun := ((𝒜.obj n).val.map (homOfLE h).op).hom
      map_add' := map_add _
      map_smul' := fun r x ↦ ((𝒜.obj n).val.map (homOfLE h).op).hom.map_smul r x }
  exact f.liftBaseChange _

@[simp]
theorem sectionBaseChange_tmul {U V : S.Opens} (h : U ≤ V) (n : ℕ)
    (r : Γ(S, U)) (x : degree 𝒜 V n) :
    letI := (S.presheaf.map (homOfLE h).op).hom.toAlgebra
    sectionBaseChange 𝒜 h n (r ⊗ₜ x) =
      r • ((𝒜.obj n).val.map (homOfLE h).op).hom x := rfl

/-- Scalar extension preserves the actual degree-zero unit. -/
@[simp]
theorem sectionBaseChange_one {U V : S.Opens} (h : U ≤ V) :
    letI := (S.presheaf.map (homOfLE h).op).hom.toAlgebra
    sectionBaseChange 𝒜 h 0 (1 ⊗ₜ 𝒜.one (op V)) = 𝒜.one (op U) := by
  rw [sectionBaseChange_tmul, one_smul]
  exact 𝒜.map_one (homOfLE h).op

set_option maxHeartbeats 800000 in
/-- The nonnegative tensor comparison preserves homogeneous multiplication on pure tensors. -/
theorem sectionBaseChange_mul_tmul {U V : S.Opens} (h : U ≤ V) (n m : ℕ)
    (r s : Γ(S, U)) (x : degree 𝒜 V n) (y : degree 𝒜 V m) :
    letI := (S.presheaf.map (homOfLE h).op).hom.toAlgebra
    sectionBaseChange 𝒜 h (n + m) ((r * s) ⊗ₜ 𝒜.mul (op V) n m x y) =
      𝒜.mul (op U) n m (sectionBaseChange 𝒜 h n (r ⊗ₜ x))
        (sectionBaseChange 𝒜 h m (s ⊗ₜ y)) := by
  dsimp only [sectionBaseChange_tmul]
  rw [𝒜.map_mul, LinearMap.map_smul₂, map_smul, smul_smul]

/-- Pure-tensor computation for successive restrictions of nonnegative sections. -/
theorem sectionBaseChange_restrict_tmul {U V W : S.Opens} (h : U ≤ V) (h' : V ≤ W)
    (n : ℕ) (r : Γ(S, U)) (x : degree 𝒜 W n) :
    letI := (S.presheaf.map (homOfLE h').op).hom.toAlgebra
    letI := (S.presheaf.map (homOfLE (h.trans h')).op).hom.toAlgebra
    sectionBaseChange 𝒜 (h.trans h') n (r ⊗ₜ x) =
      r • ((𝒜.obj n).val.map (homOfLE h).op).hom
        (sectionBaseChange 𝒜 h' n (1 ⊗ₜ x)) := by
  simp only [sectionBaseChange_tmul, one_smul]
  congr 1
  change (𝒜.obj n).val.map ((homOfLE h').op ≫ (homOfLE h).op) x =
    (𝒜.obj n).val.map (homOfLE h).op ((𝒜.obj n).val.map (homOfLE h').op x)
  exact (𝒜.obj n).val.map_comp_apply (homOfLE h').op (homOfLE h).op x

/-- Positive-degree scalar generation suffices for the canonical Proj restriction to have
full domain. This applies directly to nonnegative section algebras and needs no twist data
or degree-zero surjectivity. -/
theorem domain_eq_top_of_sectionBaseChange_surjective [𝒜.IsCommutative]
    {U V : S.Opens} (h : U ≤ V)
    (hsurj : ∀ n : ℕ, 0 < n → Function.Surjective (sectionBaseChange 𝒜 h n)) :
    projMapDomain (gradedRestriction 𝒜 h) = ⊤ := by
  letI := (S.presheaf.map (homOfLE h).op).hom.toAlgebra
  apply top_unique
  intro point _
  by_contra hpoint
  have hrestrict (n : ℕ) (hn : 0 < n) (x : degree 𝒜 V n) :
      gradedRestriction 𝒜 h (DirectSum.of (degree 𝒜 V) n x) ∈
        point.asHomogeneousIdeal.toIdeal := by
    by_contra hmem
    exact hpoint (TopologicalSpace.Opens.mem_iSup.mpr
      ⟨⟨_, n, hn, ⟨x, rfl⟩⟩, hmem⟩)
  apply point.not_irrelevant_le
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro n hn a ha
  change a ∈ point.asHomogeneousIdeal.toIdeal
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨t, ht⟩ := hsurj n hn x
  have hmem : DirectSum.of (degree 𝒜 U) n (sectionBaseChange 𝒜 h n t) ∈
      point.asHomogeneousIdeal.toIdeal := by
    clear ht
    induction t using TensorProduct.induction_on with
    | zero => simpa only [map_zero] using Ideal.zero_mem point.asHomogeneousIdeal.toIdeal
    | add x y hx hy =>
      simpa only [map_add] using Ideal.add_mem point.asHomogeneousIdeal.toIdeal hx hy
    | tmul r x =>
      rw [sectionBaseChange_tmul, of_smul]
      apply Ideal.mul_mem_left
      have hx := hrestrict n hn x
      change restriction 𝒜 h (DirectSum.of (degree 𝒜 V) n x) ∈
        point.asHomogeneousIdeal.toIdeal at hx
      rw [restriction_of] at hx
      exact hx
  simpa only [DirectSum.lof_eq_of, ht] using hmem

/-- Restricting a base function times the unit agrees with restricting both factors. -/
theorem restriction_baseToZero {U V : S.Opens} (h : U ≤ V) (r : Γ(S, V)) :
    restriction 𝒜 h (baseToZero 𝒜 V r) =
      (baseToZero 𝒜 U ((S.presheaf.map (homOfLE h).op).hom r) : sectionRing 𝒜 U) := by
  change restriction 𝒜 h (DirectSum.of (degree 𝒜 V) 0 (r • 𝒜.one (op V))) = _
  rw [restriction_of]
  congr 1
  rw [(𝒜.obj 0).val.map_smul, 𝒜.map_one]
  rfl

/-- The total tensor comparison is determined by the actual restriction ring map. -/
def baseChangeRingHom [𝒜.IsCommutative] {U V : S.Opens} (h : U ≤ V) :
    letI := (S.presheaf.map (homOfLE h).op).hom.toAlgebra
    Γ(S, U) ⊗[Γ(S, V)] sectionRing 𝒜 V →+* sectionRing 𝒜 U := by
  letI := (S.presheaf.map (homOfLE h).op).hom.toAlgebra
  letI : Algebra Γ(S, V) (sectionRing 𝒜 U) :=
    Algebra.restrictScalars _ Γ(S, U) _
  letI : IsScalarTower Γ(S, V) Γ(S, U) (sectionRing 𝒜 U) :=
    IsScalarTower.of_algebraMap_eq' rfl
  exact (AlgHom.liftEquiv _ _ _ _
    { restriction 𝒜 h with commutes' := restriction_baseToZero 𝒜 h }).toRingHom

/-- On pure tensors, the comparison is scalar multiplication followed by restriction. -/
@[simp]
theorem baseChangeRingHom_tmul [𝒜.IsCommutative] {U V : S.Opens} (h : U ≤ V)
    (r : Γ(S, U)) (x : sectionRing 𝒜 V) :
    letI := (S.presheaf.map (homOfLE h).op).hom.toAlgebra
    baseChangeRingHom 𝒜 h (r ⊗ₜ x) = r • restriction 𝒜 h x := rfl

/-- The total comparison restricts to the specified comparison on every homogeneous piece. -/
@[simp]
theorem baseChangeRingHom_tmul_of [𝒜.IsCommutative] {U V : S.Opens} (h : U ≤ V)
    (n : ℕ) (r : Γ(S, U)) (x : degree 𝒜 V n) :
    letI := (S.presheaf.map (homOfLE h).op).hom.toAlgebra
    baseChangeRingHom 𝒜 h (r ⊗ₜ DirectSum.of (degree 𝒜 V) n x) =
      DirectSum.of (degree 𝒜 U) n (sectionBaseChange 𝒜 h n (r ⊗ₜ x)) := by
  rw [baseChangeRingHom_tmul, restriction_of, sectionBaseChange_tmul]
  exact (DirectSum.lof Γ(S, U) ℕ (degree 𝒜 U) n).map_smul r _ |>.symm

/-- The linear form of the total comparison is the direct sum of the degreewise comparisons. -/
theorem baseChangeRingHom_eq_lmap [𝒜.IsCommutative] {U V : S.Opens} (h : U ≤ V) :
    letI := (S.presheaf.map (homOfLE h).op).hom.toAlgebra
    ∀ t, baseChangeRingHom 𝒜 h t =
      DirectSum.lmap (fun n ↦ sectionBaseChange 𝒜 h n)
        (TensorProduct.directSumRight Γ(S, V) Γ(S, U) Γ(S, U) (degree 𝒜 V) t) := by
  letI := (S.presheaf.map (homOfLE h).op).hom.toAlgebra
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r x =>
    induction x using DirectSum.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | of n x =>
      rw [baseChangeRingHom_tmul_of]
      change _ = DirectSum.lmap (fun n ↦ sectionBaseChange 𝒜 h n)
        (TensorProduct.directSumRight Γ(S, V) Γ(S, U) Γ(S, U) (degree 𝒜 V)
          (r ⊗ₜ DirectSum.lof Γ(S, V) ℕ (degree 𝒜 V) n x))
      rw [TensorProduct.directSumRight_tmul_lof, DirectSum.lmap_lof]
      rfl

/-- Degreewise bijectivity implies bijectivity of the actual total-ring comparison.
This uses the tensor/direct-sum distributivity equivalence, without choosing inverses. -/
theorem baseChangeRingHom_bijective [𝒜.IsCommutative] {U V : S.Opens} (h : U ≤ V)
    (hbij : ∀ n, Function.Bijective (sectionBaseChange 𝒜 h n)) :
    Function.Bijective (baseChangeRingHom 𝒜 h) := by
  letI := (S.presheaf.map (homOfLE h).op).hom.toAlgebra
  have hm : Function.Bijective (DirectSum.lmap (fun n ↦ sectionBaseChange 𝒜 h n)) :=
    ⟨(DirectSum.lmap_injective _).2 (fun n ↦ (hbij n).1),
      (DirectSum.lmap_surjective _).2 (fun n ↦ (hbij n).2)⟩
  have he := hm.comp
    (TensorProduct.directSumRight Γ(S, V) Γ(S, U) Γ(S, U) (degree 𝒜 V)).bijective
  simpa only [Function.comp_def, ← baseChangeRingHom_eq_lmap] using he

/-- The total comparison is linear over the ring of functions on the smaller open. -/
theorem baseChangeRingHom_smul [𝒜.IsCommutative] {U V : S.Opens} (h : U ≤ V)
    (r : Γ(S, U))
    (t : letI := (S.presheaf.map (homOfLE h).op).hom.toAlgebra
      Γ(S, U) ⊗[Γ(S, V)] sectionRing 𝒜 V) :
    letI := (S.presheaf.map (homOfLE h).op).hom.toAlgebra
    baseChangeRingHom 𝒜 h (r • t) = r • baseChangeRingHom 𝒜 h t := by
  rw [baseChangeRingHom_eq_lmap, baseChangeRingHom_eq_lmap, map_smul, map_smul]

/-- The actual ring comparison preserves the scalar-extended homogeneous summands. -/
def baseChangeGradedHom [𝒜.IsCommutative] {U V : S.Opens} (h : U ≤ V) :
    letI := (S.presheaf.map (homOfLE h).op).hom.toAlgebra
    tensorProductBaseChangeGrading (R' := Γ(S, U)) (grading 𝒜 V) →+*ᵍ grading 𝒜 U := by
  letI := (S.presheaf.map (homOfLE h).op).hom.toAlgebra
  refine { baseChangeRingHom 𝒜 h with map_mem := ?_ }
  intro n t ht
  change t ∈ (grading 𝒜 V n).baseChange Γ(S, U) at ht
  rw [Submodule.baseChange_eq_span] at ht
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨x, ⟨a, rfl⟩, rfl⟩ := ht
    change baseChangeRingHom 𝒜 h (1 ⊗ₜ DirectSum.of (degree 𝒜 V) n a) ∈ grading 𝒜 U n
    rw [baseChangeRingHom_tmul_of]
    exact ⟨_, rfl⟩
  | zero => simpa only [map_zero] using (grading 𝒜 U n).zero_mem
  | add x y _ _ hx hy => simpa only [map_add] using (grading 𝒜 U n).add_mem hx hy
  | smul r x _ hx =>
    rw [baseChangeRingHom_smul]
    exact (grading 𝒜 U n).smul_mem r hx

/-- The tensor comparison after the tensor unit is exactly the original graded restriction. -/
theorem baseChangeGradedHom_comp_psi [𝒜.IsCommutative] {U V : S.Opens} (h : U ≤ V) :
    letI := (S.presheaf.map (homOfLE h).op).hom.toAlgebra
    (baseChangeGradedHom 𝒜 h).comp
        (tensorProductBaseChangePsi (R' := Γ(S, U)) (grading 𝒜 V)) =
      gradedRestriction 𝒜 h := by
  letI := (S.presheaf.map (homOfLE h).op).hom.toAlgebra
  apply GradedRingHom.ext
  intro x
  exact (baseChangeRingHom_tmul 𝒜 h 1 x).trans (one_smul _ _)

/-- Each homogeneous part of the total comparison is surjective when the degreewise
section comparison is surjective. No inverse map is used in this assertion. -/
theorem baseChangeGradedHom_graded_surjective [𝒜.IsCommutative]
    {U V : S.Opens} (h : U ≤ V) (n : ℕ)
    (hsurj : Function.Surjective (sectionBaseChange 𝒜 h n)) :
    Function.Surjective ((baseChangeGradedHom 𝒜 h).gradedAddHom n) := by
  letI := (S.presheaf.map (homOfLE h).op).hom.toAlgebra
  rintro ⟨x, a, rfl⟩
  obtain ⟨t, rfl⟩ := hsurj a
  have ht : ∃ y : (grading 𝒜 V n).baseChange Γ(S, U),
      baseChangeRingHom 𝒜 h y = DirectSum.of (degree 𝒜 U) n (sectionBaseChange 𝒜 h n t) := by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp only [map_zero, ZeroMemClass.coe_zero]⟩
    | add x y hx hy =>
      obtain ⟨x', hx'⟩ := hx
      obtain ⟨y', hy'⟩ := hy
      exact ⟨x' + y', by simpa only [Submodule.coe_add, map_add, hx', hy']⟩
    | tmul r a =>
      exact ⟨⟨r ⊗ₜ DirectSum.of (degree 𝒜 V) n a,
        Submodule.tmul_mem_baseChange_of_mem (A := Γ(S, U)) (p := grading 𝒜 V n) r ⟨a, rfl⟩⟩,
        baseChangeRingHom_tmul_of 𝒜 h n r a⟩
  obtain ⟨y, hy⟩ := ht
  exact ⟨y, Subtype.ext hy⟩

/-- Direct and successive restriction are equal as graded ring homomorphisms. -/
theorem gradedRestriction_comp {U V W : S.Opens} (h : U ≤ V) (h' : V ≤ W) :
    gradedRestriction 𝒜 (h.trans h') =
      (gradedRestriction 𝒜 h).comp (gradedRestriction 𝒜 h') := by
  apply GradedRingHom.ext
  intro a
  exact DFunLike.congr_fun (DirectSum.ringHom_ext (f := restriction 𝒜 (h.trans h'))
    (g := (restriction 𝒜 h).comp (restriction 𝒜 h')) fun n x ↦ by
    change restriction 𝒜 (h.trans h') (DirectSum.of (degree 𝒜 W) n x) =
      restriction 𝒜 h (restriction 𝒜 h' (DirectSum.of (degree 𝒜 W) n x))
    simp only [restriction_of]
    congr 1
    exact (𝒜.obj n).val.map_comp_apply (homOfLE h').op (homOfLE h).op x) a

end NatAffineOpenSectionProj

end AlgebraicGeometry
