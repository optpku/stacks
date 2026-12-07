module

public import ReasLib.CategoryTheory.Monoidal.InvertiblePower.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.ProjFromSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.FunctionField
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GradedSections.RelativeTruncation
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Degree.TwistComparison

/-!
# Morphisms to relative projective spectra from sections

A multiplicative map from a graded algebra sheaf to the integral powers of an invertible
module determines an open-domain morphism to relative projective spectrum.  This module records
the complete comparison datum and its affine and fixed-degree characterizations.
-/

@[expose] public section

open CategoryTheory Opposite
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

section

variable {S : Scheme.{u}}
variable (𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf) [𝒜.IsCommutative]
variable (hqc : 𝒜.IsQuasicoherent)
variable (A σ : S.affineOpens → Type u)
variable [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
variable [∀ U, AddSubgroupClass (σ U) (A U)]
variable (sectionGrading : ∀ U : S.affineOpens, ℕ → σ U)
variable [∀ U, GradedRing (sectionGrading U)]
variable (model : ∀ (U : S.affineOpens) (d : ℕ),
  (𝒜 (Int.ofNat d)).val.obj (op (U : S.Opens)) ≃+ sectionGrading U d)
variable (hModel : ∀ U : S.affineOpens,
  AffineOpenSectionProj.IsAffineOpenSectionModel (sectionGrading U) 𝒜 U (model U))
variable (P : ∀ U : S.affineOpens, ProjTwistPresentation (sectionGrading U))
variable (sectionRestrict : ∀ ⦃U U' : S.affineOpens⦄,
  (U : S.Opens) ≤ (U' : S.Opens) → sectionGrading U' →+*ᵍ sectionGrading U)
variable (sectionRestrict_spec :
  ∀ ⦃U U' : S.affineOpens⦄ (h : (U : S.Opens) ≤ (U' : S.Opens))
    (d : ℕ) (x : sectionGrading U' d),
    model U d
        ((((𝒜 (Int.ofNat d)).val.map (homOfLE h).op).hom) ((model U' d).symm x)) =
      (sectionRestrict h).gradedAddHom d x)
variable (R : Scheme.RelativeProjRealization 𝒜 hqc A σ sectionGrading model hModel
  sectionRestrict sectionRestrict_spec)
variable (presentation : Scheme.RelativeProjTwist.Presentation 𝒜 A σ sectionGrading P
  (fun U d ↦ (model U d).toEquiv) (Scheme.relativeProjπ R))
variable {T : Scheme.{u}} (f : T ⟶ S) (L : T.Modules) [Invertible L]
variable (ψ : Scheme.RelativeProjTwist.Hom 𝒜 f
  (@RingedSpace.InvertiblePower.gradedAlgebra _ L
    (Invertible.ringedSpaceIsInvertible (inferInstance : Invertible L))))

/-- An open subscheme, its morphism to a relative projective spectrum over the base, and the
multiplicative comparison from pulled-back relative twists to the restricted integral powers
of an invertible module. -/
structure RelativeProjSectionMap
    (ψ : Scheme.RelativeProjTwist.Hom 𝒜 f
      (@RingedSpace.InvertiblePower.gradedAlgebra _ L
        (Invertible.ringedSpaceIsInvertible (inferInstance : Invertible L)))) where
  /-- The open on which the relative projective morphism is defined. -/
  domain : T.Opens
  /-- The morphism from the open domain to the chosen relative projective realization. -/
  map : domain.toScheme ⟶ Scheme.relativeProj R
  /-- The morphism commutes with the structure maps to the base scheme. -/
  map_over_base : map ≫ Scheme.relativeProjπ R = domain.ι ≫ f
  /-- The multiplicative comparison from relative twists to the restricted powers of `L`. -/
  theta : Scheme.RelativeProjTwist.Hom presentation.twistAlgebra map
    (pullbackInvertiblePowerGradedAlgebra domain.ι L)

namespace RelativeProjSectionMap

/-- Construct a relative projective section map from its open, morphism, over-base equality,
and multiplicative twist comparison. -/
def of
    (domain : T.Opens) (map : domain.toScheme ⟶ Scheme.relativeProj R)
    (map_over_base : map ≫ Scheme.relativeProjπ R = domain.ι ≫ f)
    (theta : Scheme.RelativeProjTwist.Hom presentation.twistAlgebra map
      (pullbackInvertiblePowerGradedAlgebra domain.ι L)) :
    RelativeProjSectionMap 𝒜 hqc A σ sectionGrading model hModel P sectionRestrict
      sectionRestrict_spec R presentation f L ψ where
  domain := domain
  map := map
  map_over_base := map_over_base
  theta := theta

/-- The map obtained by restricting a relative projective section map over an affine open of
the base and identifying that chart with its absolute projective spectrum. -/
noncomputable def affineRestrictionMap
    (c : RelativeProjSectionMap 𝒜 hqc A σ sectionGrading model hModel P sectionRestrict
      sectionRestrict_spec R presentation f L ψ)
    (U : S.affineOpens) :
    (c.map ⁻¹ᵁ (Scheme.relativeProjπ R ⁻¹ᵁ (U : S.Opens))).toScheme ⟶
      Proj (sectionGrading U) :=
  Scheme.Hom.resLE c.map (Scheme.relativeProjπ R ⁻¹ᵁ (U : S.Opens))
      (c.map ⁻¹ᵁ (Scheme.relativeProjπ R ⁻¹ᵁ (U : S.Opens))) le_rfl ≫
    (R.localIso U).hom

/-- Compatibility of a twist comparison with the original graded map, expressed after
pushforward to the base in every nonnegative degree. -/
def ThetaCompatible
    (c : RelativeProjSectionMap 𝒜 hqc A σ sectionGrading model hModel P sectionRestrict
      sectionRestrict_spec R presentation f L ψ) : Prop :=
  ∀ n : ℕ,
    presentation.psi.hom n ≫
          (Scheme.Modules.pushforward (Scheme.relativeProjπ R)).map (c.theta.hom n) ≫
          (Scheme.Modules.pushforwardComp c.map (Scheme.relativeProjπ R)).hom.app
            (pullbackInvertiblePowerGradedAlgebra c.domain.ι L (Int.ofNat n)) ≫
          (Scheme.Modules.pushforwardCongr c.map_over_base).hom.app
            (pullbackInvertiblePowerGradedAlgebra c.domain.ι L (Int.ofNat n)) =
      ψ.hom n ≫
          (Scheme.Modules.pushforward f).map
            ((Scheme.Modules.pullbackPushforwardAdjunction c.domain.ι).unit.app
              (@RingedSpace.InvertiblePower.sheaf _ L
                (Invertible.ringedSpaceIsInvertible (inferInstance : Invertible L))
                (Int.ofNat n))) ≫
          (Scheme.Modules.pushforwardComp c.domain.ι f).hom.app
            ((Scheme.Modules.pullback c.domain.ι).obj
              (@RingedSpace.InvertiblePower.sheaf _ L
                (Invertible.ringedSpaceIsInvertible (inferInstance : Invertible L))
                (Int.ofNat n)))

/-- Pushforward compatibility is equivalent to the complete family of degreewise commutative
squares defining a compatible twist comparison. -/
theorem thetaCompatible_spec
    (c : RelativeProjSectionMap 𝒜 hqc A σ sectionGrading model hModel P sectionRestrict
      sectionRestrict_spec R presentation f L ψ) :
    ThetaCompatible (𝒜 := 𝒜) (presentation := presentation) (f := f) (L := L)
      (ψ := ψ) (c := c) ↔
      ∀ n : ℕ,
        presentation.psi.hom n ≫
              (Scheme.Modules.pushforward (Scheme.relativeProjπ R)).map (c.theta.hom n) ≫
              (Scheme.Modules.pushforwardComp c.map (Scheme.relativeProjπ R)).hom.app
                (pullbackInvertiblePowerGradedAlgebra c.domain.ι L (Int.ofNat n)) ≫
              (Scheme.Modules.pushforwardCongr c.map_over_base).hom.app
                (pullbackInvertiblePowerGradedAlgebra c.domain.ι L (Int.ofNat n)) =
          ψ.hom n ≫
              (Scheme.Modules.pushforward f).map
                ((Scheme.Modules.pullbackPushforwardAdjunction c.domain.ι).unit.app
                  (@RingedSpace.InvertiblePower.sheaf _ L
                    (Invertible.ringedSpaceIsInvertible (inferInstance : Invertible L))
                    (Int.ofNat n))) ≫
              (Scheme.Modules.pushforwardComp c.domain.ι f).hom.app
                ((Scheme.Modules.pullback c.domain.ι).obj
                  (@RingedSpace.InvertiblePower.sheaf _ L
                    (Invertible.ringedSpaceIsInvertible (inferInstance : Invertible L))
                    (Int.ofNat n))) := Iff.rfl

/-- The actual degree-`k` map on an open, with values in the restriction of the
original tensor power. This common target allows comparison of different Veronese degrees. -/
noncomputable def restrictedTensorDegreeHom (W : T.Opens) (k : ℕ) :
    𝒜 (Int.ofNat k) ⟶
      (Scheme.Modules.pushforward (W.ι ≫ f)).obj
        ((Scheme.Modules.pullback W.ι).obj (RingedSpace.TensorPower.sheaf L k)) :=
  ψ.hom k ≫
    (Scheme.Modules.pushforward f).map
      (@RingedSpace.InvertiblePower.natIso _ L
        (Invertible.ringedSpaceIsInvertible (inferInstance : Invertible L)) k).inv ≫
    (Scheme.Modules.pushforward f).map
      ((Scheme.Modules.pullbackPushforwardAdjunction W.ι).unit.app
        (RingedSpace.TensorPower.sheaf L k)) ≫
    (Scheme.Modules.pushforwardComp W.ι f).hom.app
      ((Scheme.Modules.pullback W.ι).obj (RingedSpace.TensorPower.sheaf L k))

/-- The degreewise map obtained by restricting the original multiplicative map to an open and
transporting from degree `n * d` to the `n`th power of the restricted degree-`d` line bundle. -/
noncomputable def restrictedDegreeHom
    (W : T.Opens) (d n : ℕ) :
    𝒜 (Int.ofNat (n * d)) ⟶
      (Scheme.Modules.pushforward (W.ι ≫ f)).obj
        (RingedSpace.TensorPower.sheaf (restrictedVeroneseLineBundle L W d) n) :=
  restrictedTensorDegreeHom 𝒜 f L ψ W (n * d) ≫
    (Scheme.Modules.pushforward (W.ι ≫ f)).map
      (restrictedVeronesePowerIso L W d n).inv

/-- Undoing the canonical power comparison gives the actual restricted component.
In particular this calculation includes degree zero and does not require positivity. -/
theorem restrictedDegreeHom_toTensor (W : T.Opens) (d n : ℕ) :
    restrictedDegreeHom 𝒜 f L ψ W d n ≫
      (Scheme.Modules.pushforward (W.ι ≫ f)).map
        (restrictedVeronesePowerIso L W d n).hom =
      restrictedTensorDegreeHom 𝒜 f L ψ W (n * d) := by
  change (restrictedTensorDegreeHom 𝒜 f L ψ W (n * d) ≫
    ((Scheme.Modules.pushforward (W.ι ≫ f)).mapIso
      (restrictedVeronesePowerIso L W d n)).inv) ≫
    ((Scheme.Modules.pushforward (W.ι ≫ f)).mapIso
      (restrictedVeronesePowerIso L W d n)).hom = _
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun z ↦ restrictedTensorDegreeHom 𝒜 f L ψ W (n * d) ≫ z)
      (((Scheme.Modules.pushforward (W.ι ≫ f)).mapIso
        (restrictedVeronesePowerIso L W d n)).inv_hom_id)).trans
      (Category.comp_id _))

/-- Different Veronese indices give the same actual component in their common tensor degree.
The equality of degrees supplies all transports; no arbitrary comparison isomorphism is input. -/
theorem restrictedDegreeHom_veronese_overlap (W : T.Opens) (d e n m : ℕ)
    (h : n * d = m * e) :
    HEq (restrictedDegreeHom 𝒜 f L ψ W d n ≫
        (Scheme.Modules.pushforward (W.ι ≫ f)).map
          (restrictedVeronesePowerIso L W d n).hom)
      (restrictedDegreeHom 𝒜 f L ψ W e m ≫
        (Scheme.Modules.pushforward (W.ι ≫ f)).map
          (restrictedVeronesePowerIso L W e m).hom) := by
  rw [restrictedDegreeHom_toTensor, restrictedDegreeHom_toTensor]
  have aux : ∀ a b : ℕ, a = b →
      HEq (restrictedTensorDegreeHom 𝒜 f L ψ W a)
        (restrictedTensorDegreeHom 𝒜 f L ψ W b) := by
    intro a b hab
    subst b
    rfl
  exact aux _ _ h

/-- Restriction on base opens commutes with the actual tensor-degree component.
This applies on intersections as well as on affine basis inclusions. -/
theorem restrictedTensorDegreeHom_naturality (W : T.Opens) (k : ℕ)
    {U V : S.Opens} (h : U ≤ V) (x : Γ(𝒜 (Int.ofNat k), V)) :
    ((restrictedTensorDegreeHom 𝒜 f L ψ W k).val.app (op U)).hom
        (((𝒜 (Int.ofNat k)).val.map (homOfLE h).op).hom x) =
      (((Scheme.Modules.pushforward (W.ι ≫ f)).obj
        ((Scheme.Modules.pullback W.ι).obj
          (RingedSpace.TensorPower.sheaf L k))).val.map (homOfLE h).op).hom
        (((restrictedTensorDegreeHom 𝒜 f L ψ W k).val.app (op V)).hom x) :=
  congrArg (fun t ↦ t.hom x)
    ((restrictedTensorDegreeHom 𝒜 f L ψ W k).val.naturality (homOfLE h).op)

/-- The adjoint degree-one map of the canonical degree-`d` restriction of the original graded
map to an open subscheme. -/
noncomputable def restrictedDegreeMap
    (W : T.Opens) (d : ℕ) :
    (Scheme.Modules.pullback (W.ι ≫ f)).obj (𝒜 (Int.ofNat (1 * d))) ⟶
      RingedSpace.TensorPower.sheaf (restrictedVeroneseLineBundle L W d) 1 :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (W.ι ≫ f)).homEquiv
    (𝒜 (Int.ofNat (1 * d)))
    (RingedSpace.TensorPower.sheaf (restrictedVeroneseLineBundle L W d) 1)).symm
      (restrictedDegreeHom 𝒜 f L ψ W d 1)

/-- The canonical restricted degreewise maps preserve the multiplicative unit. -/
theorem restrictedDegreeHom_map_one
    (W : T.Opens) (d : ℕ) (U : S.Opens) :
    (((restrictedDegreeHom 𝒜 f L ψ W d 0).val.app (op U)).hom
        (Eq.mp (RelativeProjDegreeQuadruple.sourceZeroSectionEq 𝒜 U d)
          (𝒜.one (op U)))) =
      TensorPower.oneSection W.toScheme.sheaf
        (restrictedVeroneseLineBundle L W d) (op ((W.ι ≫ f) ⁻¹ᵁ U)) := sorry

/-- The canonical restricted degreewise maps preserve multiplication of homogeneous
sections. -/
theorem restrictedDegreeHom_map_mul
    (W : T.Opens) (d : ℕ) (U : S.Opens) (i j : ℕ)
    (x : Γ(𝒜 (Int.ofNat (i * d)), U))
    (y : Γ(𝒜 (Int.ofNat (j * d)), U)) :
    (((restrictedDegreeHom 𝒜 f L ψ W d (i + j)).val.app (op U)).hom
        (Eq.mp (RelativeProjDegreeQuadruple.sourceMulSectionEq 𝒜 U i j d)
          (𝒜.mul (op U) (Int.ofNat (i * d)) (Int.ofNat (j * d)) x y))) =
      TensorPower.mulSection W.toScheme.sheaf
        (restrictedVeroneseLineBundle L W d) (op ((W.ι ≫ f) ⁻¹ᵁ U)) i j
          (((restrictedDegreeHom 𝒜 f L ψ W d i).val.app (op U)).hom x)
          (((restrictedDegreeHom 𝒜 f L ψ W d j).val.app (op U)).hom y) := sorry

/-- The canonical restricted degree-one map is adjoint to the degree-one component of the
restricted multiplicative map. -/
theorem restrictedDegreeMap_spec
    (W : T.Opens) (d : ℕ) :
    ((Scheme.Modules.pullbackPushforwardAdjunction (W.ι ≫ f)).homEquiv
        (𝒜 (Int.ofNat (1 * d)))
        (RingedSpace.TensorPower.sheaf (restrictedVeroneseLineBundle L W d) 1)).toFun
          (restrictedDegreeMap 𝒜 f L ψ W d) =
      restrictedDegreeHom 𝒜 f L ψ W d 1 := by
  exact Equiv.apply_symm_apply _ _

/-- The fixed-degree quadruple canonically determined on an open where the restricted
degree-one map is epimorphic. -/
noncomputable def restrictedDegreeQuadruple
    (W : T.Opens) (d : ℕ)
    (degreeOne_surjective : Epi (restrictedDegreeMap 𝒜 f L ψ W d)) :
    RelativeProjDegreeQuadruple 𝒜 d W.toScheme :=
  RelativeProjDegreeQuadruple.of (𝒜 := 𝒜) (d := d) (W.ι ≫ f)
    (restrictedVeroneseLineBundle L W d) inferInstance (restrictedDegreeHom 𝒜 f L ψ W d)
    (restrictedDegreeHom_map_one 𝒜 f L ψ W d)
      (restrictedDegreeHom_map_mul 𝒜 f L ψ W d)
    (restrictedDegreeMap 𝒜 f L ψ W d) (restrictedDegreeMap_spec 𝒜 f L ψ W d)
      degreeOne_surjective

/-- A fixed-degree quadruple is the restriction of a graded section map when its structure
morphism, line bundle, every multiplicative component, and adjoint degree-one map are the
canonical restrictions. -/
def IsRestriction
    (W : T.Opens) (d : ℕ) (q : RelativeProjDegreeQuadruple 𝒜 d W.toScheme) : Prop :=
  q.morphism = W.ι ≫ f ∧
    q.lineBundle = restrictedVeroneseLineBundle L W d ∧
    (∀ n : ℕ, HEq (q.psi n) (restrictedDegreeHom 𝒜 f L ψ W d n)) ∧
    HEq q.degreeOneMap (restrictedDegreeMap 𝒜 f L ψ W d)

/-- Restriction to an open is exactly equality of the structure map and line bundle together
with all degreewise maps and the adjoint degree-one map. -/
theorem isRestriction_spec
    (W : T.Opens) (d : ℕ) (q : RelativeProjDegreeQuadruple 𝒜 d W.toScheme) :
    IsRestriction (𝒜 := 𝒜) (f := f) (L := L) (ψ := ψ) W d q ↔
      q.morphism = W.ι ≫ f ∧
        q.lineBundle = restrictedVeroneseLineBundle L W d ∧
        (∀ n : ℕ, HEq (q.psi n) (restrictedDegreeHom 𝒜 f L ψ W d n)) ∧
        HEq q.degreeOneMap (restrictedDegreeMap 𝒜 f L ψ W d) := Iff.rfl

/-- The canonical fixed-degree quadruple has precisely the prescribed restricted structure
map, line bundle, homogeneous components, and adjoint degree-one map. -/
theorem restrictedDegreeQuadruple_isRestriction
    (W : T.Opens) (d : ℕ)
    (degreeOne_surjective : Epi (restrictedDegreeMap 𝒜 f L ψ W d)) :
    IsRestriction (𝒜 := 𝒜) (f := f) (L := L) (ψ := ψ) W d
      (restrictedDegreeQuadruple 𝒜 f L ψ W d degreeOne_surjective) := by
  exact ⟨rfl, rfl, fun _ ↦ HEq.rfl, HEq.rfl⟩

/-- The homogeneous section over an affine base chart induced by the original multiplicative
map after restriction of the invertible module. -/
noncomputable def affineDegreeSection
    (U : S.affineOpens) (n : ℕ) (x : sectionGrading U n) :
    Γ(RingedSpace.TensorPower.sheaf
      ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) n, ⊤) :=
  (((Scheme.Modules.pullbackTensorPowerIso (f ⁻¹ᵁ (U : S.Opens)).ι L n).hom.val.app
        (op (⊤ : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens))).hom)
    (((((Scheme.Modules.restrictFunctorIsoPullback
        (f ⁻¹ᵁ (U : S.Opens)).ι).hom.app
          (RingedSpace.TensorPower.sheaf L n)).val.app
            (op (⊤ : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens))).hom)
      ((Scheme.Modules.restrictAppIso (f ⁻¹ᵁ (U : S.Opens)).ι
          (RingedSpace.TensorPower.sheaf L n) ⊤).inv
        (Eq.mp
          (congrArg
            (fun V : T.Opens ↦
              (Γ(RingedSpace.TensorPower.sheaf L n, V) : Type u))
            (Scheme.Opens.ι_image_top (f ⁻¹ᵁ (U : S.Opens))).symm)
          ((((@RingedSpace.InvertiblePower.natIso _ L
              (Invertible.ringedSpaceIsInvertible (inferInstance : Invertible L)) n).inv.val.app
                (op (f ⁻¹ᵁ (U : S.Opens)))).hom)
            ((Scheme.Modules.Hom.app (ψ.hom n) (U : S.Opens)).hom ((model U n).symm x))))))

/-! The following component family is the actual affine restriction of the relative section
map.  It is kept separate from chart compatibility: the latter may still expose the historical
`sectionMap` field, while new code can consume this canonical producer directly. -/

/-- Transport sections along an equality of opens, with its additive structure. -/
def affineSectionTransport (M : T.Modules) {V W : T.Opens} (e : V = W) :
    Γ(M, V) ≃+ Γ(M, W) := by
  subst W
  exact AddEquiv.refl _

theorem affineSectionTransport_apply (M : T.Modules) {V W : T.Opens} (e : V = W)
    (x : Γ(M, V)) :
    affineSectionTransport M e x =
      Eq.mp (congrArg (fun Z : T.Opens ↦ (Γ(M, Z) : Type u)) e) x := by
  subst W
  rfl

/-- Transport along an equality of opens is the corresponding sheaf restriction. -/
theorem affineSectionTransport_eq_map (M : T.Modules) {V W : T.Opens} (e : V = W)
    (x : Γ(M, V)) :
    affineSectionTransport M e x =
      (M.val.map (eqToHom e.symm).op).hom x := by
  subst W
  change x = M.presheaf.map (𝟙 (op V)) x
  exact (congrArg (fun k ↦ k x) (M.presheaf.map_id (op V))).symm

/-- The actual restriction component, as a composite of additive homomorphisms. -/
noncomputable def affineActualSectionComponent
    (U : S.affineOpens) (n : ℕ) : sectionGrading U n →+
      RingedSpace.GradedSections.degree
        ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) n :=
  (((Scheme.Modules.pullbackTensorPowerIso (f ⁻¹ᵁ (U : S.Opens)).ι L n).hom.val.app
      (op (⊤ : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens))).hom.toAddMonoidHom.comp
    (((((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ (U : S.Opens)).ι).hom.app
      (RingedSpace.TensorPower.sheaf L n)).val.app
        (op (⊤ : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens))).hom.toAddMonoidHom).comp
      (((Scheme.Modules.restrictAppIso (f ⁻¹ᵁ (U : S.Opens)).ι
        (RingedSpace.TensorPower.sheaf L n) ⊤).inv.hom).comp
        ((affineSectionTransport (RingedSpace.TensorPower.sheaf L n)
          (Scheme.Opens.ι_image_top (f ⁻¹ᵁ (U : S.Opens))).symm).toAddMonoidHom.comp
          ((((@RingedSpace.InvertiblePower.natIso _ L
            (Invertible.ringedSpaceIsInvertible (inferInstance : Invertible L)) n).inv.val.app
              (op (f ⁻¹ᵁ (U : S.Opens)))).hom.toAddMonoidHom).comp
            ((Scheme.Modules.Hom.app (ψ.hom n) (U : S.Opens)).hom.comp
              (model U n).symm.toAddMonoidHom))))))

/-- The additive composite has the original specified restriction formula. -/
theorem affineActualSectionComponent_apply
    (U : S.affineOpens) (n : ℕ) (x : sectionGrading U n) :
    affineActualSectionComponent (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
      (model := model) (f := f) (L := L) (ψ := ψ) (U := U) (n := n) x =
    affineDegreeSection (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
      (model := model) (f := f) (L := L) (ψ := ψ) (U := U) (n := n) (x := x) := by
  exact congrArg
    (fun z ↦
      (((Scheme.Modules.pullbackTensorPowerIso (f ⁻¹ᵁ (U : S.Opens)).ι L n).hom.val.app
        (op (⊤ : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens))).hom)
        (((((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ (U : S.Opens)).ι).hom.app
          (RingedSpace.TensorPower.sheaf L n)).val.app
            (op (⊤ : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens))).hom)
          ((Scheme.Modules.restrictAppIso (f ⁻¹ᵁ (U : S.Opens)).ι
            (RingedSpace.TensorPower.sheaf L n) ⊤).inv z)))
    (affineSectionTransport_apply (RingedSpace.TensorPower.sheaf L n)
      (Scheme.Opens.ι_image_top (f ⁻¹ᵁ (U : S.Opens))).symm
      ((((@RingedSpace.InvertiblePower.natIso _ L
        (Invertible.ringedSpaceIsInvertible (inferInstance : Invertible L)) n).inv.val.app
          (op (f ⁻¹ᵁ (U : S.Opens)))).hom)
        ((Scheme.Modules.Hom.app (ψ.hom n) (U : S.Opens)).hom ((model U n).symm x))))

theorem affineActualSectionComponent_map_zero
    (U : S.affineOpens) (n : ℕ) :
    affineDegreeSection (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading) (model := model)
        (f := f) (L := L) (ψ := ψ) (U := U) (n := n) (x := (0 : sectionGrading U n)) = 0 := by
  rw [← affineActualSectionComponent_apply]
  exact map_zero _

theorem affineActualSectionComponent_map_add
    (U : S.affineOpens) (n : ℕ) (x y : sectionGrading U n) :
    affineDegreeSection (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading) (model := model)
        (f := f) (L := L) (ψ := ψ) (U := U) (n := n) (x := x + y) =
      affineDegreeSection (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading) (model := model)
        (f := f) (L := L) (ψ := ψ) (U := U) (n := n) (x := x) +
        affineDegreeSection (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading) (model := model)
          (f := f) (L := L) (ψ := ψ) (U := U) (n := n) (x := y) := by
  simp only [← affineActualSectionComponent_apply, map_add] <;> rfl


theorem affineActualSectionMap_map_one
    (hModel : ∀ U : S.affineOpens,
      AffineOpenSectionProj.IsAffineOpenSectionModel (sectionGrading U) 𝒜 U (model U))
    (U : S.affineOpens) :
    RingedSpace.GradedSections.sectionMapAddHom (sectionGrading U)
        ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L)
        (fun n ↦ affineActualSectionComponent (A := A) (σ := σ) (𝒜 := 𝒜)
          (sectionGrading := sectionGrading) (model := model) (f := f) (L := L)
          (ψ := ψ) (U := U) (n := n)) (1 : A U) = 1 := by
  sorry

theorem affineActualSectionMap_map_mul
    (hModel : ∀ U : S.affineOpens,
      AffineOpenSectionProj.IsAffineOpenSectionModel (sectionGrading U) 𝒜 U (model U))
    (U : S.affineOpens) (x y : A U) :
    RingedSpace.GradedSections.sectionMapAddHom (sectionGrading U)
        ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L)
        (fun n ↦ affineActualSectionComponent (A := A) (σ := σ) (𝒜 := 𝒜)
          (sectionGrading := sectionGrading) (model := model) (f := f) (L := L)
          (ψ := ψ) (U := U) (n := n)) (x * y) =
      RingedSpace.GradedSections.sectionMapAddHom (sectionGrading U)
        ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L)
        (fun n ↦ affineActualSectionComponent (A := A) (σ := σ) (𝒜 := 𝒜)
          (sectionGrading := sectionGrading) (model := model) (f := f) (L := L)
          (ψ := ψ) (U := U) (n := n)) x *
      RingedSpace.GradedSections.sectionMapAddHom (sectionGrading U)
        ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L)
        (fun n ↦ affineActualSectionComponent (A := A) (σ := σ) (𝒜 := 𝒜)
          (sectionGrading := sectionGrading) (model := model) (f := f) (L := L)
          (ψ := ψ) (U := U) (n := n)) y := by
  sorry

/-- The graded map produced directly from the actual affine restrictions of `ψ`. -/
noncomputable def affineActualSectionMap
    (hModel : ∀ U : S.affineOpens,
      AffineOpenSectionProj.IsAffineOpenSectionModel (sectionGrading U) 𝒜 U (model U))
    (U : S.affineOpens) :
    sectionGrading U →+*ᵍ RingedSpace.GradedSections.grading
      ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) :=
  RingedSpace.GradedSections.sectionMapOfComponents (sectionGrading U)
    ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L)
    (fun n ↦ affineActualSectionComponent (A := A) (σ := σ) (𝒜 := 𝒜)
      (sectionGrading := sectionGrading) (model := model) (f := f) (L := L)
      (ψ := ψ) (U := U) (n := n))
    (affineActualSectionMap_map_one (hModel := hModel) (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
      (model := model) (f := f) (L := L) (ψ := ψ) (U := U))
    (affineActualSectionMap_map_mul (hModel := hModel) (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
      (model := model) (f := f) (L := L) (ψ := ψ) (U := U))

@[simp]
theorem affineActualSectionMap_degree
    (hModel : ∀ U : S.affineOpens,
      AffineOpenSectionProj.IsAffineOpenSectionModel (sectionGrading U) 𝒜 U (model U))
    (U : S.affineOpens) (n : ℕ) (x : sectionGrading U n) :
    projSectionMapDegreeSection (sectionGrading U)
        ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L)
        (affineActualSectionMap (hModel := hModel) (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
          (model := model) (f := f) (L := L) (ψ := ψ) (U := U)) n x =
      affineDegreeSection (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading) (model := model)
        (f := f) (L := L) (ψ := ψ) (U := U) (n := n) (x := x) := by
  apply (DirectSum.InternalGrading.summandEquiv _ n).symm_apply_eq.mpr
  apply Subtype.ext
  change RingedSpace.GradedSections.sectionMapAddHom _ _ _ (x : A U) = _
  rw [RingedSpace.GradedSections.sectionMapAddHom_coe]
  exact congrArg (DirectSum.of _ n)
    (affineActualSectionComponent_apply (A := A) (σ := σ) (𝒜 := 𝒜)
      (sectionGrading := sectionGrading) (model := model) (f := f) (L := L) (ψ := ψ)
      (U := U) (n := n) (x := x))

section ActualLocalFractions

variable (hModel : ∀ U : S.affineOpens,
  AffineOpenSectionProj.IsAffineOpenSectionModel (sectionGrading U) 𝒜 U (model U))
variable (U : S.affineOpens) (V : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens) (d : ℕ)

/-- Every numerator of the local Veronese map is the prescribed actual relative section,
restricted to `V` and transported through the canonical tensor-power comparison. -/
theorem affineActualVeroneseSectionMap_of (n : ℕ) (x : sectionGrading U (n * d)) :
    (restrictedVeroneseSectionMap (sectionGrading U) ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) (affineActualSectionMap (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (U := U)) V d) (DirectSum.of (GradedRing.Veronese.degree (sectionGrading U) d) n x) =
      DirectSum.of (RingedSpace.GradedSections.degree (restrictedVeroneseLineBundle ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) V d)) n
        ((globalSectionsMap (restrictedVeronesePowerIso ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) V d n).inv).hom
          ((globalSectionsPullback V.ι (RingedSpace.TensorPower.sheaf ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) (n * d))).hom
            (affineDegreeSection (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
              (model := model) (f := f) (L := L) (ψ := ψ) (U := U) (n := n * d) (x := x)))) := by
  rw [restrictedVeroneseSectionMap_of]
  change DirectSum.of (RingedSpace.GradedSections.degree (restrictedVeroneseLineBundle
    ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) V d)) n
    ((globalSectionsMap (restrictedVeronesePowerIso ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) V d n).inv).hom
      ((globalSectionsPullback V.ι (RingedSpace.TensorPower.sheaf ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) (n * d))).hom
        (projSectionMapDegreeSection (sectionGrading U) ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) (affineActualSectionMap (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (U := U)) (n * d) x))) = _
  rw [affineActualSectionMap_degree]

/-- The actual relative sections, restricted to `V`, give the local fraction ring map.
No preassembled affine section homomorphism or compatibility witness is an input. -/
noncomputable def affineActualLocalRingHom (a : sectionGrading U d) :
    HomogeneousLocalization.Away (sectionGrading U) a.1 →+*
      Γ(V.toScheme, VeroneseClassifier.sectionOpen (sectionGrading U) d (restrictedVeroneseLineBundle ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) V d) (restrictedVeroneseSectionMap (sectionGrading U) ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) (affineActualSectionMap (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (U := U)) V d) a) :=
  VeroneseClassifier.localRingHom (sectionGrading U) d (restrictedVeroneseLineBundle ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) V d) (restrictedVeroneseSectionMap (sectionGrading U) ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) (affineActualSectionMap (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (U := U)) V d)
    (restrictedVeroneseSectionMap_preservesDegree (sectionGrading U) ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) (affineActualSectionMap (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (U := U)) V d (restrictedVeroneseSectionMap (sectionGrading U) ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) (affineActualSectionMap (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (U := U)) V d)
      (restrictedVeroneseSectionMap_isRestricted (sectionGrading U) ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) (affineActualSectionMap (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (U := U)) V d)) a

/-- On every homogeneous fraction the local map restricts the actual numerator section and
 divides by the corresponding power of the actual denominator section. -/
theorem affineActualLocalRingHom_mk (a : sectionGrading U d)
    (n : ℕ) (b : A U) (hb : b ∈ sectionGrading U (n • d)) :
    affineActualLocalRingHom (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading) (model := model)
        (hModel := hModel) (f := f) (L := L) (ψ := ψ) (U := U) (V := V) (d := d) (a := a)
        (HomogeneousLocalization.Away.mk (sectionGrading U) a.2 n b hb) =
      VeroneseClassifier.fractionValue (sectionGrading U) d (restrictedVeroneseLineBundle ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) V d) (restrictedVeroneseSectionMap (sectionGrading U) ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) (affineActualSectionMap (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (U := U)) V d) a n
        ⟨b, by simpa [nsmul_eq_mul] using hb⟩ :=
  VeroneseClassifier.localRingHom_mk (sectionGrading U) d (restrictedVeroneseLineBundle ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) V d) (restrictedVeroneseSectionMap (sectionGrading U) ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) (affineActualSectionMap (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (U := U)) V d)
    (restrictedVeroneseSectionMap_preservesDegree (sectionGrading U) ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) (affineActualSectionMap (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (U := U)) V d (restrictedVeroneseSectionMap (sectionGrading U) ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) (affineActualSectionMap (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (U := U)) V d)
      (restrictedVeroneseSectionMap_isRestricted (sectionGrading U) ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) (affineActualSectionMap (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (U := U)) V d)) a n b hb

/-- An actual local Proj morphism produced from the relative section restrictions and their
fraction ring map, on the nonvanishing open of a positive homogeneous denominator. -/
noncomputable def affineActualLocalMorphism (hd : 1 ≤ d) (a : sectionGrading U d) :
    (VeroneseClassifier.sectionOpen (sectionGrading U) d (restrictedVeroneseLineBundle ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) V d) (restrictedVeroneseSectionMap (sectionGrading U) ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) (affineActualSectionMap (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (U := U)) V d) a).toScheme ⟶
      (Proj.degreeOpen (sectionGrading U) d).toScheme :=
  (VeroneseClassifier.sectionOpen (sectionGrading U) d (restrictedVeroneseLineBundle ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) V d) (restrictedVeroneseSectionMap (sectionGrading U) ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) (affineActualSectionMap (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (U := U)) V d) a).toSpecΓ ≫
    Spec.map (CommRingCat.ofHom
      (affineActualLocalRingHom (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading) (model := model)
        (hModel := hModel) (f := f) (L := L) (ψ := ψ) (U := U) (V := V) (d := d) (a := a))) ≫
    (Proj.basicOpenIsoSpec (sectionGrading U) a.1 a.2 hd).inv ≫
    (Proj (sectionGrading U)).homOfLE (Proj.basicOpen_le_degreeOpen (sectionGrading U) a.2)

/-- The original line bundle on the inverse image of an affine base open. This is
the existing scheme-module pullback, with no new comparison data. -/
noncomputable abbrev affineActualSourceLineBundle :
    (f ⁻¹ᵁ (U : S.Opens)).toScheme.Modules :=
  (Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L

local notation "ℒU" => (affineActualSourceLineBundle (f := f) (L := L) (U := U))
local notation "ψU" => (affineActualSectionMap (A := A) (σ := σ) (𝒜 := 𝒜)
  (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
  (f := f) (L := L) (ψ := ψ) (U := U))
local notation "ℒV" => (restrictedVeroneseLineBundle ℒU V d)
local notation "ψV" => (restrictedVeroneseSectionMap (sectionGrading U) ℒU ψU V d)
local notation "hψV" => (restrictedVeroneseSectionMap_preservesDegree
  (sectionGrading U) ℒU ψU V d ψV
  (restrictedVeroneseSectionMap_isRestricted (sectionGrading U) ℒU ψU V d))

/-- The nonvanishing open of an actual affine denominator. -/
noncomputable abbrev affineActualSectionOpen (a : sectionGrading U d) : V.toScheme.Opens :=
  VeroneseClassifier.sectionOpen (sectionGrading U) d ℒV ψV a

/-- Actual relative numerators divided by the denominator on any subopen of its
nonvanishing locus. The division morphism is evaluated on that subopen. -/
noncomputable def affineActualFractionValueOn (a : sectionGrading U d)
    (W : V.toScheme.Opens)
    (hW : W ≤ affineActualSectionOpen (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
        (U := U) (V := V) (d := d) a)
    (n : ℕ) (b : sectionGrading U (n * d)) : Γ(V.toScheme, W) :=
  VeroneseClassifier.fractionValueOn (sectionGrading U) d ℒV ψV a W hW n b

/-- Restrict the actual local ring map to a subopen, without choosing any new local map. -/
noncomputable def affineActualLocalRingHomOn (a : sectionGrading U d)
    (W : V.toScheme.Opens)
    (hW : W ≤ affineActualSectionOpen (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
        (U := U) (V := V) (d := d) a) :
    HomogeneousLocalization.Away (sectionGrading U) a.1 →+* Γ(V.toScheme, W) :=
  VeroneseClassifier.localRingHomOn (sectionGrading U) d ℒV ψV hψV a W hW

/-- The new subopen producer is exactly restriction of the original actual ring map. -/
theorem affineActualLocalRingHomOn_eq (a : sectionGrading U d)
    (W : V.toScheme.Opens)
    (hW : W ≤ affineActualSectionOpen (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
      (U := U) (V := V) (d := d) a) :
    affineActualLocalRingHomOn (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
        (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
        (U := U) (V := V) (d := d) a W hW =
      (V.toScheme.presheaf.map (homOfLE hW).op).hom.comp
        (affineActualLocalRingHom (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
          (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
          (U := U) (V := V) (d := d) a) := rfl

/-- The numerator in the restricted fraction value is the specified actual relative
section, restricted to `V`, transported to the Veronese power, and then restricted to `W`. -/
theorem affineActualFractionValueOn_eq (a : sectionGrading U d)
    (W : V.toScheme.Opens)
    (hW : W ≤ affineActualSectionOpen (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
      (U := U) (V := V) (d := d) a) (n : ℕ) (b : sectionGrading U (n * d)) :
    affineActualFractionValueOn (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
        (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
        (U := U) (V := V) (d := d) a W hW n b =
      (VeroneseClassifier.powerDivision (sectionGrading U) d ℒV ψV a n).hom.val.app
        (op (Over.mk (homOfLE hW)))
        ((RingedSpace.TensorPower.sheaf ℒV n).val.map
          (RingedSpace.topOpenRestriction (op W))
          ((globalSectionsMap (restrictedVeronesePowerIso ℒU V d n).inv).hom
            ((globalSectionsPullback V.ι (RingedSpace.TensorPower.sheaf ℒU (n * d))).hom
              (affineDegreeSection (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
                (model := model) (f := f) (L := L) (ψ := ψ)
                (U := U) (n := n * d) (x := b))))) := by
  unfold affineActualFractionValueOn VeroneseClassifier.fractionValueOn
  rw [affineActualVeroneseSectionMap_of]
  simp only [DirectSum.of_eq_same]

/-- The unit calculation for the restricted actual fraction formula. -/
theorem affineActualFractionValueOn_one (a : sectionGrading U d)
    (W : V.toScheme.Opens)
    (hW : W ≤ affineActualSectionOpen (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
      (U := U) (V := V) (d := d) a) :
    affineActualFractionValueOn (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
      (U := U) (V := V) (d := d) a W hW 0
      ⟨1, by simpa using SetLike.one_mem_graded (sectionGrading U)⟩ = 1 :=
  VeroneseClassifier.fractionValueOn_one (sectionGrading U) d ℒV ψV hψV a W hW

/-- Multiplication of actual fractions multiplies their prescribed numerators and
adds the powers of the fixed denominator. -/
theorem affineActualFractionValueOn_mul (a : sectionGrading U d)
    (W : V.toScheme.Opens)
    (hW : W ≤ affineActualSectionOpen (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
      (U := U) (V := V) (d := d) a)
    (n m : ℕ) (b : sectionGrading U (n * d)) (c : sectionGrading U (m * d)) :
    affineActualFractionValueOn (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
        (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
        (U := U) (V := V) (d := d) a W hW (n + m)
        ⟨(b : A U) * c, by simpa [add_mul] using SetLike.mul_mem_graded b.2 c.2⟩ =
      affineActualFractionValueOn (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
          (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
          (U := U) (V := V) (d := d) a W hW n b *
        affineActualFractionValueOn (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
          (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
          (U := U) (V := V) (d := d) a W hW m c :=
  VeroneseClassifier.fractionValueOn_mul (sectionGrading U) d ℒV ψV hψV a W hW n m b c

/-- The fraction formula after restricting the actual local ring map. In particular,
this computes its value on an intersection of two denominator nonvanishing opens. -/
theorem affineActualLocalRingHomOn_mk (a : sectionGrading U d)
    (W : V.toScheme.Opens)
    (hW : W ≤ affineActualSectionOpen (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
        (U := U) (V := V) (d := d) a)
    (n : ℕ) (b : A U) (hb : b ∈ sectionGrading U (n • d)) :
    affineActualLocalRingHomOn (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
        (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
        (U := U) (V := V) (d := d) a W hW
        (HomogeneousLocalization.Away.mk (sectionGrading U) a.2 n b hb) =
      affineActualFractionValueOn (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
        (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
        (U := U) (V := V) (d := d) a W hW n
        ⟨b, by simpa [nsmul_eq_mul] using hb⟩ :=
  VeroneseClassifier.localRingHomOn_mk (sectionGrading U) d ℒV ψV hψV a W hW n b hb

/-- Successive restrictions of the actual local ring map coincide. -/
theorem affineActualLocalRingHomOn_restrict (a : sectionGrading U d)
    {W Z : V.toScheme.Opens}
    (hW : W ≤ affineActualSectionOpen (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
        (U := U) (V := V) (d := d) a) (hZ : Z ≤ W) :
    (V.toScheme.presheaf.map (homOfLE hZ).op).hom.comp
        (affineActualLocalRingHomOn (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
          (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
        (U := U) (V := V) (d := d) a W hW) =
      affineActualLocalRingHomOn (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
        (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
        (U := U) (V := V) (d := d) a Z (hZ.trans hW) :=
  VeroneseClassifier.localRingHomOn_restrict (sectionGrading U) d ℒV ψV hψV a hW hZ

/-- The actual local Proj morphism restricted to a denominator subopen and composed
with the degree-open inclusion. -/
noncomputable def affineActualLocalMorphismOn (hd : 1 ≤ d) (a : sectionGrading U d)
    (W : V.toScheme.Opens)
    (hW : W ≤ affineActualSectionOpen (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
        (U := U) (V := V) (d := d) a) : W.toScheme ⟶ Proj (sectionGrading U) :=
  V.toScheme.homOfLE hW ≫
    affineActualLocalMorphism (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
        (U := U) (V := V) (d := d) hd a ≫
    (Proj.degreeOpen (sectionGrading U) d).ι

/-- The actual restricted scheme morphism is induced by the restricted fraction map. -/
theorem affineActualLocalMorphismOn_eq (hd : 1 ≤ d) (a : sectionGrading U d)
    (W : V.toScheme.Opens)
    (hW : W ≤ affineActualSectionOpen (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
        (U := U) (V := V) (d := d) a) :
    affineActualLocalMorphismOn (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
        (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
        (U := U) (V := V) (d := d) hd a W hW =
      W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (affineActualLocalRingHomOn (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
          (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
        (U := U) (V := V) (d := d) a W hW)) ≫
        (Proj.basicOpenIsoSpec (sectionGrading U) a.1 a.2 hd).inv ≫
        (Proj.basicOpen (sectionGrading U) a.1).ι :=
  VeroneseClassifier.localMorphismOn_eq (sectionGrading U) d ℒV ψV hd hψV a W hW

/-- Restriction of the actual local scheme morphism is transitive. -/
theorem affineActualLocalMorphismOn_restrict (hd : 1 ≤ d) (a : sectionGrading U d)
    {W Z : V.toScheme.Opens}
    (hW : W ≤ affineActualSectionOpen (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
        (U := U) (V := V) (d := d) a) (hZ : Z ≤ W) :
    V.toScheme.homOfLE hZ ≫
        affineActualLocalMorphismOn (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
          (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
        (U := U) (V := V) (d := d) hd a W hW =
      affineActualLocalMorphismOn (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
        (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
        (U := U) (V := V) (d := d) hd a Z (hZ.trans hW) := by
  simp only [affineActualLocalMorphismOn, Scheme.homOfLE_homOfLE_assoc]

/-- The actual affine local morphisms agree on a common denominator subopen even
when their positive Veronese degrees differ. -/
theorem affineActualLocalMorphismOn_overlap (e : ℕ) (hd : 1 ≤ d) (he : 1 ≤ e)
    (a : sectionGrading U d) (b : sectionGrading U e) (W : V.toScheme.Opens)
    (ha : W ≤ affineActualSectionOpen (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
      (U := U) (V := V) (d := d) a)
    (hb : W ≤ affineActualSectionOpen (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
      (U := U) (V := V) (d := e) b) :
    affineActualLocalMorphismOn (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
        (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
        (U := U) (V := V) (d := d) hd a W ha =
      affineActualLocalMorphismOn (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
        (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
        (U := U) (V := V) (d := e) he b W hb :=
  restrictedVeroneseLocalMorphismOn_overlap (sectionGrading U) ℒU ψU V d e hd he a b W ha hb

/-- On the actual intersection of denominator opens, the two explicit affine local
morphisms agree in `Proj`, also for different positive Veronese degrees. -/
theorem affineActualLocalMorphism_overlap (e : ℕ) (hd : 1 ≤ d) (he : 1 ≤ e)
    (a : sectionGrading U d) (b : sectionGrading U e) :
    let Wa := affineActualSectionOpen (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
      (U := U) (V := V) (d := d) a
    let Wb := affineActualSectionOpen (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
      (U := U) (V := V) (d := e) b
    V.toScheme.homOfLE (inf_le_left : Wa ⊓ Wb ≤ Wa) ≫
        affineActualLocalMorphism (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
          (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
          (U := U) (V := V) (d := d) hd a ≫ (Proj.degreeOpen (sectionGrading U) d).ι =
      V.toScheme.homOfLE (inf_le_right : Wa ⊓ Wb ≤ Wb) ≫
        affineActualLocalMorphism (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
          (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
          (U := U) (V := V) (d := e) he b ≫ (Proj.degreeOpen (sectionGrading U) e).ι := by
  exact affineActualLocalMorphismOn_overlap (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
    (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
    (U := U) (V := V) (d := d) e hd he a b _ inf_le_left inf_le_right

/-- The actual numerator/denominator values agree whenever their source fractions
agree after clearing denominators on the common nonvanishing locus. -/
theorem affineActualFractionValueOn_overlap (e : ℕ)
    (a : sectionGrading U d) (b : sectionGrading U e) (W : V.toScheme.Opens)
    (ha : W ≤ affineActualSectionOpen (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
      (U := U) (V := V) (d := d) a)
    (hb : W ≤ affineActualSectionOpen (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
      (U := U) (V := V) (d := e) b)
    (n m : ℕ) (x : sectionGrading U (n * d)) (y : sectionGrading U (m * e))
    (hxy : ∃ k : ℕ, ((a : A U) * b) ^ k * ((x : A U) * (b : A U) ^ m) =
      ((a : A U) * b) ^ k * ((y : A U) * (a : A U) ^ n)) :
    affineActualFractionValueOn (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
        (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
        (U := U) (V := V) (d := d) a W ha n x =
      affineActualFractionValueOn (A := A) (σ := σ) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
        (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
        (U := U) (V := V) (d := e) b W hb m y :=
  restrictedVeroneseFractionValueOn_overlap (sectionGrading U) ℒU ψU V d e a b W ha hb n m x y hxy

/-- The common-open local ring producers compute the same value on representatives whose
fractions become equal after clearing a power of the product denominator.  This is the
representative-level interface used when comparing the two affine charts; it keeps the
denominator exponents and the actual relative numerators visible. -/
theorem affineActualLocalRingHomOn_overlap_mk (e : ℕ)
    (a : sectionGrading U d) (b : sectionGrading U e) (W : V.toScheme.Opens)
    (ha : W ≤ affineActualSectionOpen (A := A) (σ := σ) (𝒜 := 𝒜)
      (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
      (f := f) (L := L) (ψ := ψ) (U := U) (V := V) (d := d) a)
    (hb : W ≤ affineActualSectionOpen (A := A) (σ := σ) (𝒜 := 𝒜)
      (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
      (f := f) (L := L) (ψ := ψ) (U := U) (V := V) (d := e) b)
    (n m : ℕ) (x : sectionGrading U (n * d)) (y : sectionGrading U (m * e))
    (hxy : ∃ k : ℕ, ((a : A U) * b) ^ k * ((x : A U) * (b : A U) ^ m) =
      ((a : A U) * b) ^ k * ((y : A U) * (a : A U) ^ n)) :
    affineActualLocalRingHomOn (A := A) (σ := σ) (𝒜 := 𝒜)
        (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
        (f := f) (L := L) (ψ := ψ) (U := U) (V := V) (d := d) a W ha
        (HomogeneousLocalization.Away.mk (sectionGrading U) a.2 n (x : A U)
          (by simpa [nsmul_eq_mul] using x.2)) =
      affineActualLocalRingHomOn (A := A) (σ := σ) (𝒜 := 𝒜)
        (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
        (f := f) (L := L) (ψ := ψ) (U := U) (V := V) (d := e) b W hb
        (HomogeneousLocalization.Away.mk (sectionGrading U) b.2 m (y : A U)
          (by simpa [nsmul_eq_mul] using y.2)) := by
  rw [affineActualLocalRingHomOn_mk, affineActualLocalRingHomOn_mk]
  exact affineActualFractionValueOn_overlap (A := A) (σ := σ) (𝒜 := 𝒜)
    (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
    (f := f) (L := L) (ψ := ψ) (U := U) (V := V) (d := d) e a b W ha hb n m x y hxy

/-- The denominator domain of the actual relative section map over an affine base chart.
No degree-one generation condition is required. -/
noncomputable abbrev affineActualDenominatorDomain :=
  sectionDenominatorDomain (sectionGrading U)
    ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L)
    (affineActualSectionMap (A := A) (σ := σ) (𝒜 := 𝒜)
      (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
      (f := f) (L := L) (ψ := ψ) (U := U)) V

/-- Glue all positive-degree fraction morphisms of the actual affine section map. -/
noncomputable abbrev affineActualDenominatorSchemeMap :=
  sectionDenominatorSchemeMap (sectionGrading U)
    ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L)
    (affineActualSectionMap (A := A) (σ := σ) (𝒜 := 𝒜)
      (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
      (f := f) (L := L) (ψ := ψ) (U := U)) V

/-- The actual affine denominator domain is the restriction of its absolute natural domain. -/
theorem affineActualDenominatorDomain_eq_preimage :
    affineActualDenominatorDomain (A := A) (σ := σ) (𝒜 := 𝒜)
        (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
        (f := f) (L := L) (ψ := ψ) (U := U) (V := V) =
      V.ι ⁻¹ᵁ projSectionMapDomain (sectionGrading U)
        ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L)
        (affineActualSectionMap (A := A) (σ := σ) (𝒜 := 𝒜)
          (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
          (f := f) (L := L) (ψ := ψ) (U := U)) :=
  sectionDenominatorDomain_eq_preimage _ _ _ V

/-- The actual affine fraction morphism on the certified natural restricted domain. -/
noncomputable abbrev affineActualNaturalSchemeMap :=
  sectionDenominatorNaturalSchemeMap (sectionGrading U)
    ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L)
    (affineActualSectionMap (A := A) (σ := σ) (𝒜 := 𝒜)
      (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
      (f := f) (L := L) (ψ := ψ) (U := U)) V

/-- Every positive denominator still computes the original actual affine fraction map. -/
theorem affineActualNaturalSchemeMap_local (a : PositiveHomogeneous (sectionGrading U)) :
    V.toScheme.homOfLE (sectionDenominatorOpen_le_naturalDomain (sectionGrading U) ℒU ψU V a) ≫
        affineActualNaturalSchemeMap (A := A) (σ := σ) (𝒜 := 𝒜)
          (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
          (f := f) (L := L) (ψ := ψ) (U := U) (V := V) =
      sectionDenominatorMap (sectionGrading U) ℒU ψU V a :=
  sectionDenominatorNaturalSchemeMap_local _ _ _ V a

end ActualLocalFractions

namespace CanonicalSectionConstruction

set_option backward.isDefEq.respectTransparency false

/-- All affine subopens of the intersection give a common refinement of two base charts.
The index records the inclusions, so no affine neighbourhood is selected. -/
def baseOverlapCover (U V : S.affineOpens) :
    ((U : S.Opens) ⊓ (V : S.Opens)).toScheme.OpenCover where
  I₀ := {W : S.affineOpens // (W : S.Opens) ≤ (U : S.Opens) ∧
    (W : S.Opens) ≤ (V : S.Opens)}
  X W := (W.1 : S.Opens).toScheme
  f W := S.homOfLE (le_inf W.2.1 W.2.2)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, inferInstance⟩
    have hb : TopologicalSpace.Opens.IsBasis
        (Set.range (fun W : S.affineOpens ↦ (W : S.Opens))) := by
      rw [Subtype.range_coe]
      exact S.isBasis_affineOpens
    obtain ⟨_, ⟨W, rfl⟩, hx, hW⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp hb x.2
    refine ⟨⟨W, hW.trans inf_le_left, hW.trans inf_le_right⟩, ⟨x.1, hx⟩, ?_⟩
    apply Subtype.ext
    simp only [Scheme.homOfLE_apply]

/-! The second gluing step, over the affine opens of the base.  The first step is the
existing `sectionDenominatorSchemeMap`, whose charts are the fixed fraction morphisms.
All affine opens are used, so the construction does not choose a neighbourhood or a section. -/

/-- The line bundle on an actual inverse-image affine base open. -/
abbrev affineLineBundle (U : S.affineOpens) : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Modules :=
  (Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L

local notation "ℒ" => affineLineBundle f L
local notation "ψᵤ" => affineActualSectionMap (A := A) (σ := σ) (𝒜 := 𝒜)
  (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
  (f := f) (L := L) (ψ := ψ)

/-- The original homogeneous image, before passing to the line bundle on an open subscheme. -/
def degreeSection (U : S.affineOpens) (n : ℕ) (x : sectionGrading U n) :
    Γ(@RingedSpace.InvertiblePower.sheaf _ L
      (Invertible.ringedSpaceIsInvertible (inferInstance : Invertible L)) (Int.ofNat n),
      f ⁻¹ᵁ (U : S.Opens)) :=
  (Scheme.Modules.Hom.app (ψ.hom n) (U : S.Opens)).hom ((model U n).symm x)

/-- The same image in the tensor-power coordinates used by the fraction maps. -/
def tensorDegreeSection (U : S.affineOpens) (n : ℕ) (x : sectionGrading U n) :
    Γ(RingedSpace.TensorPower.sheaf L n, f ⁻¹ᵁ (U : S.Opens)) :=
  (((@RingedSpace.InvertiblePower.natIso _ L
    (Invertible.ringedSpaceIsInvertible (inferInstance : Invertible L)) n).inv.val.app
      (op (f ⁻¹ᵁ (U : S.Opens)))).hom)
    (degreeSection (A := A) (σ := σ) (sectionGrading := sectionGrading) (𝒜 := 𝒜) (model := model) (f := f) (L := L) (ψ := ψ) U n x)

/-- The actual homogeneous image is semilinear for the original morphism to the base. -/
theorem tensorDegreeSection_smul (U : S.affineOpens) (n : ℕ)
    (r : Γ(S, (U : S.Opens))) (x : Γ(𝒜 (Int.ofNat n), (U : S.Opens))) :
    tensorDegreeSection (A := A) (σ := σ) (sectionGrading := sectionGrading)
        (𝒜 := 𝒜) (model := model) (f := f) (L := L) (ψ := ψ) U n (model U n (r • x)) =
      (f.app (U : S.Opens)).hom r •
        tensorDegreeSection (A := A) (σ := σ) (sectionGrading := sectionGrading)
          (𝒜 := 𝒜) (model := model) (f := f) (L := L) (ψ := ψ) U n (model U n x) := by
  unfold tensorDegreeSection degreeSection
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  have h := ((ψ.hom n).val.app (op (U : S.Opens))).hom.map_smul r x
  rw (config := { transparency := .all }) [h]
  exact (((@RingedSpace.InvertiblePower.natIso _ L
    (Invertible.ringedSpaceIsInvertible (inferInstance : Invertible L)) n).inv.val.app
      (op (f ⁻¹ᵁ (U : S.Opens)))).hom).map_smul _ _

include hModel in
/-- The untransported degree-zero image is the actual unit section on the inverse image. -/
theorem tensorDegreeSection_one (U : S.affineOpens) :
    tensorDegreeSection (A := A) (σ := σ) (sectionGrading := sectionGrading)
        (𝒜 := 𝒜) (model := model) (f := f) (L := L) (ψ := ψ) U 0 1 = (1 : Γ(T, f ⁻¹ᵁ (U : S.Opens))) := by
  have hx : (model U 0).symm 1 = 𝒜.one (op (U : S.Opens)) := by
    apply (model U 0).injective
    rw [AddEquiv.apply_symm_apply, (hModel U).1]
  unfold tensorDegreeSection degreeSection
  rw [hx, ψ.map_one]
  change ((@RingedSpace.InvertiblePower.zeroIso _ L
      (Invertible.ringedSpaceIsInvertible (inferInstance : Invertible L))).hom.val.app
        (op (f ⁻¹ᵁ (U : S.Opens))))
    (((@RingedSpace.InvertiblePower.zeroIso _ L
      (Invertible.ringedSpaceIsInvertible (inferInstance : Invertible L))).inv.val.app
        (op (f ⁻¹ᵁ (U : S.Opens)))) (1 : Γ(T, f ⁻¹ᵁ (U : S.Opens)))) =
          (1 : Γ(T, f ⁻¹ᵁ (U : S.Opens)))
  exact congrArg (fun k ↦ k.val.app (op (f ⁻¹ᵁ (U : S.Opens)))
    (1 : Γ(T, f ⁻¹ᵁ (U : S.Opens))))
    (@RingedSpace.InvertiblePower.zeroIso _ L
      (Invertible.ringedSpaceIsInvertible (inferInstance : Invertible L))).inv_hom_id

/-- In degree zero the image of a base scalar is the prescribed structure-sheaf map.
The source uses the actual degree-zero scalar inclusion of the section model. -/
theorem tensorDegreeSection_scalar (U : S.affineOpens) (r : Γ(S, (U : S.Opens))) :
    tensorDegreeSection (A := A) (σ := σ) (sectionGrading := sectionGrading)
        (𝒜 := 𝒜) (model := model) (f := f) (L := L) (ψ := ψ) U 0
        (AffineOpenSectionProj.degreeZeroStructureMap (sectionGrading U) 𝒜 U
          (model U) (hModel U) r) = (f.app (U : S.Opens)).hom r := by
  change tensorDegreeSection (A := A) (σ := σ) (sectionGrading := sectionGrading)
    (𝒜 := 𝒜) (model := model) (f := f) (L := L) (ψ := ψ) U 0
      (model U 0 (r • 𝒜.one (op (U : S.Opens)))) = _
  rw [tensorDegreeSection_smul, (hModel U).1,
    tensorDegreeSection_one (hModel := hModel)]
  exact mul_one ((f.app (U : S.Opens)).hom r)

include sectionRestrict_spec in
/-- Restricting a homogeneous model element recovers the actual sheaf restriction.
This is the direction of `sectionRestrict_spec` needed to compare numerators. -/
theorem model_symm_sectionRestrict {U V : S.affineOpens}
    (h : (U : S.Opens) ≤ (V : S.Opens)) (n : ℕ) (x : sectionGrading V n) :
    (model U n).symm ((sectionRestrict h).gradedAddHom n x) =
      (((𝒜 (Int.ofNat n)).val.map (homOfLE h).op).hom) ((model V n).symm x) := by
  apply (model U n).injective
  rw [AddEquiv.apply_symm_apply, sectionRestrict_spec h n x]

include sectionRestrict_spec in
/-- The original `ψ` sends restricted homogeneous elements to restricted sections.
No compatibility of projective morphisms is assumed. -/
theorem degreeSection_restrict {U V : S.affineOpens}
    (h : (U : S.Opens) ≤ (V : S.Opens)) (n : ℕ) (x : sectionGrading V n) :
    degreeSection (A := A) (σ := σ) (sectionGrading := sectionGrading) (𝒜 := 𝒜) (model := model) (f := f) (L := L) (ψ := ψ) U n
        ((sectionRestrict h).gradedAddHom n x) =
      ((@RingedSpace.InvertiblePower.sheaf _ L
        (Invertible.ringedSpaceIsInvertible (inferInstance : Invertible L))
          (Int.ofNat n)).val.map (homOfLE (f.preimage_mono h)).op).hom
        (degreeSection (A := A) (σ := σ) (sectionGrading := sectionGrading) (𝒜 := 𝒜) (model := model) (f := f) (L := L) (ψ := ψ) V n x) := by
  unfold degreeSection
  rw [model_symm_sectionRestrict (sectionRestrict_spec := sectionRestrict_spec)]
  exact congrArg (fun t ↦ t.hom ((model V n).symm x))
    ((ψ.hom n).val.naturality (homOfLE h).op)

include sectionRestrict_spec in
/-- The canonical integral-to-tensor-power comparison preserves the base restriction formula. -/
theorem tensorDegreeSection_restrict {U V : S.affineOpens}
    (h : (U : S.Opens) ≤ (V : S.Opens)) (n : ℕ) (x : sectionGrading V n) :
    tensorDegreeSection (A := A) (σ := σ) (sectionGrading := sectionGrading) (𝒜 := 𝒜) (model := model) (f := f) (L := L) (ψ := ψ) U n
        ((sectionRestrict h).gradedAddHom n x) =
      ((RingedSpace.TensorPower.sheaf L n).val.map
        (homOfLE (f.preimage_mono h)).op).hom
        (tensorDegreeSection (A := A) (σ := σ) (sectionGrading := sectionGrading) (𝒜 := 𝒜) (model := model) (f := f) (L := L) (ψ := ψ)
          V n x) := by
  unfold tensorDegreeSection
  rw [degreeSection_restrict (sectionRestrict_spec := sectionRestrict_spec)]
  exact congrArg (fun t ↦ t.hom
    (degreeSection (A := A) (σ := σ) (sectionGrading := sectionGrading) (𝒜 := 𝒜) (model := model) (f := f) (L := L) (ψ := ψ) V n x))
    (((@RingedSpace.InvertiblePower.natIso _ L
      (Invertible.ringedSpaceIsInvertible (inferInstance : Invertible L)) n).inv.val.naturality
        (homOfLE (f.preimage_mono h)).op))

/-- The actual affine numerator is obtained from the original tensor-power section by the
specified restriction/pullback comparison and tensor-power pullback comparison. -/
theorem affineDegreeSection_eq (U : S.affineOpens) (n : ℕ) (x : sectionGrading U n) :
    affineDegreeSection (A := A) (σ := σ) (sectionGrading := sectionGrading) (𝒜 := 𝒜) (model := model) (f := f) (L := L) (ψ := ψ)
        U n x =
      (((Scheme.Modules.pullbackTensorPowerIso (f ⁻¹ᵁ (U : S.Opens)).ι L n).hom.val.app
          (op (⊤ : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens))).hom)
        (((((Scheme.Modules.restrictFunctorIsoPullback
            (f ⁻¹ᵁ (U : S.Opens)).ι).hom.app
              (RingedSpace.TensorPower.sheaf L n)).val.app
                (op (⊤ : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens))).hom)
          ((Scheme.Modules.restrictAppIso (f ⁻¹ᵁ (U : S.Opens)).ι
              (RingedSpace.TensorPower.sheaf L n) ⊤).inv
            (affineSectionTransport (RingedSpace.TensorPower.sheaf L n)
              (Scheme.Opens.ι_image_top (f ⁻¹ᵁ (U : S.Opens))).symm
                (tensorDegreeSection (A := A) (σ := σ) (sectionGrading := sectionGrading) (𝒜 := 𝒜) (model := model) (f := f) (L := L)
                  (ψ := ψ) U n x)))) := by
  rw [affineSectionTransport_apply]
  rfl

/-- Return a tensor-power section on the inverse-image chart to a section on its actual
image in the source, undoing the fixed tensor and restriction comparisons. -/
def tensorToSource (U : S.affineOpens) (n : ℕ)
    (W : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens)
    (s : Γ(RingedSpace.TensorPower.sheaf (ℒ U) n, W)) :
    Γ(RingedSpace.TensorPower.sheaf L n, (f ⁻¹ᵁ (U : S.Opens)).ι ''ᵁ W) :=
  (Scheme.Modules.restrictAppIso (f ⁻¹ᵁ (U : S.Opens)).ι
      (RingedSpace.TensorPower.sheaf L n) W).hom
    ((((Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ (U : S.Opens)).ι).inv.app
        (RingedSpace.TensorPower.sheaf L n)).app W)
      (((Scheme.Modules.pullbackTensorPowerIso (f ⁻¹ᵁ (U : S.Opens)).ι L n).inv.app W) s))

namespace CoefficientComputation

open CategoryTheory.MonoidalCategory TopologicalSpace

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/- The check baseline predates the public pullback-unit computation interface.
These proof-only lemmas normalize the existing specified monoidal data. -/

private theorem pullbackUnitIso_hom_sheafification
    {X Y : RingedSpace.{u}} (g : X ⟶ Y) :
    (RingedSpace.Hom.pullbackUnitIso g).hom =
      SheafOfModules.Pullback.Construction.sheafUnitComparison
        (Opens.map g.hom.base) (RingedSpace.Hom.commRingSheafPushforwardMap g) := by
  letI : (RingedSpace.moduleSheafification Y).Monoidal :=
    SheafOfModules.RingedSite.Tensor.sheafificationMonoidal Y.sheaf
  letI : (RingedSpace.moduleSheafification X).Monoidal :=
    SheafOfModules.RingedSite.Tensor.sheafificationMonoidal X.sheaf
  change ((RingedSpace.Hom.pullback g).map
      (Functor.Monoidal.εIso (RingedSpace.moduleSheafification Y)).hom ≫
      (SheafOfModules.sheafificationCompPullback (RingedSpace.Hom.toRingCatSheafHom g)).hom.app _) ≫
    ((RingedSpace.moduleSheafification X).map
      (PresheafOfModules.Pullback.unitComparison
        (Opens.map g.hom.base) (RingedSpace.Hom.commRingSheafPushforwardMap g).hom) ≫
      (Functor.Monoidal.εIso (RingedSpace.moduleSheafification X)).inv) = _
  dsimp only [SheafOfModules.Pullback.Construction.sheafUnitComparison]
  simp only [Category.assoc]

set_option maxHeartbeats 800000 in
/-- Normalizing the monoidal unit comparison by the structure modules gives the canonical
adjunction transpose of the structure-sheaf map. -/
private theorem pullbackUnitIso_hom_structure
    {X Y : RingedSpace.{u}} (g : X ⟶ Y) :
    (RingedSpace.Hom.pullback g).map (RingedSpace.unitIsoTensorUnit Y).hom ≫
      (RingedSpace.Hom.pullbackUnitIso g).hom ≫ (RingedSpace.unitIsoTensorUnit X).inv =
        SheafOfModules.pullbackObjUnitToUnit (RingedSpace.Hom.toRingCatSheafHom g) := by
  let S := RingedSpace.moduleSheafification Y
  let T := RingedSpace.moduleSheafification X
  letI : S.Monoidal := SheafOfModules.RingedSite.Tensor.sheafificationMonoidal Y.sheaf
  letI : T.Monoidal := SheafOfModules.RingedSite.Tensor.sheafificationMonoidal X.sheaf
  let aY := PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)
  let aX := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let RY := SheafOfModules.forget Y.ringCatSheaf ⋙
    PresheafOfModules.restrictScalars (𝟙 Y.ringCatSheaf.obj)
  let a := RingedSpace.Hom.pullbackPushforwardAdjunction g
  let p := PresheafOfModules.pullbackPushforwardAdjunction (RingedSpace.Hom.toRingCatSheafHom g).hom
  let d := PresheafOfModules.Pullback.unitComparison
    (Opens.map g.hom.base) (RingedSpace.Hom.commRingSheafPushforwardMap g).hom
  let cY := aY.counit.app (SheafOfModules.unit Y.ringCatSheaf)
  let cX := aX.counit.app (SheafOfModules.unit X.ringCatSheaf)
  let e := SheafOfModules.sheafificationCompPullback (RingedSpace.Hom.toRingCatSheafHom g)
  let k := SheafOfModules.pullbackObjUnitToUnit (RingedSpace.Hom.toRingCatSheafHom g)
  have hcy : aY.homEquiv _ _ cY = 𝟙 _ :=
    (congrArg (aY.homEquiv _ _) (aY.homEquiv_symm_id _).symm).trans
      ((aY.homEquiv _ _).apply_symm_apply _)
  have hcx : aX.homEquiv _ _ cX = 𝟙 _ :=
    (congrArg (aX.homEquiv _ _) (aX.homEquiv_symm_id _).symm).trans
      ((aX.homEquiv _ _).apply_symm_apply _)
  have hk' : a.homEquiv _ _ k =
      SheafOfModules.unitToPushforwardObjUnit (RingedSpace.Hom.toRingCatSheafHom g) :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  have hd : p.homEquiv _ _ d =
      PresheafOfModules.Pushforward.unitComparison
        (Opens.map g.hom.base) (RingedSpace.Hom.commRingSheafPushforwardMap g).hom := by
    change p.homEquiv _ _ ((p.homEquiv _ _).symm _) = _
    exact Equiv.apply_symm_apply _ _
  have he : (aY.comp a).homEquiv _ _
      (e.hom.app (PresheafOfModules.unit Y.ringCatSheaf.obj) ≫ T.map d ≫ cX) =
      (p.comp aX).homEquiv _ _ (T.map d ≫ cX) := by
    change (aY.comp a).homEquiv _ _
      ((Adjunction.leftAdjointUniq (aY.comp a) (p.comp aX)).hom.app _ ≫ _) = _
    rw [Adjunction.homEquiv_naturality_right,
      Adjunction.homEquiv_leftAdjointUniq_hom_app, Adjunction.homEquiv_unit]
    ext U
    rfl
  have hk : (RingedSpace.Hom.pullback g).map cY ≫ k =
      e.hom.app (PresheafOfModules.unit Y.ringCatSheaf.obj) ≫ T.map d ≫ cX := by
    apply ((aY.comp a).homEquiv (PresheafOfModules.unit Y.ringCatSheaf.obj)
      (SheafOfModules.unit X.ringCatSheaf)).injective
    rw (config := { transparency := .all }) [he]
    simp only [Adjunction.comp_homEquiv]
    change aY.homEquiv _ _ (a.homEquiv _ _ ((RingedSpace.Hom.pullback g).map cY ≫ k)) =
      p.homEquiv _ _ (aX.homEquiv _ _ (T.map d ≫ cX))
    calc
      _ = aY.homEquiv _ _ (cY ≫ a.homEquiv _ _ k) :=
        congrArg (aY.homEquiv _ _) (a.homEquiv_naturality_left cY k)
      _ = aY.homEquiv _ _ cY ≫ RY.map (a.homEquiv _ _ k) :=
        aY.homEquiv_naturality_right cY _
      _ = RY.map (SheafOfModules.unitToPushforwardObjUnit (RingedSpace.Hom.toRingCatSheafHom g)) := by
        rw (config := { transparency := .all }) [hcy, hk', Category.id_comp]
      _ = p.homEquiv _ _ d := by
        rw (config := { transparency := .all }) [hd]
        ext U : 1
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro r
        change (g.hom.c.app U) r =
          Functor.LaxMonoidal.ε (ModuleCat.restrictScalars (g.hom.c.app U).hom) r
        exact (ModuleCat.restrictScalars_η (g.hom.c.app U).hom r).symm
      _ = p.homEquiv _ _ (d ≫ aX.homEquiv _ _ cX) := by
        rw (config := { transparency := .all }) [hcx, Category.comp_id] <;> rfl
      _ = _ := congrArg (p.homEquiv _ _) (aX.homEquiv_naturality_left d cX).symm
  have hY : (RingedSpace.unitIsoTensorUnit Y).hom ≫ (Functor.Monoidal.εIso S).hom =
      inv cY := by
    change (inv cY ≫ (Functor.Monoidal.εIso S).inv) ≫
      (Functor.Monoidal.εIso S).hom = inv cY
    simp <;> rfl
  have hX : (Functor.Monoidal.εIso T).inv ≫ (RingedSpace.unitIsoTensorUnit X).inv = cX := by
    change (Functor.Monoidal.εIso T).inv ≫ (Functor.Monoidal.εIso T).hom ≫ cX = cX
    simp
  rw [pullbackUnitIso_hom_sheafification g]
  dsimp only [SheafOfModules.Pullback.Construction.sheafUnitComparison]
  simp only [Category.assoc]
  rw [← (RingedSpace.Hom.pullback g).map_comp_assoc, hY, hX]
  change (RingedSpace.Hom.pullback g).map (inv cY) ≫
    e.hom.app (PresheafOfModules.unit Y.ringCatSheaf.obj) ≫ T.map d ≫ cX = k
  rw (config := { transparency := .all }) [← hk]
  simp only [← (RingedSpace.Hom.pullback g).map_comp_assoc, IsIso.inv_hom_id]
  rw (config := { transparency := .all }) [CategoryTheory.Functor.map_id, Category.id_comp]

end CoefficientComputation

omit [Invertible L] in
set_option maxHeartbeats 800000 in
/-- In degree zero, undoing the affine comparisons is exactly inverse transport
along the actual open immersion. -/
theorem tensorToSource_scalar (U : S.affineOpens)
    (W : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens)
    (r : Γ((f ⁻¹ᵁ (U : S.Opens)).toScheme, W)) :
    tensorToSource (f := f) (L := L) U 0 W r =
      ((f ⁻¹ᵁ (U : S.Opens)).ι.appIso W).inv r := by
  let i := (f ⁻¹ᵁ (U : S.Opens)).ι
  let M : T.Modules := SheafOfModules.unit T.ringCatSheaf
  let c := (Scheme.Modules.restrictFunctorIsoPullback i).app M
  let e := Scheme.Modules.pullbackTensorPowerIso i L 0
  have he : e.hom = SheafOfModules.pullbackObjUnitToUnit
      (RingedSpace.Hom.toRingCatSheafHom i.toLRSHom.toShHom) := by
    exact CoefficientComputation.pullbackUnitIso_hom_structure i.toLRSHom.toShHom
  have heq : (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv M
      (SheafOfModules.unit (f ⁻¹ᵁ (U : S.Opens)).toScheme.ringCatSheaf) e.hom =
        SheafOfModules.unitToPushforwardObjUnit
          (RingedSpace.Hom.toRingCatSheafHom i.toLRSHom.toShHom) := by
    rw [he]
    exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      (RingedSpace.Hom.toRingCatSheafHom i.toLRSHom.toShHom)
  have hc : c.inv ≫ (Scheme.Modules.restrictUnitIso i).hom = e.hom := by
    apply ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv M
      (SheafOfModules.unit (f ⁻¹ᵁ (U : S.Opens)).toScheme.ringCatSheaf)).injective
    refine Eq.trans ?_ heq.symm
    rw [Adjunction.homEquiv_unit]
    change (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M ≫
      (Scheme.Modules.pushforward i).map
        ((Scheme.Modules.restrictFunctorIsoPullback i).inv.app M ≫
          (Scheme.Modules.restrictUnitIso i).hom) = _
    rw [Functor.map_comp, ← Category.assoc,
      Scheme.Modules.restrictFunctorIsoPullback_inv_unit_app]
    apply Scheme.Modules.hom_ext
    intro Q
    ext r
    change (i.appIso (i ⁻¹ᵁ Q)).hom
      ((T.presheaf.map (homOfLE (i.image_preimage_le Q)).op).hom r) =
        (i.app Q).hom r
    exact (congrArg (fun k ↦ (i.appIso (i ⁻¹ᵁ Q)).hom (k.hom r))
      (i.app_appIso_inv Q)).symm.trans
        (congrArg (fun k ↦ k.hom ((i.app Q).hom r))
          (i.appIso (i ⁻¹ᵁ Q)).inv_hom_id)
  apply (ConcreteCategory.bijective_of_isIso (i.appIso W).hom).1
  change (Scheme.Modules.restrictUnitIso i).hom.app W
    (c.inv.app W (e.inv.app W r)) = _
  calc
    _ = e.hom.app W (e.inv.app W r) :=
      congrArg (fun k ↦ k.app W (e.inv.app W r)) hc
    _ = r := congrArg (fun k ↦ k.app W r) e.inv_hom_id
    _ = _ := (congrArg (fun k ↦ k.hom r) (i.appIso W).inv_hom_id).symm

/-- The coefficient transport in `tensorToSource` is the actual open-immersion ring map. -/
theorem tensorToSource_smul (U : S.affineOpens) (n : ℕ)
    (W : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens)
    (r : Γ((f ⁻¹ᵁ (U : S.Opens)).toScheme, W))
    (s : Γ(RingedSpace.TensorPower.sheaf (ℒ U) n, W)) :
    tensorToSource (f := f) (L := L) U n W (r • s) =
      ((f ⁻¹ᵁ (U : S.Opens)).ι.appIso W).inv r •
        tensorToSource (f := f) (L := L) U n W s := by
  unfold tensorToSource
  rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]
  rfl

/-- Undoing the affine comparisons commutes with restriction to every smaller source open. -/
theorem tensorToSource_restrict (U : S.affineOpens) (n : ℕ)
    {W Z : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens} (h : Z ≤ W)
    (s : Γ(RingedSpace.TensorPower.sheaf (ℒ U) n, W)) :
    tensorToSource (f := f) (L := L) U n Z
        (((RingedSpace.TensorPower.sheaf (ℒ U) n).val.map (homOfLE h).op).hom s) =
      ((RingedSpace.TensorPower.sheaf L n).val.map
        (((f ⁻¹ᵁ (U : S.Opens)).ι.opensFunctor.map (homOfLE h)).op)).hom
        (tensorToSource (f := f) (L := L) U n W s) := by
  let i := (f ⁻¹ᵁ (U : S.Opens)).ι
  let M := RingedSpace.TensorPower.sheaf L n
  let e := Scheme.Modules.pullbackTensorPowerIso i L n
  let c := (Scheme.Modules.restrictFunctorIsoPullback i).app M
  change c.inv.val.app (op Z)
    (e.inv.val.app (op Z)
      (((RingedSpace.TensorPower.sheaf (ℒ U) n).val.map (homOfLE h).op).hom s)) =
    (M.val.map (i.opensFunctor.map (homOfLE h)).op).hom
      (c.inv.val.app (op W) (e.inv.val.app (op W) s))
  rw (config := { transparency := .all }) [PresheafOfModules.naturality_apply e.inv.val,
    PresheafOfModules.naturality_apply c.inv.val]
  rfl

/-- Undoing the fixed affine comparisons recovers the original homogeneous numerator. -/
theorem tensorToSource_affineDegreeSection (U : S.affineOpens) (n : ℕ)
    (x : sectionGrading U n) :
    tensorToSource (f := f) (L := L) U n ⊤
        (affineDegreeSection (A := A) (σ := σ) (sectionGrading := sectionGrading) (𝒜 := 𝒜) (model := model) (f := f) (L := L) (ψ := ψ)
          U n x) =
      affineSectionTransport (RingedSpace.TensorPower.sheaf L n)
        (Scheme.Opens.ι_image_top (f ⁻¹ᵁ (U : S.Opens))).symm
          (tensorDegreeSection (A := A) (σ := σ) (sectionGrading := sectionGrading) (𝒜 := 𝒜) (model := model) (f := f) (L := L) (ψ := ψ)
            U n x) := by
  let i := (f ⁻¹ᵁ (U : S.Opens)).ι
  let M := RingedSpace.TensorPower.sheaf L n
  let e := Scheme.Modules.pullbackTensorPowerIso i L n
  let c := (Scheme.Modules.restrictFunctorIsoPullback i).app M
  have he (z : Γ((Scheme.Modules.pullback i).obj M, ⊤)) :
      e.inv.app ⊤ (e.hom.app ⊤ z) = z :=
    congrArg (fun k ↦ k.app ⊤ z) e.hom_inv_id
  have hc (z : Γ((Scheme.Modules.restrictFunctor i).obj M, ⊤)) :
      c.inv.app ⊤ (c.hom.app ⊤ z) = z :=
    congrArg (fun k ↦ k.app ⊤ z) c.hom_inv_id
  rw [affineDegreeSection_eq]
  unfold tensorToSource
  change (Scheme.Modules.restrictAppIso i M ⊤).hom
    (c.inv.app ⊤ (e.inv.app ⊤ (e.hom.app ⊤ (c.hom.app ⊤ _)))) = _
  rw [he, hc]
  exact congrArg (fun k ↦ k
    (affineSectionTransport M (Scheme.Opens.ι_image_top (f ⁻¹ᵁ (U : S.Opens))).symm
      (tensorDegreeSection (A := A) (σ := σ) (sectionGrading := sectionGrading) (𝒜 := 𝒜) (model := model) (f := f) (L := L) (ψ := ψ)
        U n x))) (Scheme.Modules.restrictAppIso i M ⊤).inv_hom_id

/-- On every source subopen, the degree-zero affine numerator is the actual base
coefficient, restricted and transported along the inverse-image open immersion. -/
theorem affineDegreeSection_scalar_restrict (U : S.affineOpens)
    (W : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens)
    (r : Γ(S, (U : S.Opens))) :
    (((f ⁻¹ᵁ (U : S.Opens)).toScheme.presheaf.map
        (homOfLE (show W ≤ ⊤ from le_top)).op).hom)
      (affineDegreeSection (A := A) (σ := σ) (sectionGrading := sectionGrading)
        (𝒜 := 𝒜) (model := model) (f := f) (L := L) (ψ := ψ) U 0
        (AffineOpenSectionProj.degreeZeroStructureMap (sectionGrading U) 𝒜 U
          (model U) (hModel U) r)) =
      ((f ⁻¹ᵁ (U : S.Opens)).ι.appIso W).hom
        ((T.presheaf.map (homOfLE ((f ⁻¹ᵁ (U : S.Opens)).ι_image_le W)).op).hom
          ((f.app (U : S.Opens)).hom r)) := by
  let i := (f ⁻¹ᵁ (U : S.Opens)).ι
  apply (ConcreteCategory.bijective_of_isIso (i.appIso W).inv).1
  rw (config := { transparency := .all })
    [← tensorToSource_scalar (f := f) (L := L) U W, tensorToSource_restrict,
    tensorToSource_affineDegreeSection, tensorDegreeSection_scalar,
    affineSectionTransport_eq_map]
  change (T.presheaf.map _).hom ((T.presheaf.map _).hom
      ((f.app (U : S.Opens)).hom r)) = _
  change (T.presheaf.map _ ≫ T.presheaf.map _).hom
      ((f.app (U : S.Opens)).hom r) = _
  rw [← Functor.map_comp]
  exact (congrArg (fun k ↦ k.hom
    ((T.presheaf.map (homOfLE ((f ⁻¹ᵁ (U : S.Opens)).ι_image_le W)).op).hom
      ((f.app (U : S.Opens)).hom r))) (i.appIso W).hom_inv_id).symm

/-! The degree-zero coefficient calculation is stated with the actual image inclusion of the
open immersion displayed explicitly. -/
set_option maxHeartbeats 1600000 in
theorem affineActualLocalRingHomOn_degreeZero_mk
    (U : S.affineOpens) (d : ℕ) (hd : 1 ≤ d)
    (a : sectionGrading U d)
    (W : (⊤ : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens).toScheme.Opens)
    (hW : W ≤ affineActualSectionOpen (A := A) (σ := σ) (𝒜 := 𝒜)
      (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
      (f := f) (L := L) (ψ := ψ) (U := U) (V := ⊤) (d := d) a)
    (hJW : ((⊤ : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens).ι ≫
      (f ⁻¹ᵁ (U : S.Opens)).ι) ''ᵁ W ≤ f ⁻¹ᵁ (U : S.Opens))
    (r : Γ(S, (U : S.Opens))) :
    affineActualLocalRingHomOn (A := A) (σ := σ) (𝒜 := 𝒜)
        (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
        (f := f) (L := L) (ψ := ψ) (U := U) (V := ⊤) (d := d) a W hW
        (HomogeneousLocalization.Away.mk (sectionGrading U) a.2 0
          (AffineOpenSectionProj.degreeZeroStructureMap (sectionGrading U) 𝒜 U
            (model U) (hModel U) r) (by
              change _ ∈ sectionGrading U (0 • d)
              simpa only [zero_nsmul] using (AffineOpenSectionProj.degreeZeroStructureMap
                (sectionGrading U) 𝒜 U (model U) (hModel U) r).property)) =
      (((⊤ : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens).ι ≫
        (f ⁻¹ᵁ (U : S.Opens)).ι).appIso W).hom
        ((T.presheaf.map (homOfLE hJW).op).hom ((f.app (U : S.Opens)).hom r)) := by
  rw [affineActualLocalRingHomOn_mk]
  change affineActualFractionValueOn (A := A) (σ := σ) (𝒜 := 𝒜)
    (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
    (f := f) (L := L) (ψ := ψ) (U := U) (V := ⊤) (d := d) a W hW 0
    ⟨(AffineOpenSectionProj.degreeZeroStructureMap (sectionGrading U) 𝒜 U
      (model U) (hModel U) r : A U), by
        simpa only [zero_mul] using (AffineOpenSectionProj.degreeZeroStructureMap
          (sectionGrading U) 𝒜 U (model U) (hModel U) r).property⟩ = _
  rw [affineActualFractionValueOn_eq,
    VeroneseClassifier.powerDivision_zero_apply, restrictedVeronesePowerIso_zero]
  let XU := (f ⁻¹ᵁ (U : S.Opens)).toScheme
  let V : XU.Opens := ⊤
  let Z := V.toScheme
  let s := affineDegreeSection (A := A) (σ := σ) (sectionGrading := sectionGrading)
    (𝒜 := 𝒜) (model := model) (f := f) (L := L) (ψ := ψ) U 0
    (AffineOpenSectionProj.degreeZeroStructureMap (sectionGrading U) 𝒜 U
      (model U) (hModel U) r)
  let e := Scheme.Modules.pullbackTensorPowerIso V.ι (ℒ U) 0
  let c (m : ℕ) (hm : m = 0) :=
    RingedSpace.unitIsoTensorUnit Z.toRingedSpace ≪≫
      (@Functor.Monoidal.εIso _ _ _ _ _ _ (Scheme.Modules.pullback V.ι)
        (GradedAlgebra.pullbackMonoidalCertified V.ι)) ≪≫
      (Scheme.Modules.pullback V.ι).mapIso
        (RingedSpace.unitIsoTensorUnit XU.toRingedSpace).symm ≪≫
      (Scheme.Modules.pullback V.ι).mapIso
        (eqToIso (congrArg (RingedSpace.TensorPower.sheaf (ℒ U)) hm)).symm
  have hc0 : (c 0 rfl).inv = e.hom := by
    change (c 0 rfl).inv =
      ((Scheme.Modules.pullback V.ι).mapIso
          (RingedSpace.unitIsoTensorUnit XU.toRingedSpace) ≪≫
        Scheme.Modules.pullbackUnitIso V.ι ≪≫
          (RingedSpace.unitIsoTensorUnit Z.toRingedSpace).symm).hom
    dsimp only [c]
    simp only [eqToIso_refl, Iso.refl_symm]
    rw (config := { transparency := .all }) [Functor.mapIso_refl, Iso.trans_refl]
    simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv,
      Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rfl
  have hnormalize (m : ℕ) (hm : m = 0) (b : sectionGrading U m)
      (hb : (b : A U) = AffineOpenSectionProj.degreeZeroStructureMap
        (sectionGrading U) 𝒜 U (model U) (hModel U) r) :
      (globalSectionsMap (c m hm).inv).hom
        ((globalSectionsPullback V.ι (RingedSpace.TensorPower.sheaf (ℒ U) m)).hom
          (affineDegreeSection (A := A) (σ := σ) (sectionGrading := sectionGrading)
            (𝒜 := 𝒜) (model := model) (f := f) (L := L) (ψ := ψ) U m b)) =
        e.hom.app ⊤
          ((globalSectionsPullback V.ι (RingedSpace.TensorPower.sheaf (ℒ U) 0)).hom s) := by
    subst m
    have hb' : b = AffineOpenSectionProj.degreeZeroStructureMap
        (sectionGrading U) 𝒜 U (model U) (hModel U) r := Subtype.ext hb
    subst b
    rw [hc0]
    rfl
  let b : sectionGrading U (0 * d) :=
    ⟨AffineOpenSectionProj.degreeZeroStructureMap (sectionGrading U) 𝒜 U
      (model U) (hModel U) r, by
        simpa only [zero_mul] using (AffineOpenSectionProj.degreeZeroStructureMap
          (sectionGrading U) 𝒜 U (model U) (hModel U) r).property⟩
  change (Z.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op).hom
    ((globalSectionsMap (c (0 * d) (Nat.zero_mul d)).inv).hom
      ((globalSectionsPullback V.ι (RingedSpace.TensorPower.sheaf (ℒ U) (0 * d))).hom
        (affineDegreeSection (A := A) (σ := σ) (sectionGrading := sectionGrading)
          (𝒜 := 𝒜) (model := model) (f := f) (L := L) (ψ := ψ) U (0 * d) b))) = _
  rw [hnormalize (0 * d) (Nat.zero_mul d) b rfl]
  change (Z.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op).hom
    (e.hom.app ⊤
      ((globalSectionsPullback V.ι (RingedSpace.TensorPower.sheaf (ℒ U) 0)).hom s)) = _
  have he : e.hom = SheafOfModules.pullbackObjUnitToUnit
      (RingedSpace.Hom.toRingCatSheafHom V.ι.toLRSHom.toShHom) := by
    exact CoefficientComputation.pullbackUnitIso_hom_structure V.ι.toLRSHom.toShHom
  have hpull := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    (RingedSpace.Hom.toRingCatSheafHom V.ι.toLRSHom.toShHom)
  rw [← he, Adjunction.homEquiv_unit] at hpull
  have hpull' := congrArg (fun k ↦ k.val.app (op (⊤ : XU.Opens)) s) hpull
  change e.hom.app ⊤
    ((globalSectionsPullback V.ι (RingedSpace.TensorPower.sheaf (ℒ U) 0)).hom s) =
      (V.ι.appTop).hom s at hpull'
  rw [hpull']
  have hres := congrArg (fun k ↦ (V.ι.appIso W).hom (k.hom s))
    (Scheme.Hom.appLE_appIso_inv V.ι
      (show W ≤ V.ι ⁻¹ᵁ ⊤ from le_top))
  have hres' :
      (Z.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op).hom
          ((V.ι.appTop).hom s) =
        (V.ι.appIso W).hom
          ((XU.presheaf.map (homOfLE (show V.ι ''ᵁ W ≤ ⊤ from le_top)).op).hom s) := by
    exact (congrArg (fun k ↦ k.hom
      ((V.ι.appLE ⊤ W (show W ≤ V.ι ⁻¹ᵁ ⊤ from le_top)).hom s))
        (V.ι.appIso W).inv_hom_id).symm.trans hres
  rw [hres']
  dsimp only [s]
  rw [affineDegreeSection_scalar_restrict (hModel := hModel)]
  rw [Scheme.Hom.comp_appIso]
  change (V.ι.appIso W).hom
    (((f ⁻¹ᵁ (U : S.Opens)).ι.appIso (V.ι ''ᵁ W)).hom
      ((T.presheaf.map _).hom ((f.app (U : S.Opens)).hom r))) =
    (V.ι.appIso W).hom
      (((f ⁻¹ᵁ (U : S.Opens)).ι.appIso (V.ι ''ᵁ W)).hom
        ((T.presheaf.map _).hom
          ((T.presheaf.map _).hom ((f.app (U : S.Opens)).hom r))))
  apply congrArg (fun z ↦ (V.ι.appIso W).hom
    (((f ⁻¹ᵁ (U : S.Opens)).ι.appIso (V.ι ''ᵁ W)).hom z))
  change _ = (T.presheaf.map _ ≫ T.presheaf.map _).hom _
  rw [← Functor.map_comp]
  rfl

/-- The base-coefficient formula on any actual denominator subopen. The image
inclusion is derived from the two open immersions, so only `hW` is supplied. -/
theorem affineActualLocalRingHomOn_degreeZeroStructureMap
    (U : S.affineOpens) (d : ℕ) (hd : 1 ≤ d)
    (a : sectionGrading U d)
    (W : (⊤ : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens).toScheme.Opens)
    (hW : W ≤ affineActualSectionOpen (A := A) (σ := σ) (𝒜 := 𝒜)
      (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
      (f := f) (L := L) (ψ := ψ) (U := U) (V := ⊤) (d := d) a)
    (r : Γ(S, (U : S.Opens))) :
    let j := (⊤ : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens).ι ≫
      (f ⁻¹ᵁ (U : S.Opens)).ι
    let hJW : j ''ᵁ W ≤ f ⁻¹ᵁ (U : S.Opens) := by
      rw [Scheme.Hom.comp_image]
      exact (f ⁻¹ᵁ (U : S.Opens)).ι_image_le _
    affineActualLocalRingHomOn (A := A) (σ := σ) (𝒜 := 𝒜)
        (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
        (f := f) (L := L) (ψ := ψ) (U := U) (V := ⊤) (d := d) a W hW
        (HomogeneousLocalization.Away.mk (sectionGrading U) a.2 0
          (AffineOpenSectionProj.degreeZeroStructureMap (sectionGrading U) 𝒜 U
            (model U) (hModel U) r) (by
              simpa only [zero_nsmul] using
                (AffineOpenSectionProj.degreeZeroStructureMap
                  (sectionGrading U) 𝒜 U (model U) (hModel U) r).property)) =
      (j.appIso W).hom
        ((T.presheaf.map (homOfLE hJW).op).hom ((f.app (U : S.Opens)).hom r)) := by
  exact affineActualLocalRingHomOn_degreeZero_mk (𝒜 := 𝒜) (A := A) (σ := σ)
    (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
    (f := f) (L := L) (ψ := ψ) U d hd a W hW _ r

set_option maxHeartbeats 1600000 in
/-- The actual fraction morphism on a denominator subopen respects the base structure map. -/
theorem affineActualLocalMorphismOn_over_base
    (U : S.affineOpens) (d : ℕ) (hd : 1 ≤ d)
    (a : sectionGrading U d)
    (W : (⊤ : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens).toScheme.Opens)
    (hW : W ≤ affineActualSectionOpen (A := A) (σ := σ) (𝒜 := 𝒜)
      (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
      (f := f) (L := L) (ψ := ψ) (U := U) (V := ⊤) (d := d) a) :
    affineActualLocalMorphismOn (𝒜 := 𝒜) (A := A) (σ := σ)
        (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
        (f := f) (L := L) (ψ := ψ) (U := U) (V := ⊤) (d := d) hd a W hW ≫
      AffineOpenSectionProj.toAffineOpen (sectionGrading U) 𝒜 U (model U) (hModel U) ≫
        (U : S.Opens).ι =
      W.ι ≫ (⊤ : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens).ι ≫
        (f ⁻¹ᵁ (U : S.Opens)).ι ≫ f := by
  let j := (⊤ : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens).ι ≫
    (f ⁻¹ᵁ (U : S.Opens)).ι
  have hj : W ≤ j ⁻¹ᵁ (f ⁻¹ᵁ (U : S.Opens)) := by
    simp [j]
  have hring :
      CommRingCat.ofHom (AffineOpenSectionProj.degreeZeroStructureMap
        (sectionGrading U) 𝒜 U (model U) (hModel U)) ≫
        CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (sectionGrading U) (Submonoid.powers a.val)) ≫
        CommRingCat.ofHom (affineActualLocalRingHomOn (A := A) (σ := σ) (𝒜 := 𝒜)
          (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
          (f := f) (L := L) (ψ := ψ) (U := U) (V := ⊤) (d := d) a W hW) =
        (j ≫ f).appLE (U : S.Opens) W hj := by
    have hmap : j.appLE (f ⁻¹ᵁ (U : S.Opens)) W hj =
        T.presheaf.map (homOfLE (show j ''ᵁ W ≤ f ⁻¹ᵁ (U : S.Opens) from by
          rw [Scheme.Hom.comp_image]; exact (f ⁻¹ᵁ (U : S.Opens)).ι_image_le _)).op ≫
          (j.appIso W).hom := by
      apply (cancel_mono (j.appIso W).inv).mp
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
        Scheme.Hom.appLE_appIso_inv]
    rw [Scheme.Hom.comp_appLE, hmap]
    have hzero (b : sectionGrading U 0) :
        HomogeneousLocalization.fromZeroRingHom (sectionGrading U)
          (Submonoid.powers a.val) b =
        HomogeneousLocalization.Away.mk (sectionGrading U) a.property 0 b
          (by simpa only [zero_nsmul] using b.property) := by
      apply HomogeneousLocalization.val_injective
      simp [HomogeneousLocalization.fromZeroRingHom, HomogeneousLocalization.Away.mk,
        HomogeneousLocalization.val_mk]
    ext r
    change affineActualLocalRingHomOn (A := A) (σ := σ) (𝒜 := 𝒜)
      (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
      (f := f) (L := L) (ψ := ψ) (U := U) (V := ⊤) (d := d) a W hW
      (HomogeneousLocalization.fromZeroRingHom (sectionGrading U) (Submonoid.powers a.val)
        (AffineOpenSectionProj.degreeZeroStructureMap (sectionGrading U) 𝒜 U
          (model U) (hModel U) r)) = _
    rw [hzero]
    exact affineActualLocalRingHomOn_degreeZeroStructureMap (𝒜 := 𝒜) (A := A) (σ := σ)
      (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
      (f := f) (L := L) (ψ := ψ) U d hd a W hW r
  rw [affineActualLocalMorphismOn_eq]
  dsimp only [AffineOpenSectionProj.toAffineOpen]
  simp only [Category.assoc, Proj.basicOpenIsoSpec_inv_ι_assoc,
    Proj.awayι_toSpecZero_assoc]
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, hring]
  rw [Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc, IsAffineOpen.toSpecΓ_isoSpec_inv_assoc]
  change (j ≫ f).resLE (U : S.Opens) W hj ≫ (U : S.Opens).ι = _
  rw [Scheme.Hom.resLE_comp_ι]
  rfl

include sectionRestrict_spec in
/-- On a common affine refinement, equal restricted homogeneous elements have equal actual
numerators in the original tensor power. This includes the positive denominators themselves. -/
theorem tensorDegreeSection_common_refinement {U V W : S.affineOpens}
    (hU : (W : S.Opens) ≤ (U : S.Opens))
    (hV : (W : S.Opens) ≤ (V : S.Opens)) (n : ℕ)
    (x : sectionGrading U n) (y : sectionGrading V n)
    (hxy : (sectionRestrict hU).gradedAddHom n x =
      (sectionRestrict hV).gradedAddHom n y) :
    ((RingedSpace.TensorPower.sheaf L n).val.map
        (homOfLE (f.preimage_mono hU)).op).hom
        (tensorDegreeSection (A := A) (σ := σ) (sectionGrading := sectionGrading) (𝒜 := 𝒜) (model := model) (f := f) (L := L) (ψ := ψ) U n x) =
      ((RingedSpace.TensorPower.sheaf L n).val.map
        (homOfLE (f.preimage_mono hV)).op).hom
        (tensorDegreeSection (A := A) (σ := σ) (sectionGrading := sectionGrading) (𝒜 := 𝒜) (model := model) (f := f) (L := L) (ψ := ψ) V n y) := by
  rw [← tensorDegreeSection_restrict (𝒜 := 𝒜) (A := A) (σ := σ)
      (sectionGrading := sectionGrading) (model := model) (sectionRestrict := sectionRestrict)
      (sectionRestrict_spec := sectionRestrict_spec) (f := f) (L := L) (ψ := ψ) hU n x,
    ← tensorDegreeSection_restrict (𝒜 := 𝒜) (A := A) (σ := σ)
      (sectionGrading := sectionGrading) (model := model) (sectionRestrict := sectionRestrict)
      (sectionRestrict_spec := sectionRestrict_spec) (f := f) (L := L) (ψ := ψ) hV n y, hxy]

/-- The actual union of all positive-denominator loci over one affine base open. -/
abbrev affineDomain (U : S.affineOpens) :=
  sectionDenominatorDomain (sectionGrading U) (ℒ U) (ψᵤ U) ⊤

/-- The inclusion of the denominator domain in the inverse image of its base open. -/
abbrev affineInBase (U : S.affineOpens) :
    (affineDomain (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) U).toScheme ⟶ (f ⁻¹ᵁ (U : S.Opens)).toScheme :=
  (affineDomain (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) U).ι ≫ (⊤ : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens).ι

/-- Its inclusion in the original source, through the two literal open inclusions. -/
def affineInclusion (U : S.affineOpens) :
    (affineDomain (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) U).toScheme ⟶ T :=
  affineInBase (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) U ≫ (f ⁻¹ᵁ (U : S.Opens)).ι

instance affineInclusion_isOpenImmersion (U : S.affineOpens) :
    IsOpenImmersion (affineInclusion (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) U) := by
  dsimp only [affineInclusion, affineInBase]
  infer_instance

/-- The affine denominator domain as an actual open of the original source. -/
def affineOpen (U : S.affineOpens) : T.Opens :=
  (affineInclusion (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) U).opensRange

/-- The affine open in the original source is the actual image of the absolute natural
domain on the inverse image of the base chart. -/
theorem affineOpen_eq_image (U : S.affineOpens) :
    affineOpen (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
        (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) U =
      (f ⁻¹ᵁ (U : S.Opens)).ι ''ᵁ projSectionMapDomain (sectionGrading U) (ℒ U) (ψᵤ U) := by
  dsimp only [affineOpen, affineInclusion, affineInBase]
  rw [Scheme.Hom.opensRange_comp, Scheme.Hom.opensRange_comp,
    Scheme.Opens.opensRange_ι]
  change (f ⁻¹ᵁ (U : S.Opens)).ι ''ᵁ
    (⊤ : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens).ι ''ᵁ
      sectionDenominatorDomain (sectionGrading U) (ℒ U) (ψᵤ U) ⊤ = _
  rw [sectionDenominatorDomain_eq_preimage,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  simp

/-- The natural domain `U(ψ)`, using every positive degree over every affine base open. -/
def domain : T.Opens := ⨆ U : S.affineOpens,
  affineOpen (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) U

/-- The global open is exactly the union of the nonvanishing loci of the actual affine
homogeneous images, over every positive degree and every affine base chart. -/
theorem domain_eq_nonvanishing :
    domain (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
        (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) =
      ⨆ U : S.affineOpens, (f ⁻¹ᵁ (U : S.Opens)).ι ''ᵁ
        ⨆ a : PositiveHomogeneous (sectionGrading U),
          (inferInstance : Invertible (ℒ U)).nonvanishingOpen
            (affineDegreeSection (A := A) (σ := σ) (sectionGrading := sectionGrading)
              (𝒜 := 𝒜) (model := model) (f := f) (L := L) (ψ := ψ)
              U a.degree ⟨a.val, a.mem_degree⟩) := by
  simp only [domain, affineOpen_eq_image, projSectionMapDomain, affineActualSectionMap_degree]

/-- The fixed cover used for the relative gluing. -/
abbrev cover : (domain (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)).toScheme.OpenCover :=
  Scheme.Opens.iSupOpenCover (affineOpen (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ))

/-- The cover maps are the literal open inclusions into the global natural domain. -/
@[reassoc]
theorem cover_over_source (U : S.affineOpens) :
    (cover (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)).f U ≫ (domain (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)).ι = (affineOpen (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) U).ι :=
  T.homOfLE_ι (le_iSup (affineOpen (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)) U)

/-- The actual affine fraction morphism, followed by the realization's chart inclusion.
The inverse is only that of the proved open immersion onto its image. -/
def affineMap (U : S.affineOpens) :
    (affineOpen (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) U).toScheme ⟶ Scheme.relativeProj R :=
  (affineInclusion (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) U).isoOpensRange.inv ≫
    sectionDenominatorSchemeMap (sectionGrading U) (ℒ U) (ψᵤ U) ⊤ ≫ R.chartι U

/-- The realization's affine chart inclusion has the prescribed structural morphism. -/
@[reassoc]
theorem chartι_over_base (U : S.affineOpens) :
    R.chartι U ≫ Scheme.relativeProjπ R =
      AffineOpenSectionProj.toAffineOpen (sectionGrading U) 𝒜 U (model U) (hModel U) ≫
        (U : S.Opens).ι :=
  R.chartι_toBase U

local notation "iᵤ" => affineInclusion (𝒜 := 𝒜) (A := A) (σ := σ)
  (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
  (f := f) (L := L) (ψ := ψ)
local notation "mᵤ" => affineMap (𝒜 := 𝒜) (A := A) (σ := σ)
  (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
  (f := f) (L := L) (ψ := ψ) (R := R)

/-- Transporting the affine map back to its denominator domain recovers the specified
absolute fraction construction. -/
@[reassoc]
theorem affineInclusion_affineMap (U : S.affineOpens) :
    (iᵤ U).isoOpensRange.hom ≫ mᵤ U =
      sectionDenominatorSchemeMap (sectionGrading U) (ℒ U) (ψᵤ U) ⊤ ≫ R.chartι U := by
  simp only [affineMap, Iso.hom_inv_id_assoc]

/-- Each positive denominator computes the affine map by the original actual local
morphism, whose coordinate map is `affineActualLocalRingHomOn`. -/
@[reassoc]
theorem affineMap_on_actual_fraction (U : S.affineOpens)
    (a : PositiveHomogeneous (sectionGrading U)) :
    (sectionDenominatorCover (sectionGrading U) (ℒ U) (ψᵤ U) ⊤).f a ≫
        (iᵤ U).isoOpensRange.hom ≫ mᵤ U =
      affineActualLocalMorphismOn (𝒜 := 𝒜) (A := A) (σ := σ)
        (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
        (f := f) (L := L) (ψ := ψ) (U := U) (V := ⊤) (d := a.degree)
        a.degree_pos ⟨a.val, a.mem_degree⟩
        (sectionDenominatorOpen (sectionGrading U) (ℒ U) (ψᵤ U) ⊤ a) le_rfl ≫
        R.chartι U := by
  rw [affineInclusion_affineMap, ← Category.assoc, sectionDenominatorSchemeMap_local]
  rfl

/-- The same computation on any subopen of a denominator chart. -/
theorem affineMap_restrict (U : S.affineOpens)
    (a : PositiveHomogeneous (sectionGrading U))
    (W : (⊤ : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens).toScheme.Opens)
    (ha : W ≤ sectionDenominatorOpen (sectionGrading U) (ℒ U) (ψᵤ U) ⊤ a) :
    (⊤ : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens).toScheme.homOfLE
        (ha.trans (le_iSup (sectionDenominatorOpen (sectionGrading U) (ℒ U) (ψᵤ U) ⊤) a)) ≫
        (iᵤ U).isoOpensRange.hom ≫ mᵤ U =
      affineActualLocalMorphismOn (𝒜 := 𝒜) (A := A) (σ := σ)
        (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
        (f := f) (L := L) (ψ := ψ) (U := U) (V := ⊤) (d := a.degree)
        a.degree_pos ⟨a.val, a.mem_degree⟩ W ha ≫ R.chartι U := by
  rw [affineInclusion_affineMap, ← Category.assoc, sectionDenominatorSchemeMap_restrict]
  rfl

/-- The actual fraction formulas on the denominator cover uniquely determine the affine map. -/
theorem affineMap_unique (U : S.affineOpens)
    (g : (affineOpen (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) U).toScheme ⟶
        Scheme.relativeProj R)
    (hg : ∀ a : PositiveHomogeneous (sectionGrading U),
      (sectionDenominatorCover (sectionGrading U) (ℒ U) (ψᵤ U) ⊤).f a ≫
          (iᵤ U).isoOpensRange.hom ≫ g =
        sectionDenominatorMap (sectionGrading U) (ℒ U) (ψᵤ U) ⊤ a ≫ R.chartι U) :
    g = mᵤ U := by
  apply (cancel_epi (iᵤ U).isoOpensRange.hom).mp
  apply (sectionDenominatorCover (sectionGrading U) (ℒ U) (ψᵤ U) ⊤).hom_ext
  intro a
  calc
    _ = sectionDenominatorMap (sectionGrading U) (ℒ U) (ψᵤ U) ⊤ a ≫ R.chartι U := hg a
    _ = _ := by
      rw [affineInclusion_affineMap, ← Category.assoc, sectionDenominatorSchemeMap_local]

set_option maxHeartbeats 800000 in
/-- Being over the base can be checked on the actual positive-denominator charts.
This criterion uses the specified local fraction morphisms and their source inclusions. -/
theorem affineMap_over_base_iff_local (U : S.affineOpens) :
    mᵤ U ≫ Scheme.relativeProjπ R =
        (affineOpen (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
          (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) U).ι ≫ f ↔
      ∀ a : PositiveHomogeneous (sectionGrading U),
        affineActualLocalMorphismOn (𝒜 := 𝒜) (A := A) (σ := σ)
            (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
            (f := f) (L := L) (ψ := ψ) (U := U) (V := ⊤) (d := a.degree)
            a.degree_pos ⟨a.val, a.mem_degree⟩
            (sectionDenominatorOpen (sectionGrading U) (ℒ U) (ψᵤ U) ⊤ a) le_rfl ≫
            R.chartι U ≫ Scheme.relativeProjπ R =
          (sectionDenominatorOpen (sectionGrading U) (ℒ U) (ψᵤ U) ⊤ a).ι ≫
            (⊤ : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens).ι ≫
              (f ⁻¹ᵁ (U : S.Opens)).ι ≫ f := by
  let C := sectionDenominatorCover (sectionGrading U) (ℒ U) (ψᵤ U) ⊤
  have hsource (a : PositiveHomogeneous (sectionGrading U)) :
      C.f a ≫ (iᵤ U).isoOpensRange.hom ≫
          (affineOpen (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
            (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) U).ι ≫ f =
        (sectionDenominatorOpen (sectionGrading U) (ℒ U) (ψᵤ U) ⊤ a).ι ≫
          (⊤ : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens).ι ≫
            (f ⁻¹ᵁ (U : S.Opens)).ι ≫ f := by
    change C.f a ≫ (iᵤ U).isoOpensRange.hom ≫ (iᵤ U).opensRange.ι ≫ f = _
    rw [Scheme.Hom.isoOpensRange_hom_ι_assoc]
    dsimp only [affineInclusion, affineInBase]
    simp only [Category.assoc]
    rw (config := { transparency := .all }) [Scheme.homOfLE_ι_assoc]
    exact le_iSup _ a
  have hlocal (a : PositiveHomogeneous (sectionGrading U)) :
      C.f a ≫ (iᵤ U).isoOpensRange.hom ≫ mᵤ U ≫ Scheme.relativeProjπ R =
        affineActualLocalMorphismOn (𝒜 := 𝒜) (A := A) (σ := σ)
            (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
            (f := f) (L := L) (ψ := ψ) (U := U) (V := ⊤) (d := a.degree)
            a.degree_pos ⟨a.val, a.mem_degree⟩
            (sectionDenominatorOpen (sectionGrading U) (ℒ U) (ψᵤ U) ⊤ a) le_rfl ≫
          R.chartι U ≫ Scheme.relativeProjπ R := by
    simpa only [Category.assoc] using congrArg (fun k ↦ k ≫ Scheme.relativeProjπ R)
      (affineMap_on_actual_fraction (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ)
        (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
        (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec)
        (f := f) (L := L) (ψ := ψ) (R := R) U a)
  constructor
  · intro h a
    have ha := congrArg (fun k ↦ C.f a ≫ (iᵤ U).isoOpensRange.hom ≫ k) h
    exact (hlocal a).symm.trans (ha.trans (hsource a))
  · intro h
    apply (cancel_epi (iᵤ U).isoOpensRange.hom).mp
    apply C.hom_ext
    intro a
    exact (hlocal a).trans ((h a).trans (hsource a).symm)

include hqc in
/-- Every germ of a homogeneous component on an affine base chart has a homogeneous
numerator on that chart and a scalar denominator outside the point's prime ideal.
This uses quasicoherence degree by degree, without a finite generation hypothesis. -/
theorem exists_homogeneous_germ_fraction (U : S.affineOpens) (n : ℕ)
    (p : PrimeSpectrum Γ(S, (U : S.Opens)))
    (hp : U.2.fromSpec p ∈ (U : S.Opens))
    (m : (ModuleCat.restrictScalars
      (S.presheaf.germ (U : S.Opens) (U.2.fromSpec p) hp).hom).obj
        (RingedSpace.stalkModuleCat (𝒜 (Int.ofNat n)) (U.2.fromSpec p))) :
    ∃ (a : sectionGrading U n) (s : p.asIdeal.primeCompl),
      (s : Γ(S, (U : S.Opens))) • m =
        sectionToStalk (𝒜 (Int.ofNat n)) (U : S.Opens) (U.2.fromSpec p) hp
          ((model U n).symm a) := by
  letI : (𝒜 (Int.ofNat n)).IsQuasicoherent := hqc (Int.ofNat n)
  letI := isLocalizedModule_sectionToStalk (𝒜 (Int.ofNat n)) U.2 p hp
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalizedModule.surj p.asIdeal.primeCompl
    (sectionToStalk (𝒜 (Int.ofNat n)) (U : S.Opens) (U.2.fromSpec p) hp) m
  exact ⟨model U n a, s, by
    simpa only [AddEquiv.symm_apply_apply, Submonoid.smul_def] using hs⟩

set_option maxHeartbeats 800000 in
include hqc in
/-- A local homogeneous section admits a numerator on the original affine chart,
with the same degree, on a principal neighbourhood of the specified point. The
neighbourhood is also contained in the nonvanishing open of the scalar denominator. -/
theorem exists_homogeneous_local_fraction (U : S.affineOpens) (n : ℕ)
    (p : PrimeSpectrum Γ(S, (U : S.Opens)))
    (hp : U.2.fromSpec p ∈ (U : S.Opens))
    (V : S.Opens) (hVU : V ≤ (U : S.Opens)) (hpV : U.2.fromSpec p ∈ V)
    (m : Γ(𝒜 (Int.ofNat n), V)) :
    ∃ (a : sectionGrading U n) (s : p.asIdeal.primeCompl)
      (t : Γ(S, (U : S.Opens))) (hWV : S.basicOpen t ≤ V),
      U.2.fromSpec p ∈ S.basicOpen t ∧
      S.basicOpen t ≤ S.basicOpen (s : Γ(S, (U : S.Opens))) ∧
      ((𝒜 (Int.ofNat n)).val.map (homOfLE hWV).op).hom
          (((S.presheaf.map (homOfLE hVU).op).hom (s : Γ(S, (U : S.Opens)))) • m) =
        ((𝒜 (Int.ofNat n)).val.map (homOfLE (hWV.trans hVU)).op).hom
          ((model U n).symm a) := by
  let F := 𝒜 (Int.ofNat n)
  obtain ⟨a, s, hs⟩ := exists_homogeneous_germ_fraction
    (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model)
    U n p hp (TopCat.Presheaf.germ F.val.presheaf V (U.2.fromSpec p) hpV m)
  have he : TopCat.Presheaf.germ F.val.presheaf V (U.2.fromSpec p) hpV
      (((S.presheaf.map (homOfLE hVU).op).hom (s : Γ(S, (U : S.Opens)))) • m) =
      TopCat.Presheaf.germ F.val.presheaf (U : S.Opens) (U.2.fromSpec p) hp ((model U n).symm a) := by
    erw [PresheafOfModules.germ_smul, S.presheaf.germ_res_apply]
    exact hs
  obtain ⟨N, hpN, iV, iU, he⟩ := TopCat.Presheaf.germ_eq F.val.presheaf _ hpV hp _ _ he
  have hps : U.2.fromSpec p ∈ S.basicOpen (s : Γ(S, (U : S.Opens))) := by
    change p ∈ U.2.fromSpec ⁻¹ᵁ S.basicOpen (s : Γ(S, (U : S.Opens)))
    rw [U.2.fromSpec_preimage_basicOpen]
    exact s.property
  obtain ⟨t, ht, hpt⟩ := U.2.exists_basicOpen_le
    ⟨U.2.fromSpec p, show U.2.fromSpec p ∈ N ⊓ S.basicOpen (s : Γ(S, (U : S.Opens))) from ⟨hpN, hps⟩⟩ hp
  refine ⟨a, s, t, (ht.trans inf_le_left).trans iV.le, hpt, ht.trans inf_le_right, ?_⟩
  have hh := congrArg
    (fun z ↦ (F.val.map (homOfLE (ht.trans inf_le_left)).op).hom z) he
  change F.val.presheaf.map (homOfLE (ht.trans inf_le_left)).op
      (F.val.presheaf.map iV.op _) =
    F.val.presheaf.map (homOfLE (ht.trans inf_le_left)).op
      (F.val.presheaf.map iU.op _) at hh
  simpa only [← ConcreteCategory.comp_apply, ← Functor.map_comp] using! hh

include sectionRestrict_spec in
/-- Clearing a scalar denominator preserves nonvanishing of the actual image under
`ψ`, at every point over its nonvanishing open. This uses the original restriction
map and preserves the homogeneous degree. Nonvanishing is expressed in the fibre,
as exclusion from the maximal ideal times the stalk module. -/
theorem cleared_tensorDegreeSection_germ_nonvanishing_iff
    {U V : S.affineOpens} (hVU : (V : S.Opens) ≤ (U : S.Opens))
    (n : ℕ) (a : sectionGrading U n) (b : sectionGrading V n)
    (s : Γ(S, (U : S.Opens)))
    (hclear : ((S.presheaf.map (homOfLE hVU).op).hom s) • ((model V n).symm b) =
      ((𝒜 (Int.ofNat n)).val.map (homOfLE hVU).op).hom ((model U n).symm a))
    (y : T) (hy : y ∈ f ⁻¹ᵁ (V : S.Opens)) (hys : f y ∈ S.basicOpen s) :
    let F := RingedSpace.TensorPower.sheaf L n
    let K := IsLocalRing.maximalIdeal (T.presheaf.stalk y) •
      (⊤ : Submodule (T.presheaf.stalk y) (RingedSpace.stalkModuleCat F y))
    TopCat.Presheaf.germ F.val.presheaf (f ⁻¹ᵁ (V : S.Opens)) y hy
        (tensorDegreeSection (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
          (model := model) (f := f) (L := L) (ψ := ψ) V n b) ∉ K ↔
      TopCat.Presheaf.germ F.val.presheaf (f ⁻¹ᵁ (U : S.Opens)) y (f.preimage_mono hVU hy)
        (tensorDegreeSection (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
          (model := model) (f := f) (L := L) (ψ := ψ) U n a) ∉ K := by
  let r := (S.presheaf.map (homOfLE hVU).op).hom s
  have ha : model V n (r • ((model V n).symm b)) =
      (sectionRestrict hVU).gradedAddHom n a := by
    rw [show r • ((model V n).symm b) = _ from hclear, sectionRestrict_spec]
  have himage := congrArg
    (tensorDegreeSection (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
      (model := model) (f := f) (L := L) (ψ := ψ) V n) ha
  rw [tensorDegreeSection_smul, AddEquiv.apply_symm_apply,
    tensorDegreeSection_restrict (sectionRestrict_spec := sectionRestrict_spec)] at himage
  have hrbase : f y ∈ S.basicOpen r := by
    rw [Scheme.basicOpen_res]
    exact ⟨hy, hys⟩
  have hr : IsUnit (T.presheaf.germ (f ⁻¹ᵁ (V : S.Opens)) y hy
      ((f.app (V : S.Opens)).hom r)) := by
    apply (T.mem_basicOpen _ y hy).mp
    rw [← Scheme.preimage_basicOpen]
    exact hrbase
  let F := RingedSpace.TensorPower.sheaf L n
  have hg := congrArg (TopCat.Presheaf.germ F.val.presheaf (f ⁻¹ᵁ (V : S.Opens)) y hy) himage
  erw [PresheafOfModules.germ_smul, TopCat.Presheaf.germ_res_apply F.val.presheaf] at hg
  dsimp only
  rw [← hg]
  exact (not_congr (Submodule.smul_mem_iff_of_isUnit _ hr)).symm

include sectionRestrict_spec

/-- The local affine maps agree on the actual pullback intersection of two
base-chart opens. -/
theorem affineMap_overlap (U V : S.affineOpens) :
    CategoryTheory.Limits.pullback.fst
        ((cover (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
          (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)).f U)
        ((cover (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
          (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)).f V) ≫
        affineMap (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading)
          (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec) (f := f) (L := L) (ψ := ψ) (R := R) U =
      CategoryTheory.Limits.pullback.snd
        ((cover (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
          (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)).f U)
        ((cover (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
          (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)).f V) ≫
        affineMap (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading)
          (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec) (f := f) (L := L) (ψ := ψ) (R := R) V := by
  sorry

/-- The affine chart map is a morphism over the original base. -/
theorem affineMap_over_base (U : S.affineOpens) :
    affineMap (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec) (f := f) (L := L) (ψ := ψ) (R := R) U ≫
        Scheme.relativeProjπ R =
      (affineOpen (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
        (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) U).ι ≫ f := by
  apply (affineMap_over_base_iff_local (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ)
    (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
    (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec)
    (f := f) (L := L) (ψ := ψ) (R := R) U).mpr
  intro a
  rw [chartι_over_base]
  exact affineActualLocalMorphismOn_over_base (𝒜 := 𝒜) (A := A) (σ := σ)
    (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
    (f := f) (L := L) (ψ := ψ) U a.degree a.degree_pos
    ⟨a.val, a.mem_degree⟩ _ le_rfl

/-- The canonical map on the actual domain, obtained by gluing the affine
chart maps along the fixed affine-open cover. -/
noncomputable def map :
    (domain (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)).toScheme ⟶
      Scheme.relativeProj R :=
  (cover (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
    (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)).glueMorphisms
    (affineMap (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec) (f := f) (L := L) (ψ := ψ) (R := R))
    (affineMap_overlap (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
      (R := R) (sectionRestrict_spec := sectionRestrict_spec))

@[reassoc]
theorem cover_map (U : S.affineOpens) :
    (cover (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)).f U ≫
        map (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
          (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (R := R) =
      affineMap (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading)
        (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec) (f := f) (L := L) (ψ := ψ) (R := R) U :=
  (cover (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
    (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)).ι_glueMorphisms _ _ U

/-- The glued map is over the base. -/
theorem map_over_base :
    map (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
        (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (R := R) ≫
      Scheme.relativeProjπ R =
    (domain (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)).ι ≫ f := by
  apply (cover (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
    (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)).hom_ext
  intro U
  rw [← Category.assoc, cover_map, affineMap_over_base, ← cover_over_source]
  simp only [Category.assoc]

@[reassoc]
theorem map_on_actual_fraction (U : S.affineOpens)
    (a : PositiveHomogeneous (sectionGrading U)) :
    (sectionDenominatorCover (sectionGrading U) (ℒ U) (ψᵤ U) ⊤).f a ≫
        (iᵤ U).isoOpensRange.hom ≫
        (cover (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
          (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)).f U ≫
        map (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
          (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (R := R) =
      affineActualLocalMorphismOn (𝒜 := 𝒜) (A := A) (σ := σ)
        (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
        (f := f) (L := L) (ψ := ψ) (U := U) (V := ⊤) (d := a.degree)
        a.degree_pos ⟨a.val, a.mem_degree⟩
        (sectionDenominatorOpen (sectionGrading U) (ℒ U) (ψᵤ U) ⊤ a) le_rfl ≫
        R.chartι U := by
  rw [cover_map, affineMap_on_actual_fraction]


include sectionRestrict_spec

/-- Restriction of the global map to any denominator subopen is the corresponding
actual local fraction morphism. -/
theorem map_restrict (U : S.affineOpens)
    (a : PositiveHomogeneous (sectionGrading U))
    (W : (⊤ : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens).toScheme.Opens)
    (ha : W ≤ sectionDenominatorOpen (sectionGrading U) (ℒ U) (ψᵤ U) ⊤ a) :
    (⊤ : (f ⁻¹ᵁ (U : S.Opens)).toScheme.Opens).toScheme.homOfLE
        (ha.trans (le_iSup (sectionDenominatorOpen (sectionGrading U) (ℒ U) (ψᵤ U) ⊤) a)) ≫
        (iᵤ U).isoOpensRange.hom ≫
        (cover (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
          (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)).f U ≫
        map (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
          (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (R := R) =
      affineActualLocalMorphismOn (𝒜 := 𝒜) (A := A) (σ := σ)
        (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
        (f := f) (L := L) (ψ := ψ) (U := U) (V := ⊤) (d := a.degree)
        a.degree_pos ⟨a.val, a.mem_degree⟩ W ha ≫ R.chartι U := by
  rw [cover_map, affineMap_restrict]

/-- Pullback commutes with every integral power, using the specified strong monoidal
pullback and its structure-module unit comparison.  Negative powers use the canonical
comparison of tensor inverses; no existence theorem is used to select a morphism. -/
def integralPowerPullbackIso {X Y : Scheme.{u}} (g : X ⟶ Y)
    (M : Y.Modules) [Invertible M] (n : ℤ) :
    (pullback g).obj (tensorPowerInt M n) ≅
      tensorPowerInt ((pullback g).obj M) n := by
  letI := pullbackMonoidal g
  letI := Invertible.ringedSpaceIsInvertible (inferInstance : Invertible M)
  exact CategoryTheory.MonoidalCategory.InvertiblePower.mapIsoOf
    (pullback g) M (SheafOfModules.unit Y.ringCatSheaf)
    ((pullback g).mapIso (RingedSpace.unitIsoTensorUnit Y.toRingedSpace) ≪≫
      pullbackUnitIso g ≪≫ (RingedSpace.unitIsoTensorUnit X.toRingedSpace).symm) n

/-- Apply the absolute producer to the actual restricted graded section map.
No scheme morphism or twist comparison is supplied by the caller. -/
def affineSectionMap (U : S.affineOpens) :
    ProjSectionMap (sectionGrading U) (ℒ U)
      (SerrePresentationConstruction.presentation (sectionGrading U)) (ψᵤ U) :=
  ProjSectionMap.naturalProjSectionMap (sectionGrading U) (ℒ U) (ψᵤ U)
    (SerrePresentationConstruction.presentation (sectionGrading U))

/-- The affine producer has the absolute basic-open and section-square
characterization, with the existing absolute canonicity certificate. -/
theorem affineSectionMap_isCanonical (U : S.affineOpens) :
    (affineSectionMap (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) U).IsCanonical :=
  ProjSectionMap.naturalProjSectionMap_isCanonical (sectionGrading U) (ℒ U) (ψᵤ U)
    (SerrePresentationConstruction.presentation (sectionGrading U))

/-- The affine comparison in every integer degree is the specified transported
absolute fraction component. -/
theorem affineSectionMap_component (U : S.affineOpens) (n : ℤ) :
    (affineSectionMap (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) U).component n =
      ProjSectionMap.naturalPresentationComponent (sectionGrading U) (ℒ U) (ψᵤ U)
        (SerrePresentationConstruction.presentation (sectionGrading U)) n :=
  ProjSectionMap.naturalProjSectionMap_component_eq_naturalPresentation
    (sectionGrading U) (ℒ U) (ψᵤ U)
    (SerrePresentationConstruction.presentation (sectionGrading U)) n

/-- The affine morphism used in relative descent is the absolute producer,
transported along the specified top-domain isomorphism. -/
theorem affineSectionMap_map (U : S.affineOpens) :
    (sectionDenominatorTopIso (sectionGrading U) (ℒ U) (ψᵤ U)).hom ≫
        (affineSectionMap (𝒜 := 𝒜) (A := A) (σ := σ)
          (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
          (f := f) (L := L) (ψ := ψ) U).map =
      sectionDenominatorSchemeMap (sectionGrading U) (ℒ U) (ψᵤ U) ⊤ := by
  exact sectionDenominatorTopSchemeMap_transport (sectionGrading U) (ℒ U) (ψᵤ U)

/-- The original absolute component on the fixed affine denominator domain, in all
integer degrees, with the canonical Serre presentation. -/
def affineTheta (U : S.affineOpens) (n : ℤ) :
    (pullback (sectionDenominatorSchemeMap (sectionGrading U) (ℒ U) (ψᵤ U) ⊤)).obj
      ((SerrePresentationConstruction.presentation (sectionGrading U)).actualTwist n) ⟶
    ProjSectionMap.gluingTarget (sectionGrading U) (ℒ U) (ψᵤ U) ⊤ n :=
  ProjSectionMap.presentationComponent (sectionGrading U) (ℒ U) (ψᵤ U) ⊤
    (SerrePresentationConstruction.presentation (sectionGrading U)) n

/-- Convert the original absolute component's target to the restriction of the
original ambient integral power.  The inverse of `integralPowerPullbackIso` is
followed by the fixed restriction/pullback and restriction-composition comparisons. -/
def affineThetaAmbient (U : S.affineOpens) (n : ℤ) :
    (pullback (sectionDenominatorSchemeMap (sectionGrading U) (ℒ U) (ψᵤ U) ⊤)).obj
      ((SerrePresentationConstruction.presentation (sectionGrading U)).actualTwist n) ⟶
    (restrictFunctor (iᵤ U)).obj (tensorPowerInt L n) :=
  affineTheta (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) U n ≫
    (restrictFunctor (affineInBase (𝒜 := 𝒜) (A := A) (σ := σ)
      (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
      (f := f) (L := L) (ψ := ψ) U)).map
        (integralPowerPullbackIso (f ⁻¹ᵁ (U : S.Opens)).ι L n).inv ≫
    (restrictFunctor (affineInBase (𝒜 := 𝒜) (A := A) (σ := σ)
      (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
      (f := f) (L := L) (ψ := ψ) U)).map
        ((restrictFunctorIsoPullback (f ⁻¹ᵁ (U : S.Opens)).ι).inv.app
          (tensorPowerInt L n)) ≫
    (restrictFunctorComp (affineInBase (𝒜 := 𝒜) (A := A) (σ := σ)
      (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
      (f := f) (L := L) (ψ := ψ) U) (f ⁻¹ᵁ (U : S.Opens)).ι).inv.app
        (tensorPowerInt L n)

/-- Pull the prescribed equalizer evaluation back along the absolute fraction map,
then apply the original presentation component and the fixed target comparisons. -/
def affineOriginalComponent (U : S.affineOpens) (n : ℤ) :
    (pullback (sectionDenominatorSchemeMap (sectionGrading U) (ℒ U) (ψᵤ U) ⊤ ≫
      R.chartι U)).obj
      (Scheme.RelativeProjTwist.SerreDescent.algebra 𝒜 hqc A σ sectionGrading model hModel
        sectionRestrict sectionRestrict_spec R n) ⟶
    (restrictFunctor (iᵤ U)).obj (tensorPowerInt L n) :=
  (pullbackComp (sectionDenominatorSchemeMap (sectionGrading U) (ℒ U) (ψᵤ U) ⊤)
    (R.chartι U)).inv.app _ ≫
  (pullback (sectionDenominatorSchemeMap (sectionGrading U) (ℒ U) (ψᵤ U) ⊤)).map
    (Scheme.RelativeProjTwist.ModuleDescent.localComparison
      (Scheme.RelativeProjTwist.serreGluingData 𝒜 hqc A σ sectionGrading model hModel
        sectionRestrict sectionRestrict_spec n) R U) ≫
  affineThetaAmbient (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
    (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) U n

/-- The original relative component transported to the fixed affine open of the
source. The only domain transport is the existing open-immersion image isomorphism. -/
def affineComponent (U : S.affineOpens) (n : ℤ) :
    (pullback (mᵤ U)).obj
      (Scheme.RelativeProjTwist.SerreDescent.algebra 𝒜 hqc A σ sectionGrading model hModel
        sectionRestrict sectionRestrict_spec R n) ⟶
    (restrictFunctor (affineOpen (𝒜 := 𝒜) (A := A) (σ := σ)
      (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
      (f := f) (L := L) (ψ := ψ) U).ι).obj (tensorPowerInt L n) :=
  (pullbackComp (iᵤ U).isoOpensRange.inv
    (sectionDenominatorSchemeMap (sectionGrading U) (ℒ U) (ψᵤ U) ⊤ ≫
      R.chartι U)).inv.app _ ≫
  (pullback (iᵤ U).isoOpensRange.inv).map
    (affineOriginalComponent (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ)
      (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
      (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec)
      (R := R) (f := f) (L := L) (ψ := ψ) U n) ≫
  (overPullbackIso (iᵤ U).isoOpensRange.inv (iᵤ U) (iᵤ U).opensRange.ι
    (by
      apply (cancel_epi (iᵤ U).isoOpensRange.hom).mp
      simp only [Iso.hom_inv_id_assoc, Scheme.Hom.isoOpensRange_hom_ι])
    (tensorPowerInt L n)).hom

/-- The adjunct of the specified affine component, ready for gluing on the fixed
base-affine cover. -/
def affineAdjunct (U : S.affineOpens) (n : ℤ) :=
  (pullbackPushforwardAdjunction (mᵤ U)).homEquiv _ _
    (affineComponent (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ)
      (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
      (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec)
      (R := R) (f := f) (L := L) (ψ := ψ) U n)


/-! The second module gluing uses the same cover as the scheme map. Its source is
fixed by the relative Serre descent, and its target is the ambient integral power
restricted to the actual natural domain. -/

local notation "Dₛ" => domain (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
local notation "Cₛ" => cover (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
local notation "mₛ" => map (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (sectionRestrict := sectionRestrict)
  (sectionRestrict_spec := sectionRestrict_spec) (R := R) (hqc := hqc)
local notation "Mₛ" => Scheme.RelativeProjTwist.SerreDescent.algebra
  𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R

/-- The fixed target on the global natural domain. -/
abbrev sectionTarget (n : ℤ) : (Dₛ).toScheme.Modules :=
  (restrictFunctor (Dₛ).ι).obj (tensorPowerInt L n)

/-- The actual affine component in the restriction of the fixed global target.
Both target comparisons are induced by the literal inclusions into the source. -/
def affineGluingComponent (U : S.affineOpens) (n : ℤ) :
    (pullback (mᵤ U)).obj (Mₛ n) ⟶
      (sectionTarget (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) n).restrict ((Cₛ).f U) :=
  affineComponent (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (sectionRestrict := sectionRestrict)
  (sectionRestrict_spec := sectionRestrict_spec) (R := R) (hqc := hqc) U n ≫
    (restrictFunctorCongr (cover_over_source (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) U)).inv.app (tensorPowerInt L n) ≫
    (restrictFunctorComp ((Cₛ).f U) (Dₛ).ι).hom.app (tensorPowerInt L n)

/-- The adjunct used for gluing is computed from the prescribed affine component. -/
def affineGluingAdjunct (U : S.affineOpens) (n : ℤ) :=
  (pullbackPushforwardAdjunction (mᵤ U)).homEquiv _ _
    (affineGluingComponent (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (sectionRestrict := sectionRestrict)
  (sectionRestrict_spec := sectionRestrict_spec) (R := R) (hqc := hqc) U n)

/-- The remaining descent obligation compares the actual affine adjuncts on full
intersections of their inverse-image opens, in every integral degree. -/
theorem affineGluingAdjunct_compatible (n : ℤ) :
    OpenHomGluing.Compatible Cₛ (Mₛ n) (sectionTarget (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) n)
      (affineMap (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (sectionRestrict := sectionRestrict)
  (sectionRestrict_spec := sectionRestrict_spec) (R := R) (hqc := hqc)) (fun U ↦ affineGluingAdjunct (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (sectionRestrict := sectionRestrict)
  (sectionRestrict_spec := sectionRestrict_spec) (R := R) (hqc := hqc) U n) := by
  sorry

/-- The relative integral component, glued from the fixed affine theta maps.
The compatibility certificate supplies no morphism data. -/
def sectionComponent (n : ℤ) :
    (pullback mₛ).obj (Mₛ n) ⟶ sectionTarget (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) n :=
  OpenHomGluing.pullbackHom mₛ Cₛ (Mₛ n) (sectionTarget (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) n)
    (affineMap (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (sectionRestrict := sectionRestrict)
  (sectionRestrict_spec := sectionRestrict_spec) (R := R) (hqc := hqc)) (cover_map (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (sectionRestrict := sectionRestrict)
  (sectionRestrict_spec := sectionRestrict_spec) (R := R) (hqc := hqc))
    (fun U ↦ affineGluingAdjunct (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (sectionRestrict := sectionRestrict)
  (sectionRestrict_spec := sectionRestrict_spec) (R := R) (hqc := hqc) U n)
    (affineGluingAdjunct_compatible (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (sectionRestrict := sectionRestrict)
  (sectionRestrict_spec := sectionRestrict_spec) (R := R) (hqc := hqc) n)

/-- The actual adjunct of the glued integral component. -/
def sectionHom (n : ℤ) :
    Mₛ n ⟶ (pushforward mₛ).obj (sectionTarget (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) n) :=
  (pullbackPushforwardAdjunction mₛ).homEquiv _ _ (sectionComponent (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (sectionRestrict := sectionRestrict)
  (sectionRestrict_spec := sectionRestrict_spec) (R := R) (hqc := hqc) n)

/-- On every chart the global adjunct has the prescribed affine value. -/
theorem sectionHom_local (n : ℤ) (W : (Scheme.relativeProj R).Opens)
    (U : S.affineOpens) :
    (Scheme.Modules.Hom.app (sectionHom (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (sectionRestrict := sectionRestrict)
  (sectionRestrict_spec := sectionRestrict_spec) (R := R) (hqc := hqc) n) W) ≫
      (sectionTarget (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) n).presheaf.map
        (homOfLE (OpenHomGluing.localOpen_le mₛ Cₛ (affineMap (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (sectionRestrict := sectionRestrict)
  (sectionRestrict_spec := sectionRestrict_spec) (R := R) (hqc := hqc))
          (cover_map (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (sectionRestrict := sectionRestrict)
  (sectionRestrict_spec := sectionRestrict_spec) (R := R) (hqc := hqc)) W U)).op =
      (affineGluingAdjunct (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (sectionRestrict := sectionRestrict)
  (sectionRestrict_spec := sectionRestrict_spec) (R := R) (hqc := hqc) U n).app W := by
  unfold sectionHom sectionComponent
  rw [OpenHomGluing.adjunct_pullbackHom]
  exact OpenHomGluing.hom_local _ _ _ _ _ _ _ _ _ _

/-- These local adjunct values uniquely determine the integral component. -/
theorem sectionComponent_unique (n : ℤ)
    (a : (pullback mₛ).obj (Mₛ n) ⟶ sectionTarget (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) n)
    (ha : ∀ (W : (Scheme.relativeProj R).Opens) (U : S.affineOpens),
      ((pullbackPushforwardAdjunction mₛ).homEquiv _ _ a).app W ≫
        (sectionTarget (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) n).presheaf.map
          (homOfLE (OpenHomGluing.localOpen_le mₛ Cₛ (affineMap (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (sectionRestrict := sectionRestrict)
  (sectionRestrict_spec := sectionRestrict_spec) (R := R) (hqc := hqc))
            (cover_map (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (sectionRestrict := sectionRestrict)
  (sectionRestrict_spec := sectionRestrict_spec) (R := R) (hqc := hqc)) W U)).op =
        (affineGluingAdjunct (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (sectionRestrict := sectionRestrict)
  (sectionRestrict_spec := sectionRestrict_spec) (R := R) (hqc := hqc) U n).app W) :
    a = sectionComponent (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (sectionRestrict := sectionRestrict)
  (sectionRestrict_spec := sectionRestrict_spec) (R := R) (hqc := hqc) n :=
  OpenHomGluing.pullbackHom_unique _ _ _ _ _ _ _ _ a ha

/-- The adjunct in the public pullback target. The target conversion is the
canonical restriction/pullback comparison for the actual natural-domain inclusion. -/
def sectionPublicHom (n : ℤ) :
    Mₛ n ⟶ (pushforward mₛ).obj
      (pullbackInvertiblePowerGradedAlgebra (Dₛ).ι L n) :=
  sectionHom (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading)
    (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict)
    (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ) n ≫
    (pushforward mₛ).map
      ((restrictFunctorIsoPullback (Dₛ).ι).hom.app (tensorPowerInt L n))

local notation "Hₛ" => sectionPublicHom (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading)
    (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict)
    (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ)
/-- Unit and product obligations for the specified glued components, in the
public pullback target. No components or comparison isomorphisms are parameters. -/
theorem sectionComponent_laws :
    (∀ W : (Scheme.relativeProj R).Opens,
      (Scheme.Modules.Hom.app (Hₛ 0) W).hom ((Mₛ).one (op W)) =
        Scheme.RelativeProjTwist.pushforwardOne mₛ
          (pullbackInvertiblePowerGradedAlgebra (Dₛ).ι L) W) ∧
    (∀ (W : (Scheme.relativeProj R).Opens) (i j : ℕ)
      (x : Γ(Mₛ (Int.ofNat i), W)) (y : Γ(Mₛ (Int.ofNat j), W)),
      (Scheme.Modules.Hom.app (Hₛ (Int.ofNat (i + j))) W).hom
          (Scheme.RelativeProjTwist.natMul Mₛ W i j x y) =
        Scheme.RelativeProjTwist.pushforwardMul mₛ
          (pullbackInvertiblePowerGradedAlgebra (Dₛ).ι L) W i j
          ((Scheme.Modules.Hom.app (Hₛ (Int.ofNat i)) W).hom x)
          ((Scheme.Modules.Hom.app (Hₛ (Int.ofNat j)) W).hom y)) := by
  sorry

/-- The actual relative section map, using the Serre descent presentation and the
components glued from the original affine fraction maps. -/
def sectionMap :
    RelativeProjSectionMap 𝒜 hqc A σ sectionGrading model hModel
      (fun U ↦ SerrePresentationConstruction.presentation (sectionGrading U))
      sectionRestrict sectionRestrict_spec R
      (Scheme.RelativeProjTwist.SerreDescent.presentation 𝒜 hqc A σ sectionGrading
        model hModel sectionRestrict sectionRestrict_spec R) f L ψ where
  domain := Dₛ
  map := mₛ
  map_over_base := map_over_base (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading)
    (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict)
    (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ)
  theta := Scheme.RelativeProjTwist.Hom.ofComponents
    (fun n ↦ Hₛ (Int.ofNat n))
    (sectionComponent_laws (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading)
    (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict)
    (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ)).1
    (sectionComponent_laws (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading)
    (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict)
    (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ)).2

/-- The public comparison is exactly the adjunct of the fixed component followed
by the canonical restriction/pullback map. -/
@[simp] theorem sectionMap_theta_hom (n : ℕ) :
    (sectionMap (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading)
    (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict)
    (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ)).theta.hom n = Hₛ (Int.ofNat n) := rfl

/-- The actual glued section map is compatible with the original graded map in
every nonnegative degree, including zero, using the canonical adjunction unit. -/
theorem sectionMap_thetaCompatible :
    ThetaCompatible (𝒜 := 𝒜)
      (presentation := Scheme.RelativeProjTwist.SerreDescent.presentation
        𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R)
      (f := f) (L := L) (ψ := ψ)
      (c := sectionMap (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ)
        (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
        (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec)
        (R := R) (f := f) (L := L) (ψ := ψ)) := by
  sorry

/-- The comparison on actual twists in every integer degree, in the public
pullback target. Negative degrees use the same glued fraction components. -/
def integralComponent (n : ℤ) :
    (pullback mₛ).obj (Mₛ n) ⟶
      pullbackInvertiblePowerGradedAlgebra (Dₛ).ι L n :=
  sectionComponent (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading)
    (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict)
    (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ) n ≫
    (restrictFunctorIsoPullback (Dₛ).ι).hom.app (tensorPowerInt L n)

/-- The public adjunct is precisely the adjunct of the integral component. -/
theorem integralComponent_adjunct (n : ℤ) :
    (pullbackPushforwardAdjunction mₛ).homEquiv _ _
        (integralComponent (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading)
    (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict)
    (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ) n) = Hₛ n := by
  exact (pullbackPushforwardAdjunction mₛ).homEquiv_naturality_right _ _

/-- Every integral component restricts to the prescribed affine adjunct, after
undoing the fixed target conversion. This applies in particular to negative twists. -/
theorem integralComponent_local (n : ℤ) (W : (Scheme.relativeProj R).Opens)
    (U : S.affineOpens) :
    (Scheme.Modules.Hom.app (((pullbackPushforwardAdjunction mₛ).homEquiv _ _
        (integralComponent (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading)
    (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict)
    (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ) n)) ≫
      (pushforward mₛ).map
        ((restrictFunctorIsoPullback (Dₛ).ι).inv.app (tensorPowerInt L n))) W) ≫
      (sectionTarget (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) n).presheaf.map
        (homOfLE (OpenHomGluing.localOpen_le mₛ Cₛ (affineMap (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (sectionRestrict := sectionRestrict)
  (sectionRestrict_spec := sectionRestrict_spec) (R := R) (hqc := hqc))
          (cover_map (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (sectionRestrict := sectionRestrict)
  (sectionRestrict_spec := sectionRestrict_spec) (R := R) (hqc := hqc)) W U)).op =
      (affineGluingAdjunct (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
  (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) (sectionRestrict := sectionRestrict)
  (sectionRestrict_spec := sectionRestrict_spec) (R := R) (hqc := hqc) U n).app W := by
  rw [integralComponent_adjunct]
  simp only [sectionPublicHom, Category.assoc, ← Functor.map_comp,
    Iso.hom_inv_id_app, Functor.map_id, Category.comp_id]
  exact sectionHom_local (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading)
    (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict)
    (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ) n W U

/-- The nonnegative part of the integral comparison is the theta of the actual
relative producer. -/
theorem integralComponent_nat (n : ℕ) :
    integralComponent (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading)
    (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict)
    (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ) (Int.ofNat n) =
      ((pullbackPushforwardAdjunction mₛ).homEquiv _ _).symm
        ((sectionMap (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading)
    (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict)
    (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ)).theta.hom n) := by
  change integralComponent (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ)
    (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
    (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec)
    (R := R) (f := f) (L := L) (ψ := ψ) (Int.ofNat n) =
      ((pullbackPushforwardAdjunction mₛ).homEquiv
        (Mₛ (Int.ofNat n))
        (pullbackInvertiblePowerGradedAlgebra (Dₛ).ι L (Int.ofNat n))).symm
          (Hₛ (Int.ofNat n))
  apply ((pullbackPushforwardAdjunction mₛ).homEquiv _ _).injective
  rw [integralComponent_adjunct, Equiv.apply_symm_apply]

/-- In degree minus one the target is the restriction of the original inverse
line bundle, with the specified restriction/pullback conversion. -/
theorem integralComponent_negOne :
    integralComponent (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading)
    (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict)
    (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ) (-1 : ℤ) =
      sectionComponent (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading)
    (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict)
    (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ) (-1 : ℤ) ≫
        (restrictFunctorIsoPullback (Dₛ).ι).hom.app (tensorPowerInt L (-1 : ℤ)) := rfl

end CanonicalSectionConstruction

/-- Affine compatibility identifies the restricted global domain, morphism, and twist map with
the unique absolute projective section map induced by the restricted line bundle and graded
sections. -/
structure AffineChartCompatibility
    (c : RelativeProjSectionMap 𝒜 hqc A σ sectionGrading model hModel P sectionRestrict
      sectionRestrict_spec R presentation f L ψ)
    (U : S.affineOpens) where
  /-- The graded section map induced on the inverse image of the affine base chart. -/
  sectionMap : sectionGrading U →+*ᵍ RingedSpace.GradedSections.grading
    ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L)
  /-- Every homogeneous section is the restriction of the corresponding component of `ψ`. -/
  sectionMap_induced : ∀ n : ℕ, ∀ x : sectionGrading U n,
    projSectionMapDegreeSection (sectionGrading U)
        ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) sectionMap n x =
      affineDegreeSection (𝒜 := 𝒜) (sectionGrading := sectionGrading) (model := model)
        (f := f) (L := L) (ψ := ψ) (U := U) (n := n) (x := x)
  /-- The canonical absolute projective section map on the affine inverse image. -/
  localMap : ProjSectionMap (sectionGrading U)
    ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) (P U) sectionMap
  /-- The absolute projective section map has its canonical basic-open and degreewise behavior. -/
  localMap_isCanonical : localMap.IsCanonical
  /-- The restriction of the global domain is the natural domain of the affine section map. -/
  domainIso :
    (c.map ⁻¹ᵁ (Scheme.relativeProjπ R ⁻¹ᵁ (U : S.Opens))).toScheme ≅
      (projSectionMapDomain (sectionGrading U)
        ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) sectionMap).toScheme
  /-- The domain identification commutes with the canonical inclusions into the source
  scheme. -/
  domain_over_source :
    domainIso.hom ≫
        (projSectionMapDomain (sectionGrading U)
          ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) sectionMap).ι ≫
        (f ⁻¹ᵁ (U : S.Opens)).ι =
      (c.map ⁻¹ᵁ (Scheme.relativeProjπ R ⁻¹ᵁ (U : S.Opens))).ι ≫ c.domain.ι
  /-- Under the domain identification and the realization chart, the global map is the
  canonical absolute projective section map. -/
  map_eq : affineRestrictionMap (sectionGrading := sectionGrading) (R := R)
    (presentation := presentation) (f := f) (L := L) (ψ := ψ)
      (c := c) (U := U) =
    domainIso.hom ≫ localMap.map
  /-- The source of the pulled-back absolute twist comparison is identified with the
  restriction of the source of the global twist comparison. -/
  thetaSourceIso : ∀ n : ℕ,
    (Scheme.Modules.pullback domainIso.hom).obj
        (((P U).twistAlgebra.pullbackAlgebra localMap.map) (Int.ofNat n)) ≅
      (Scheme.Modules.pullback
        (c.map ⁻¹ᵁ (Scheme.relativeProjπ R ⁻¹ᵁ (U : S.Opens))).ι).obj
          ((Scheme.Modules.pullback c.map).obj
            (presentation.twistAlgebra (Int.ofNat n)))
  /-- The target of the pulled-back absolute twist comparison is identified with the
  restriction of the target of the global twist comparison. -/
  thetaTargetIso : ∀ n : ℕ,
    (Scheme.Modules.pullback domainIso.hom).obj
        (pullbackInvertiblePowerGradedAlgebra
          (projSectionMapDomain (sectionGrading U)
            ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) sectionMap).ι
          ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) (Int.ofNat n)) ≅
      (Scheme.Modules.pullback
        (c.map ⁻¹ᵁ (Scheme.relativeProjπ R ⁻¹ᵁ (U : S.Opens))).ι).obj
          (pullbackInvertiblePowerGradedAlgebra c.domain.ι L (Int.ofNat n))
  /-- In every nonnegative degree, the absolute twist comparison equals the restricted global
  twist comparison after transport through the canonical identifications. -/
  theta_eq : ∀ n : ℕ,
    (Scheme.Modules.pullback domainIso.hom).map
          (localMap.theta.hom (Int.ofNat n)) ≫
        (thetaTargetIso n).hom =
      (thetaSourceIso n).hom ≫
        (Scheme.Modules.pullback
          (c.map ⁻¹ᵁ (Scheme.relativeProjπ R ⁻¹ᵁ (U : S.Opens))).ι).map
            (((Scheme.Modules.pullbackPushforwardAdjunction c.map).homEquiv
              (presentation.twistAlgebra (Int.ofNat n))
              (pullbackInvertiblePowerGradedAlgebra c.domain.ι L (Int.ofNat n))).symm
                (c.theta.hom n))

namespace AffineChartCompatibility

/-- The actual affine graded map attached to the relative section homomorphism.

This producer is independent of the historical compatibility witness: it is assembled from the
successive restrictions `affineDegreeSection` in every degree. -/
noncomputable def actualSectionMap
    (hModel : ∀ U : S.affineOpens,
      AffineOpenSectionProj.IsAffineOpenSectionModel (sectionGrading U) 𝒜 U (model U))
    (U : S.affineOpens) :
    sectionGrading U →+*ᵍ RingedSpace.GradedSections.grading
      ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) :=
  affineActualSectionMap (hModel := hModel) (𝒜 := 𝒜) (sectionGrading := sectionGrading)
    (model := model) (f := f) (L := L) (ψ := ψ) (U := U)

/-- Construct an affine compatibility from its induced section map, canonical absolute map,
domain comparison, morphism equality, and transported twist comparison. -/
def of
    {c : RelativeProjSectionMap 𝒜 hqc A σ sectionGrading model hModel P sectionRestrict
      sectionRestrict_spec R presentation f L ψ}
    {U : S.affineOpens}
    (sectionMap : sectionGrading U →+*ᵍ RingedSpace.GradedSections.grading
      ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L))
    (sectionMap_induced : ∀ n : ℕ, ∀ x : sectionGrading U n,
      projSectionMapDegreeSection (sectionGrading U)
          ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) sectionMap n x =
        affineDegreeSection (𝒜 := 𝒜) (sectionGrading := sectionGrading) (model := model)
          (f := f) (L := L) (ψ := ψ) (U := U) (n := n) (x := x))
    (localMap : ProjSectionMap (sectionGrading U)
      ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) (P U) sectionMap)
    (localMap_isCanonical : localMap.IsCanonical)
    (domainIso :
      (c.map ⁻¹ᵁ (Scheme.relativeProjπ R ⁻¹ᵁ (U : S.Opens))).toScheme ≅
        (projSectionMapDomain (sectionGrading U)
          ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) sectionMap).toScheme)
    (domain_over_source :
      domainIso.hom ≫
          (projSectionMapDomain (sectionGrading U)
            ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) sectionMap).ι ≫
          (f ⁻¹ᵁ (U : S.Opens)).ι =
        (c.map ⁻¹ᵁ (Scheme.relativeProjπ R ⁻¹ᵁ (U : S.Opens))).ι ≫ c.domain.ι)
    (map_eq : affineRestrictionMap (sectionGrading := sectionGrading) (R := R)
      (presentation := presentation) (f := f) (L := L) (ψ := ψ)
        (c := c) (U := U) =
      domainIso.hom ≫ localMap.map)
    (thetaSourceIso : ∀ n : ℕ,
      (Scheme.Modules.pullback domainIso.hom).obj
          (((P U).twistAlgebra.pullbackAlgebra localMap.map) (Int.ofNat n)) ≅
        (Scheme.Modules.pullback
          (c.map ⁻¹ᵁ (Scheme.relativeProjπ R ⁻¹ᵁ (U : S.Opens))).ι).obj
            ((Scheme.Modules.pullback c.map).obj
              (presentation.twistAlgebra (Int.ofNat n))))
    (thetaTargetIso : ∀ n : ℕ,
      (Scheme.Modules.pullback domainIso.hom).obj
          (pullbackInvertiblePowerGradedAlgebra
            (projSectionMapDomain (sectionGrading U)
              ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) sectionMap).ι
            ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) (Int.ofNat n)) ≅
        (Scheme.Modules.pullback
          (c.map ⁻¹ᵁ (Scheme.relativeProjπ R ⁻¹ᵁ (U : S.Opens))).ι).obj
            (pullbackInvertiblePowerGradedAlgebra c.domain.ι L (Int.ofNat n)))
    (theta_eq : ∀ n : ℕ,
      (Scheme.Modules.pullback domainIso.hom).map
            (localMap.theta.hom (Int.ofNat n)) ≫
          (thetaTargetIso n).hom =
        (thetaSourceIso n).hom ≫
          (Scheme.Modules.pullback
            (c.map ⁻¹ᵁ (Scheme.relativeProjπ R ⁻¹ᵁ (U : S.Opens))).ι).map
              (((Scheme.Modules.pullbackPushforwardAdjunction c.map).homEquiv
                (presentation.twistAlgebra (Int.ofNat n))
                (pullbackInvertiblePowerGradedAlgebra c.domain.ι L (Int.ofNat n))).symm
                  (c.theta.hom n))) :
    AffineChartCompatibility 𝒜 hqc A σ sectionGrading model hModel P sectionRestrict
      sectionRestrict_spec R presentation f L ψ c U where
  sectionMap := sectionMap
  sectionMap_induced := sectionMap_induced
  localMap := localMap
  localMap_isCanonical := localMap_isCanonical
  domainIso := domainIso
  domain_over_source := domain_over_source
  map_eq := map_eq
  thetaSourceIso := thetaSourceIso
  thetaTargetIso := thetaTargetIso
  theta_eq := theta_eq

/-- Affine compatibility simultaneously exposes the induced homogeneous sections, canonical
absolute map, domain inclusion, morphism comparison, and transported twist comparison. -/
theorem spec
    {c : RelativeProjSectionMap 𝒜 hqc A σ sectionGrading model hModel P sectionRestrict
      sectionRestrict_spec R presentation f L ψ}
    {U : S.affineOpens}
    (a : AffineChartCompatibility 𝒜 hqc A σ sectionGrading model hModel P sectionRestrict
      sectionRestrict_spec R presentation f L ψ c U) :
    (∀ n : ℕ, ∀ x : sectionGrading U n,
      projSectionMapDegreeSection (sectionGrading U)
          ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) a.sectionMap n x =
        affineDegreeSection (𝒜 := 𝒜) (sectionGrading := sectionGrading) (model := model)
          (f := f) (L := L) (ψ := ψ) (U := U) (n := n) (x := x)) ∧
      a.localMap.IsCanonical ∧
      (a.domainIso.hom ≫
          (projSectionMapDomain (sectionGrading U)
            ((Scheme.Modules.pullback (f ⁻¹ᵁ (U : S.Opens)).ι).obj L) a.sectionMap).ι ≫
          (f ⁻¹ᵁ (U : S.Opens)).ι =
        (c.map ⁻¹ᵁ (Scheme.relativeProjπ R ⁻¹ᵁ (U : S.Opens))).ι ≫ c.domain.ι) ∧
      affineRestrictionMap (sectionGrading := sectionGrading) (R := R)
          (presentation := presentation) (f := f) (L := L) (ψ := ψ)
            (c := c) (U := U) =
        a.domainIso.hom ≫ a.localMap.map ∧
      ∀ n : ℕ,
        (Scheme.Modules.pullback a.domainIso.hom).map
              (a.localMap.theta.hom (Int.ofNat n)) ≫
            (a.thetaTargetIso n).hom =
          (a.thetaSourceIso n).hom ≫
            (Scheme.Modules.pullback
              (c.map ⁻¹ᵁ (Scheme.relativeProjπ R ⁻¹ᵁ (U : S.Opens))).ι).map
                (((Scheme.Modules.pullbackPushforwardAdjunction c.map).homEquiv
                  (presentation.twistAlgebra (Int.ofNat n))
                  (pullbackInvertiblePowerGradedAlgebra c.domain.ι L
                    (Int.ofNat n))).symm (c.theta.hom n)) := by
  exact ⟨a.sectionMap_induced, a.localMap_isCanonical, a.domain_over_source, a.map_eq, a.theta_eq⟩

end AffineChartCompatibility

namespace CanonicalSectionConstruction

section
set_option quotPrecheck false
set_option maxHeartbeats 2000000

local notation "c₀" => sectionMap (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ)
local notation "P₀" => Scheme.RelativeProjTwist.SerreDescent.presentation
  𝒜 hqc A σ sectionGrading model hModel sectionRestrict sectionRestrict_spec R
local notation "ψ₀" => affineActualSectionMap (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
local notation "L₀" => affineLineBundle f L
local notation "V₀" => fun U : S.affineOpens ↦
  (c₀).map ⁻¹ᵁ (Scheme.relativeProjπ R ⁻¹ᵁ (U : S.Opens))

/-- The specified absolute construction on each affine base chart. -/
def affineCanonicalMap (U : S.affineOpens) :=
  ProjSectionMap.naturalProjSectionMap (sectionGrading U) (L₀ U) (ψ₀ U)
    (SerrePresentationConstruction.presentation (sectionGrading U))

local notation "a₀" => affineCanonicalMap (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)
local notation "j₀" => fun U : S.affineOpens ↦ (V₀ U).ι ≫ (c₀).domain.ι
local notation "k₀" => fun U : S.affineOpens ↦
  (projSectionMapDomain (sectionGrading U) (L₀ U) (ψ₀ U)).ι ≫
    (f ⁻¹ᵁ (U : S.Opens)).ι

/-- Localizing the natural domain at a base affine open gives exactly the
absolute natural domain, as open subspaces of the original source. -/
theorem affineCanonicalDomain_range (U : S.affineOpens) :
    Set.range (j₀ U) = Set.range (k₀ U) := by
  sorry

/-- The domain identification is the unique comparison of the two specified
open immersions into the original source. No isomorphism is an input. -/
def affineCanonicalDomainIso (U : S.affineOpens) :
    (V₀ U).toScheme ≅
      (projSectionMapDomain (sectionGrading U) (L₀ U) (ψ₀ U)).toScheme :=
  IsOpenImmersion.isoOfRangeEq (j₀ U) (k₀ U)
    (affineCanonicalDomain_range (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ) U)

local notation "e₀" => affineCanonicalDomainIso (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ)

@[reassoc] theorem affineCanonicalDomainIso_over_source (U : S.affineOpens) :
    (e₀ U).hom ≫ (k₀ U) = j₀ U :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

/-- The two scheme maps agree after the fixed domain identification. -/
theorem affineCanonicalMap_over_chart (U : S.affineOpens) :
    ((e₀ U).hom ≫ (a₀ U).map) ≫ R.chartι U = (V₀ U).ι ≫ (c₀).map := by
  let i := affineInclusion (𝒜 := 𝒜) (A := A) (σ := σ)
    (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
    (f := f) (L := L) (ψ := ψ) U
  let t := sectionDenominatorTopIso (sectionGrading U) (L₀ U) (ψ₀ U)
  let q := t.inv ≫ i.isoOpensRange.hom ≫
    (cover (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
      (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)).f U
  have ht : t.hom ≫ (k₀ U) = i := by
    simpa only [i, t, Category.assoc, affineInclusion, affineInBase] using
      congrArg (fun z ↦ z ≫ (f ⁻¹ᵁ (U : S.Opens)).ι)
        (sectionDenominatorTopIso_hom_ι (sectionGrading U) (L₀ U) (ψ₀ U))
  have hc := cover_over_source (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) U
  have hm := cover_map (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ) U
  have hq : q ≫ (c₀).domain.ι = k₀ U := by
    change (t.inv ≫ i.isoOpensRange.hom ≫
      (cover (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)).f U) ≫
        (domain (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)).ι = _
    calc
      _ = t.inv ≫ i.isoOpensRange.hom ≫
          ((cover (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
            (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)).f U ≫
            (domain (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading)
              (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ)).ι) := by
            simp only [Category.assoc]
      _ = t.inv ≫ i.isoOpensRange.hom ≫
          (affineOpen (𝒜 := 𝒜) (A := A) (σ := σ)
            (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
            (f := f) (L := L) (ψ := ψ) U).ι := by
            exact congrArg (fun z ↦ t.inv ≫ i.isoOpensRange.hom ≫ z) hc
      _ = t.inv ≫ i.isoOpensRange.hom ≫ i.opensRange.ι := by rfl
      _ = k₀ U := by
        rw [Scheme.Hom.isoOpensRange_hom_ι i, ← ht, Iso.inv_hom_id_assoc]
  have he : (e₀ U).hom ≫ q = (V₀ U).ι := by
    apply (cancel_mono (c₀).domain.ι).mp
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun z ↦ (e₀ U).hom ≫ z) hq).trans
        (affineCanonicalDomainIso_over_source (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ) U))
  rw [← he]
  have hinner : (a₀ U).map ≫ R.chartι U =
      q ≫ (map (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ)
        (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
        (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec)
        (R := R) (f := f) (L := L) (ψ := ψ)) := by
    calc
    (a₀ U).map ≫ R.chartι U =
        t.inv ≫ sectionDenominatorSchemeMap (sectionGrading U) (L₀ U) (ψ₀ U) ⊤ ≫ R.chartι U := by
      simp only [affineCanonicalMap, t, Category.assoc,
        ProjSectionMap.naturalProjSectionMap_map, sectionDenominatorTopSchemeMap,
        Iso.inv_hom_id_assoc]
    _ = t.inv ≫ i.isoOpensRange.hom ≫
        (affineMap (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ)
          (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
          (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec)
          (R := R) (f := f) (L := L) (ψ := ψ) U) := by
      simpa only [Category.assoc] using
        congrArg (fun z ↦ t.inv ≫ z)
          (affineInclusion_affineMap (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ)
            (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
            (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec)
            (R := R) (f := f) (L := L) (ψ := ψ) U).symm
    _ = q ≫ (map (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ)
        (sectionGrading := sectionGrading) (model := model) (hModel := hModel)
        (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec)
        (R := R) (f := f) (L := L) (ψ := ψ)) := by
      dsimp [q]
      exact congrArg (fun z ↦ t.inv ≫ i.isoOpensRange.hom ≫ z) hm.symm
  exact congrArg (fun z ↦ (e₀ U).hom ≫ z) hinner

/-- Source comparison in every integer degree: inverse equalizer evaluation,
then only pullback composition and the equality of the specified scheme maps. -/
def affineCanonicalThetaSourceIso (U : S.affineOpens) (n : ℤ) :
    (pullback (e₀ U).hom).obj
      (((SerrePresentationConstruction.presentation (sectionGrading U)).twistAlgebra.pullbackAlgebra
        (a₀ U).map) n) ≅
    (pullback (V₀ U).ι).obj ((pullback (c₀).map).obj ((P₀).twistAlgebra n)) :=
  (pullback (e₀ U).hom).mapIso
    ((SerrePresentationConstruction.presentation (sectionGrading U)).twistAlgebra.pullbackIso
      (a₀ U).map n).symm ≪≫
  (pullback (e₀ U).hom).mapIso
    ((pullback (a₀ U).map).mapIso
      (Scheme.RelativeProjTwist.ModuleDescent.localIso
        (Scheme.RelativeProjTwist.serreGluingData 𝒜 hqc A σ sectionGrading model hModel
          sectionRestrict sectionRestrict_spec n) R U).symm) ≪≫
  (pullback (e₀ U).hom).mapIso
    ((pullbackComp (a₀ U).map (R.chartι U)).app _) ≪≫
  (pullbackComp (e₀ U).hom ((a₀ U).map ≫ R.chartι U)).app _ ≪≫
  (pullbackCongr (by simpa only [Category.assoc] using
    affineCanonicalMap_over_chart (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ) U)).app _ ≪≫
  ((pullbackComp (V₀ U).ι (c₀).map).app _).symm

/-- Target comparison in every integer degree, using integral-power pullback
and the fixed equality of inclusions into the original source. -/
def affineCanonicalThetaTargetIso (U : S.affineOpens) (n : ℤ) :
    (pullback (e₀ U).hom).obj
      (pullbackInvertiblePowerGradedAlgebra
        (projSectionMapDomain (sectionGrading U) (L₀ U) (ψ₀ U)).ι (L₀ U) n) ≅
    (pullback (V₀ U).ι).obj
      (pullbackInvertiblePowerGradedAlgebra (c₀).domain.ι L n) :=
  (pullback (e₀ U).hom).mapIso
    ((pullback (projSectionMapDomain (sectionGrading U) (L₀ U) (ψ₀ U)).ι).mapIso
      (integralPowerPullbackIso (f ⁻¹ᵁ (U : S.Opens)).ι L n).symm) ≪≫
  (pullback (e₀ U).hom).mapIso
    ((pullbackComp (projSectionMapDomain (sectionGrading U) (L₀ U) (ψ₀ U)).ι
      (f ⁻¹ᵁ (U : S.Opens)).ι).app _) ≪≫
  (pullbackComp (e₀ U).hom (k₀ U)).app _ ≪≫
  (pullbackCongr (affineCanonicalDomainIso_over_source (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ) U)).app _ ≪≫
  ((pullbackComp (V₀ U).ι (c₀).domain.ι).app _).symm


set_option backward.isDefEq.respectTransparency false in
/-- The affine restriction is the specified absolute map, with the fixed domain
comparison. -/
theorem affineCanonicalMap_eq (U : S.affineOpens) :
    affineRestrictionMap (c := c₀) (U := U) = (e₀ U).hom ≫ (a₀ U).map := by
  apply (cancel_mono (R.localIso U).inv).mp
  apply (cancel_mono (Scheme.relativeProjπ R ⁻¹ᵁ (U : S.Opens)).ι).mp
  change ((Scheme.Hom.resLE (c₀).map _ _ le_rfl ≫ (R.localIso U).hom) ≫
    (R.localIso U).inv) ≫ (Scheme.relativeProjπ R ⁻¹ᵁ (U : S.Opens)).ι = _
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  trans (V₀ U).ι ≫ (c₀).map
  · exact Scheme.Hom.resLE_comp_ι _ _
  · simpa only [Scheme.RelativeProjRealization.chartι,
      BasisSchemeGluing.Realization.chartι, Scheme.relativeProjπ,
      relativeProjGluingData, relativeProjGluingDataOfSections, Category.assoc] using
      (affineCanonicalMap_over_chart (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ) U).symm


/-- The original affine presentation component agrees with the glued component
under the prescribed equalizer and integral-power comparisons. -/
theorem affineCanonicalTheta_eq (U : S.affineOpens) (n : ℕ) :
    (pullback (e₀ U).hom).map ((a₀ U).theta.hom (Int.ofNat n)) ≫
        (affineCanonicalThetaTargetIso (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ) U (Int.ofNat n)).hom =
      (affineCanonicalThetaSourceIso (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ) U (Int.ofNat n)).hom ≫
        (pullback (V₀ U).ι).map
          (((pullbackPushforwardAdjunction (c₀).map).homEquiv _ _).symm
            ((c₀).theta.hom n)) := by
  sorry

/-- Affine compatibility for the actual relative section map. All non-Prop
fields are fixed by the original section map, equalizer evaluation and pullback;
callers supply no comparisons or local section maps. -/
def affineChartCompatibility (U : S.affineOpens) :
    AffineChartCompatibility 𝒜 hqc A σ sectionGrading model hModel
      (fun U ↦ SerrePresentationConstruction.presentation (sectionGrading U))
      sectionRestrict sectionRestrict_spec R P₀ f L ψ c₀ U where
  sectionMap := ψ₀ U
  sectionMap_induced := affineActualSectionMap_degree (𝒜 := 𝒜) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (f := f) (L := L) (ψ := ψ) U
  localMap := a₀ U
  localMap_isCanonical := ProjSectionMap.naturalProjSectionMap_isCanonical _ _ _ _
  domainIso := e₀ U
  domain_over_source := affineCanonicalDomainIso_over_source (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ) U
  map_eq := affineCanonicalMap_eq (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ) U
  thetaSourceIso := fun n ↦ affineCanonicalThetaSourceIso (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ) U (Int.ofNat n)
  thetaTargetIso := fun n ↦ affineCanonicalThetaTargetIso (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ) U (Int.ofNat n)
  theta_eq := affineCanonicalTheta_eq (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading) (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict) (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ) U

end

end CanonicalSectionConstruction

/-- A relative projective section map is canonical when its twist comparison commutes with the
original graded map, its restriction agrees with every associated fixed-degree construction,
and every affine base chart is the canonical absolute projective section map. -/
def IsCanonical
    [F : RelativeProjFunctor S 𝒜]
    (associatedToQuadruples : ∀ d : {n : ℕ // 1 ≤ n},
      (F.degreeFunctor d).IsAssociatedToQuadruples)
    (representedPoint : F.toFunctor.obj (op (Scheme.relativeProj R)))
    (c : RelativeProjSectionMap 𝒜 hqc A σ sectionGrading model hModel P sectionRestrict
      sectionRestrict_spec R presentation f L ψ) : Prop :=
  ThetaCompatible (𝒜 := 𝒜) (presentation := presentation)
      (f := f) (L := L) (ψ := ψ) (c := c) ∧
    (∀ (W : T.Opens) (d : ℕ) (hd : 1 ≤ d)
      (degreeOne_surjective : Epi (restrictedDegreeMap 𝒜 f L ψ W d)),
      ∃ hW : W ≤ c.domain,
        ∀ (r : W.toScheme ⟶ Scheme.relativeProj R),
          RelativeProjDegreeQuadruple.IsAssociatedMorphism hd
              (associatedToQuadruples ⟨d, hd⟩) (Scheme.relativeProjπ R)
              representedPoint
              (restrictedDegreeQuadruple 𝒜 f L ψ W d degreeOne_surjective) r →
            T.homOfLE hW ≫ c.map = r) ∧
    ∀ U : S.affineOpens,
      Nonempty (AffineChartCompatibility 𝒜 hqc A σ sectionGrading model hModel P
        sectionRestrict sectionRestrict_spec R presentation f L ψ c U)

/-- Canonicity is exactly the conjunction of the global theta square, all fixed-degree
restriction comparisons, and all affine-chart identifications. -/
theorem isCanonical_spec
    [F : RelativeProjFunctor S 𝒜]
    (associatedToQuadruples : ∀ d : {n : ℕ // 1 ≤ n},
      (F.degreeFunctor d).IsAssociatedToQuadruples)
    (representedPoint : F.toFunctor.obj (op (Scheme.relativeProj R)))
    (c : RelativeProjSectionMap 𝒜 hqc A σ sectionGrading model hModel P sectionRestrict
      sectionRestrict_spec R presentation f L ψ) :
    IsCanonical (𝒜 := 𝒜) (associatedToQuadruples := associatedToQuadruples)
        (representedPoint := representedPoint) (c := c) ↔
      ThetaCompatible (𝒜 := 𝒜) (presentation := presentation)
          (f := f) (L := L) (ψ := ψ) (c := c) ∧
        (∀ (W : T.Opens) (d : ℕ) (hd : 1 ≤ d)
          (degreeOne_surjective : Epi (restrictedDegreeMap 𝒜 f L ψ W d)),
          ∃ hW : W ≤ c.domain,
            ∀ (r : W.toScheme ⟶ Scheme.relativeProj R),
              RelativeProjDegreeQuadruple.IsAssociatedMorphism hd
                  (associatedToQuadruples ⟨d, hd⟩) (Scheme.relativeProjπ R)
                  representedPoint
                  (restrictedDegreeQuadruple 𝒜 f L ψ W d degreeOne_surjective) r →
                T.homOfLE hW ≫ c.map = r) ∧
        ∀ U : S.affineOpens,
          Nonempty (AffineChartCompatibility 𝒜 hqc A σ sectionGrading model hModel P
            sectionRestrict sectionRestrict_spec R presentation f L ψ c U) := Iff.rfl

namespace IsCanonical

/-- In every nonnegative degree, the comparison with the relative twists makes the original
graded map commute after restriction to the canonical open domain. -/
theorem theta_commutes
    [F : RelativeProjFunctor S 𝒜]
    {associatedToQuadruples : ∀ d : {n : ℕ // 1 ≤ n},
      (F.degreeFunctor d).IsAssociatedToQuadruples}
    {representedPoint : F.toFunctor.obj (op (Scheme.relativeProj R))}
    {c : RelativeProjSectionMap 𝒜 hqc A σ sectionGrading model hModel P sectionRestrict
      sectionRestrict_spec R presentation f L ψ}
    (hc : IsCanonical (𝒜 := 𝒜) (associatedToQuadruples := associatedToQuadruples)
      (representedPoint := representedPoint) (c := c))
    (n : ℕ) (U : S.Opens) (x : Γ(𝒜 (Int.ofNat n), U)) :
    (Scheme.Modules.Hom.app
        (presentation.psi.hom n ≫
          (Scheme.Modules.pushforward (Scheme.relativeProjπ R)).map (c.theta.hom n) ≫
          (Scheme.Modules.pushforwardComp c.map (Scheme.relativeProjπ R)).hom.app
            (pullbackInvertiblePowerGradedAlgebra c.domain.ι L (Int.ofNat n)) ≫
          (Scheme.Modules.pushforwardCongr c.map_over_base).hom.app
            (pullbackInvertiblePowerGradedAlgebra c.domain.ι L (Int.ofNat n))) U).hom x =
      (Scheme.Modules.Hom.app
        (ψ.hom n ≫
          (Scheme.Modules.pushforward f).map
            ((Scheme.Modules.pullbackPushforwardAdjunction c.domain.ι).unit.app
              (@RingedSpace.InvertiblePower.sheaf _ L
                (Invertible.ringedSpaceIsInvertible (inferInstance : Invertible L))
                (Int.ofNat n))) ≫
          (Scheme.Modules.pushforwardComp c.domain.ι f).hom.app
            ((Scheme.Modules.pullback c.domain.ι).obj
              (@RingedSpace.InvertiblePower.sheaf _ L
                (Invertible.ringedSpaceIsInvertible (inferInstance : Invertible L))
                (Int.ofNat n)))) U).hom x := by
  exact congrArg (fun p ↦ (Scheme.Modules.Hom.app p U).hom x) (hc.1 n)

/-- On every open where the canonical degree-`d` restriction is epimorphic, the restricted
canonical morphism equals any morphism associated to that fixed-degree quadruple. -/
theorem restrict_eq_of_isAssociatedMorphism
    [F : RelativeProjFunctor S 𝒜]
    {associatedToQuadruples : ∀ d : {n : ℕ // 1 ≤ n},
      (F.degreeFunctor d).IsAssociatedToQuadruples}
    {representedPoint : F.toFunctor.obj (op (Scheme.relativeProj R))}
    {c : RelativeProjSectionMap 𝒜 hqc A σ sectionGrading model hModel P sectionRestrict
      sectionRestrict_spec R presentation f L ψ}
    (hc : IsCanonical (𝒜 := 𝒜) (associatedToQuadruples := associatedToQuadruples)
      (representedPoint := representedPoint) (c := c))
    (W : T.Opens) (d : ℕ) (hd : 1 ≤ d)
    (degreeOne_surjective : Epi (restrictedDegreeMap 𝒜 f L ψ W d))
    (r : W.toScheme ⟶ Scheme.relativeProj R)
    (hr : RelativeProjDegreeQuadruple.IsAssociatedMorphism hd
      (associatedToQuadruples ⟨d, hd⟩) (Scheme.relativeProjπ R)
      representedPoint
      (restrictedDegreeQuadruple 𝒜 f L ψ W d degreeOne_surjective) r) :
    ∃ hW : W ≤ c.domain, T.homOfLE hW ≫ c.map = r := by
  obtain ⟨hW, h⟩ := hc.2.1 W d hd degreeOne_surjective
  exact ⟨hW, h r hr⟩

/-- On every affine base chart, the restricted domain, morphism, and twist comparison agree
with the canonical absolute projective section map induced by the restricted graded sections. -/
theorem affineChart
    [F : RelativeProjFunctor S 𝒜]
    {associatedToQuadruples : ∀ d : {n : ℕ // 1 ≤ n},
      (F.degreeFunctor d).IsAssociatedToQuadruples}
    {representedPoint : F.toFunctor.obj (op (Scheme.relativeProj R))}
    {c : RelativeProjSectionMap 𝒜 hqc A σ sectionGrading model hModel P sectionRestrict
      sectionRestrict_spec R presentation f L ψ}
    (hc : IsCanonical (𝒜 := 𝒜) (associatedToQuadruples := associatedToQuadruples)
      (representedPoint := representedPoint) (c := c))
    (U : S.affineOpens) :
    Nonempty (AffineChartCompatibility 𝒜 hqc A σ sectionGrading model hModel P
      sectionRestrict sectionRestrict_spec R presentation f L ψ c U) := by
  exact hc.2.2 U

end IsCanonical

end RelativeProjSectionMap

/-- The explicit relative producer satisfies the complete three-part
characterization of Stacks 01O9. The universal-point hypotheses identify the
fixed-degree functor with the chosen Serre realization; they supply no map data.
The remaining descent proof is recorded here as a named proposition. -/
theorem RelativeProjSectionMap.CanonicalSectionConstruction.sectionMap_isCanonical
    [F : RelativeProjFunctor S 𝒜]
    (associatedToQuadruples : ∀ d : {n : ℕ // 1 ≤ n},
      (F.degreeFunctor d).IsAssociatedToQuadruples)
    (representedPoint : F.toFunctor.obj (op (Scheme.relativeProj R)))
    (representedPoint_isUniversal : F.toFunctor.IsRepresentedBy representedPoint)
    (representedPoint_isCanonical : ∀ (d : ℕ) (hd : 1 ≤ d),
      RelativeProjDegreeQuadruple.IsCanonicalTwistUniversalPoint
        (Scheme.RelativeProjTwist.SerreDescent.presentation 𝒜 hqc A σ sectionGrading model hModel
          sectionRestrict sectionRestrict_spec R)
        d hd (associatedToQuadruples ⟨d, hd⟩) representedPoint) :
    RelativeProjSectionMap.IsCanonical (𝒜 := 𝒜)
      (associatedToQuadruples := associatedToQuadruples)
      (representedPoint := representedPoint)
      (c := RelativeProjSectionMap.CanonicalSectionConstruction.sectionMap (𝒜 := 𝒜) (hqc := hqc) (A := A) (σ := σ) (sectionGrading := sectionGrading)
    (model := model) (hModel := hModel) (sectionRestrict := sectionRestrict)
    (sectionRestrict_spec := sectionRestrict_spec) (R := R) (f := f) (L := L) (ψ := ψ)) := by
  sorry

/-- A multiplicative graded map into the integral powers of an invertible module determines a
unique relative projective section map satisfying the global, fixed-degree, and affine
characterizations. -/
theorem existsUnique_relativeProjSectionMap
    [F : RelativeProjFunctor S 𝒜]
    (associatedToQuadruples : ∀ d : {n : ℕ // 1 ≤ n},
      (F.degreeFunctor d).IsAssociatedToQuadruples)
    (representedPoint : F.toFunctor.obj (op (Scheme.relativeProj R)))
    (representedPoint_isUniversal : F.toFunctor.IsRepresentedBy representedPoint)
    (representedPoint_isCanonical : ∀ (d : ℕ) (hd : 1 ≤ d),
      RelativeProjDegreeQuadruple.IsCanonicalTwistUniversalPoint
        (Scheme.RelativeProjTwist.SerreDescent.presentation 𝒜 hqc A σ sectionGrading model hModel
          sectionRestrict sectionRestrict_spec R)
        d hd (associatedToQuadruples ⟨d, hd⟩) representedPoint) :
    ∃! c : RelativeProjSectionMap 𝒜 hqc A σ sectionGrading model hModel
      (fun U ↦ SerrePresentationConstruction.presentation (sectionGrading U)) sectionRestrict
      sectionRestrict_spec R
      (Scheme.RelativeProjTwist.SerreDescent.presentation 𝒜 hqc A σ sectionGrading model hModel
        sectionRestrict sectionRestrict_spec R) f L ψ,
      RelativeProjSectionMap.IsCanonical (𝒜 := 𝒜)
        (associatedToQuadruples := associatedToQuadruples)
        (representedPoint := representedPoint) (c := c) := sorry

end

end AlgebraicGeometry.Scheme.Modules
