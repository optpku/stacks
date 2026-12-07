module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.Hom
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Extension
public import ReasLib.AlgebraicGeometry.RingedSpace.Modules.InfinitesimalExtension

/-!
# Compatible maps of mixed-scalar module extensions

Along a first-order thickening, a morphism of mixed-scalar extensions over prescribed
endpoint maps is an `𝒪_{X'}`-linear middle map making the kernel and cokernel squares commute.
The `𝒪_X`-linear Hom-action on that fiber is by adding `π ≫ i_* α ≫ ι`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Preadditive
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace (Modules)
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.RingedSpace.Hom.ModulePushforward.ClosedImmersion
open scoped AlgebraicGeometry

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace AlgebraicGeometry.RingedSpace.Hom

namespace ModuleExtension

variable {X X' : RingedSpace.{u}} {i : X ⟶ X'} [IsFirstOrderThickening i]

/-- The infinitesimal comparison of a mixed-scalar extension, as an `𝒪_X`-module map
`ℐ ⊗ ℱ ⟶ 𝒦`. -/
noncomputable def infinitesimalMap_restrict (E : ModuleExtension i) :
    idealModule i ⊗ E.cokernel ⟶ E.kernel :=
  Modules.infinitesimalMap_restrict i
    (Modules.infinitesimalMap i E.ι E.π E.zero E.shortExact)

/-- The kernel inclusion of a mixed-scalar extension is a monomorphism. -/
instance instMono_ι (E : ModuleExtension i) : Mono E.ι :=
  E.shortExact.mono_f

/-- The cokernel projection of a mixed-scalar extension is an epimorphism. -/
instance instEpi_π (E : ModuleExtension i) : Epi E.π :=
  E.shortExact.epi_g

/-- An `𝒪_{X'}`-linear map of middle terms of mixed-scalar extensions along a first-order
thickening, compatible with given endpoint maps `ψ : 𝒦 ⟶ ℒ` and `φ : ℱ ⟶ 𝒢`. -/
@[ext]
structure CompatibleMap (E E' : ModuleExtension i)
    (ψ : E.kernel ⟶ E'.kernel) (φ : E.cokernel ⟶ E'.cokernel) where
  /-- The underlying morphism of middle `𝒪_{X'}`-modules. -/
  hom : E.middle ⟶ E'.middle
  /-- Compatibility with the inclusions of `i_* 𝒦` and `i_* ℒ`. -/
  comm_ι : E.ι ≫ hom = (pushforward i).map ψ ≫ E'.ι
  /-- Compatibility with the projections onto `i_* ℱ` and `i_* 𝒢`. -/
  comm_π : hom ≫ E'.π = E.π ≫ (pushforward i).map φ

namespace CompatibleMap

variable {E E' : ModuleExtension i}
variable {ψ : E.kernel ⟶ E'.kernel} {φ : E.cokernel ⟶ E'.cokernel}

/-- Assemble a compatible middle map from an `𝒪_{X'}`-linear morphism and the two commuting
squares with `ψ` and `φ`. -/
def of (hom : E.middle ⟶ E'.middle)
    (comm_ι : E.ι ≫ hom = (pushforward i).map ψ ≫ E'.ι)
    (comm_π : hom ≫ E'.π = E.π ≫ (pushforward i).map φ) :
    CompatibleMap E E' ψ φ where
  hom := hom
  comm_ι := comm_ι
  comm_π := comm_π

/-- A compatible middle map makes both endpoint squares commute. -/
theorem spec (φ' : CompatibleMap E E' ψ φ) :
    E.ι ≫ φ'.hom = (pushforward i).map ψ ≫ E'.ι ∧
    φ'.hom ≫ E'.π = E.π ≫ (pushforward i).map φ :=
  ⟨φ'.comm_ι, φ'.comm_π⟩

/-- A middle map underlies a compatible map with endpoints `ψ` and `φ` if and only if both
endpoint squares commute. -/
theorem spec_iff (hom : E.middle ⟶ E'.middle) :
    (∃ φ' : CompatibleMap E E' ψ φ, φ'.hom = hom) ↔
      E.ι ≫ hom = (pushforward i).map ψ ≫ E'.ι ∧
        hom ≫ E'.π = E.π ≫ (pushforward i).map φ := by
  constructor
  · rintro ⟨φ', rfl⟩
    exact φ'.spec
  · rintro ⟨hι, hπ⟩
    exact ⟨CompatibleMap.of hom hι hπ, rfl⟩

/-- The morphism of underlying short complexes of `𝒪_{X'}`-modules attached to a compatible
middle map. -/
def toShortComplexHom (φ' : CompatibleMap E E' ψ φ) :
    E.toShortComplex ⟶ E'.toShortComplex where
  τ₁ := (pushforward i).map ψ
  τ₂ := φ'.hom
  τ₃ := (pushforward i).map φ
  comm₁₂ := φ'.comm_ι.symm
  comm₂₃ := φ'.comm_π

/-- Adding `π ≫ i_* α ≫ ι` to a compatible middle map preserves its kernel square. -/
theorem perturb_comm_ι (α : E.cokernel ⟶ E'.kernel) (φ' : CompatibleMap E E' ψ φ) :
    E.ι ≫ (φ'.hom + E.π ≫ (pushforward i).map α ≫ E'.ι) =
      (pushforward i).map ψ ≫ E'.ι := by
  rw [comp_add, φ'.comm_ι]
  rw [← Category.assoc, E.zero, zero_comp, add_zero]

/-- Adding `π ≫ i_* α ≫ ι` to a compatible middle map preserves its cokernel square. -/
theorem perturb_comm_π (α : E.cokernel ⟶ E'.kernel) (φ' : CompatibleMap E E' ψ φ) :
    (φ'.hom + E.π ≫ (pushforward i).map α ≫ E'.ι) ≫ E'.π =
      E.π ≫ (pushforward i).map φ := by
  rw [add_comp, φ'.comm_π]
  simp only [Category.assoc]
  rw [← Category.assoc, E'.zero, comp_zero, add_zero]

/-- The action of `α : ℱ ⟶ ℒ` on a compatible middle map, by adding `π ≫ i_* α ≫ ι`. -/
def perturb (α : E.cokernel ⟶ E'.kernel) (φ' : CompatibleMap E E' ψ φ) :
    CompatibleMap E E' ψ φ where
  hom := φ'.hom + E.π ≫ (pushforward i).map α ≫ E'.ι
  comm_ι := perturb_comm_ι α φ'
  comm_π := perturb_comm_π α φ'

/-- The underlying morphism of a perturbed compatible map is the original morphism plus
`π ≫ i_* α ≫ ι`. -/
theorem perturb_hom (α : E.cokernel ⟶ E'.kernel) (φ' : CompatibleMap E E' ψ φ) :
    (perturb α φ').hom = φ'.hom + E.π ≫ (pushforward i).map α ≫ E'.ι := rfl

/-- Perturbing a compatible middle map by the zero morphism leaves it unchanged. -/
theorem perturb_zero (φ' : CompatibleMap E E' ψ φ) :
    perturb 0 φ' = φ' := by
  apply CompatibleMap.ext
  change φ'.hom + E.π ≫ (pushforward i).map 0 ≫ E'.ι = φ'.hom
  simp

/-- Perturbation by a sum is the composite of the two perturbations. -/
theorem perturb_add (α β : E.cokernel ⟶ E'.kernel) (φ' : CompatibleMap E E' ψ φ) :
    perturb (α + β) φ' = perturb α (perturb β φ') := by
  letI : (pushforward i).Additive := ⟨by intros; rfl⟩
  apply CompatibleMap.ext
  change φ'.hom + E.π ≫ (pushforward i).map (α + β) ≫ E'.ι =
    (φ'.hom + E.π ≫ (pushforward i).map β ≫ E'.ι) +
      E.π ≫ (pushforward i).map α ≫ E'.ι
  simp only [Functor.map_add, add_comp, comp_add]
  abel

/-- The difference of two compatible middle maps is killed by the cokernel projection. -/
theorem hom_sub_comp_π (φ' φ'' : CompatibleMap E E' ψ φ) :
    (φ''.hom - φ'.hom) ≫ E'.π = 0 := by
  rw [sub_comp, φ''.comm_π, φ'.comm_π, sub_self]

/-- After lifting the difference through the kernel inclusion of the target extension, the source
kernel inclusion composes to zero. -/
private theorem ι_comp_hom_sub_lift (φ' φ'' : CompatibleMap E E' ψ φ) [Mono E'.ι] :
    E.ι ≫ E'.shortExact.exact.lift (φ''.hom - φ'.hom) (hom_sub_comp_π φ' φ'') = 0 := by
  apply (cancel_mono E'.ι).1
  rw [Category.assoc, E'.shortExact.exact.lift_f]
  rw [comp_sub, φ''.comm_ι, φ'.comm_ι, sub_self, zero_comp]

/-- The unique `𝒪_X`-linear map `ℱ ⟶ ℒ` measuring the difference of two compatible middle
maps, obtained by factoring through the short exact sequences and applying the Hom equivalence. -/
noncomputable def difference (φ' φ'' : CompatibleMap E E' ψ φ) :
    E.cokernel ⟶ E'.kernel :=
  (fullyFaithful i (IsThickening.isHomeomorph_base i).isClosedEmbedding).homEquiv.symm
    (E.shortExact.exact.desc
      (E'.shortExact.exact.lift (φ''.hom - φ'.hom) (hom_sub_comp_π φ' φ''))
      (by exact ι_comp_hom_sub_lift φ' φ''))

/-- Pushing forward the difference and composing with the quotient and inclusion recovers
the difference of the middle maps. -/
private theorem difference_fac (φ' φ'' : CompatibleMap E E' ψ φ) :
    E.π ≫ (pushforward i).map (difference φ' φ'') ≫ E'.ι = φ''.hom - φ'.hom := by
  change E.π ≫ (pushforward i).map
    ((fullyFaithful i (IsThickening.isHomeomorph_base i).isClosedEmbedding).preimage _) ≫
      E'.ι = _
  rw [(fullyFaithful i (IsThickening.isHomeomorph_base i).isClosedEmbedding).map_preimage,
    ← Category.assoc]
  erw [E.shortExact.exact.g_desc, E'.shortExact.exact.lift_f]

/-- The difference between a compatible map and its perturbation is the perturbing morphism. -/
theorem difference_perturb (α : E.cokernel ⟶ E'.kernel) (φ' : CompatibleMap E E' ψ φ) :
    difference φ' (perturb α φ') = α := by
  apply (fullyFaithful i (IsThickening.isHomeomorph_base i).isClosedEmbedding).map_injective
  apply (cancel_epi E.π).mp
  apply (cancel_mono E'.ι).mp
  rw [Category.assoc, difference_fac, perturb_hom]
  abel

/-- Perturbing a compatible map by its difference with another recovers that other map. -/
theorem perturb_difference (φ' φ'' : CompatibleMap E E' ψ φ) :
    perturb (difference φ' φ'') φ' = φ'' := by
  apply CompatibleMap.ext
  rw [perturb_hom, difference_fac]
  abel

/-- Relative to one compatible middle map, perturbation by `Hom_{𝒪_X}(ℱ, ℒ)` parametrizes
all compatible middle maps. -/
noncomputable def perturbEquiv (φ' : CompatibleMap E E' ψ φ) :
    (E.cokernel ⟶ E'.kernel) ≃ CompatibleMap E E' ψ φ where
  toFun α := perturb α φ'
  invFun φ'' := difference φ' φ''
  left_inv α := difference_perturb α φ'
  right_inv φ'' := perturb_difference φ' φ''

end CompatibleMap

open CompatibleMap

/-- A compatible middle map makes the infinitesimal comparison square commute. -/
theorem infinitesimalMap_commSq
    (E E' : ModuleExtension i)
    (ψ : E.kernel ⟶ E'.kernel) (φ : E.cokernel ⟶ E'.cokernel)
    (φ' : CompatibleMap E E' ψ φ) :
    CommSq E.infinitesimalMap_restrict (tensorHom (𝟙 (idealModule i)) φ) ψ
      E'.infinitesimalMap_restrict := by
  have hc := Modules.infinitesimalMap_naturality i
    E.ι E.π E.zero E.shortExact E'.ι E'.π E'.zero E'.shortExact
    ((pushforward i).map ψ) φ'.hom ((pushforward i).map φ) φ'.comm_ι φ'.comm_π
  have hε := (pullbackPushforwardAdjunction i).counit.naturality ψ
  simp only [Functor.comp_map, Functor.id_map] at hε
  have hφ :
      (asIso ((pullbackPushforwardAdjunction i).counit.app E.cokernel)).inv ≫
          (pullback i).map ((pushforward i).map φ) =
        φ ≫ (asIso ((pullbackPushforwardAdjunction i).counit.app E'.cokernel)).inv := by
    apply (cancel_mono ((pullbackPushforwardAdjunction i).counit.app E'.cokernel)).mp
    simp only [Category.assoc]
    have hnat := (pullbackPushforwardAdjunction i).counit.naturality φ
    simp only [Functor.comp_map, Functor.id_map] at hnat
    rw [hnat]
    simp
  constructor
  dsimp only [infinitesimalMap_restrict, Modules.infinitesimalMap_restrict]
  simp only [Category.assoc]
  rw [← hε, ← Functor.map_comp_assoc, hc, Functor.map_comp_assoc]
  have hμ :
      tensorHom (𝟙 (idealModule i)) ((pullback i).map ((pushforward i).map φ)) ≫
          Functor.LaxMonoidal.μ (pullback i) (kernelIdealSheaf i)
            ((pushforward i).obj E'.cokernel) =
        Functor.LaxMonoidal.μ (pullback i) (kernelIdealSheaf i)
            ((pushforward i).obj E.cokernel) ≫
          (pullback i).map
            (tensorHom (𝟙 (kernelIdealSheaf i)) ((pushforward i).map φ)) := by
    have h := Functor.LaxMonoidal.μ_natural (pullback i)
      (𝟙 (kernelIdealSheaf i)) ((pushforward i).map φ)
    have hid : (pullback i).map (𝟙 (kernelIdealSheaf i)) = 𝟙 (idealModule i) :=
      (pullback i).map_id _
    rw [hid] at h
    exact h
  have ht : (tensorLeft (kernelIdealSheaf i)).map ((pushforward i).map φ) =
      tensorHom (𝟙 (kernelIdealSheaf i)) ((pushforward i).map φ) :=
    (id_tensorHom (kernelIdealSheaf i) ((pushforward i).map φ)).symm
  rw [Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_hom, ht,
    ← reassoc_of% hμ]
  have htensor :
      tensorHom (𝟙 (idealModule i))
          (asIso ((pullbackPushforwardAdjunction i).counit.app E.cokernel)).inv ≫
        tensorHom (𝟙 (idealModule i)) ((pullback i).map ((pushforward i).map φ)) =
      tensorHom (𝟙 (idealModule i)) φ ≫
        tensorHom (𝟙 (idealModule i))
          (asIso ((pullbackPushforwardAdjunction i).counit.app E'.cokernel)).inv := by
    erw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    rw [hφ]
  rw [← Category.assoc, htensor, Category.assoc]

/-- For fixed endpoint maps, compatible middle maps form a principal homogeneous space under
`Hom_{𝒪_X}(ℱ, ℒ)` whenever the fiber is nonempty. -/
theorem compatibleMap_principalHomogeneous
    (E E' : ModuleExtension i)
    (ψ : E.kernel ⟶ E'.kernel) (φ : E.cokernel ⟶ E'.cokernel)
    (φ' φ'' : CompatibleMap E E' ψ φ) :
    ∃! α : E.cokernel ⟶ E'.kernel, perturb α φ' = φ'' := by
  refine ⟨difference φ' φ'', perturb_difference φ' φ'', ?_⟩
  intro α hα
  rw [← hα, difference_perturb]

end ModuleExtension
end AlgebraicGeometry.RingedSpace.Hom
