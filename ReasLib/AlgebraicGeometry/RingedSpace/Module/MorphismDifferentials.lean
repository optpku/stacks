module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Differentials
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
import all ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Derivation.InverseImage
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative differentials for morphisms of ringed spaces

This file specializes relative derivations and differentials to a morphism `f : X ⟶ S` of
ringed spaces.  It provides named API for the represented derivation functor and reserves
`Ω[f]` and `d[f]` as concise notation for its canonical owner objects.
-/

@[expose] public section

open CategoryTheory TopCat TopologicalSpace
open AlgebraicGeometry
open TopCat.Sheaf
open scoped AlgebraicGeometry RelativeDerivation

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom

variable {X S : RingedSpace.{u}}

/-- The type of `S`-derivations from `𝒪_X` to an `𝒪_X`-module `F`. -/
@[stacks 08RT "relative derivations"]
abbrev derivations (f : X ⟶ S) (F : X.Modules) : Type _ :=
  SheafOfModules.RelativeDerivation
    (J := Opens.grothendieckTopology X)
    (inverseImageStructureSheafHomComm f) F

/-- The sheaf of relative differentials `Ω_{X/S}` of a morphism of ringed spaces. -/
@[stacks 08RT "relative differentials"]
abbrev differentials (f : X ⟶ S) : X.Modules :=
  TopCat.Sheaf.relativeDifferentials
    (inverseImageStructureSheafHomComm f)

/-- The universal `S`-derivation `d_{X/S} : 𝒪_X ⟶ Ω_{X/S}`. -/
@[stacks 08RT "universal derivation"]
abbrev universalDerivation (f : X ⟶ S) :
    derivations f (differentials f) :=
  TopCat.Sheaf.relativeDifferential
    (inverseImageStructureSheafHomComm f)

/-- The morphism `Ω_{X/S} ⟶ F` represented by an `S`-derivation into `F`. -/
@[stacks 08RT "derivation descent"]
abbrev differentialDesc (f : X ⟶ S) {F : X.Modules}
    (D : derivations f F) : differentials f ⟶ F :=
  TopCat.Sheaf.relativeDifferentialDesc
    (inverseImageStructureSheafHomComm f) D

/-- The Type-valued functor of `S`-derivations with varying target module sheaf. -/
@[stacks 08RT "derivation functor"]
noncomputable abbrev derivationsFunctor (f : X ⟶ S) :
    X.Modules ⥤ Type _ :=
  SheafOfModules.RelativeDerivation.functor
    (J := Opens.grothendieckTopology X) (inverseImageStructureSheafHomComm f)

/-- Morphisms out of `Ω[f]` are equivalent to `S`-derivations with the same target. -/
@[stacks 08RT "morphism--derivation equivalence"]
noncomputable abbrev homEquiv (f : X ⟶ S) (F : X.Modules) :
    (differentials f ⟶ F) ≃ derivations f F :=
  TopCat.Sheaf.RelativeDifferentials.homEquiv
    (inverseImageStructureSheafHomComm f) F

/-- The sheaf `Ω[f]` corepresents the functor of `S`-derivations. -/
@[stacks 08RT "corepresented derivation functor"]
noncomputable abbrev corepresentableBy (f : X ⟶ S) :
    (derivationsFunctor f).CorepresentableBy (differentials f) :=
  TopCat.Sheaf.RelativeDifferentials.corepresentableBy
    (inverseImageStructureSheafHomComm f)

/-- The natural representing isomorphism for the `S`-derivation functor. -/
@[stacks 08RT "representing isomorphism"]
noncomputable abbrev representingIso (f : X ⟶ S) :
    coyoneda.obj (Opposite.op (differentials f)) ≅ derivationsFunctor f :=
  TopCat.Sheaf.RelativeDifferentials.representingIso
    (inverseImageStructureSheafHomComm f)

/-- Descending an `S`-derivation through `Ω_{X/S}` recovers the original derivation. -/
@[stacks 08RT "universal factorization"]
theorem differentialDesc_fac (f : X ⟶ S) {F : X.Modules}
    (D : derivations f F) :
    (universalDerivation f).postcomp (differentialDesc f D).val = D := by
  exact SheafOfModules.RingedSite.relativeDifferentialDesc_fac
    (inverseImageStructureSheafHomComm f) D

/-- Evaluation of the universal factorization on an arbitrary local section. -/
theorem differentialDesc_fac_app (f : X ⟶ S) {F : X.Modules}
    (D : derivations f F) {U : (Opens X)ᵒᵖ} (t : X.presheaf.obj U) :
    (differentialDesc f D).val.app U ((universalDerivation f).d t) = D.d t := by
  have h := differentialDesc_fac f D
  exact congrArg (fun E => E.d t) h

/-- Compatibility name for evaluation of universal descent on a local differential. -/
theorem differentialDesc_app (f : X ⟶ S) {F : X.Modules}
    (D : derivations f F) {U : (Opens X)ᵒᵖ} (t : X.presheaf.obj U) :
    (differentialDesc f D).val.app U ((universalDerivation f).d t) = D.d t :=
  differentialDesc_fac_app f D t

/-- Every relative derivation kills sections of the inverse-image base sheaf. -/
theorem derivation_d_app (f : X ⟶ S) {F : X.Modules}
    (D : derivations f F) {U : (Opens X)ᵒᵖ}
    (a : ((TopCat.Sheaf.pullback CommRingCat.{u} f.hom.base).obj S.sheaf).obj.obj U) :
    D.d ((inverseImageStructureSheafHomComm f).hom.app U a) = 0 := by
  exact D.d_app a

/-- Compatibility name for vanishing on a section of the inverse-image base sheaf. -/
theorem derivation_base_app (f : X ⟶ S) {F : X.Modules}
    (D : derivations f F) {U : (Opens X)ᵒᵖ}
    (a : ((TopCat.Sheaf.pullback CommRingCat.{u} f.hom.base).obj S.sheaf).obj.obj U) :
    D.d ((inverseImageStructureSheafHomComm f).hom.app U a) = 0 := by
  exact D.d_app a

/-- A relative derivation vanishes on a base section restricted to any open
whose image factors through the base open. No image-equality condition on the opens is needed. -/
theorem derivation_d_appLE (f : X ⟶ S) {F : X.Modules} (D : derivations f F)
    (U : Opens X) (V : Opens S) (i : U ⟶ (Opens.map f.hom.base).obj V)
    (a : S.presheaf.obj (Opposite.op V)) :
    D.d (X.presheaf.map i.op (f.hom.c.app (Opposite.op V) a)) = 0 := by
  have hh := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
    f.hom.base).homEquiv _ _).apply_symm_apply (commRingSheafPushforwardMap f)
  have he := congrArg (fun k => k.hom.app (Opposite.op V) a) hh
  change (inverseImageStructureSheafHomComm f).hom.app _
      (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
        f.hom.base).unit.app S.sheaf).hom.app (Opposite.op V) a) = f.hom.c.app (Opposite.op V) a at he
  have hz : D.d (f.hom.c.app (Opposite.op V) a) = 0 :=
    (congrArg (fun t => D.d t) he.symm).trans (D.d_app _)
  exact (D.d_map i.op _).trans
    ((congrArg (fun t => F.val.map i.op t) hz).trans (map_zero _))

open SheafOfModules.RelativeDerivation.InverseImage in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Vanishing on local base sections gives the inverse-image-sheaf vanishing
condition needed to construct a relative derivation. Only addition, Leibniz, and
restriction compatibility are required of the given section maps. -/
theorem derivation_d_app_of_base (f : X ⟶ S) {F : X.Modules}
    (D : ∀ U : (Opens X)ᵒᵖ, X.presheaf.obj U →+ F.val.obj U)
    (d_mul : ∀ (U : (Opens X)ᵒᵖ) (a b : X.presheaf.obj U),
      D U (a * b) = a • D U b + b • D U a)
    (d_map : ∀ {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) (a : X.presheaf.obj U),
      D V (X.presheaf.map i a) = F.val.map i (D U a))
    (base_vanish : ∀ (V : Opens S) (a : S.presheaf.obj (Opposite.op V)),
      D (Opposite.op ((Opens.map f.hom.base).obj V)) (f.hom.c.app (Opposite.op V) a) = 0)
    {U : (Opens X)ᵒᵖ}
    (a : ((TopCat.Sheaf.pullback CommRingCat.{u} f.hom.base).obj S.sheaf).obj.obj U) :
    D U ((inverseImageStructureSheafHomComm f).hom.app U a) = 0 := by
  have h_one (V : (Opens X)ᵒᵖ) : D V 1 = 0 := by
    have hh : D V 1 = D V 1 + D V 1 := by simpa using d_mul V 1 1
    exact add_left_cancel (hh.symm.trans (add_zero _).symm)
  let graph : X.sheaf ⟶
      squareZeroSheaf (K := Opens.grothendieckTopology X) X.sheaf F := ObjectProperty.homMk
    { app V :=
        letI : Module (X.sheaf.obj.obj V)ᵐᵒᵖ (F.val.obj V) := oppositeModule _ _
        letI : IsCentralScalar (X.sheaf.obj.obj V) (F.val.obj V) := ⟨fun _ _ => rfl⟩
        CommRingCat.ofHom
          { toFun := fun t => (t, D V t)
            map_zero' := by
              ext
              · rfl
              · exact map_zero _
            map_one' := by
              ext
              · rfl
              · exact h_one V
            map_add' := by
              intro t s
              ext
              · rfl
              · exact map_add _ _ _
            map_mul' := by
              intro t s
              ext
              · rfl
              · exact d_mul V t s }
      naturality := by
        intro V W i
        ext t
        apply Prod.ext
        · rfl
        · exact d_map i t }
  let zeroSection : X.sheaf ⟶
      squareZeroSheaf (K := Opens.grothendieckTopology X) X.sheaf F := ObjectProperty.homMk
    { app V :=
        letI : Module (X.sheaf.obj.obj V)ᵐᵒᵖ (F.val.obj V) := oppositeModule _ _
        letI : IsCentralScalar (X.sheaf.obj.obj V) (F.val.obj V) := ⟨fun _ _ => rfl⟩
        CommRingCat.ofHom (TrivSqZeroExt.inlHom _ _)
      naturality := by
        intro V W i
        ext t
        apply Prod.ext
        · rfl
        · exact (map_zero (F.val.map i).hom).symm }
  have heq : inverseImageStructureSheafHomComm f ≫ graph =
      inverseImageStructureSheafHomComm f ≫ zeroSection := by
    let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.hom.base
    apply (adj.homEquiv _ _).injective
    simp only [adj.homEquiv_naturality_right]
    rw [show adj.homEquiv _ _ (inverseImageStructureSheafHomComm f) =
        commRingSheafPushforwardMap f from (adj.homEquiv _ _).apply_symm_apply _]
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext V
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro t
    apply Prod.ext
    · rfl
    · exact base_vanish V.unop t
  exact congrArg (fun k => (k.hom.app U a).2) heq

/-- For natural additive Leibniz maps, vanishing on the inverse-image base
sheaf is equivalent to vanishing on base sections over every factoring pair of opens. -/
theorem derivation_d_app_iff_base (f : X ⟶ S) {F : X.Modules}
    (D : ∀ U : (Opens X)ᵒᵖ, X.presheaf.obj U →+ F.val.obj U)
    (d_mul : ∀ (U : (Opens X)ᵒᵖ) (a b : X.presheaf.obj U),
      D U (a * b) = a • D U b + b • D U a)
    (d_map : ∀ {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) (a : X.presheaf.obj U),
      D V (X.presheaf.map i a) = F.val.map i (D U a)) :
    (∀ (U : (Opens X)ᵒᵖ)
      (a : ((TopCat.Sheaf.pullback CommRingCat.{u} f.hom.base).obj S.sheaf).obj.obj U),
      D U ((inverseImageStructureSheafHomComm f).hom.app U a) = 0) ↔
    (∀ (U : Opens X) (V : Opens S) (i : U ⟶ (Opens.map f.hom.base).obj V)
      (a : S.presheaf.obj (Opposite.op V)),
      D (Opposite.op U) (X.presheaf.map i.op (f.hom.c.app (Opposite.op V) a)) = 0) := by
  constructor
  · intro h U V i a
    let delta : derivations f F :=
      { d := fun {U} => D U
        d_mul := fun {U} => d_mul U
        d_map := d_map
        d_app := fun {U} a => h U a }
    exact derivation_d_appLE f delta U V i a
  · intro h U a
    apply derivation_d_app_of_base f D d_mul d_map _ a
    intro V t
    simpa using h ((Opens.map f.hom.base).obj V) V (𝟙 _) t

/-- A morphism from `Ω_{X/S}` is determined by its composite with `d_{X/S}`. -/
theorem universalDerivation_postcomp_injective (f : X ⟶ S) {F : X.Modules}
    ⦃g h : differentials f ⟶ F⦄
    (eq : (universalDerivation f).postcomp g.val =
      (universalDerivation f).postcomp h.val) :
    g = h := by
  exact SheafOfModules.RingedSite.relativeDifferential_postcomp_injective
    (inverseImageStructureSheafHomComm f) eq

/-- The sheaf `Ω_{X/S}` represents the functor of `S`-derivations. -/
@[stacks 08RT "universal property"]
theorem differentials_representsDerivations
    (f : X ⟶ S) (F : X.Modules) (D : derivations f F) :
    ∃! g : differentials f ⟶ F,
      (universalDerivation f).postcomp g.val = D := by
  refine ⟨differentialDesc f D, differentialDesc_fac f D, ?_⟩
  intro g hg
  apply universalDerivation_postcomp_injective f
  exact hg.trans (differentialDesc_fac f D).symm

/-- Morphisms from relative differentials agree exactly when they agree on every
local differential. -/
theorem differentials_hom_ext_iff (f : X ⟶ S) {F : X.Modules}
    (a b : differentials f ⟶ F) :
    a = b ↔ ∀ (U : (Opens X)ᵒᵖ) (t : X.presheaf.obj U),
      a.val.app U ((universalDerivation f).d t) =
        b.val.app U ((universalDerivation f).d t) := by
  constructor
  · intro h U t
    exact congrArg (fun k => k.val.app U ((universalDerivation f).d t)) h
  · intro h
    apply universalDerivation_postcomp_injective f
    ext U t
    exact h U t

/-- A sectionwise map of relative derivations is equivalent to the corresponding
square of descended morphisms. -/
theorem differentialDesc_comp_eq_iff (f : X ⟶ S) {F G : X.Modules}
    (D : derivations f F) (E : derivations f G) (a : F ⟶ G) :
    differentialDesc f D ≫ a = differentialDesc f E ↔
      ∀ (U : (Opens X)ᵒᵖ) (t : X.presheaf.obj U),
        a.val.app U (D.d t) = E.d t := by
  rw [differentials_hom_ext_iff]
  constructor
  · intro h U t
    have hh := h U t
    change a.val.app U ((differentialDesc f D).val.app U ((universalDerivation f).d t)) =
      (differentialDesc f E).val.app U ((universalDerivation f).d t) at hh
    simpa only [differentialDesc_fac_app] using hh
  · intro h U t
    change a.val.app U ((differentialDesc f D).val.app U ((universalDerivation f).d t)) =
      (differentialDesc f E).val.app U ((universalDerivation f).d t)
    simpa only [differentialDesc_fac_app] using h U t

/-- Ordinary base vanishing on every factoring open implies vanishing on all
sections of the inverse-image structure sheaf. -/
theorem baseSections_vanish_inverseImage (f : X ⟶ S) {F : X.Modules}
    (D : ∀ U : (Opens X)ᵒᵖ, X.presheaf.obj U →+ F.val.obj U)
    (d_mul : ∀ (U : (Opens X)ᵒᵖ) (a b : X.presheaf.obj U),
      D U (a * b) = a • D U b + b • D U a)
    (d_map : ∀ {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) (a : X.presheaf.obj U),
      D V (X.presheaf.map i a) = F.val.map i (D U a))
    (base_vanish : ∀ (U : Opens X) (V : Opens S)
      (i : U ⟶ (Opens.map f.hom.base).obj V) (a : S.presheaf.obj (Opposite.op V)),
      D (Opposite.op U) (X.presheaf.map i.op (f.hom.c.app (Opposite.op V) a)) = 0) {U : (Opens X)ᵒᵖ}
    (a : ((TopCat.Sheaf.pullback CommRingCat.{u} f.hom.base).obj S.sheaf).obj.obj U) :
    D U ((inverseImageStructureSheafHomComm f).hom.app U a) = 0 :=
  (derivation_d_app_iff_base f D d_mul d_map).mpr base_vanish U a

/-- Construct a relative derivation directly from additive local section maps.
The base condition covers every open factoring through a base open. -/
def derivationOfBaseSections (f : X ⟶ S) {F : X.Modules}
    (D : ∀ U : (Opens X)ᵒᵖ, X.presheaf.obj U →+ F.val.obj U)
    (d_mul : ∀ (U : (Opens X)ᵒᵖ) (a b : X.presheaf.obj U),
      D U (a * b) = a • D U b + b • D U a)
    (d_map : ∀ {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) (a : X.presheaf.obj U),
      D V (X.presheaf.map i a) = F.val.map i (D U a))
    (base_vanish : ∀ (U : Opens X) (V : Opens S)
      (i : U ⟶ (Opens.map f.hom.base).obj V) (a : S.presheaf.obj (Opposite.op V)),
      D (Opposite.op U) (X.presheaf.map i.op (f.hom.c.app (Opposite.op V) a)) = 0) :
    derivations f F where
  d {U} := D U
  d_mul {U} := d_mul U
  d_map := d_map
  d_app a := baseSections_vanish_inverseImage f D d_mul d_map base_vanish a

/-- The constructed derivation uses the supplied section maps without a choice. -/
@[simp] theorem derivationOfBaseSections_d (f : X ⟶ S) {F : X.Modules}
    (D : ∀ U : (Opens X)ᵒᵖ, X.presheaf.obj U →+ F.val.obj U)
    (d_mul : ∀ (U : (Opens X)ᵒᵖ) (a b : X.presheaf.obj U),
      D U (a * b) = a • D U b + b • D U a)
    (d_map : ∀ {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) (a : X.presheaf.obj U),
      D V (X.presheaf.map i a) = F.val.map i (D U a))
    (base_vanish : ∀ (U : Opens X) (V : Opens S)
      (i : U ⟶ (Opens.map f.hom.base).obj V) (a : S.presheaf.obj (Opposite.op V)),
      D (Opposite.op U) (X.presheaf.map i.op (f.hom.c.app (Opposite.op V) a)) = 0)
    {U : (Opens X)ᵒᵖ} (t : X.presheaf.obj U) :
    (derivationOfBaseSections f D d_mul d_map base_vanish).d t = D U t := rfl

/-- Sectionwise postcomposition commutes with universal descent. -/
theorem differentialDesc_postcomp_of_app (f : X ⟶ S) {F G : X.Modules}
    (D : derivations f F) (E : derivations f G) (q : F ⟶ G)
    (he : ∀ (U : (Opens X)ᵒᵖ) (t : X.presheaf.obj U),
      q.val.app U (D.d t) = E.d t) :
    differentialDesc f D ≫ q = differentialDesc f E :=
  (differentialDesc_comp_eq_iff f D E q).mpr he

end AlgebraicGeometry.RingedSpace.Hom

namespace AlgebraicGeometry.RingedSpace

variable {X S : RingedSpace.{u}}

/-- `Ω[f]` is the sheaf of relative differentials `Ω_{X/S}` for a morphism of ringed spaces. -/
scoped[AlgebraicGeometry] notation3:max "Ω[" f "]" =>
  RingedSpace.Hom.differentials f

/-- `d[f]` is the universal derivation attached to a morphism of ringed spaces. -/
scoped[AlgebraicGeometry] notation3:max "d[" f "]" =>
  RingedSpace.Hom.universalDerivation f

end AlgebraicGeometry.RingedSpace
