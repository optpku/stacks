module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SquareZeroExtension.Module
public import ReasLib.AlgebraicGeometry.RingedSpace.Definition
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.Topology.Sheaves.LocallySurjective

/-!
# Square-zero extensions of schemes

A locally surjective square-zero extension of a scheme's structure sheaf with quasi-coherent
kernel determines a scheme and a first-order thickening. Conversely, a first-order thickening
is recovered from its inverse-image presentation sheaf.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.SquareZeroExtension

variable {S X : Scheme.{u}} [X.Over S]
variable (A : TopCat.Sheaf CommRingCat.{u} X.toTopCat)
variable (π : A ⟶ X.sheaf)
variable [hπsurj : CategoryTheory.Sheaf.IsLocallySurjective π]
variable (hπ : KernelIdeal.IsSquareZero π)

/-- The square-zero kernel, with its canonical module structure over `X.sheaf`. -/
abbrev kernelModule : X.Modules :=
  hπ.targetModule (KernelIdeal.quotientComparison_isIso π)

set_option backward.isDefEq.respectTransparency false in
include hπsurj hπ in
/-- The stalk projection of a locally surjective square-zero extension reflects units. -/
theorem stalkProjection_isLocalHom (x : X) :
    IsLocalHom ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map π.hom).hom := by
  let f := ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map π.hom).hom
  have hsurj : Function.Surjective f :=
    (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks π.hom).mp hπsurj x
  have hnil : ∀ z, f z = 0 → IsNilpotent z := by
    intro z hz
    obtain ⟨U, hx, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq A.obj z
    have heq : TopCat.Presheaf.germ X.sheaf.obj U x hx (π.hom.app (op U) s) =
        TopCat.Presheaf.germ X.sheaf.obj U x hx 0 := by
      change (TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map π.hom
        (TopCat.Presheaf.germ A.obj U x hx s) = 0 at hz
      simpa only [map_zero] using
        (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx π.hom s).symm.trans hz
    obtain ⟨W, hxW, j, _, heq⟩ := TopCat.Presheaf.germ_eq X.sheaf.obj x hx hx _ _ heq
    have hs : π.hom.app (op W) (A.obj.map j.op s) = 0 := by
      have hn := ConcreteCategory.congr_hom (π.hom.naturality j.op) s
      have hn' : π.hom.app (op W) (A.obj.map j.op s) =
          X.sheaf.obj.map j.op (π.hom.app (op U) s) := hn
      simpa using hn'.trans heq
    have hm : (A.obj.map j.op s) ^ 2 ∈ KernelIdeal.sectionIdeal π (op W) ^ 2 := by
      simpa only [pow_two] using Ideal.mul_mem_mul
        (show A.obj.map j.op s ∈ KernelIdeal.sectionIdeal π (op W) from hs)
        (show A.obj.map j.op s ∈ KernelIdeal.sectionIdeal π (op W) from hs)
    rw [hπ (op W)] at hm
    have hsq : (A.obj.map j.op s) ^ 2 = 0 := by
      simpa only [pow_two, Ideal.mem_bot] using hm
    refine ⟨2, ?_⟩
    rw [← TopCat.Presheaf.germ_res_apply A.obj j x hxW s]
    change (TopCat.Presheaf.germ A.obj W x hxW).hom (A.obj.map j.op s) ^ 2 = 0
    rw [← map_pow, hsq, map_zero]
  refine ⟨fun a ha ↦ ?_⟩
  obtain ⟨b, hb⟩ := hsurj (↑(ha.unit⁻¹))
  have hz : f (1 - a * b) = 0 := by
    rw [map_sub, map_one, map_mul, hb, ha.mul_val_inv, sub_self]
  have hu := (hnil (1 - a * b) hz).isUnit_one_sub
  exact isUnit_of_mul_isUnit_left (y := b) (by simpa only [sub_sub_cancel] using hu)

set_option backward.isDefEq.respectTransparency false in
include hπsurj hπ in
/-- The stalks of a locally surjective square-zero extension of the structure sheaf are local
rings. -/
theorem stalk_isLocalRing (x : X) : IsLocalRing (A.presheaf.stalk x) := by
  letI := stalkProjection_isLocalHom A π hπ x
  letI : IsLocalRing ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).obj X.sheaf.obj) :=
    X.toLocallyRingedSpace.isLocalRing x
  exact RingHom.domain_isLocalRing
    ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map π.hom).hom

/-- The locally ringed space on the topological space of `X` with structure sheaf `A`. -/
def locallyRingedSpace : LocallyRingedSpace.{u} where
  toSheafedSpace :=
    { carrier := X.toTopCat
      presheaf := A.presheaf
      IsSheaf := A.2 }
  isLocalRing := stalk_isLocalRing A π hπ

variable [hqc : (kernelModule A π hπ).IsQuasicoherent]

include hqc in
/-- Quasi-coherence of the square-zero kernel gives affine neighbourhoods for the locally
ringed space defined by `A`. -/
theorem locallyRingedSpace_local_affine :
    ∀ x : locallyRingedSpace A π hπ,
      ∃ (U : OpenNhds x) (R : CommRingCat.{u}),
        Nonempty
          ((locallyRingedSpace A π hπ).restrict U.isOpenEmbedding ≅
            Spec.toLocallyRingedSpace.obj (op R)) := sorry

/-- The scheme on the topological space of `X` whose structure sheaf is `A`. -/
def scheme : Scheme.{u} where
  toLocallyRingedSpace := locallyRingedSpace A π hπ
  local_affine := locallyRingedSpace_local_affine A π hπ

/-- The underlying presheafed-space morphism from `X` to its square-zero extension. -/
def inclusionToHom :
    X.toPresheafedSpace ⟶ (locallyRingedSpace A π hπ).toPresheafedSpace where
  base := 𝟙 X.toTopCat
  c := π.hom

omit hqc in
/-- The stalk map of the inclusion is the stalk of the supplied projection. -/
theorem inclusionToHom_stalkMap (x : X) :
    (inclusionToHom A π hπ).stalkMap x =
      (TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map π.hom := by
  apply TopCat.Presheaf.stalk_hom_ext _
  intro U hx
  rw [PresheafedSpace.stalkMap_germ]
  exact (TopCat.Presheaf.stalkFunctor_map_germ U x hx π.hom).symm

/-- The stalk maps of the square-zero-extension projection are local homomorphisms. -/
theorem inclusionToHom_isLocalHom (x : X) :
    IsLocalHom ((inclusionToHom A π hπ).stalkMap x).hom := by
  rw [inclusionToHom_stalkMap]
  exact stalkProjection_isLocalHom A π hπ x

/-- The locally ringed-space morphism from `X` to its square-zero extension. -/
def inclusionLRSHom :
    X.toLocallyRingedSpace ⟶ (locallyRingedSpace A π hπ) where
  toHom := inclusionToHom A π hπ
  prop := inclusionToHom_isLocalHom A π hπ

/-- The scheme morphism from `X` to the square-zero extension defined by `A`. -/
def ι : X ⟶ scheme A π hπ :=
  ⟨inclusionLRSHom A π hπ⟩

set_option backward.isDefEq.respectTransparency false in
/-- The constructed morphism is a first-order thickening. -/
instance ι_isFirstOrderThickening : IsFirstOrderThickening (ι A π hπ) := by
  have hc : IsClosedImmersion (ι A π hπ) :=
    { isClosedEmbedding := by
        change Topology.IsClosedEmbedding (id : X → X)
        exact Topology.IsClosedEmbedding.id
      stalkMap_surjective := fun x ↦ by
        change Function.Surjective ((inclusionToHom A π hπ).stalkMap x)
        rw [inclusionToHom_stalkMap]
        exact (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks π.hom).mp
          hπsurj x }
  have hpow : (ι A π hπ).ker ^ 2 = 0 := by
    apply Scheme.IdealSheafData.ext
    funext U
    change (ι A π hπ).ker.ideal U ^ 2 = ⊥
    apply bot_unique
    calc
      (ι A π hπ).ker.ideal U ^ 2 ≤ KernelIdeal.sectionIdeal π (op U.1) ^ 2 :=
        pow_le_pow_left' ((ι A π hπ).ideal_ker_le U) 2
      _ = ⊥ := hπ (op U.1)
  exact
    { isClosedImmersion := hc
      ker_isNilpotent := ⟨2, hpow⟩
      ker_pow_succ := hpow }

/-- The inverse image of the structure sheaf of the base along the structure morphism of `X`. -/
abbrev baseSheaf (S X : Scheme.{u}) [X.Over S] :
    TopCat.Sheaf CommRingCat.{u} X.toTopCat :=
  (TopCat.Sheaf.pullback CommRingCat.{u} (X ↘ S).base).obj S.sheaf

/-- The canonical projection from the inverse image of the base structure sheaf to `X.sheaf`. -/
def baseProjection (S X : Scheme.{u}) [X.Over S] : baseSheaf S X ⟶ X.sheaf :=
  RingedSpace.Hom.inverseImageStructureSheafHomComm (X ↘ S).toShHom

variable (α : baseSheaf S X ⟶ A)
variable (hα : α ≫ π = baseProjection S X)

/-- The underlying presheafed-space map from the square-zero extension to `S`. -/
def toBaseToHom :
    (locallyRingedSpace A π hπ).toPresheafedSpace ⟶ S.toPresheafedSpace where
  base := (X ↘ S).base
  c := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
    (X ↘ S).base).homEquiv _ _) α |>.hom

set_option backward.isDefEq.respectTransparency false in
omit hqc in
include hα in
/-- The adjoint algebra map gives the original structure map after the inclusion. -/
theorem inclusionToHom_comp_toBaseToHom :
    inclusionToHom A π hπ ≫ toBaseToHom A π hπ α = (X ↘ S).toLRSHom.toHom := by
  have hs : ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
      (X ↘ S).base).homEquiv _ _) α ≫
      (TopCat.Sheaf.pushforward CommRingCat.{u} (X ↘ S).base).map π =
      RingedSpace.Hom.commRingSheafPushforwardMap (X ↘ S).toShHom := by
    rw [← Adjunction.homEquiv_naturality_right, hα]
    exact Equiv.apply_symm_apply _ _
  refine PresheafedSpace.ext (inclusionToHom A π hπ ≫ toBaseToHom A π hπ α)
    (X ↘ S).toLRSHom.toHom rfl ?_
  simp only [eqToHom_refl, CategoryTheory.Functor.whiskerRight_id']
  exact (Category.comp_id _).trans (congrArg (fun f ↦ f.hom) hs)

set_option backward.isDefEq.respectTransparency false in
include hα in
/-- The stalk maps of the morphism from the square-zero extension to `S` are local. -/
theorem toBaseToHom_isLocalHom (x : locallyRingedSpace A π hπ) :
    IsLocalHom ((toBaseToHom A π hπ α).stalkMap x).hom := by
  letI : IsLocalHom (((inclusionToHom A π hπ).stalkMap x).hom.comp
      ((toBaseToHom A π hπ α).stalkMap x).hom) := by
    have hlocal : IsLocalHom
        ((inclusionToHom A π hπ ≫ toBaseToHom A π hπ α).stalkMap (x : X)).hom := by
      rw [inclusionToHom_comp_toBaseToHom A π hπ α hα]
      exact (X ↘ S).toLRSHom.prop x
    erw [PresheafedSpace.stalkMap.comp (inclusionToHom A π hπ)
      (toBaseToHom A π hπ α) (x : X)] at hlocal
    exact hlocal
  exact isLocalHom_of_comp ((toBaseToHom A π hπ α).stalkMap x).hom
    ((inclusionToHom A π hπ).stalkMap x).hom

/-- The structure morphism from the square-zero extension to `S`. -/
def toBase : scheme A π hπ ⟶ S :=
  ⟨{ toHom := toBaseToHom A π hπ α
     prop := toBaseToHom_isLocalHom A π hπ α hα }⟩

/-- The square-zero-extension scheme bundled as an `S`-scheme. -/
def obj : Over S :=
  Over.mk (toBase A π hπ α hα)

set_option backward.isDefEq.respectTransparency false in
include hα in
/-- The square-zero-extension inclusion commutes with the structure morphisms to `S`. -/
theorem inclusion_toBase : ι A π hπ ≫ toBase A π hπ α hα = X ↘ S := by
  apply Scheme.Hom.ext'
  apply LocallyRingedSpace.Hom.ext'
  exact inclusionToHom_comp_toBaseToHom A π hπ α hα

/-- The first-order thickening from `X` to the square-zero extension, bundled over `S`. -/
def inclusion : X.asOver S ⟶ obj A π hπ α hα :=
  Over.homMk (ι A π hπ) (inclusion_toBase A π hπ α hα)

/-- The bundled inclusion over `S` is a first-order thickening on underlying schemes. -/
instance inclusion_isFirstOrderThickening :
    IsFirstOrderThickening (inclusion A π hπ α hα).left := by
  change IsFirstOrderThickening (ι A π hπ)
  infer_instance

end AlgebraicGeometry.Scheme.SquareZeroExtension

namespace AlgebraicGeometry.IsFirstOrderThickening

variable {S X X' : Scheme.{u}}
variable (i : X ⟶ X') [hi : IsFirstOrderThickening i]

/-- The inverse-image presentation sheaf of a first-order thickening. -/
abbrev presentationSheaf : TopCat.Sheaf CommRingCat.{u} X.toTopCat :=
  (TopCat.Sheaf.pullback CommRingCat.{u} i.base).obj X'.sheaf

/-- The canonical projection from the inverse-image presentation sheaf to `X.sheaf`. -/
def presentationProjection : presentationSheaf i ⟶ X.sheaf :=
  RingedSpace.Hom.inverseImageStructureSheafHomComm i.toShHom

include hi in
/-- The kernel of the canonical presentation of a first-order thickening is square zero. -/
theorem presentationKernel_isSquareZero :
    KernelIdeal.IsSquareZero (presentationProjection i) := sorry

set_option backward.isDefEq.respectTransparency false in
include hi in
/-- The canonical presentation projection is locally surjective. -/
instance presentationProjection_isLocallySurjective :
    CategoryTheory.Sheaf.IsLocallySurjective (presentationProjection i) := by
  letI : IsClosedImmersion i := hi.toIsFiniteOrderThickening.isClosedImmersion
  let P : PresheafedSpace CommRingCat.{u} :=
    { carrier := X.toTopCat
      presheaf := (presentationSheaf i).obj }
  let j : X.toPresheafedSpace ⟶ P :=
    { base := 𝟙 X.toTopCat
      c := (presentationProjection i).hom }
  let r : P ⟶ X'.toPresheafedSpace :=
    { base := i.base
      c := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} i.base).unit.app
        X'.sheaf).hom }
  have hcomp : j ≫ r = i.toLRSHom.toHom := by
    have hs : (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} i.base).unit.app
        X'.sheaf ≫ (TopCat.Sheaf.pushforward CommRingCat.{u} i.base).map
          (presentationProjection i) =
        RingedSpace.Hom.commRingSheafPushforwardMap i.toShHom := by
      change ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} i.base).homEquiv
        _ _) (presentationProjection i) = _
      exact Equiv.apply_symm_apply _ _
    refine PresheafedSpace.ext (j ≫ r) i.toLRSHom.toHom rfl ?_
    simp only [eqToHom_refl, CategoryTheory.Functor.whiskerRight_id']
    exact (Category.comp_id _).trans (congrArg (fun f ↦ f.hom) hs)
  apply (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mpr
  intro x
  have hsurj : Function.Surjective ((j ≫ r).stalkMap x) := by
    rw [hcomp]
    exact i.stalkMap_surjective x
  rw [PresheafedSpace.stalkMap.comp] at hsurj
  have hj : j.stalkMap x =
      (TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map (presentationProjection i).hom := by
    apply TopCat.Presheaf.stalk_hom_ext _
    intro U hx
    rw [PresheafedSpace.stalkMap_germ]
    exact (TopCat.Presheaf.stalkFunctor_map_germ U x hx (presentationProjection i).hom).symm
  rw [← hj]
  exact Function.Surjective.of_comp hsurj

/-- The square-zero kernel of the canonical presentation is quasi-coherent over `X.sheaf`. -/
instance presentationKernel_isQuasicoherent :
    (Scheme.SquareZeroExtension.kernelModule (presentationSheaf i)
      (presentationProjection i) (presentationKernel_isSquareZero i)).IsQuasicoherent := sorry

/-- Reconstruct the ambient scheme of a first-order thickening from its inverse-image structure
sheaf on `X`. -/
def reconstructedScheme : Scheme.{u} :=
  Scheme.SquareZeroExtension.scheme (presentationSheaf i) (presentationProjection i)
    (presentationKernel_isSquareZero i)

/-- The underlying presheafed-space comparison from the reconstructed scheme to `X'`. -/
def reconstructionToHom :
    (reconstructedScheme i).toPresheafedSpace ⟶ X'.toPresheafedSpace where
  base := i.base
  c := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} i.base).unit.app
    X'.sheaf).hom

/-- Square-zero support gives surjectivity of the supplied closed immersion. -/
theorem presentation_surjective : Function.Surjective i := by
  letI : IsClosedImmersion i := hi.toIsFiniteOrderThickening.isClosedImmersion
  have hsupport : i.ker.support = ⊤ := by
    rw [← Scheme.IdealSheafData.support_pow_succ i.ker 1, hi.ker_pow_succ]
    exact Scheme.IdealSheafData.support_bot
  apply Set.range_eq_univ.mp
  rw [← i.isClosedEmbedding.isClosed_range.closure_eq, ← Scheme.Hom.support_ker]
  exact congrArg SetLike.coe hsupport

/-- The underlying homeomorphism uses the stored closed-immersion and square-zero
conditions, with the native ideal-support argument supplying its surjectivity. -/
def presentationHomeomorph : X ≃ₜ X' := by
  letI : IsClosedImmersion i := hi.toIsFiniteOrderThickening.isClosedImmersion
  exact (isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨i.isClosedEmbedding.isEmbedding, presentation_surjective i⟩).homeomorph

/-- The actual inverse map on underlying topological spaces. -/
def reconstructionInverseBase : X'.toTopCat ⟶ (reconstructedScheme i).toTopCat :=
  TopCat.ofHom (presentationHomeomorph i).symm

/-- The image of an open subset under the thickening is the inverse image under its
specified topological inverse. -/
theorem presentationImage_eq (U : Opens X) :
    (Topology.IsOpenEmbedding.functor
      ((presentationHomeomorph i).isOpenEmbedding)).obj U =
      (Opens.map (reconstructionInverseBase i)).obj U := by
  apply Opens.ext
  change (presentationHomeomorph i) '' (U : Set X) =
    (presentationHomeomorph i).symm ⁻¹' (U : Set X)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hy
    exact ⟨(presentationHomeomorph i).symm y, hy,
      (presentationHomeomorph i).apply_symm_apply y⟩

set_option backward.isDefEq.respectTransparency false in
/-- The open-embedding pullback comparison sends the sheaf adjunction unit to restriction. -/
private theorem reconstructionPullback_unit_app {X Y : TopCat} {f : X ⟶ Y}
    (hf : Topology.IsOpenEmbedding f)
    (F : TopCat.Sheaf CommRingCat Y) (V : Opens Y) :
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f).unit.app F).hom.app (op V) ≫
        ((hf.sheafPullbackIso CommRingCat).hom.app F).hom.app
          (op ((Opens.map f).obj V)) =
      F.obj.map (homOfLE (Set.image_preimage_subset f (V : Set Y))).op := by
  let J := Opens.grothendieckTopology X
  let P := (TopCat.Presheaf.pullback CommRingCat f).obj F.obj
  let N := hf.functor.op ⋙ F.obj
  let k : P ⟶ N := (hf.isOpenMap.pullbackObjIso F.obj).hom
  let e := TopCat.Sheaf.pullbackIso CommRingCat f
  let a := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (Opens.map f) CommRingCat (Opens.grothendieckTopology Y) J
  let b := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f
  have ha : (a.unit.app F).hom =
      ((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat f).unit.app F.obj) ≫
        (Opens.map f).op.whiskerLeft (toSheafify J P) := by
    change (sheafToPresheaf (Opens.grothendieckTopology Y) CommRingCat).map
      (a.unit.app F) = _
    dsimp only [a, Functor.sheafPullbackConstruction.sheafAdjunctionContinuous]
    rw [Adjunction.map_restrictFullyFaithful_unit_app]
    simp only [Iso.refl_hom, NatTrans.id_app, Adjunction.comp_unit_app]
    rfl
  have hu := congrArg (fun q ↦ q.hom)
    (Adjunction.unit_leftAdjointUniq_hom_app b a F)
  change (b.unit.app F).hom ≫
    (Opens.map f).op.whiskerLeft ((e.hom.app F).hom) = (a.unit.app F).hom at hu
  have hN : Presheaf.IsSheaf J N :=
    TopCat.Presheaf.isSheaf_of_isOpenEmbedding hf F.property
  have ht : toSheafify J P ≫ sheafifyMap J k ≫ (isoSheafify J hN).inv = k := by
    rw [← Category.assoc, ← toSheafify_naturality, Category.assoc,
      isoSheafify_inv, toSheafify_sheafifyLift, Category.comp_id]
  have hreduce :
      ((b.unit.app F).hom ≫ (Opens.map f).op.whiskerLeft
        (((hf.sheafPullbackIso CommRingCat).hom.app F).hom)) =
      ((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat f).unit.app F.obj) ≫
        (Opens.map f).op.whiskerLeft k := by
    change (b.unit.app F).hom ≫ (Opens.map f).op.whiskerLeft
      ((e.hom.app F).hom ≫ sheafifyMap J k ≫ (isoSheafify J hN).inv) = _
    simp only [Functor.whiskerLeft_comp, ← Category.assoc]
    rw [hu, ha]
    simp only [Category.assoc, ← Functor.whiskerLeft_comp]
    rw [ht]
  have hv := congrArg (fun q ↦ q.app (op V)) hreduce
  change ((b.unit.app F).hom.app (op V) ≫
    ((hf.sheafPullbackIso CommRingCat).hom.app F).hom.app
      (op ((Opens.map f).obj V))) =
    ((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat f).unit.app F.obj).app
      (op V) ≫ k.app (op ((Opens.map f).obj V)) at hv
  rw [hv]
  let L := (Opens.map f).op
  let W := op ((Opens.map f).obj V)
  let j : CostructuredArrow L W := CostructuredArrow.mk (𝟙 W)
  let E := Functor.LeftExtension.mk (L.leftKanExtension F.obj)
    (L.leftKanExtensionUnit F.obj)
  have hi : ((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat f).unit.app
      F.obj).app (op V) = (E.coconeAt W).ι.app j := by
    dsimp only [TopCat.Presheaf.pullbackPushforwardAdjunction]
    rw [Functor.lanAdjunction_unit]
    change (L.leftKanExtensionUnit F.obj).app (op V) =
      (L.leftKanExtensionUnit F.obj).app (op V) ≫ (L.leftKanExtension F.obj).map (𝟙 W)
    calc
      _ = _ ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = _ := congrArg (fun q ↦ (L.leftKanExtensionUnit F.obj).app (op V) ≫ q)
        ((L.leftKanExtension F.obj).map_id W).symm
  change ((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat f).unit.app
    F.obj).app (op V) ≫ k.app W = _
  rw [hi]
  simp only [k, IsOpenMap.pullbackObjIso, NatIso.ofComponents_hom_app,
    TopCat.Presheaf.pullbackObjObjOfImageOpen]
  rw [Limits.IsColimit.comp_coconePointUniqueUpToIso_hom,
    Limits.coconeOfDiagramTerminal_ι_app]
  change F.obj.map _ = F.obj.map _
  congr 1

set_option backward.isDefEq.respectTransparency false in
/-- The inverse reconstruction sheaf map is the native inverse-image comparison for the
underlying homeomorphism, followed by equality of its actual open subsets. -/
def reconstructionInverseToHom :
    X'.toPresheafedSpace ⟶ (reconstructedScheme i).toPresheafedSpace where
  base := reconstructionInverseBase i
  c :=
    { app := fun U ↦
        ((((presentationHomeomorph i).isOpenEmbedding.sheafPullbackIso CommRingCat.{u}).hom.app
          X'.sheaf).hom.app U) ≫
        eqToHom (congrArg (fun V ↦ X'.presheaf.obj (op V)) (presentationImage_eq i U.unop))
      naturality := by
        intro U V f
        erw [← Category.assoc,
          ((((presentationHomeomorph i).isOpenEmbedding.sheafPullbackIso
            CommRingCat.{u}).hom.app X'.sheaf).hom).naturality f,
          Category.assoc]
        simp only [Category.assoc]
        congr 1
        erw [← eqToHom_map X'.presheaf (congrArg op (presentationImage_eq i V.unop)),
          ← eqToHom_map X'.presheaf (congrArg op (presentationImage_eq i U.unop)),
          ← CategoryTheory.Functor.map_comp]
        change X'.presheaf.map
          ((presentationHomeomorph i).isOpenEmbedding.functor.op.map f) ≫
          X'.presheaf.map _ = X'.presheaf.map _
        rw [← CategoryTheory.Functor.map_comp]
        congr 1 }

set_option backward.isDefEq.respectTransparency false in
/-- The explicit inverse comparison is an isomorphism of presheafed spaces. -/
theorem reconstructionInverseToHom_isIso : IsIso (reconstructionInverseToHom i) := by
  let e := (presentationHomeomorph i).isOpenEmbedding.sheafPullbackIso CommRingCat.{u}
  letI : IsIso ((e.hom.app X'.sheaf).hom) :=
    (TopCat.Sheaf.forget CommRingCat.{u} X.toTopCat).map_isIso (e.hom.app X'.sheaf)
  letI : IsIso (reconstructionInverseToHom i).base :=
    (TopCat.isoOfHomeo (presentationHomeomorph i).symm).isIso_hom
  letI : IsIso (reconstructionInverseToHom i).c := by
    letI : ∀ U, IsIso ((reconstructionInverseToHom i).c.app U) := by
      intro U
      change IsIso (((e.hom.app X'.sheaf).hom.app U) ≫ eqToHom _)
      infer_instance
    exact NatIso.isIso_of_isIso_app _
  exact PresheafedSpace.isIso_of_components (reconstructionInverseToHom i)

/-- The inverse sheaf comparison induces local homomorphisms on all stalks. -/
theorem reconstructionInverseToHom_isLocalHom (x : X') :
    IsLocalHom ((reconstructionInverseToHom i).stalkMap x).hom := by
  letI := reconstructionInverseToHom_isIso i
  exact isLocalHom_of_isIso _

/-- The specified inverse reconstruction morphism, with its actual topological and sheaf maps. -/
def reconstructionInverseHom : X' ⟶ reconstructedScheme i :=
  ⟨{ toHom := reconstructionInverseToHom i
     prop := reconstructionInverseToHom_isLocalHom i }⟩

set_option backward.isDefEq.respectTransparency false in
/-- The stalk maps of the reconstruction comparison are local homomorphisms. -/
theorem reconstructionToHom_isLocalHom (x : reconstructedScheme i) :
    IsLocalHom ((reconstructionToHom i).stalkMap x).hom := by
  let j := Scheme.SquareZeroExtension.inclusionToHom (presentationSheaf i)
    (presentationProjection i) (presentationKernel_isSquareZero i)
  have hcomp : j ≫ reconstructionToHom i = i.toLRSHom.toHom := by
    have hs : (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} i.base).unit.app
        X'.sheaf ≫ (TopCat.Sheaf.pushforward CommRingCat.{u} i.base).map
          (presentationProjection i) =
        RingedSpace.Hom.commRingSheafPushforwardMap i.toShHom := by
      change ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} i.base).homEquiv
        _ _) (presentationProjection i) = _
      exact Equiv.apply_symm_apply _ _
    refine PresheafedSpace.ext (j ≫ reconstructionToHom i) i.toLRSHom.toHom rfl ?_
    simp only [eqToHom_refl, CategoryTheory.Functor.whiskerRight_id']
    exact (Category.comp_id _).trans (congrArg (fun f ↦ f.hom) hs)
  letI : IsLocalHom (((j.stalkMap x).hom).comp
      ((reconstructionToHom i).stalkMap x).hom) := by
    have hlocal : IsLocalHom ((j ≫ reconstructionToHom i).stalkMap (x : X)).hom := by
      rw [hcomp]
      exact i.toLRSHom.prop x
    erw [PresheafedSpace.stalkMap.comp] at hlocal
    exact hlocal
  exact isLocalHom_of_comp ((reconstructionToHom i).stalkMap x).hom (j.stalkMap x).hom

/-- The canonical scheme morphism from the reconstruction of a first-order thickening to its
original ambient scheme. -/
def reconstructionHom : reconstructedScheme i ⟶ X' :=
  ⟨{ toHom := reconstructionToHom i
     prop := reconstructionToHom_isLocalHom i }⟩

set_option backward.isDefEq.respectTransparency false in
/-- The explicit inverse comparison followed by the canonical comparison is the identity. -/
theorem reconstructionInverseToHom_comp_reconstructionToHom :
    reconstructionInverseToHom i ≫ reconstructionToHom i =
      𝟙 X'.toPresheafedSpace := by
  have hb : (reconstructionInverseToHom i ≫ reconstructionToHom i).base =
      𝟙 X'.toTopCat := by
    ext x
    exact (presentationHomeomorph i).apply_symm_apply x
  refine PresheafedSpace.ext _ _ hb ?_
  apply NatTrans.ext
  funext V
  rw [NatTrans.comp_app, PresheafedSpace.comp_c_app]
  change (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} i.base).unit.app
      X'.sheaf).hom.app V ≫
    ((((presentationHomeomorph i).isOpenEmbedding.sheafPullbackIso CommRingCat.{u}).hom.app
      X'.sheaf).hom.app (op ((Opens.map i.base).obj V.unop)) ≫ eqToHom _)) ≫ _ = _
  rw [← Category.assoc, reconstructionPullback_unit_app]
  erw [← eqToHom_map X'.presheaf
    (congrArg op (presentationImage_eq i ((Opens.map i.base).obj V.unop)))]
  change (X'.presheaf.map _ ≫ X'.presheaf.map _) ≫ X'.presheaf.map _ = 𝟙 _
  rw [← X'.presheaf.map_comp, ← X'.presheaf.map_comp]
  exact (congrArg X'.presheaf.map (Subsingleton.elim _ (𝟙 V))).trans
    (X'.presheaf.map_id V)

/-- The explicit inverse comparison is a left inverse of the reconstruction morphism. -/
theorem reconstructionInverseHom_comp_reconstructionHom :
    reconstructionInverseHom i ≫ reconstructionHom i = 𝟙 X' := by
  apply Scheme.Hom.ext'
  apply LocallyRingedSpace.Hom.ext'
  exact reconstructionInverseToHom_comp_reconstructionToHom i

/-- The explicit inverse comparison is also a right inverse of the reconstruction morphism. -/
theorem reconstructionHom_comp_reconstructionInverseHom :
    reconstructionHom i ≫ reconstructionInverseHom i = 𝟙 (reconstructedScheme i) := by
  apply Scheme.Hom.ext'
  apply LocallyRingedSpace.Hom.ext'
  change reconstructionToHom i ≫ reconstructionInverseToHom i =
    𝟙 (reconstructedScheme i).toPresheafedSpace
  letI := reconstructionInverseToHom_isIso i
  apply (cancel_epi (reconstructionInverseToHom i)).mp
  rw [← Category.assoc, reconstructionInverseToHom_comp_reconstructionToHom,
    Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The reconstructed inclusion agrees with the original first-order thickening after the
canonical comparison. -/
theorem inclusion_reconstructionHom :
    Scheme.SquareZeroExtension.ι (presentationSheaf i) (presentationProjection i)
        (presentationKernel_isSquareZero i) ≫ reconstructionHom i = i := by
  refine Scheme.Hom.ext
    (f := Scheme.SquareZeroExtension.ι (presentationSheaf i) (presentationProjection i)
      (presentationKernel_isSquareZero i) ≫ reconstructionHom i) (g := i) rfl ?_
  intro U
  have hs : (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} i.base).unit.app
      X'.sheaf ≫ (TopCat.Sheaf.pushforward CommRingCat.{u} i.base).map
        (presentationProjection i) =
      RingedSpace.Hom.commRingSheafPushforwardMap i.toShHom := by
    change ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} i.base).homEquiv
      _ _) (presentationProjection i) = _
    exact Equiv.apply_symm_apply _ _
  change _ ≫ X.presheaf.map (𝟙 _) = _
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  exact congrArg (fun f ↦ f.hom.app (op U)) hs

variable (S : Scheme.{u}) [X.Over S] [X'.Over S] [hOver : i.IsOver S]

/-- The reconstructed ambient scheme, equipped with its canonical structure morphism to `S`. -/
def reconstructedObj : Over S :=
  Over.mk (reconstructionHom i ≫ X' ↘ S)

include hOver in
/-- The reconstructed inclusion commutes with the structure morphisms to `S`. -/
theorem reconstructedInclusion_w :
    Scheme.SquareZeroExtension.ι (presentationSheaf i) (presentationProjection i)
        (presentationKernel_isSquareZero i) ≫ (reconstructedObj i S).hom = X ↘ S := by
  change Scheme.SquareZeroExtension.ι (presentationSheaf i) (presentationProjection i)
    (presentationKernel_isSquareZero i) ≫ (reconstructionHom i ≫ X' ↘ S) = X ↘ S
  rw [← Category.assoc, inclusion_reconstructionHom]
  exact hOver.1

/-- The reconstructed first-order thickening, bundled as a morphism of schemes over `S`. -/
def reconstructedInclusion : X.asOver S ⟶ reconstructedObj i S :=
  Over.homMk
    (Scheme.SquareZeroExtension.ι (presentationSheaf i) (presentationProjection i)
      (presentationKernel_isSquareZero i))
    (reconstructedInclusion_w i S)

/-- The canonical reconstruction comparison commutes with the structure morphisms to `S`. -/
theorem reconstructionOverHom_w :
    reconstructionHom i ≫ (X' ↘ S) = (reconstructedObj i S).hom := rfl

/-- The canonical comparison from the reconstructed thickening to the original one over `S`. -/
def reconstructionOverHom : reconstructedObj i S ⟶ X'.asOver S :=
  Over.homMk (reconstructionHom i) (reconstructionOverHom_w i S)

/-- The actual inverse reconstruction map commutes with the structural maps to the base. -/
theorem reconstructionInverseOverHom_w :
    reconstructionInverseHom i ≫ (reconstructedObj i S).hom = X' ↘ S := by
  change reconstructionInverseHom i ≫ (reconstructionHom i ≫ X' ↘ S) = X' ↘ S
  rw [← Category.assoc, reconstructionInverseHom_comp_reconstructionHom, Category.id_comp]

/-- The specified inverse reconstruction morphism over the base. -/
def reconstructionInverseOverHom : X'.asOver S ⟶ reconstructedObj i S :=
  Over.homMk (reconstructionInverseHom i) (reconstructionInverseOverHom_w i S)

/-- The reconstruction isomorphism stores both actual morphisms independently of its laws. -/
def reconstructionOverIso : reconstructedObj i S ≅ X'.asOver S where
  hom := reconstructionOverHom i S
  inv := reconstructionInverseOverHom i S
  hom_inv_id := by
    apply Over.OverMorphism.ext
    exact reconstructionHom_comp_reconstructionInverseHom i
  inv_hom_id := by
    apply Over.OverMorphism.ext
    exact reconstructionInverseHom_comp_reconstructionHom i

/-- The canonical reconstruction comparison is invertible via the specified inverse. -/
instance reconstructionOverHom_isIso : IsIso (reconstructionOverHom i S) :=
  (reconstructionOverIso i S).isIso_hom

/-- Every first-order thickening over `S` is recovered from its inverse-image structure sheaf,
with its reconstructed inclusion identified with the original thickening. -/
theorem reconstruction :
    reconstructedInclusion i S ≫ reconstructionOverHom i S = i.asOver S := by
  apply Over.OverMorphism.ext
  exact inclusion_reconstructionHom i

end AlgebraicGeometry.IsFirstOrderThickening
