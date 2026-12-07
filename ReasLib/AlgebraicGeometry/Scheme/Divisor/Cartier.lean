module

public import ReasLib.Algebra.Category.Ring.Sheaf.Units.Map
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.MeromorphicFunction
public import Mathlib.Algebra.Homology.ShortComplex.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Topology.Sheaves.Skyscraper
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Cartier divisors

A Cartier divisor on a scheme `S` is a global section of the quotient sheaf
`𝒦_S^⁎ / 𝒪_S^⁎`, realized as the cokernel of the additive units map along
`𝒪_S ⟶ 𝒦_S`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u})
variable [HasSheafify (Opens.grothendieckTopology S.toTopCat) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology S.toTopCat).HasSheafCompose
  (CategoryTheory.forget CommRingCat.{u})]

/-- The additive sheaf of Cartier divisors is the cokernel of
`𝒪_S^⁎ ⟶ 𝒦_S^⁎`. -/
def cartierDivisorAddSheaf : Sheaf (Opens.grothendieckTopology S.toTopCat) AddCommGrpCat.{u} :=
  cokernel (Sheaf.unitsAddMap S.toLocallyRingedSpace.toMeromorphicFunctionSheafHom)

/-- The additive Cartier sheaf is the cokernel of the units map from the structure
sheaf to the meromorphic function sheaf. -/
theorem cartierDivisorAddSheaf_eq_cokernel :
    cartierDivisorAddSheaf S =
      cokernel (Sheaf.unitsAddMap S.toLocallyRingedSpace.toMeromorphicFunctionSheafHom) :=
  rfl

/-- A Cartier divisor on a scheme is a global section of `𝒦_S^⁎ / 𝒪_S^⁎`. -/
abbrev CartierDivisor : Type u :=
  (cartierDivisorAddSheaf S).1.obj (op ⊤)

/-- The type of Cartier divisors is the type of global sections of the additive Cartier sheaf. -/
theorem cartierDivisor_def :
    CartierDivisor S = (cartierDivisorAddSheaf S).1.obj (op ⊤) :=
  rfl

/-- The canonical projection from meromorphic units onto Cartier divisors. -/
def ofMeromorphicUnits
    (f : ((S.toLocallyRingedSpace.meromorphicFunctionSheaf).presheaf.obj (op ⊤))ˣ) :
    CartierDivisor S :=
  ((cokernel.π (Sheaf.unitsAddMap S.toLocallyRingedSpace.toMeromorphicFunctionSheafHom)).hom.app
      (op ⊤)).hom
    (Sheaf.unitsAddSheafSection S.toLocallyRingedSpace.meromorphicFunctionSheaf f)

/-- `ofMeromorphicUnits` is the global component of the cokernel projection on a meromorphic
unit. -/
theorem ofMeromorphicUnits_eq
    (f : ((S.toLocallyRingedSpace.meromorphicFunctionSheaf).presheaf.obj (op ⊤))ˣ) :
    ofMeromorphicUnits S f =
      ((cokernel.π (Sheaf.unitsAddMap S.toLocallyRingedSpace.toMeromorphicFunctionSheafHom)).hom.app
          (op ⊤)).hom
        (Sheaf.unitsAddSheafSection S.toLocallyRingedSpace.meromorphicFunctionSheaf f) :=
  rfl

/-- The structure-sheaf units map into meromorphic units composes to zero with the Cartier
projection. -/
theorem unitsAddMap_toMeromorphic_comp_π :
    Sheaf.unitsAddMap S.toLocallyRingedSpace.toMeromorphicFunctionSheafHom ≫
        cokernel.π (Sheaf.unitsAddMap S.toLocallyRingedSpace.toMeromorphicFunctionSheafHom) =
      0 :=
  cokernel.condition _

/-- The short complex `𝒪_S^⁎ ⟶ 𝒦_S^⁎ ⟶ 𝒦_S^⁎ / 𝒪_S^⁎`. -/
def cartierDivisorShortComplex :
    ShortComplex (Sheaf (Opens.grothendieckTopology S.toTopCat) AddCommGrpCat.{u}) :=
  ShortComplex.mk (Sheaf.unitsAddMap S.toLocallyRingedSpace.toMeromorphicFunctionSheafHom)
    (cokernel.π (Sheaf.unitsAddMap S.toLocallyRingedSpace.toMeromorphicFunctionSheafHom))
    (unitsAddMap_toMeromorphic_comp_π S)

/-- The defining short complex of the Cartier sheaf is the units map followed by its cokernel
projection. -/
theorem cartierDivisorShortComplex_mk :
    cartierDivisorShortComplex S =
      ShortComplex.mk (Sheaf.unitsAddMap S.toLocallyRingedSpace.toMeromorphicFunctionSheafHom)
        (cokernel.π (Sheaf.unitsAddMap S.toLocallyRingedSpace.toMeromorphicFunctionSheafHom))
        (unitsAddMap_toMeromorphic_comp_π S) :=
  rfl

/-- The sequence `0 ⟶ 𝒪_S^⁎ ⟶ 𝒦_S^⁎ ⟶ 𝒦_S^⁎ / 𝒪_S^⁎ ⟶ 0` is short exact. -/
theorem cartierDivisorShortComplex_shortExact :
    (cartierDivisorShortComplex S).ShortExact := sorry

scoped notation "CaDiv(" S ")" => CartierDivisor S

variable {X : Scheme.{u}}

/-- The additive units presheaf of meromorphic functions. -/
def meromorphicUnitsAddPresheaf :
    TopCat.Presheaf AddCommGrpCat.{u} X.toTopCat :=
  (Sheaf.unitsAddSheaf X.toLocallyRingedSpace.meromorphicFunctionSheaf).1

/-- The meromorphic units additive presheaf is the underlying presheaf of the units sheaf. -/
theorem meromorphicUnitsAddPresheaf_eq :
    meromorphicUnitsAddPresheaf =
      (Sheaf.unitsAddSheaf X.toLocallyRingedSpace.meromorphicFunctionSheaf).1 :=
  rfl

variable [HasSheafify (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology X.toTopCat).HasSheafCompose
  (CategoryTheory.forget CommRingCat.{u})]

/-- The additive presheaf underlying the Cartier divisor sheaf. -/
def cartierDivisorAddPresheaf :
    TopCat.Presheaf AddCommGrpCat.{u} X.toTopCat :=
  (cartierDivisorAddSheaf X).1

/-- The Cartier additive presheaf is the underlying presheaf of the Cartier sheaf. -/
theorem cartierDivisorAddPresheaf_eq :
    cartierDivisorAddPresheaf = (cartierDivisorAddSheaf X).1 :=
  rfl

/-- The germ of a Cartier divisor at a point. -/
def cartierGerm (τ : CartierDivisor X) (x : X) :=
  (TopCat.Presheaf.Γgerm
    (cartierDivisorAddPresheaf : TopCat.Presheaf AddCommGrpCat.{u} X.toTopCat) x).hom τ

/-- The germ of a Cartier divisor is the image of the global section under `Γgerm`. -/
theorem cartierGerm_eq (τ : CartierDivisor X) (x : X) :
    cartierGerm τ x =
      (TopCat.Presheaf.Γgerm
        (cartierDivisorAddPresheaf : TopCat.Presheaf AddCommGrpCat.{u} X.toTopCat) x).hom τ :=
  rfl

/-- The stalk map induced by the cokernel projection `𝒦^⁎ ⟶ 𝒦^⁎ / 𝒪^⁎`. -/
def cartierCokernelStalk (x : X) :
    TopCat.Presheaf.stalk
        (meromorphicUnitsAddPresheaf : TopCat.Presheaf AddCommGrpCat.{u} X.toTopCat) x ⟶
      TopCat.Presheaf.stalk
        (cartierDivisorAddPresheaf : TopCat.Presheaf AddCommGrpCat.{u} X.toTopCat) x :=
  (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
    (cokernel.π (Sheaf.unitsAddMap X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom)).hom

/-- The Cartier cokernel on stalks is the stalk map of the sheaf cokernel projection. -/
theorem cartierCokernelStalk_eq (x : X) :
    cartierCokernelStalk x =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        (cokernel.π
          (Sheaf.unitsAddMap X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom)).hom :=
  rfl

/-- The projection from meromorphic-unit germs to Cartier germs is surjective. -/
theorem cartierCokernelStalk_surjective (x : X) :
    Function.Surjective (cartierCokernelStalk x).hom := by
  let F := TopCat.Sheaf.forget AddCommGrpCat.{u} X.toTopCat ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  let q := cokernel.π
    (Sheaf.unitsAddMap X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom)
  have hq : Epi q := coequalizer.π_epi
  haveI : Epi (cartierCokernelStalk x) :=
    @Functor.map_epi _ _ _ _ F inferInstance _ _ q hq
  exact (AddCommGrpCat.epi_iff_surjective _).mp inferInstance

/-! The stalk projection is used as the actual cokernel projection below.  Keeping this
comparison next to the Cartier construction prevents downstream definitions from choosing a
representative of a Cartier germ. -/

/-- The stalk of the additive-units map. -/
noncomputable def unitsAddMapStalk (x : X) :=
  (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
    (Sheaf.unitsAddMap X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom).hom

/-- The stalk units map followed by the Cartier projection is zero. -/
theorem unitsAddMapStalk_comp_cartierCokernelStalk (x : X) :
    unitsAddMapStalk x ≫ cartierCokernelStalk x = 0 := by
  let F := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  have h := congrArg (fun k => k.hom)
    (unitsAddMap_toMeromorphic_comp_π X)
  change F.map (Sheaf.unitsAddMap X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom).hom ≫
      F.map (cokernel.π (Sheaf.unitsAddMap X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom)).hom = 0
  rw [← F.map_comp]
  have h' :
      (Sheaf.unitsAddMap X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom).hom ≫
          (cokernel.π (Sheaf.unitsAddMap X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom)).hom = 0 := by
    exact h
  have hmap := congrArg (fun k => F.map k) h'
  calc
    F.map ((Sheaf.unitsAddMap X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom).hom ≫
        (cokernel.π (Sheaf.unitsAddMap X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom)).hom) =
        F.map 0 := hmap
    _ = 0 := Functor.map_zero F _ _

/-- The canonical map from the cokernel of the stalk units map to the Cartier germ stalk. -/
noncomputable def cartierCokernelStalkComparison (x : X) :
    cokernel (unitsAddMapStalk x) ⟶
      TopCat.Presheaf.stalk
        (cartierDivisorAddPresheaf : TopCat.Presheaf AddCommGrpCat.{u} X.toTopCat) x :=
  cokernel.desc (unitsAddMapStalk x) (cartierCokernelStalk x)
    (unitsAddMapStalk_comp_cartierCokernelStalk x)

set_option backward.isDefEq.respectTransparency false in
/-- The stalk cokernel comparison is an isomorphism. -/
theorem cartierCokernelStalkComparison_isIso (x : X) :
    IsIso (cartierCokernelStalkComparison x) := by
  classical
  let F := TopCat.Sheaf.forget AddCommGrpCat.{u} X.toTopCat ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  letI hF : F.PreservesZeroMorphisms := ⟨fun A B ↦ by
    change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (0 : A.1 ⟶ B.1) = 0
    exact Functor.map_zero (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) A.1 B.1⟩
  letI : PreservesColimitsOfShape WalkingParallelPair F :=
    (_root_.stalkSkyscraperSheafAdjunction (C := AddCommGrpCat.{u}) x).leftAdjoint_preservesColimits.preservesColimitsOfShape
  change IsIso (@cokernelComparison _ _ _ _ _
    (Sheaf.unitsAddMap X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom) _ _ _ F hF _ _)
  infer_instance

end AlgebraicGeometry.Scheme
