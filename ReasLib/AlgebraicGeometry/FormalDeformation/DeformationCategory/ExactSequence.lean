module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Prod
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Projections
public import ReasLib.AlgebraicGeometry.FormalDeformation.Differential
public import ReasLib.AlgebraicGeometry.FormalDeformation.RimSchlessinger.Schlessinger
public import ReasLib.AlgebraicGeometry.FormalDeformation.Schlessinger.FiberIsoClass
public import ReasLib.AlgebraicGeometry.FormalDeformation.InfinitesimalAutomorphisms.Unpointed
public import ReasLib.AlgebraicGeometry.FormalDeformation.DeformationCategory.TwoFibreProduct

/-!
# The infinitesimal and tangent exact sequence of a two-fibre product

A cospan of deformation categories has a canonical six-term exact sequence.
Its boundary sends an infinitesimal automorphism to the fibre class obtained
by twisting the comparison of a chosen dual-number pushforward.
-/

-- Public fibre constructions use the private comparison verticality certificate.
set_option backward.privateInPublic true

@[expose] public section

noncomputable section

open CategoryTheory ArtinianLocalAlgCat Functor BasedCategory
open CofiberedCategoryOver.Groupoids
open scoped Bicategory BasedFunctor
open Fiber
open Functor.Chosen
open Limits

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.BasedFunctor

variable {F G H : CofiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u} (ArtinianLocalAlgCat Λ k)}
variable (f : H ⟶ F) (g : G ⟶ F)
variable [IsDeformationCategory F.p] [IsDeformationCategory G.p] [IsDeformationCategory H.p]

/-- The projection functor of the chosen 2-fibre product of `f` and `g`. -/
abbrev apexProjection :=
  CofiberedCategoryOver.Groupoids.p (TwoFibreProduct.apex.{u + 1, u, u + 1, u} f g)

/-- The first `H`-leg of the chosen residue object of `W`, as a residue fibre object. -/
def connectingResidueFstFiber : H.p.Fiber (residue Λ k) :=
  let w0 := chosenResidueFiberObj (apexProjection f g)
  ⟨BasedCategory.PseudoPullback.fstObj w0.1,
    (BasedCategory.PseudoPullback.fiberObj w0.1).fst.2.trans w0.2⟩

/-- The first `H`-leg `y'0` of the chosen dual-number pushforward of `W`. -/
def connectingDualNumberFstFiber : H.p.Fiber (dualNumber Λ k) :=
  let w0' :=
    pushforwardObj (apexProjection f g) (residueToDualNumber Λ k)
      (chosenResidueFiberObj (apexProjection f g))
  ⟨BasedCategory.PseudoPullback.fstObj w0'.1,
    (BasedCategory.PseudoPullback.fiberObj w0'.1).fst.2.trans w0'.2⟩

/-- The second `G`-leg `z'0` of the chosen dual-number pushforward of `W`. -/
def connectingDualNumberSndFiber : G.p.Fiber (dualNumber Λ k) :=
  let w0' :=
    pushforwardObj (apexProjection f g) (residueToDualNumber Λ k)
      (chosenResidueFiberObj (apexProjection f g))
  ⟨BasedCategory.PseudoPullback.sndObj w0'.1,
    (BasedCategory.PseudoPullback.fiberObj w0'.1).snd.2.trans w0'.2⟩

/-- The morphism `f(y0) ⟶ f(y'0)` obtained by applying `f` to the first component of the
chosen dual-number pushforward of `W`. -/
def connectingLegPushforward :
    fiberInclusion.obj
        ((f.hom.fiberFunctor (residue Λ k)).obj (connectingResidueFstFiber f g)) ⟶
      fiberInclusion.obj
        ((f.hom.fiberFunctor (dualNumber Λ k)).obj (connectingDualNumberFstFiber f g)) :=
  f.hom.map
    (BasedCategory.PseudoPullback.fstMap
      (chosenDualNumberHom (apexProjection f g)
        (chosenResidueFiberObj (apexProjection f g))))

/-- The first-leg pushforward `f(y0) ⟶ f(y'0)` is strongly cocartesian over
`residueToDualNumber`. -/
instance instIsStronglyCocartesian_connectingLegPushforward :
    F.p.IsStronglyCocartesian (residueToDualNumber Λ k)
      (connectingLegPushforward f g) := by
  have opLift {R S : ArtinianLocalAlgCat Λ k} {a b : F.total}
      (base : R ⟶ S) (arrow : a ⟶ b) (h : F.p.IsHomLift base arrow) :
      F.p.op.IsHomLift base.op arrow.op := by
    cases h
    exact IsHomLift.map F.p.op _
  have unopLift {R S : (ArtinianLocalAlgCat Λ k)ᵒᵖ} {a b : F.totalᵒᵖ}
      (base : R ⟶ S) (arrow : a ⟶ b) (h : F.p.op.IsHomLift base arrow) :
      F.p.IsHomLift base.unop arrow.unop := by
    cases h
    exact IsHomLift.map F.p _
  have hLift : F.p.IsHomLift (residueToDualNumber Λ k)
      (connectingLegPushforward f g) := by
    let φ := BasedCategory.PseudoPullback.fst f.hom g.hom ⋙ f.hom
    change F.p.IsHomLift (residueToDualNumber Λ k)
      (φ.map (chosenDualNumberHom (apexProjection f g)
        (chosenResidueFiberObj (apexProjection f g))))
    letI : (BasedCategory.PseudoPullback f.hom g.hom).p.IsHomLift
        (residueToDualNumber Λ k)
        (chosenDualNumberHom (apexProjection f g)
          (chosenResidueFiberObj (apexProjection f g))) :=
      (instIsStronglyCocartesian_chosenDualNumberHom (apexProjection f g)
        (chosenResidueFiberObj (apexProjection f g))).toIsHomLift
    exact BasedFunctor.preserves_isHomLift φ _ _
  have cartesian_of_lift {R S : (ArtinianLocalAlgCat Λ k)ᵒᵖ}
      {a b : F.totalᵒᵖ} {base : R ⟶ S} {arrow : a ⟶ b}
      (h : F.p.op.IsHomLift base arrow) : F.p.op.IsStronglyCartesian base arrow := by
    cases h
    infer_instance
  have hCart : F.p.op.IsStronglyCartesian (residueToDualNumber Λ k).op
      (connectingLegPushforward f g).op := by
    exact cartesian_of_lift (opLift _ _ hLift)
  refine { toIsHomLift := hLift, universal_property' := ?_ }
  intro target base arrow arrowLift
  have oppositeLift : F.p.op.IsHomLift
      (base.op ≫ (residueToDualNumber Λ k).op) arrow.op := by
    simpa only [op_comp] using opLift _ _ arrowLift
  obtain ⟨factor, ⟨factorLift, factorization⟩, uniqueness⟩ :=
    @IsStronglyCartesian.universal_property' _ _ _ _ F.p.op _ _ _ _
      (residueToDualNumber Λ k).op (connectingLegPushforward f g).op hCart
      (Opposite.op target) base.op arrow.op oppositeLift
  refine ⟨factor.unop, ⟨unopLift _ _ factorLift, ?_⟩, ?_⟩
  · exact congrArg Quiver.Hom.unop factorization
  · intro candidate candidateProperty
    apply Quiver.Hom.op_inj
    exact uniqueness candidate.op
      ⟨opLift _ _ candidateProperty.1, congrArg Quiver.Hom.op candidateProperty.2⟩

/-- The original comparison `c' : f(y'0) ≅ g(z'0)` of the chosen dual-number pushforward of
`W` is vertical over the identity of `dualNumber`. -/
private theorem connectingComparison_isHomLift :
    F.p.IsHomLift (𝟙 (dualNumber Λ k))
      (BasedCategory.PseudoPullback.comparisonIsoApp
        (pushforwardObj (apexProjection f g) (residueToDualNumber Λ k)
          (chosenResidueFiberObj (apexProjection f g))).1).hom := by
  let w := pushforwardObj (apexProjection f g) (residueToDualNumber Λ k)
    (chosenResidueFiberObj (apexProjection f g))
  have h := BasedCategory.PseudoPullback.comparisonIsoApp.hom.isHomLift w.1
  change F.p.IsHomLift (𝟙 ((apexProjection f g).obj w.1))
    (BasedCategory.PseudoPullback.comparisonIsoApp w.1).hom at h
  rw [w.2] at h
  exact h

/-- The original comparison `c'` of the chosen dual-number pushforward of `W`, as a fibre
isomorphism `f(y'0) ≅ g(z'0)`. -/
def connectingComparison :
    (f.hom.fiberFunctor (dualNumber Λ k)).obj (connectingDualNumberFstFiber f g) ≅
      (g.hom.fiberFunctor (dualNumber Λ k)).obj (connectingDualNumberSndFiber f g) :=
  Fiber.isoMk
    (BasedCategory.PseudoPullback.comparisonIsoApp
      (pushforwardObj (apexProjection f g) (residueToDualNumber Λ k)
        (chosenResidueFiberObj (apexProjection f g))).1)
    (connectingComparison_isHomLift f g)

/-- An infinitesimal automorphism of `F`, transported to an automorphism of the `F`-leg
`f(y'0)` of the chosen dual-number pushforward of `W`. -/
def connectingAut (α : infinitesimalAutomorphisms F.p) :
    Aut ((f.hom.fiberFunctor (dualNumber Λ k)).obj (connectingDualNumberFstFiber f g)) :=
  (infinitesimalAutomorphismsEquivAt F.p
      ((f.hom.fiberFunctor (residue Λ k)).obj (connectingResidueFstFiber f g))
      ((f.hom.fiberFunctor (dualNumber Λ k)).obj (connectingDualNumberFstFiber f g))
      (connectingLegPushforward f g) α).val

/-- The dual-number fibre object of `W` with legs `y'0 = fstObj` and `z'0 = sndObj` of the
chosen dual-number pushforward, and with comparison `c' ∘ α ∘ b'` under the normalization
`b' = 𝟙` and `x'0 = f(y'0)`, i.e. the transported automorphism of the `F`-leg followed by
the original comparison `c'`. -/
def connectingObj (α : infinitesimalAutomorphisms F.p) :
    (apexProjection f g).Fiber (dualNumber Λ k) :=
  ⟨BasedCategory.PseudoPullback.mk f.hom g.hom (dualNumber Λ k)
      ⟨connectingDualNumberFstFiber f g, connectingDualNumberSndFiber f g,
        connectingAut f g α ≪≫ connectingComparison f g⟩, rfl⟩

/-- The connecting map `δ : Inf(F) ⟶ T W` sending an infinitesimal automorphism of `F` to the
isomorphism class of `connectingObj`. -/
def connecting (α : infinitesimalAutomorphisms F.p) :
    (fiberIsoClassFunctor (apexProjection f g)).obj (dualNumber Λ k) :=
  Quotient.mk'' (connectingObj f g α)

/-- `connecting α` is the dual-number fibre class of the object with legs `fstObj`/`sndObj`
of the chosen dual-number pushforward of `W` and comparison `α.hom ≫ c'`, where `c'` is the
original comparison of that pushforward (normalization `b' = 𝟙`, `x'0 = f(y'0)`). -/
theorem connecting_mk (α : infinitesimalAutomorphisms F.p) :
    connecting f g α = Quotient.mk'' (connectingObj f g α) ∧
      BasedCategory.PseudoPullback.fstObj (connectingObj f g α).1 =
        (connectingDualNumberFstFiber f g).1 ∧
      BasedCategory.PseudoPullback.sndObj (connectingObj f g α).1 =
        (connectingDualNumberSndFiber f g).1 ∧
      BasedCategory.PseudoPullback.comparison (connectingObj f g α).1 =
        fiberInclusion.map (connectingAut f g α).hom ≫
          BasedCategory.PseudoPullback.comparison
            (pushforwardObj (apexProjection f g) (residueToDualNumber Λ k)
              (chosenResidueFiberObj (apexProjection f g))).1 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The connecting map is `k`-linear. -/
theorem isLinearMap_connecting : IsLinearMap k (connecting f g) := sorry

/-- The bundled `k`-linear connecting map `Inf(F) ⟶ T W`. -/
def connectingLinearMap :
    infinitesimalAutomorphisms F.p →ₗ[k]
      (fiberIsoClassFunctor (apexProjection f g)).obj (dualNumber Λ k) :=
  IsLinearMap.mk' (connecting f g) (isLinearMap_connecting f g)

/-- The underlying function of `connectingLinearMap` is `connecting`. -/
theorem connectingLinearMap_apply (α : infinitesimalAutomorphisms F.p) :
    connectingLinearMap f g α = connecting f g α := rfl

/-- The map `Inf(W) ⟶ Inf(H) × Inf(G)` induced by the two projections of the 2-fibre product. -/
def infProdLinearMap :
    infinitesimalAutomorphisms (apexProjection f g) →ₗ[k]
      infinitesimalAutomorphisms H.p × infinitesimalAutomorphisms G.p :=
  LinearMap.prod
    (mapInfinitesimalAutomorphismsLinearMap
      (CofiberedCategoryOver.Groupoids.toBasedFunctor (TwoFibreProduct.fst.{u + 1, u, u + 1, u} f g)))
    (mapInfinitesimalAutomorphismsLinearMap
      (CofiberedCategoryOver.Groupoids.toBasedFunctor (TwoFibreProduct.snd.{u + 1, u, u + 1, u} f g)))

/-- `infProdLinearMap` is the pair of unpointed infinitesimal maps of the two projections. -/
theorem infProdLinearMap_apply (α : infinitesimalAutomorphisms (apexProjection f g)) :
    infProdLinearMap f g α =
      (mapInfinitesimalAutomorphisms
        (CofiberedCategoryOver.Groupoids.toBasedFunctor (TwoFibreProduct.fst.{u + 1, u, u + 1, u} f g)) α,
        mapInfinitesimalAutomorphisms
          (CofiberedCategoryOver.Groupoids.toBasedFunctor (TwoFibreProduct.snd.{u + 1, u, u + 1, u} f g)) α) := rfl

/-- The difference map `Inf(H) × Inf(G) ⟶ Inf(F)`, sending `(β, γ)` to `Inf(f)(β) - Inf(g)(γ)`. -/
def infDiffLinearMap :
    infinitesimalAutomorphisms H.p × infinitesimalAutomorphisms G.p →ₗ[k]
      infinitesimalAutomorphisms F.p :=
  LinearMap.coprod
    (mapInfinitesimalAutomorphismsLinearMap (CofiberedCategoryOver.Groupoids.toBasedFunctor f))
    (-mapInfinitesimalAutomorphismsLinearMap (CofiberedCategoryOver.Groupoids.toBasedFunctor g))

/-- `infDiffLinearMap` evaluates as `Inf(f)(β) - Inf(g)(γ)`. -/
theorem infDiffLinearMap_apply (β : infinitesimalAutomorphisms H.p)
    (γ : infinitesimalAutomorphisms G.p) :
    infDiffLinearMap f g (β, γ) =
      mapInfinitesimalAutomorphisms (CofiberedCategoryOver.Groupoids.toBasedFunctor f) β -
        mapInfinitesimalAutomorphisms (CofiberedCategoryOver.Groupoids.toBasedFunctor g) γ := by
  exact (sub_eq_add_neg
    (mapInfinitesimalAutomorphisms (CofiberedCategoryOver.Groupoids.toBasedFunctor f) β)
    (mapInfinitesimalAutomorphisms (CofiberedCategoryOver.Groupoids.toBasedFunctor g) γ)).symm

/-- The differential `T W ⟶ T H × T G` of the two projections of the 2-fibre product. -/
def tangentProdLinearMap :
    (fiberIsoClassFunctor (apexProjection f g)).obj (dualNumber Λ k) →ₗ[k]
      (fiberIsoClassFunctor H.p).obj (dualNumber Λ k) ×
        (fiberIsoClassFunctor G.p).obj (dualNumber Λ k) :=
  LinearMap.prod
    (differentialLinearMap
      (CofiberedCategoryOver.Groupoids.toBasedFunctor (TwoFibreProduct.fst.{u + 1, u, u + 1, u} f g)))
    (differentialLinearMap
      (CofiberedCategoryOver.Groupoids.toBasedFunctor (TwoFibreProduct.snd.{u + 1, u, u + 1, u} f g)))

/-- `tangentProdLinearMap` is the pair of differentials of the two projections. -/
theorem tangentProdLinearMap_apply
    (x : (fiberIsoClassFunctor (apexProjection f g)).obj (dualNumber Λ k)) :
    tangentProdLinearMap f g x =
      (differential
        (CofiberedCategoryOver.Groupoids.toBasedFunctor (TwoFibreProduct.fst.{u + 1, u, u + 1, u} f g)) x,
        differential
          (CofiberedCategoryOver.Groupoids.toBasedFunctor (TwoFibreProduct.snd.{u + 1, u, u + 1, u} f g)) x) := rfl

/-- The difference of differentials `T H × T G ⟶ T F`, sending `(y, z)` to `df(y) - dg(z)`. -/
def tangentDiffLinearMap :
    (fiberIsoClassFunctor H.p).obj (dualNumber Λ k) ×
        (fiberIsoClassFunctor G.p).obj (dualNumber Λ k) →ₗ[k]
      (fiberIsoClassFunctor F.p).obj (dualNumber Λ k) :=
  LinearMap.coprod
    (differentialLinearMap (CofiberedCategoryOver.Groupoids.toBasedFunctor f))
    (-differentialLinearMap (CofiberedCategoryOver.Groupoids.toBasedFunctor g))

/-- `tangentDiffLinearMap` evaluates as `df(y) - dg(z)`. -/
theorem tangentDiffLinearMap_apply
    (y : (fiberIsoClassFunctor H.p).obj (dualNumber Λ k))
    (z : (fiberIsoClassFunctor G.p).obj (dualNumber Λ k)) :
    tangentDiffLinearMap f g (y, z) =
      Sub.sub (α := (fiberIsoClassFunctor F.p).obj (dualNumber Λ k))
        (differential (CofiberedCategoryOver.Groupoids.toBasedFunctor f) y)
        (differential (CofiberedCategoryOver.Groupoids.toBasedFunctor g) z) := by
  exact (sub_eq_add_neg (G := (fiberIsoClassFunctor F.p).obj (dualNumber Λ k))
    (differential (CofiberedCategoryOver.Groupoids.toBasedFunctor f) y)
    (differential (CofiberedCategoryOver.Groupoids.toBasedFunctor g) z)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The first nonzero map of the six-term sequence is injective. -/
theorem infProdLinearMap_injective : Function.Injective (infProdLinearMap f g) := by
  let w0 := chosenResidueFiberObj (apexProjection f g)
  let w0' := pushforwardObj (apexProjection f g) (residueToDualNumber Λ k) w0
  let ψ := chosenDualNumberHom (apexProjection f g) w0
  let e := infinitesimalAutomorphismsEquivAt (apexProjection f g) w0 w0' ψ
  intro α β h
  rw [infProdLinearMap_apply, infProdLinearMap_apply] at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have mapEq {T : CofiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u}
      (ArtinianLocalAlgCat Λ k)} [IsDeformationCategory T.p]
      (φ : BasedCategory.ofFunctor (apexProjection f g) ⥤ᵇ BasedCategory.ofFunctor T.p)
      (heq : mapInfinitesimalAutomorphisms φ α = mapInfinitesimalAutomorphisms φ β) :
      mapAut w0' (φ.fiberFunctor (dualNumber Λ k)) (e α).val =
        mapAut w0' (φ.fiberFunctor (dualNumber Λ k)) (e β).val := by
    let equivAt := infinitesimalAutomorphismsEquivAt T.p
      ((φ.fiberFunctor (residue Λ k)).obj w0)
      ((φ.fiberFunctor (dualNumber Λ k)).obj w0')
    let eT := @equivAt (mapPushforward φ ψ) (mapPushforward_isStronglyCocartesian φ ψ)
    have heq' : infAutLinearMap φ ψ (e α) = infAutLinearMap φ ψ (e β) :=
      eT.symm.injective heq
    exact congrArg Subtype.val heq'
  have hfst := mapEq (T := H)
    (CofiberedCategoryOver.Groupoids.toBasedFunctor
      (TwoFibreProduct.fst.{u + 1, u, u + 1, u} f g)) h1
  have hsnd := mapEq (T := G)
    (CofiberedCategoryOver.Groupoids.toBasedFunctor
      (TwoFibreProduct.snd.{u + 1, u, u + 1, u} f g)) h2
  apply e.injective
  apply Subtype.ext
  apply Iso.ext
  apply Fiber.hom_ext
  apply BasedCategory.PseudoPullback.hom_ext
  · exact congrArg (fun a => a.hom.val) hfst
  · exact congrArg (fun a => a.hom.val) hsnd

/-- Exactness of the six-term sequence at `Inf(H) × Inf(G)`. -/
theorem exact_infProd_infDiff : Function.Exact (infProdLinearMap f g) (infDiffLinearMap f g) :=
  sorry

/-- Exactness of the six-term sequence at `Inf(F)`. -/
theorem exact_infDiff_connecting :
    Function.Exact (infDiffLinearMap f g) (connectingLinearMap f g) := sorry

set_option backward.isDefEq.respectTransparency false in
/-- Exactness of the six-term sequence at `T W`. -/
theorem exact_connecting_tangentProd :
    Function.Exact (connectingLinearMap f g) (tangentProdLinearMap f g) := by
  let w0 := chosenResidueFiberObj (apexProjection f g)
  let w0' := pushforwardObj (apexProjection f g) (residueToDualNumber Λ k) w0
  have hw0' : (Quotient.mk'' w0' : (fiberIsoClassFunctor (apexProjection f g)).obj (dualNumber Λ k)) =
      zeroFiberDualTangent (apexProjection f g) := by
    change Quotient.mk'' w0' =
      (fiberIsoClassFunctor (apexProjection f g)).map (residueToDualNumber Λ k) (fiberResidueClass (apexProjection f g))
    rw [← fiberResidueClass_spec (apexProjection f g) (Quotient.mk'' w0)]
    exact (fiberIsoClassFunctor.map_eq_of_isHomLift (apexProjection f g) (residueToDualNumber Λ k)
      (chosenDualNumberHom (apexProjection f g) w0)).symm
  have hlegs :
      (Quotient.mk'' (connectingDualNumberFstFiber f g),
        Quotient.mk'' (connectingDualNumberSndFiber f g)) =
      (0 : (fiberIsoClassFunctor H.p).obj (dualNumber Λ k) ×
        (fiberIsoClassFunctor G.p).obj (dualNumber Λ k)) := by
    exact (congrArg (tangentProdLinearMap f g) hw0').trans (map_zero (tangentProdLinearMap f g))
  intro w
  constructor
  · refine Quotient.inductionOn w (fun w ↦ ?_)
    intro hw
    obtain ⟨t, rfl⟩ : ∃ t : Limits.CategoricalPullback
        (f.hom.fiberFunctor (dualNumber Λ k)) (g.hom.fiberFunctor (dualNumber Λ k)),
        w = (⟨BasedCategory.PseudoPullback.mk f.hom g.hom (dualNumber Λ k) t, rfl⟩ :
          (apexProjection f g).Fiber (dualNumber Λ k)) := by
      rcases w with ⟨⟨A, t⟩, hbase⟩
      change A = dualNumber Λ k at hbase
      subst A
      exact ⟨t, rfl⟩
    let w : (apexProjection f g).Fiber (dualNumber Λ k) :=
      ⟨BasedCategory.PseudoPullback.mk f.hom g.hom (dualNumber Λ k) t, rfl⟩
    let y := ((BasedCategory.PseudoPullback.fst f.hom g.hom).fiberFunctor
      (dualNumber Λ k)).obj w
    let z := ((BasedCategory.PseudoPullback.snd f.hom g.hom).fiberFunctor
      (dualNumber Λ k)).obj w
    obtain ⟨hy0, hz0⟩ := Prod.mk.inj hlegs
    have hwlegs := hw
    rw [tangentProdLinearMap_apply] at hwlegs
    obtain ⟨hyw, hzw⟩ := Prod.mk.inj hwlegs
    have hy : Quotient.mk'' (connectingDualNumberFstFiber f g) = Quotient.mk'' y :=
      hy0.trans hyw.symm
    have hz : Quotient.mk'' (connectingDualNumberSndFiber f g) = Quotient.mk'' z :=
      hz0.trans hzw.symm
    obtain ⟨a⟩ := Quotient.exact hy
    obtain ⟨b⟩ := Quotient.exact hz
    let c : (f.hom.fiberFunctor (dualNumber Λ k)).obj y ≅
        (g.hom.fiberFunctor (dualNumber Λ k)).obj z :=
      (BasedNatIso.fiber (BasedCategory.PseudoPullback.comparisonIso f.hom g.hom)
        (dualNumber Λ k)).app w
    let aut := (f.hom.fiberFunctor (dualNumber Λ k)).mapIso a ≪≫ c ≪≫
      ((g.hom.fiberFunctor (dualNumber Λ k)).mapIso b).symm ≪≫
      (connectingComparison f g).symm
    let e := (infinitesimalAutomorphismsEquivAt F.p
      ((f.hom.fiberFunctor (residue Λ k)).obj (connectingResidueFstFiber f g))
      ((f.hom.fiberFunctor (dualNumber Λ k)).obj (connectingDualNumberFstFiber f g))
      (connectingLegPushforward f g)).trans
        (infinitesimalAutomorphismsAtMulEquivAut F.p
          ((f.hom.fiberFunctor (residue Λ k)).obj (connectingResidueFstFiber f g))
          ((f.hom.fiberFunctor (dualNumber Λ k)).obj (connectingDualNumberFstFiber f g))
          (connectingLegPushforward f g))
    obtain ⟨α, hα⟩ := e.surjective aut
    have hα' : connectingAut f g α = aut := hα
    have sq : CommSq (f.hom.map a.hom.val)
        (BasedCategory.PseudoPullback.comparison (connectingObj f g α).val)
        (BasedCategory.PseudoPullback.comparison w.val) (g.hom.map b.hom.val) := by
      constructor
      have eqFiber :
          (f.hom.fiberFunctor (dualNumber Λ k)).map a.hom ≫ c.hom =
          ((connectingAut f g α).hom ≫ (connectingComparison f g).hom) ≫
            (g.hom.fiberFunctor (dualNumber Λ k)).map b.hom := by
        rw [hα']
        simp [aut, Category.assoc]
      exact congrArg Subtype.val eqFiber
    let m : (connectingObj f g α).val ⟶ w.val :=
      BasedCategory.PseudoPullback.Hom.mk (𝟙 (dualNumber Λ k)) a.hom.val a.hom.property
        b.hom.val b.hom.property sq
    have hm : (apexProjection f g).IsHomLift (𝟙 (dualNumber Λ k)) m := by
      exact .map m
    let mf : connectingObj f g α ⟶ w := ⟨m, hm⟩
    let fa := (fiberInclusion : F.p.Fiber (dualNumber Λ k) ⥤ F.total).mapIso
      ((f.hom.fiberFunctor (dualNumber Λ k)).mapIso a)
    let gb := (fiberInclusion : F.p.Fiber (dualNumber Λ k) ⥤ F.total).mapIso
      ((g.hom.fiberFunctor (dualNumber Λ k)).mapIso b)
    have sqinv : CommSq (f.hom.map a.inv.val)
        (BasedCategory.PseudoPullback.comparison w.val)
        (BasedCategory.PseudoPullback.comparison (connectingObj f g α).val)
        (g.hom.map b.inv.val) := CommSq.horiz_inv (f := fa) (i := gb) sq
    let n : w.val ⟶ (connectingObj f g α).val :=
      BasedCategory.PseudoPullback.Hom.mk (𝟙 (dualNumber Λ k)) a.inv.val a.inv.property
        b.inv.val b.inv.property sqinv
    let nf : w ⟶ connectingObj f g α := ⟨n, .map n⟩
    refine ⟨α, Quotient.sound ⟨
      { hom := mf
        inv := nf
        hom_inv_id := ?_
        inv_hom_id := ?_ }⟩⟩
    · apply Fiber.hom_ext
      apply BasedCategory.PseudoPullback.hom_ext
      · exact congrArg Subtype.val a.hom_inv_id
      · exact congrArg Subtype.val b.hom_inv_id
    · apply Fiber.hom_ext
      apply BasedCategory.PseudoPullback.hom_ext
      · exact congrArg Subtype.val a.inv_hom_id
      · exact congrArg Subtype.val b.inv_hom_id
  · rintro ⟨α, rfl⟩
    exact hlegs

set_option backward.isDefEq.respectTransparency false in
/-- Exactness of the six-term sequence at `T H × T G`. -/
theorem exact_tangentProd_tangentDiff :
    Function.Exact (tangentProdLinearMap f g) (tangentDiffLinearMap f g) := by
  rintro ⟨y, z⟩
  rw [tangentDiffLinearMap_apply]
  erw [sub_eq_zero (G := (fiberIsoClassFunctor F.p).obj (dualNumber Λ k))]
  constructor
  · intro h
    obtain ⟨y, rfl⟩ := Quotient.exists_rep y
    obtain ⟨z, rfl⟩ := Quotient.exists_rep z
    change Quotient.mk'' ((f.hom.fiberFunctor (dualNumber Λ k)).obj y) =
      Quotient.mk'' ((g.hom.fiberFunctor (dualNumber Λ k)).obj z) at h
    obtain ⟨e⟩ := Quotient.exact h
    let w : (apexProjection f g).Fiber (dualNumber Λ k) :=
      ⟨BasedCategory.PseudoPullback.mk f.hom g.hom (dualNumber Λ k) ⟨y, z, e⟩, rfl⟩
    exact ⟨Quotient.mk'' w, rfl⟩
  · rintro ⟨w, hw⟩
    rw [tangentProdLinearMap_apply] at hw
    rcases Prod.mk.inj hw with ⟨rfl, rfl⟩
    refine Quotient.inductionOn w (fun w ↦ ?_)
    exact Quotient.sound ⟨(BasedNatIso.fiber
      (BasedCategory.PseudoPullback.comparisonIso f.hom g.hom)
      (dualNumber Λ k)).app w⟩

/-- For a cospan of deformation categories, the canonical six-term infinitesimal and
tangent sequence is exact, with injective first map. -/
theorem infTangentSequence_exact
    {F G H : CofiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u} (ArtinianLocalAlgCat Λ k)}
    (f : H ⟶ F) (g : G ⟶ F)
    [IsDeformationCategory F.p] [IsDeformationCategory G.p] [IsDeformationCategory H.p] :
    Function.Injective (infProdLinearMap f g) ∧
      Function.Exact (infProdLinearMap f g) (infDiffLinearMap f g) ∧
      Function.Exact (infDiffLinearMap f g) (connectingLinearMap f g) ∧
      Function.Exact (connectingLinearMap f g) (tangentProdLinearMap f g) ∧
      Function.Exact (tangentProdLinearMap f g) (tangentDiffLinearMap f g) :=
  ⟨infProdLinearMap_injective f g, exact_infProd_infDiff f g,
    exact_infDiff_connecting f g, exact_connecting_tangentProd f g,
    exact_tangentProd_tangentDiff f g⟩

end CategoryTheory.BasedFunctor
