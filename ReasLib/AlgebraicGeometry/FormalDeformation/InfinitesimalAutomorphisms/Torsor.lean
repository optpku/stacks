module

public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import ReasLib.AlgebraicGeometry.FormalDeformation.InfinitesimalAutomorphisms.TangentComparison
public import ReasLib.AlgebraicGeometry.FormalDeformation.InfinitesimalAutomorphisms.Module
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.SelfPullbackComparison

/-!
# Free transitive Aut-fibre action of `Inf_{x0}(F) ⊗[k] I`

If `p` is cofibered in groupoids and satisfies (RS), and `φ : x' ⟶ x` lies over a
surjection `f : A' ⟶ A` whose kernel `I` is annihilated by `m_{A'}`, the composite
of the automorphism-functor (RS) comparison, `selfPullbackIso`, and the square-zero
pullback yields an action of the identity fibre of `autFunctor` at `k[I]` on
`Inf(x'/x)`. Transporting along the tensor comparison identifies the acting group
with `Inf_{x0}(F) ⊗[k] I`.
-/

@[expose] public section

noncomputable section

open CategoryTheory hiding Linear
open CategoryTheory.Limits
open Functor Fiber Chosen ArtinianLocalAlgCat IsLocalRing
open scoped TensorProduct
open scoped Module.CommOpposite

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]
variable {p : F ⥤ ArtinianLocalAlgCat Λ k} [HasRimSchlessinger p]
variable {A' A : ArtinianLocalAlgCat Λ k}

namespace CategoryTheory.Functor

variable (f : A' ⟶ A)
variable (hI : maximalIdeal A'.carrier * RingHom.ker f.hom.toRingHom = ⊥)

/-- The identity object `A' → A'` of `Under (p.obj x')`. -/
def infAutIdUnder (x' : p.Fiber A') : Under (p.obj (fiberInclusion.obj x')) :=
  Under.mk (𝟙 (p.obj (fiberInclusion.obj x')))

/-- The object `A' → A` of `Under (p.obj x')` associated to `f`. -/
def infAutBaseUnder (x' : p.Fiber A') : Under (p.obj (fiberInclusion.obj x')) :=
  Under.mk (eqToHom x'.property ≫ f)

/-- The object `A' → A' ×_A A'` of `Under (p.obj x')`, via the diagonal. -/
def infAutSelfPullbackUnder (x' : p.Fiber A') :
    Under (p.obj (fiberInclusion.obj x')) :=
  Under.mk (eqToHom x'.property ≫ selfPullbackDiagonal f)

/-- The object `A' → A' ×_k k[I]` of `Under (p.obj x')`, via the canonical section. -/
def infAutSquareZeroPullbackUnder (x' : p.Fiber A') :
    Under (p.obj (fiberInclusion.obj x')) :=
  Under.mk (eqToHom x'.property ≫ squareZeroPullbackSection A' (kerModule f hI))

/-- The object `A' → k[I]` of `Under (p.obj x')`. -/
def infAutSquareZeroUnder (x' : p.Fiber A') :
    Under (p.obj (fiberInclusion.obj x')) :=
  Under.mk (toResidue (p.obj (fiberInclusion.obj x')) ≫ residueToSquareZero (kerModule f hI))

/-- The restriction `(A' → A') ⟶ (A' → A)` in `Under (p.obj x')`. -/
def infAutIdToBase (x' : p.Fiber A') :
    infAutIdUnder x' ⟶ infAutBaseUnder f x' :=
  Under.homMk (eqToHom x'.property ≫ f) sorry

/-- The first projection `(A' → A' ×_A A') ⟶ (A' → A')` in `Under (p.obj x')`. -/
def infAutSelfPullbackFstUnder (x' : p.Fiber A') :
    infAutSelfPullbackUnder f x' ⟶ infAutIdUnder x' :=
  Under.homMk (selfPullbackFst f ≫ eqToHom x'.property.symm) sorry

/-- The second projection `(A' → A' ×_A A') ⟶ (A' → A')` in `Under (p.obj x')`. -/
def infAutSelfPullbackSndUnder (x' : p.Fiber A') :
    infAutSelfPullbackUnder f x' ⟶ infAutIdUnder x' :=
  Under.homMk (selfPullbackSnd f ≫ eqToHom x'.property.symm) sorry

/-- The structure map `(A' → A' ×_A A') ⟶ (A' → A)` in `Under (p.obj x')`. -/
def infAutSelfPullbackToBase (x' : p.Fiber A') :
    infAutSelfPullbackUnder f x' ⟶ infAutBaseUnder f x' :=
  Under.homMk (selfPullbackToBase f) sorry

/-- The first projection `(A' → A' ×_k k[I]) ⟶ (A' → A')` in `Under (p.obj x')`. -/
def infAutSquareZeroPullbackFstUnder (x' : p.Fiber A') :
    infAutSquareZeroPullbackUnder f hI x' ⟶ infAutIdUnder x' :=
  Under.homMk (squareZeroPullbackFst A' (kerModule f hI) ≫ eqToHom x'.property.symm) sorry

/-- The second projection `(A' → A' ×_k k[I]) ⟶ (A' → k[I])` in `Under (p.obj x')`. -/
def infAutSquareZeroPullbackSndUnder (x' : p.Fiber A') :
    infAutSquareZeroPullbackUnder f hI x' ⟶ infAutSquareZeroUnder f hI x' :=
  Under.homMk (squareZeroPullbackSnd A' (kerModule f hI)) sorry

/-- The restriction `(A' → k[I]) ⟶ (A' → k)` in `Under (p.obj x')`. -/
def infAutSquareZeroToResidueUnder (x' : p.Fiber A') :
    infAutSquareZeroUnder f hI x' ⟶ residueUnder (p.obj (fiberInclusion.obj x')) :=
  Under.homMk (squareZeroToResidue Λ k (kerModule f hI)) sorry

/-- The Under-isomorphism `A' ×_A A' ≅ A' ×_k k[I]` induced by `selfPullbackIso`. -/
def infAutSelfPullbackIsoUnder (x' : p.Fiber A') :
    infAutSelfPullbackUnder f x' ≅ infAutSquareZeroPullbackUnder f hI x' :=
  Under.isoMk (selfPullbackIso f hI) sorry

/-- The self-product square of `f` in `Under (p.obj x')` is a pullback. -/
private theorem isPullback_infAutSelfPullbackUnder (x' : p.Fiber A') :
    IsPullback (infAutSelfPullbackFstUnder f x') (infAutSelfPullbackSndUnder f x')
      (infAutIdToBase f x') (infAutIdToBase f x') := sorry

/-- The underlying algebra map of `infAutIdToBase` is surjective. -/
private theorem infAutIdToBase_surjective (hf : Function.Surjective f.hom) (x' : p.Fiber A') :
    Function.Surjective (infAutIdToBase f x').right.hom := sorry

/-- Identity fibre of `autFunctor p x` along an under-morphism. -/
def autIdFiber (x : F) {U V : Under (p.obj x)} (φ : U ⟶ V) :
    Subgroup (Aut (pushforwardObj p U.hom (ofObj p x))) := by
  let S : Set (Aut (pushforwardObj p U.hom (ofObj p x))) :=
    {α | pushforwardAut p φ (ofObj p x) α = 1}
  have laws : (∀ {α β}, α ∈ S → β ∈ S → α * β ∈ S) ∧
      (1 ∈ S) ∧ (∀ {α}, α ∈ S → α⁻¹ ∈ S) := sorry
  exact {
    carrier := S, mul_mem' := laws.1, one_mem' := laws.2.1,
    inv_mem' := laws.2.2 }

/-- Membership in `autIdFiber` is the identity-fibre condition for `pushforwardAut`. -/
theorem mem_autIdFiber (x : F) {U V : Under (p.obj x)} (φ : U ⟶ V)
    (α : Aut (pushforwardObj p U.hom (ofObj p x))) :
    α ∈ autIdFiber x φ ↔
      pushforwardAut p φ (ofObj p x) α =
        (1 : Aut (pushforwardObj p V.hom (ofObj p x))) := Iff.rfl

/-- Identity fibre of `autFunctor` along `A' → k[I] ⟶ k`, as `Lift(id, k[I])`. -/
def idAutSquareZero (x' : p.Fiber A') :
    Subgroup
      (Aut (pushforwardObj p (infAutSquareZeroUnder f hI x').hom
        (ofObj p (fiberInclusion.obj x')))) :=
  autIdFiber (fiberInclusion.obj x') (infAutSquareZeroToResidueUnder f hI x')

/-- Membership in `idAutSquareZero` is the identity-fibre condition along
`infAutSquareZeroToResidueUnder`. -/
theorem mem_idAutSquareZero (x' : p.Fiber A')
    (α : Aut (pushforwardObj p (infAutSquareZeroUnder f hI x').hom
      (ofObj p (fiberInclusion.obj x')))) :
    α ∈ idAutSquareZero f hI x' ↔
      α ∈ autIdFiber (fiberInclusion.obj x') (infAutSquareZeroToResidueUnder f hI x') :=
  Iff.rfl

/-- Addition on `idAutSquareZero` is composition in `Aut`. -/
instance instAdd_idAutSquareZero (x' : p.Fiber A') :
    Add (idAutSquareZero f hI x') where
  add α β := α * β

/-- Zero in `idAutSquareZero` is the identity automorphism. -/
instance instZero_idAutSquareZero (x' : p.Fiber A') :
    Zero (idAutSquareZero f hI x') where
  zero := 1

/-- Negation on `idAutSquareZero` is inversion in `Aut`. -/
instance instNeg_idAutSquareZero (x' : p.Fiber A') :
    Neg (idAutSquareZero f hI x') where
  neg α := α⁻¹

/-- The Under-endomorphism of `A' → k[I]` induced by scaling `I` by `r`. -/
def infAutSquareZeroSMulUnder (x' : p.Fiber A') (r : k) :
    infAutSquareZeroUnder f hI x' ⟶ infAutSquareZeroUnder f hI x' :=
  Under.homMk (squareZeroMap (r • (LinearMap.id : kerModule f hI →ₗ[k] kerModule f hI))) sorry

/-- Scalar multiplication on `idAutSquareZero` by square-zero scaling of `I`. -/
def idAutSquareZeroSMul (x' : p.Fiber A') (r : k)
    (α : idAutSquareZero f hI x') : idAutSquareZero f hI x' :=
  ⟨pushforwardAut p (infAutSquareZeroSMulUnder f hI x' r)
      (ofObj p (fiberInclusion.obj x')) α.val, sorry⟩

/-- Scalar multiplication on `idAutSquareZero`. -/
instance instSMul_idAutSquareZero (x' : p.Fiber A') :
    SMul k (idAutSquareZero f hI x') where
  smul := idAutSquareZeroSMul f hI x'

/-- The additive group structure on the identity fibre of `autFunctor` at `k[I]`. -/
instance instAddCommGroup_idAutSquareZero (x' : p.Fiber A') :
    AddCommGroup (idAutSquareZero f hI x') := by
  have laws :
      (∀ a b c : idAutSquareZero f hI x', (a + b) + c = a + (b + c)) ∧
      (∀ a : idAutSquareZero f hI x', 0 + a = a) ∧
      (∀ a : idAutSquareZero f hI x', a + 0 = a) ∧
      (∀ a : idAutSquareZero f hI x', -a + a = 0) ∧
      (∀ a b : idAutSquareZero f hI x', a + b = b + a) := sorry
  exact {
    add_assoc := laws.1, zero_add := laws.2.1, add_zero := laws.2.2.1,
    nsmul := nsmulRec, neg_add_cancel := laws.2.2.2.1, zsmul := zsmulRec,
    add_comm := laws.2.2.2.2 }

/-- The `k`-module structure on the identity fibre of `autFunctor` at `k[I]`. -/
instance instModule_idAutSquareZero (x' : p.Fiber A') :
    Module k (idAutSquareZero f hI x') := by
  have laws :
      (∀ a : idAutSquareZero f hI x', (1 : k) • a = a) ∧
      (∀ (r s : k) (a : idAutSquareZero f hI x'), (r * s) • a = r • (s • a)) ∧
      (∀ r : k, r • (0 : idAutSquareZero f hI x') = 0) ∧
      (∀ (r : k) (a b : idAutSquareZero f hI x'), r • (a + b) = r • a + r • b) ∧
      (∀ (r s : k) (a : idAutSquareZero f hI x'), (r + s) • a = r • a + s • a) ∧
      (∀ a : idAutSquareZero f hI x', (0 : k) • a = 0) := sorry
  exact {
    one_smul := laws.1, mul_smul := laws.2.1, smul_zero := laws.2.2.1,
    smul_add := laws.2.2.2.1, add_smul := laws.2.2.2.2.1, zero_smul := laws.2.2.2.2.2 }

/-- The Under-morphism `(A' → k[ε]) ⟶ (A' → k[I])` induced by `span{v}`. -/
def infAutSpanUnder (x' : p.Fiber A') (v : kerModule f hI) :
    dualNumberUnder (p.obj (fiberInclusion.obj x')) ⟶ infAutSquareZeroUnder f hI x' :=
  Under.homMk
    ((dualNumberIsoSquareZero Λ k).hom ≫
      squareZeroMap (LinearMap.toSpanSingleton k (kerModule f hI) v))
    sorry

/-- The bilinear comparison sending `(α, v)` to the image of `α` under
`autFunctor.map` of `infAutSpanUnder v`. -/
def idAutSquareZeroTensorBilin (x' : p.Fiber A') :
    idTangentSpace p (fiberInclusion.obj x') →ₗ[k]
      kerModule f hI →ₗ[k] idAutSquareZero f hI x' := by
  let raw (α : idTangentSpace p (fiberInclusion.obj x')) (v : kerModule f hI) :=
    pushforwardAut p (infAutSpanUnder f hI x' v)
      (ofObj p (fiberInclusion.obj x')) α.val
  let Mem : Prop := ∀ α v, raw α v ∈ idAutSquareZero f hI x'
  let b (h : Mem) (α : idTangentSpace p (fiberInclusion.obj x')) (v : kerModule f hI) :
      idAutSquareZero f hI x' := ⟨raw α v, h α v⟩
  have laws : Mem ∧ ∀ h : Mem,
      (∀ α β v, b h (α + β) v = b h α v + b h β v) ∧
      (∀ (r : k) α v, b h (r • α) v = r • b h α v) ∧
      (∀ α v w, b h α (v + w) = b h α v + b h α w) ∧
      (∀ (r : k) α v, b h α (r • v) = r • b h α v) := sorry
  exact LinearMap.mk₂ k (b laws.1) (laws.2 laws.1).1 (laws.2 laws.1).2.1
    (laws.2 laws.1).2.2.1 (laws.2 laws.1).2.2.2

/-- On pure tensors, `idAutSquareZeroTensorBilin` applies `pushforwardAut` of
`infAutSpanUnder v`. -/
theorem idAutSquareZeroTensorBilin_apply (x' : p.Fiber A')
    (α : idTangentSpace p (fiberInclusion.obj x')) (v : kerModule f hI) :
    (idAutSquareZeroTensorBilin f hI x' α v).val =
      pushforwardAut p (infAutSpanUnder f hI x' v)
        (ofObj p (fiberInclusion.obj x')) α.val := rfl

/-- A coefficient functional induces the corresponding map from `k[I]` to the
dual numbers, over `p.obj x'`. -/
def infAutCoordinateUnder (x' : p.Fiber A') (ℓ : kerModule f hI →ₗ[k] k) :
    infAutSquareZeroUnder f hI x' ⟶ dualNumberUnder (p.obj (fiberInclusion.obj x')) :=
  Under.homMk (squareZeroMap ℓ ≫ (dualNumberIsoSquareZero Λ k).inv) (by
    apply ArtinianLocalAlgCat.hom_ext
    apply AlgHom.ext
    intro a
    change (dualNumberIsoSquareZeroInvHom Λ k)
      ((TrivSqZeroExt.map ℓ) (TrivSqZeroExt.inl
        ((toResidue (p.obj (fiberInclusion.obj x'))).hom a))) = _
    simp only [TrivSqZeroExt.map_inl]
    rfl)

/-- Restriction along a coefficient functional, before imposing the
identity-restriction condition. -/
def idAutSquareZeroCoordinate (x' : p.Fiber A') (α : idAutSquareZero f hI x')
    (ℓ : kerModule f hI →ₗ[k] k) : Aut (idTangentSpaceObj p (fiberInclusion.obj x')) :=
  pushforwardAut p (infAutCoordinateUnder f hI x' ℓ)
    (ofObj p (fiberInclusion.obj x')) α.val

omit [HasRimSchlessinger p] in
/-- A coefficient restriction commutes with restriction to the residue field. -/
theorem infAutCoordinateUnder_comp_toResidue (x' : p.Fiber A')
    (ℓ : kerModule f hI →ₗ[k] k) :
    infAutCoordinateUnder f hI x' ℓ ≫
        dualNumberToResidueUnder (p.obj (fiberInclusion.obj x')) =
      infAutSquareZeroToResidueUnder f hI x' := by
  apply Under.UnderMorphism.ext
  apply ArtinianLocalAlgCat.hom_ext
  apply AlgHom.ext
  intro a
  change (TrivSqZeroExt.map ℓ a).fst = a.fst
  exact TrivSqZeroExt.fst_map ℓ a

/-- Coefficient restriction preserves the identity-restriction condition. This
well-definedness uses functoriality, independently of the tensor inverse laws. -/
theorem idAutSquareZeroCoordinate_mem (x' : p.Fiber A')
    (α : idAutSquareZero f hI x') (ℓ : kerModule f hI →ₗ[k] k) :
    idAutSquareZeroCoordinate f hI x' α ℓ ∈
      idTangentSpace p (fiberInclusion.obj x') := by
  let x := fiberInclusion.obj x'
  let G : Under (p.obj x) ⥤ Type w :=
    { obj := fun U => Aut (pushforwardObj p U.hom (ofObj p x))
      map := fun φ => TypeCat.ofHom (pushforwardAut p φ (ofObj p x))
      map_id := (autFunctor p x).map_id
      map_comp := (autFunctor p x).map_comp }
  change G.map (dualNumberToResidueUnder (p.obj x))
      (G.map (infAutCoordinateUnder f hI x' ℓ) α.val) = 1
  have comp : G.map (dualNumberToResidueUnder (p.obj x))
      (G.map (infAutCoordinateUnder f hI x' ℓ) α.val) =
      G.map (infAutCoordinateUnder f hI x' ℓ ≫ dualNumberToResidueUnder (p.obj x)) α.val :=
    (congrArg (fun g : G.obj (infAutSquareZeroUnder f hI x') ⟶
      G.obj (residueUnder (p.obj x)) => g.hom'.toFun α.val)
      (G.map_comp (infAutCoordinateUnder f hI x' ℓ)
        (dualNumberToResidueUnder (p.obj x)))).symm
  rw [comp, infAutCoordinateUnder_comp_toResidue]
  exact α.property

/-- Coordinate reconstruction of a tensor, using a proved finite basis of `ker f`.
The argument `h` only certifies that the explicitly given coordinates restrict to
the identity; it supplies no data. -/
def idAutSquareZeroTensorReconstruct (x' : p.Fiber A')
    (h : ∀ (α : idAutSquareZero f hI x') (ℓ : kerModule f hI →ₗ[k] k),
      idAutSquareZeroCoordinate f hI x' α ℓ ∈
        idTangentSpace p (fiberInclusion.obj x'))
    (α : idAutSquareZero f hI x') :
    idTangentSpace p (fiberInclusion.obj x') ⊗[k] kerModule f hI :=
  ∑ i, (⟨idAutSquareZeroCoordinate f hI x' α
      ((Module.finBasis k (kerModule f hI)).coord i), h α _⟩ :
        idTangentSpace p (fiberInclusion.obj x')) ⊗ₜ[k]
      (Module.finBasis k (kerModule f hI)) i

/-- Restricting a span-singleton image to a coefficient is dual-number scaling. -/
theorem infAutSpanUnder_comp_coordinate (x' : p.Fiber A') (v : kerModule f hI)
    (ℓ : kerModule f hI →ₗ[k] k) :
    infAutSpanUnder f hI x' v ≫ infAutCoordinateUnder f hI x' ℓ =
      dualNumberSMulUnder (p.obj (fiberInclusion.obj x')) (ℓ v) := by
  apply Under.UnderMorphism.ext
  apply ArtinianLocalAlgCat.hom_ext
  apply AlgHom.ext
  intro a
  change TrivSqZeroExt k k at a
  change (dualNumberIsoSquareZeroInvHom Λ k)
      ((TrivSqZeroExt.map ℓ)
        ((TrivSqZeroExt.map (LinearMap.toSpanSingleton k (kerModule f hI) v))
          ((dualNumberIsoSquareZeroHom Λ k) a))) =
    (dualNumberScaleHom Λ (ℓ v)).hom a
  dsimp [dualNumberIsoSquareZeroInvHom, dualNumberIsoSquareZeroHom]
  rw [dualNumberScaleHom_apply]
  apply TrivSqZeroExt.ext
  · simp only [TrivSqZeroExt.fst_map]
    rfl
  · simp only [TrivSqZeroExt.snd_map, LinearMap.toSpanSingleton_apply]
    change ℓ (a.snd • v) = ℓ v * a.snd
    rw [LinearMap.map_smul, smul_eq_mul, mul_comm]

/-- Each coefficient of the tensor comparison on a pure tensor is the
corresponding scalar multiple of its tangent vector. -/
theorem idAutSquareZeroCoordinate_span (x' : p.Fiber A')
    (α : idTangentSpace p (fiberInclusion.obj x')) (v : kerModule f hI)
    (ℓ : kerModule f hI →ₗ[k] k) :
    idAutSquareZeroCoordinate f hI x' (idAutSquareZeroTensorBilin f hI x' α v) ℓ =
      ((ℓ v) • α : idTangentSpace p (fiberInclusion.obj x')).val := by
  let x := fiberInclusion.obj x'
  let G : Under (p.obj x) ⥤ Type w :=
    { obj := fun U => Aut (pushforwardObj p U.hom (ofObj p x))
      map := fun φ => TypeCat.ofHom (pushforwardAut p φ (ofObj p x))
      map_id := (autFunctor p x).map_id
      map_comp := (autFunctor p x).map_comp }
  change G.map (infAutCoordinateUnder f hI x' ℓ)
      (G.map (infAutSpanUnder f hI x' v) α.val) =
    G.map (dualNumberSMulUnder (p.obj x) (ℓ v)) α.val
  have comp := congrArg (fun g : G.obj (dualNumberUnder (p.obj x)) ⟶
      G.obj (dualNumberUnder (p.obj x)) => g.hom'.toFun α.val)
    (G.map_comp (infAutSpanUnder f hI x' v) (infAutCoordinateUnder f hI x' ℓ))
  rw [infAutSpanUnder_comp_coordinate] at comp
  exact comp.symm

/-- Coordinate reconstruction respects addition because restriction of
automorphisms respects composition. -/
theorem idAutSquareZeroTensorReconstruct_add (x' : p.Fiber A')
    (h : ∀ (α : idAutSquareZero f hI x') (ℓ : kerModule f hI →ₗ[k] k),
      idAutSquareZeroCoordinate f hI x' α ℓ ∈
        idTangentSpace p (fiberInclusion.obj x'))
    (α β : idAutSquareZero f hI x') :
    idAutSquareZeroTensorReconstruct f hI x' h (α + β) =
      idAutSquareZeroTensorReconstruct f hI x' h α +
        idAutSquareZeroTensorReconstruct f hI x' h β := by
  unfold idAutSquareZeroTensorReconstruct
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← TensorProduct.add_tmul]
  congr 1
  apply Subtype.ext
  rw [idTangentSpace_add_eq_mul]
  exact autFunctor.map_mul p (fiberInclusion.obj x')
    (infAutCoordinateUnder f hI x' ((Module.finBasis k (kerModule f hI)).coord i))
    α.val β.val

/-- On a pure tensor, the coordinate sum recovers the given vector by the
finite-basis expansion. -/
theorem idAutSquareZeroTensorReconstruct_tmul (x' : p.Fiber A')
    (h : ∀ (α : idAutSquareZero f hI x') (ℓ : kerModule f hI →ₗ[k] k),
      idAutSquareZeroCoordinate f hI x' α ℓ ∈
        idTangentSpace p (fiberInclusion.obj x'))
    (α : idTangentSpace p (fiberInclusion.obj x')) (v : kerModule f hI) :
    idAutSquareZeroTensorReconstruct f hI x' h
      (TensorProduct.lift (idAutSquareZeroTensorBilin f hI x') (α ⊗ₜ[k] v)) =
        α ⊗ₜ[k] v := by
  rw [TensorProduct.lift.tmul]
  unfold idAutSquareZeroTensorReconstruct
  have coordinate (i : Fin (Module.finrank k (kerModule f hI))) :
      (⟨idAutSquareZeroCoordinate f hI x' (idAutSquareZeroTensorBilin f hI x' α v)
          ((Module.finBasis k (kerModule f hI)).coord i), h _ _⟩ :
        idTangentSpace p (fiberInclusion.obj x')) =
      ((Module.finBasis k (kerModule f hI)).coord i v) • α := by
    apply Subtype.ext
    exact idAutSquareZeroCoordinate_span f hI x' α v _
  simp_rw [coordinate, TensorProduct.smul_tmul]
  rw [← TensorProduct.tmul_sum]
  congr 1
  exact (Module.finBasis k (kerModule f hI)).sum_repr v

/-- The coordinate tensor sum is a left inverse of the span-singleton
comparison. This uses only coefficient restriction and the basis expansion. -/
theorem idAutSquareZeroTensorReconstruct_leftInverse (x' : p.Fiber A')
    (h : ∀ (α : idAutSquareZero f hI x') (ℓ : kerModule f hI →ₗ[k] k),
      idAutSquareZeroCoordinate f hI x' α ℓ ∈
        idTangentSpace p (fiberInclusion.obj x')) :
    Function.LeftInverse (idAutSquareZeroTensorReconstruct f hI x' h)
      (TensorProduct.lift (idAutSquareZeroTensorBilin f hI x')) := by
  intro θ
  induction θ using TensorProduct.induction_on with
  | zero =>
      rw [map_zero]
      unfold idAutSquareZeroTensorReconstruct
      have coordinate (i : Fin (Module.finrank k (kerModule f hI))) :
          (⟨idAutSquareZeroCoordinate f hI x' 0
              ((Module.finBasis k (kerModule f hI)).coord i), h _ _⟩ :
            idTangentSpace p (fiberInclusion.obj x')) = 0 := by
        apply Subtype.ext
        exact autFunctor.map_one p (fiberInclusion.obj x') _
      simp only [coordinate, TensorProduct.zero_tmul, Finset.sum_const_zero]
  | tmul α v => exact idAutSquareZeroTensorReconstruct_tmul f hI x' h α v
  | add θ η hθ hη =>
      rw [LinearMap.map_add, idAutSquareZeroTensorReconstruct_add, hθ, hη]

/-- A coefficient endomorphism acts on the square-zero under-object by its
actual square-zero algebra map. -/
def infAutSquareZeroMapUnder (x' : p.Fiber A')
    (L : kerModule f hI →ₗ[k] kerModule f hI) :
    infAutSquareZeroUnder f hI x' ⟶ infAutSquareZeroUnder f hI x' :=
  Under.homMk (squareZeroMap L) (by
    apply ArtinianLocalAlgCat.hom_ext
    apply AlgHom.ext
    intro a
    change (TrivSqZeroExt.map L) (TrivSqZeroExt.inl _) = TrivSqZeroExt.inl _
    exact TrivSqZeroExt.map_inl L _)

omit [HasRimSchlessinger p] in
/-- Every coefficient endomorphism commutes with restriction to the residue field. -/
theorem infAutSquareZeroMapUnder_comp_toResidue (x' : p.Fiber A')
    (L : kerModule f hI →ₗ[k] kerModule f hI) :
    infAutSquareZeroMapUnder f hI x' L ≫ infAutSquareZeroToResidueUnder f hI x' =
      infAutSquareZeroToResidueUnder f hI x' := by
  apply Under.UnderMorphism.ext
  apply ArtinianLocalAlgCat.hom_ext
  apply AlgHom.ext
  intro a
  change (TrivSqZeroExt.map L a).fst = a.fst
  exact TrivSqZeroExt.fst_map L a

/-- The zero coefficient endomorphism kills every identity-restriction automorphism. -/
theorem idAutSquareZeroMap_zero (x' : p.Fiber A') (α : idAutSquareZero f hI x') :
    pushforwardAut p (infAutSquareZeroMapUnder f hI x' 0)
      (ofObj p (fiberInclusion.obj x')) α.val = 1 := by
  let x := fiberInclusion.obj x'
  let G : Under (p.obj x) ⥤ Type w :=
    { obj := fun U => Aut (pushforwardObj p U.hom (ofObj p x))
      map := fun a => TypeCat.ofHom (pushforwardAut p a (ofObj p x))
      map_id := (autFunctor p x).map_id
      map_comp := (autFunctor p x).map_comp }
  let r := infAutSquareZeroToResidueUnder f hI x'
  let z : residueUnder (p.obj x) ⟶ infAutSquareZeroUnder f hI x' :=
    Under.homMk (residueToSquareZero (kerModule f hI)) rfl
  have factor : infAutSquareZeroMapUnder f hI x' 0 = r ≫ z := by
    apply Under.UnderMorphism.ext
    apply ArtinianLocalAlgCat.hom_ext
    apply AlgHom.ext
    intro a
    apply TrivSqZeroExt.ext
    · change (TrivSqZeroExt.map (0 : kerModule f hI →ₗ[k] kerModule f hI) a).fst = a.fst
      exact TrivSqZeroExt.fst_map _ _
    · change (TrivSqZeroExt.map (0 : kerModule f hI →ₗ[k] kerModule f hI) a).snd = _
      rw [TrivSqZeroExt.snd_map, LinearMap.zero_apply]
      rfl
  have comp : G.map (r ≫ z) α.val = G.map z (G.map r α.val) :=
    congrArg (fun a : G.obj (infAutSquareZeroUnder f hI x') ⟶
      G.obj (infAutSquareZeroUnder f hI x') => a.hom'.toFun α.val) (G.map_comp r z)
  change G.map (infAutSquareZeroMapUnder f hI x' 0) α.val = 1
  rw [factor, comp, show G.map r α.val = 1 from α.property]
  exact autFunctor.map_one p x z

set_option maxHeartbeats 1200000 in
/-- On the identity fibre, addition of coefficient endomorphisms acts by
multiplication of automorphisms. The two projections of the binary product
separate automorphisms by (RS). -/
theorem idAutSquareZeroMap_add (x' : p.Fiber A')
    (L M : kerModule f hI →ₗ[k] kerModule f hI) (α : idAutSquareZero f hI x') :
    pushforwardAut p (infAutSquareZeroMapUnder f hI x' (L + M))
        (ofObj p (fiberInclusion.obj x')) α.val =
      pushforwardAut p (infAutSquareZeroMapUnder f hI x' L)
          (ofObj p (fiberInclusion.obj x')) α.val *
        pushforwardAut p (infAutSquareZeroMapUnder f hI x' M)
          (ofObj p (fiberInclusion.obj x')) α.val := by
  let x := fiberInclusion.obj x'
  let I := kerModule f hI
  let U (V : Type u) [AddCommGroup V] [Module k V] [Module.Finite k V] :
      Under (p.obj x) := Under.mk (toResidue (p.obj x) ≫ residueToSquareZero V)
  let m {V W : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
      [AddCommGroup W] [Module k W] [Module.Finite k W] (l : V →ₗ[k] W) :
      U V ⟶ U W := Under.homMk (squareZeroMap l) (by
        apply ArtinianLocalAlgCat.hom_ext
        apply AlgHom.ext
        intro a
        change (TrivSqZeroExt.map l) (TrivSqZeroExt.inl _) = TrivSqZeroExt.inl _
        exact TrivSqZeroExt.map_inl l _)
  let G : Under (p.obj x) ⥤ Type w :=
    { obj := fun V => Aut (pushforwardObj p V.hom (ofObj p x))
      map := fun a => TypeCat.ofHom (pushforwardAut p a (ofObj p x))
      map_id := (autFunctor p x).map_id
      map_comp := (autFunctor p x).map_comp }
  have mc {V W Z : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
      [AddCommGroup W] [Module k W] [Module.Finite k W]
      [AddCommGroup Z] [Module k Z] [Module.Finite k Z]
      (l : V →ₗ[k] W) (n : W →ₗ[k] Z) : m l ≫ m n = m (n.comp l) := by
    apply Under.UnderMorphism.ext
    exact (squareZeroMap_comp l n).symm
  have comp {V W Z : Under (p.obj x)} (a : V ⟶ W) (b : W ⟶ Z) (β : G.obj V) :
      G.map b (G.map a β) = G.map (a ≫ b) β :=
    (congrArg (fun h : G.obj V ⟶ G.obj Z => h.hom'.toFun β) (G.map_comp a b)).symm
  have mul {V W : Under (p.obj x)} (a : V ⟶ W) (β γ : G.obj V) :
      G.map a (β * γ) = G.map a β * G.map a γ := autFunctor.map_mul p x a β γ
  let act {V : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
      (l : I →ₗ[k] V) := G.map (m l) α.val
  have post {V W : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
      [AddCommGroup W] [Module k W] [Module.Finite k W]
      (l : I →ₗ[k] V) (n : V →ₗ[k] W) : G.map (m n) (act l) = act (n.comp l) := by
    exact (comp (m l) (m n) α.val).trans (congrArg (fun a => G.map a α.val) (mc l n))
  let r : U I ⟶ residueUnder (p.obj x) := infAutSquareZeroToResidueUnder f hI x'
  let z : residueUnder (p.obj x) ⟶ U I := Under.homMk (residueToSquareZero I) rfl
  have mz : m (0 : I →ₗ[k] I) = r ≫ z := by
    apply Under.UnderMorphism.ext
    apply ArtinianLocalAlgCat.hom_ext
    apply AlgHom.ext
    intro a
    apply TrivSqZeroExt.ext
    · change (TrivSqZeroExt.map (0 : I →ₗ[k] I) a).fst = a.fst
      exact TrivSqZeroExt.fst_map _ _
    · change (TrivSqZeroExt.map (0 : I →ₗ[k] I) a).snd = _
      rw [TrivSqZeroExt.snd_map, LinearMap.zero_apply]
      rfl
  have zero : act (0 : I →ₗ[k] I) = 1 := by
    change G.map (m (0 : I →ₗ[k] I)) α.val = 1
    rw [mz, ← comp, show G.map r α.val = 1 from α.property]
    exact autFunctor.map_one p x z
  have square : IsPullback (m (LinearMap.fst k I I)) (m (LinearMap.snd k I I)) r r := by
    apply IsPullback.of_map_of_faithful (Under.forget (p.obj x))
    change IsPullback (squareZeroMap (LinearMap.fst k I I))
      (squareZeroMap (LinearMap.snd k I I))
      (squareZeroToResidue Λ k I) (squareZeroToResidue Λ k I)
    have residue_eq : toResidue (squareZero Λ k I) = squareZeroToResidue Λ k I := by
      apply ArtinianLocalAlgCat.hom_ext
      apply AlgHom.ext
      intro a
      exact squareZeroResidueFieldIso_apply Λ k I a
    rw [← residue_eq]
    exact (isPullback_squareZeroPullback (squareZero Λ k I) I).of_iso'
      (squareZeroBinaryIso I I) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simpa using squareZeroBinaryIso_comp_fst (Λ := Λ) I I)
      (by simpa using squareZeroBinaryIso_comp_snd (Λ := Λ) I I)
      (by simp) (by simp [residue_eq])
  have bij := HasRimSchlessinger.autFunctorComparison_bijective p x r r
    (m (LinearMap.fst k I I)) (m (LinearMap.snd k I I)) square
    (squareZeroToResidue_surjective Λ k I)
  have split : act (L.prod M) =
      act ((LinearMap.inl k I I).comp L) * act ((LinearMap.inr k I I).comp M) := by
    apply bij.1
    apply Subtype.ext
    apply Prod.ext
    · change G.map (m (LinearMap.fst k I I)) (act (L.prod M)) =
        G.map (m (LinearMap.fst k I I))
          (act ((LinearMap.inl k I I).comp L) * act ((LinearMap.inr k I I).comp M))
      rw [mul, post, post, post]
      simp only [LinearMap.fst_prod, ← LinearMap.comp_assoc, LinearMap.fst_comp_inl,
        LinearMap.fst_comp_inr, LinearMap.id_comp, LinearMap.zero_comp, zero, mul_one]
    · change G.map (m (LinearMap.snd k I I)) (act (L.prod M)) =
        G.map (m (LinearMap.snd k I I))
          (act ((LinearMap.inl k I I).comp L) * act ((LinearMap.inr k I I).comp M))
      rw [mul, post, post, post]
      simp only [LinearMap.snd_prod, ← LinearMap.comp_assoc, LinearMap.snd_comp_inl,
        LinearMap.snd_comp_inr, LinearMap.id_comp, LinearMap.zero_comp, zero, one_mul]
  have sum_prod : (squareZeroAddMap I).comp (L.prod M) = L + M := by
    ext a
    rfl
  have sum_inl : (squareZeroAddMap I).comp ((LinearMap.inl k I I).comp L) = L := by
    ext a
    exact add_zero _
  have sum_inr : (squareZeroAddMap I).comp ((LinearMap.inr k I I).comp M) = M := by
    ext a
    exact zero_add _
  have result := congrArg (G.map (m (squareZeroAddMap I))) split
  rw [mul, post, post, post, sum_prod, sum_inl, sum_inr] at result
  exact result

set_option maxHeartbeats 1200000 in
/-- Restricting an automorphism to all basis coefficients and summing the
span-singleton images recovers it, by additivity in coefficient endomorphisms
and the finite-basis decomposition of the identity. -/
theorem idAutSquareZeroTensorReconstruct_rightInverse (x' : p.Fiber A') :
    ∀ h, Function.RightInverse (idAutSquareZeroTensorReconstruct f hI x' h)
      (TensorProduct.lift (idAutSquareZeroTensorBilin f hI x')) := by
  intro h α
  let x := fiberInclusion.obj x'
  let I := kerModule f hI
  let b := Module.finBasis k I
  let G : Under (p.obj x) ⥤ Type w :=
    { obj := fun U => Aut (pushforwardObj p U.hom (ofObj p x))
      map := fun a => TypeCat.ofHom (pushforwardAut p a (ofObj p x))
      map_id := (autFunctor p x).map_id
      map_comp := (autFunctor p x).map_comp }
  have mem (L : I →ₗ[k] I) :
      G.map (infAutSquareZeroMapUnder f hI x' L) α.val ∈ idAutSquareZero f hI x' := by
    let r := infAutSquareZeroToResidueUnder f hI x'
    change G.map r (G.map (infAutSquareZeroMapUnder f hI x' L) α.val) = 1
    have comp : G.map r (G.map (infAutSquareZeroMapUnder f hI x' L) α.val) =
        G.map (infAutSquareZeroMapUnder f hI x' L ≫ r) α.val :=
      (congrArg (fun a : G.obj (infAutSquareZeroUnder f hI x') ⟶
        G.obj (residueUnder (p.obj x)) => a.hom'.toFun α.val)
        (G.map_comp (infAutSquareZeroMapUnder f hI x' L) r)).symm
    rw [comp, infAutSquareZeroMapUnder_comp_toResidue]
    exact α.property
  let action : (I →ₗ[k] I) →+ idAutSquareZero f hI x' :=
    { toFun L := ⟨G.map (infAutSquareZeroMapUnder f hI x' L) α.val, mem L⟩
      map_zero' := Subtype.ext (idAutSquareZeroMap_zero f hI x' α)
      map_add' L M := Subtype.ext (idAutSquareZeroMap_add f hI x' L M α) }
  have rankone (i : Fin (Module.finrank k I)) :
      TensorProduct.lift (idAutSquareZeroTensorBilin f hI x')
          ((⟨idAutSquareZeroCoordinate f hI x' α (b.coord i), h α _⟩ :
            idTangentSpace p x) ⊗ₜ[k] b i) =
        action ((LinearMap.toSpanSingleton k I (b i)).comp (b.coord i)) := by
    rw [TensorProduct.lift.tmul]
    apply Subtype.ext
    rw [idAutSquareZeroTensorBilin_apply]
    have factor : infAutCoordinateUnder f hI x' (b.coord i) ≫ infAutSpanUnder f hI x' (b i) =
        infAutSquareZeroMapUnder f hI x'
          ((LinearMap.toSpanSingleton k I (b i)).comp (b.coord i)) := by
      apply Under.UnderMorphism.ext
      apply ArtinianLocalAlgCat.hom_ext
      apply AlgHom.ext
      intro a
      change (TrivSqZeroExt.map (LinearMap.toSpanSingleton k I (b i)))
          ((dualNumberIsoSquareZeroHom Λ k)
            ((dualNumberIsoSquareZeroInvHom Λ k) (TrivSqZeroExt.map (b.coord i) a))) =
        TrivSqZeroExt.map ((LinearMap.toSpanSingleton k I (b i)).comp (b.coord i)) a
      dsimp [dualNumberIsoSquareZeroHom, dualNumberIsoSquareZeroInvHom]
      apply TrivSqZeroExt.ext
      · simp only [TrivSqZeroExt.fst_map]
      · simp only [TrivSqZeroExt.snd_map]
        rfl
    have comp := congrArg (fun a : G.obj (infAutSquareZeroUnder f hI x') ⟶
        G.obj (infAutSquareZeroUnder f hI x') => a.hom'.toFun α.val)
      (G.map_comp (infAutCoordinateUnder f hI x' (b.coord i)) (infAutSpanUnder f hI x' (b i)))
    rw [factor] at comp
    exact comp.symm
  have basis_id : ∑ i, (LinearMap.toSpanSingleton k I (b i)).comp (b.coord i) =
      (LinearMap.id : I →ₗ[k] I) := by
    apply LinearMap.ext
    intro a
    simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
      Module.Basis.coord_apply, LinearMap.id_apply] using b.sum_repr a
  have action_id : action (LinearMap.id : I →ₗ[k] I) = α := by
    apply Subtype.ext
    have identity : infAutSquareZeroMapUnder f hI x' (LinearMap.id : I →ₗ[k] I) = 𝟙 _ := by
      apply Under.UnderMorphism.ext
      exact squareZeroMap_id I
    change G.map (infAutSquareZeroMapUnder f hI x' LinearMap.id) α.val = α.val
    rw [identity]
    exact congrArg (fun a : G.obj (infAutSquareZeroUnder f hI x') ⟶
      G.obj (infAutSquareZeroUnder f hI x') => a.hom'.toFun α.val) (G.map_id _)
  change TensorProduct.lift (idAutSquareZeroTensorBilin f hI x')
    (∑ i, (⟨idAutSquareZeroCoordinate f hI x' α (b.coord i), h α _⟩ :
      idTangentSpace p x) ⊗ₜ[k] b i) = α
  rw [_root_.map_sum]
  simp_rw [rankone]
  rw [← _root_.map_sum, basis_id, action_id]

/-- The coordinate tensor sum is a two-sided inverse of the span-singleton
comparison. The left inverse is proved by coefficient calculation; the right
inverse is isolated in `idAutSquareZeroTensorReconstruct_rightInverse`. -/
theorem idAutSquareZeroTensorReconstruct_laws (x' : p.Fiber A') :
    ∀ h, Function.LeftInverse (idAutSquareZeroTensorReconstruct f hI x' h)
        (TensorProduct.lift (idAutSquareZeroTensorBilin f hI x')) ∧
      Function.RightInverse (idAutSquareZeroTensorReconstruct f hI x' h)
        (TensorProduct.lift (idAutSquareZeroTensorBilin f hI x')) := by
  intro h
  exact ⟨idAutSquareZeroTensorReconstruct_leftInverse f hI x' h,
    idAutSquareZeroTensorReconstruct_rightInverse f hI x' h⟩

/-- Canonical `k`-linear identification of `Lift(id, k[I])` with
`T_id Aut(x') ⊗[k] I`. The map to tensors is the finite coordinate sum, and the
inverse is induced by the span-singleton maps. In particular, neither direction
is selected from an unproved bijectivity assertion. -/
def idAutSquareZeroTensor (x' : p.Fiber A') :
    idAutSquareZero f hI x' ≃ₗ[k]
      idTangentSpace p (fiberInclusion.obj x') ⊗[k] kerModule f hI := by
  let h := idAutSquareZeroCoordinate_mem f hI x'
  let laws := idAutSquareZeroTensorReconstruct_laws f hI x' h
  let e : (idTangentSpace p (fiberInclusion.obj x') ⊗[k] kerModule f hI) ≃ₗ[k]
      idAutSquareZero f hI x' :=
    { toLinearMap := TensorProduct.lift (idAutSquareZeroTensorBilin f hI x')
      invFun := idAutSquareZeroTensorReconstruct f hI x' h
      left_inv := laws.1
      right_inv := laws.2 }
  exact e.symm

/-- The tensor comparison is computed by restricting to each basis coordinate
and summing the resulting pure tensors. -/
theorem idAutSquareZeroTensor_apply (x' : p.Fiber A') (α : idAutSquareZero f hI x') :
    idAutSquareZeroTensor f hI x' α =
      idAutSquareZeroTensorReconstruct f hI x'
        (idAutSquareZeroCoordinate_mem f hI x') α := rfl

/-- The inverse tensor comparison is the lift of the span-singleton bilinear map. -/
theorem idAutSquareZeroTensor_spec (x' : p.Fiber A')
    (θ : idTangentSpace p (fiberInclusion.obj x') ⊗[k] kerModule f hI) :
    (idAutSquareZeroTensor f hI x').symm θ =
      TensorProduct.lift (idAutSquareZeroTensorBilin f hI x') θ := rfl

/-- Underlying `F`-isomorphism of a fibre automorphism of `x'`, as an automorphism
of `ofObj p x'`. -/
def infAutToOfObjAut {x' : p.Fiber A'} (α : Aut x') :
    Aut (ofObj p (fiberInclusion.obj x')) := by
  let h := fiberInclusion.map α.hom
  let i := fiberInclusion.map α.inv
  have laws : (h ≫ i = 𝟙 _) ∧ (i ≫ h = 𝟙 _) ∧
      p.IsHomLift (𝟙 (p.obj (fiberInclusion.obj x'))) h := sorry
  exact Fiber.isoMk {
    hom := h, inv := i, hom_inv_id := laws.1,
    inv_hom_id := laws.2.1 } laws.2.2

/-- Inverse of `infAutToOfObjAut`, recovering a fibre automorphism of `x'`. -/
def infAutOfObjAutToInf {x' : p.Fiber A'}
    (β : Aut (ofObj p (fiberInclusion.obj x'))) : Aut x' := by
  let h := β.hom.1
  let i := β.inv.1
  have laws : (h ≫ i = 𝟙 _) ∧ (i ≫ h = 𝟙 _) ∧
      p.IsHomLift (𝟙 A') h := sorry
  exact Fiber.isoMk {
    hom := h, inv := i, hom_inv_id := laws.1,
    inv_hom_id := laws.2.1 } laws.2.2

/-- Group isomorphism `Aut x' ≃* Aut (ofObj p x')` on underlying total arrows. -/
def infAutMulEquivOfObj (x' : p.Fiber A') :
    Aut x' ≃* Aut (ofObj p (fiberInclusion.obj x')) := by
  have laws :
      Function.LeftInverse (infAutOfObjAutToInf (p := p)) (infAutToOfObjAut (x' := x')) ∧
      Function.RightInverse (infAutOfObjAutToInf (p := p)) (infAutToOfObjAut (x' := x')) ∧
      (∀ α β : Aut x', infAutToOfObjAut (α * β) = infAutToOfObjAut α * infAutToOfObjAut β) := sorry
  exact {
    toFun := infAutToOfObjAut, invFun := infAutOfObjAutToInf,
    left_inv := laws.1, right_inv := laws.2.1, map_mul' := laws.2.2 }

/-- Selected identity-pushforward comparison `ofObj p x ≅ (𝟙)_* (ofObj p x)`. -/
def infAutIdPushforwardIso (x : F) :
    ofObj p x ≅ pushforwardObj p (𝟙 (p.obj x)) (ofObj p x) := by
  let h := pushforwardHom p (𝟙 (p.obj x)) (ofObj p x)
  let i := @IsCocartesian.map _ _ _ _ p _ _ _ _ (𝟙 (p.obj x)) h inferInstance _
    (𝟙 x) (IsHomLift.id rfl)
  have laws : (h ≫ i = 𝟙 _) ∧ (i ≫ h = 𝟙 _) ∧
      p.IsHomLift (𝟙 (p.obj x)) h := sorry
  exact Fiber.isoMk {
    hom := h, inv := i, hom_inv_id := laws.1,
    inv_hom_id := laws.2.1 } laws.2.2

/-- Group isomorphism from `Aut x'` to automorphisms of the selected identity
pushforward, which is the value of `autFunctor` at `infAutIdUnder`. -/
def infAutMulEquivSelf (x' : p.Fiber A') :
    Aut x' ≃*
      Aut (pushforwardObj p (infAutIdUnder x').hom (ofObj p (fiberInclusion.obj x'))) :=
  (infAutMulEquivOfObj x').trans
    (Aut.autMulEquivOfIso (infAutIdPushforwardIso (fiberInclusion.obj x')))

/-- Identity fibre of `autFunctor` along `A' → A`. -/
abbrev infAutIdFiberBase (x' : p.Fiber A') :=
  autIdFiber (fiberInclusion.obj x') (infAutIdToBase f x')

/-- Transport of `Inf(x'/x)` into the identity fibre of `autFunctor` along `f`. -/
def infAutToIdFiber {x' : p.Fiber A'} {x : p.Fiber A}
    (φ : fiberInclusion.obj x' ⟶ fiberInclusion.obj x) [p.IsHomLift f φ] :
    infinitesimalAut p f φ ≃ infAutIdFiberBase f x' := by
  let e := infAutMulEquivSelf x'
  let Mem : Prop :=
    (∀ α : infinitesimalAut p f φ, e α.val ∈ infAutIdFiberBase f x') ∧
    (∀ β : infAutIdFiberBase f x', e.symm β.val ∈ infinitesimalAut p f φ)
  let forward (h : Mem) (α : infinitesimalAut p f φ) : infAutIdFiberBase f x' :=
    ⟨e α.val, h.1 α⟩
  let backward (h : Mem) (β : infAutIdFiberBase f x') : infinitesimalAut p f φ :=
    ⟨e.symm β.val, h.2 β⟩
  have laws : Mem ∧ ∀ h : Mem,
      Function.LeftInverse (backward h) (forward h) ∧
      Function.RightInverse (backward h) (forward h) := sorry
  exact {
    toFun := forward laws.1, invFun := backward laws.1,
    left_inv := (laws.2 laws.1).1, right_inv := (laws.2 laws.1).2 }

/-- `infAutToIdFiber` acts by `infAutMulEquivSelf` on underlying automorphisms. -/
theorem infAutToIdFiber_apply {x' : p.Fiber A'} {x : p.Fiber A}
    (φ : fiberInclusion.obj x' ⟶ fiberInclusion.obj x) [p.IsHomLift f φ]
    (α : infinitesimalAut p f φ) :
    (infAutToIdFiber f φ α).val = infAutMulEquivSelf x' α.val := rfl

/-- (RS) comparison of `autFunctor` on the self-product square of `f`. -/
def infAutSelfPullbackComparison (hf : Function.Surjective f.hom) (x' : p.Fiber A') :
    (autFunctor p (fiberInclusion.obj x')).obj (infAutSelfPullbackUnder f x') ≃
      Types.PullbackObj
        ((autFunctor p (fiberInclusion.obj x')).map (infAutIdToBase f x'))
        ((autFunctor p (fiberInclusion.obj x')).map (infAutIdToBase f x')) :=
  Equiv.ofBijective
    (autFunctorComparison p (fiberInclusion.obj x')
      (infAutIdToBase f x') (infAutIdToBase f x')
      (infAutSelfPullbackFstUnder f x') (infAutSelfPullbackSndUnder f x')
      (by exact isPullback_infAutSelfPullbackUnder f x'))
    (HasRimSchlessinger.autFunctorComparison_bijective p (fiberInclusion.obj x')
      (infAutIdToBase f x') (infAutIdToBase f x')
      (infAutSelfPullbackFstUnder f x') (infAutSelfPullbackSndUnder f x')
      (by exact isPullback_infAutSelfPullbackUnder f x') (by exact infAutIdToBase_surjective f hf x'))

/-- Pairing of identity fibres along `f` with the identity fibre along
`A' ×_A A' ⟶ A`. -/
def infAutSelfPullbackEquiv (hf : Function.Surjective f.hom) (x' : p.Fiber A') :
    infAutIdFiberBase f x' × infAutIdFiberBase f x' ≃
      autIdFiber (fiberInclusion.obj x') (infAutSelfPullbackToBase f x') := by
  let e := infAutSelfPullbackComparison f hf x'
  let Compatible : Prop := ∀ αβ : infAutIdFiberBase f x' × infAutIdFiberBase f x',
    (autFunctor p (fiberInclusion.obj x')).map (infAutIdToBase f x') αβ.1.val =
      (autFunctor p (fiberInclusion.obj x')).map (infAutIdToBase f x') αβ.2.val
  let raw (h : Compatible) (αβ : infAutIdFiberBase f x' × infAutIdFiberBase f x') :=
    e.symm ⟨⟨αβ.1.val, αβ.2.val⟩, h αβ⟩
  let Mem (h : Compatible) : Prop :=
    (∀ αβ, raw h αβ ∈ autIdFiber (fiberInclusion.obj x') (infAutSelfPullbackToBase f x')) ∧
    (∀ γ : autIdFiber (fiberInclusion.obj x') (infAutSelfPullbackToBase f x'),
      (e γ.val).1.1 ∈ infAutIdFiberBase f x' ∧ (e γ.val).1.2 ∈ infAutIdFiberBase f x')
  let forward (h : Compatible) (m : Mem h)
      (αβ : infAutIdFiberBase f x' × infAutIdFiberBase f x') :
      autIdFiber (fiberInclusion.obj x') (infAutSelfPullbackToBase f x') :=
    ⟨raw h αβ, m.1 αβ⟩
  let backward (h : Compatible) (m : Mem h)
      (γ : autIdFiber (fiberInclusion.obj x') (infAutSelfPullbackToBase f x')) :
      infAutIdFiberBase f x' × infAutIdFiberBase f x' :=
    (⟨(e γ.val).1.1, (m.2 γ).1⟩, ⟨(e γ.val).1.2, (m.2 γ).2⟩)
  have laws : Compatible ∧ ∀ h : Compatible, Mem h ∧ ∀ m : Mem h,
      Function.LeftInverse (backward h m) (forward h m) ∧
      Function.RightInverse (backward h m) (forward h m) := sorry
  exact {
    toFun := forward laws.1 (laws.2 laws.1).1,
    invFun := backward laws.1 (laws.2 laws.1).1,
    left_inv := ((laws.2 laws.1).2 (laws.2 laws.1).1).1,
    right_inv := ((laws.2 laws.1).2 (laws.2 laws.1).1).2 }

/-- Transport of identity fibres along the Under-isomorphism `selfPullbackIso`. -/
def infAutSelfPullbackIsoFiberEquiv (x' : p.Fiber A') :
    autIdFiber (fiberInclusion.obj x') (infAutSelfPullbackToBase f x') ≃
      autIdFiber (fiberInclusion.obj x')
        (infAutSquareZeroPullbackFstUnder f hI x' ≫ infAutIdToBase f x') := by
  let forwardRaw := pushforwardAut p (infAutSelfPullbackIsoUnder f hI x').hom
    (ofObj p (fiberInclusion.obj x'))
  let backwardRaw := pushforwardAut p (infAutSelfPullbackIsoUnder f hI x').inv
    (ofObj p (fiberInclusion.obj x'))
  let S := autIdFiber (fiberInclusion.obj x') (infAutSelfPullbackToBase f x')
  let T := autIdFiber (fiberInclusion.obj x')
    (infAutSquareZeroPullbackFstUnder f hI x' ≫ infAutIdToBase f x')
  let Mem : Prop := (∀ α : S, forwardRaw α.val ∈ T) ∧
    (∀ β : T, backwardRaw β.val ∈ S)
  let forward (h : Mem) (α : S) : T := ⟨forwardRaw α.val, h.1 α⟩
  let backward (h : Mem) (β : T) : S := ⟨backwardRaw β.val, h.2 β⟩
  have laws : Mem ∧ ∀ h : Mem,
      Function.LeftInverse (backward h) (forward h) ∧
      Function.RightInverse (backward h) (forward h) := sorry
  exact {
    toFun := forward laws.1, invFun := backward laws.1,
    left_inv := (laws.2 laws.1).1, right_inv := (laws.2 laws.1).2 }

/-- The composite `x' ⟶ x ⟶ x0` lifts `toResidue` of the domain of `x'`. -/
private theorem infAut_comp_isHomLift {x' : p.Fiber A'} {x : p.Fiber A}
    (φ : fiberInclusion.obj x' ⟶ fiberInclusion.obj x) [p.IsHomLift f φ]
    {x0 : p.Fiber (residue Λ k)}
    (ψ : fiberInclusion.obj x ⟶ fiberInclusion.obj x0)
    [p.IsHomLift (toResidue A) ψ] :
    p.IsHomLift (toResidue (p.obj (fiberInclusion.obj x'))) (φ ≫ ψ) := sorry

/-- The composite of a base lift with a residue pushforward is strongly cocartesian over the residue map. -/
private theorem infAut_comp_isStronglyCocartesian {x' : p.Fiber A'} {x : p.Fiber A}
    (φ : fiberInclusion.obj x' ⟶ fiberInclusion.obj x) [p.IsHomLift f φ]
    {x0 : p.Fiber (residue Λ k)}
    (ψ : fiberInclusion.obj x ⟶ fiberInclusion.obj x0)
    [p.IsHomLift (toResidue A) ψ] [p.IsStronglyCocartesian (toResidue A) ψ] :
    p.IsStronglyCocartesian (toResidue (p.obj (fiberInclusion.obj x'))) (φ ≫ ψ) := sorry

/-- Restriction to the two projections gives a pair consisting of a base identity-fibre automorphism and a square-zero identity-fibre automorphism. -/
def infAutSquareZeroComparison (x' : p.Fiber A') :
    autIdFiber (fiberInclusion.obj x')
        (infAutSquareZeroPullbackFstUnder f hI x' ≫ infAutIdToBase f x') →
      infAutIdFiberBase f x' × idAutSquareZero f hI x' := by
  have laws : ∀ γ : autIdFiber (fiberInclusion.obj x')
      (infAutSquareZeroPullbackFstUnder f hI x' ≫ infAutIdToBase f x'),
      (pushforwardAut p (infAutSquareZeroPullbackFstUnder f hI x')
        (ofObj p (fiberInclusion.obj x')) γ.val ∈ infAutIdFiberBase f x') ∧
      (pushforwardAut p (infAutSquareZeroPullbackSndUnder f hI x')
        (ofObj p (fiberInclusion.obj x')) γ.val ∈ idAutSquareZero f hI x') := sorry
  exact fun γ ↦
    (⟨pushforwardAut p (infAutSquareZeroPullbackFstUnder f hI x')
      (ofObj p (fiberInclusion.obj x')) γ.val, (laws γ).1⟩,
    ⟨pushforwardAut p (infAutSquareZeroPullbackSndUnder f hI x')
      (ofObj p (fiberInclusion.obj x')) γ.val, (laws γ).2⟩)

/-- Every residue-compatible local algebra map commutes with the identified residue maps. -/
private theorem infAut_toResidue_naturality {A B : ArtinianLocalAlgCat Λ k} (f : A ⟶ B) :
    f ≫ toResidue B = toResidue A := by
  apply ArtinianLocalAlgCat.hom_ext
  apply AlgHom.ext
  intro a
  exact congrArg (fun h => h (IsLocalRing.residue A.carrier a)) f.residue_compat

/-- Restriction to the two projections is bijective on the identity fibres. -/
theorem infAutSquareZeroComparison_bijective (x' : p.Fiber A') :
    Function.Bijective (infAutSquareZeroComparison f hI x') := by
  let x := fiberInclusion.obj x'
  let G : Under (p.obj x) ⥤ Type w :=
    { obj := fun U => Aut (pushforwardObj p U.hom (ofObj p x))
      map := fun φ => TypeCat.ofHom (pushforwardAut p φ (ofObj p x))
      map_id := (autFunctor p x).map_id
      map_comp := (autFunctor p x).map_comp }
  let π₁ := infAutSquareZeroPullbackFstUnder f hI x'
  let π₂ := infAutSquareZeroPullbackSndUnder f hI x'
  let b := infAutIdToBase f x'
  let r₂ := infAutSquareZeroToResidueUnder f hI x'
  let r₁ : infAutIdUnder x' ⟶ residueUnder (p.obj x) :=
    Under.homMk (toResidue (p.obj x)) (by exact Category.id_comp _)
  let s : infAutBaseUnder f x' ⟶ residueUnder (p.obj x) :=
    Under.homMk (toResidue A) (by
      change (eqToHom x'.property ≫ f) ≫ toResidue A = toResidue (p.obj x)
      rw [Category.assoc, infAut_toResidue_naturality f, infAut_toResidue_naturality (eqToHom x'.property)]
      rfl)
  have hb : b ≫ s = r₁ := by
    apply Under.UnderMorphism.ext
    change (eqToHom x'.property ≫ f) ≫ toResidue A = toResidue (p.obj x)
    rw [Category.assoc, infAut_toResidue_naturality f, infAut_toResidue_naturality (eqToHom x'.property)]
    rfl
  have hSquare : IsPullback π₁ π₂ r₁ r₂ := by
    apply IsPullback.of_map_of_faithful (Under.forget (p.obj x))
    change IsPullback
      (squareZeroPullbackFst A' (kerModule f hI) ≫ eqToHom x'.property.symm)
      (squareZeroPullbackSnd A' (kerModule f hI))
      (toResidue (p.obj x)) (squareZeroToResidue Λ k (kerModule f hI))
    exact (isPullback_squareZeroPullback A' (kerModule f hI)).of_iso
      (Iso.refl _) (eqToIso x'.property.symm) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by
        change toResidue A' ≫ 𝟙 _ = eqToHom x'.property.symm ≫ toResidue (p.obj x)
        exact (Category.comp_id _).trans
          (infAut_toResidue_naturality (eqToHom (show p.obj x = A' from x'.property).symm)).symm)
      (by simp)
  have bij := HasRimSchlessinger.autFunctorComparison_bijective p x r₁ r₂ π₁ π₂ hSquare
    (squareZeroToResidue_surjective Λ k (kerModule f hI))
  have comp {U V W : Under (p.obj x)} (a : U ⟶ V) (b : V ⟶ W) (α : G.obj U) :
      G.map b (G.map a α) = G.map (a ≫ b) α :=
    (congrArg (fun h : G.obj U ⟶ G.obj W => h.hom'.toFun α) (G.map_comp a b)).symm
  constructor
  · intro α β h
    apply Subtype.ext
    apply bij.1
    apply Subtype.ext
    exact Prod.ext (congrArg (fun a => a.1.val) h) (congrArg (fun a => a.2.val) h)
  · rintro ⟨α, β⟩
    have hα : G.map r₁ α.val = 1 := by
      rw [← hb, ← comp]
      rw [show G.map b α.val = 1 from α.property]
      exact autFunctor.map_one p x s
    have hβ : G.map r₂ β.val = 1 := β.property
    obtain ⟨γ, hγ⟩ := bij.2 ⟨(α.val, β.val), hα.trans hβ.symm⟩
    have hfst : G.map π₁ γ = α.val := congrArg (fun a => a.1.1) hγ
    have hsnd : G.map π₂ γ = β.val := congrArg (fun a => a.1.2) hγ
    have hmem : γ ∈ autIdFiber x (π₁ ≫ b) := by
      change G.map (π₁ ≫ b) γ = 1
      rw [← comp, hfst]
      exact α.property
    refine ⟨⟨γ, hmem⟩, ?_⟩
    apply Prod.ext
    · exact Subtype.ext hfst
    · exact Subtype.ext hsnd

/-- The square-zero pullback identifies its base identity fibre with the product of the two identity fibres. -/
def infAutSquareZeroPullbackEquiv (x' : p.Fiber A') :
    autIdFiber (fiberInclusion.obj x')
        (infAutSquareZeroPullbackFstUnder f hI x' ≫ infAutIdToBase f x') ≃
      infAutIdFiberBase f x' × idAutSquareZero f hI x' :=
  Equiv.ofBijective (infAutSquareZeroComparison f hI x')
    (infAutSquareZeroComparison_bijective f hI x')

/-- The underlying function of `infAutSquareZeroPullbackEquiv` is
`infAutSquareZeroComparison`. -/
theorem infAutSquareZeroPullbackEquiv_spec (x' : p.Fiber A') :
    (infAutSquareZeroPullbackEquiv f hI x').toFun =
      infAutSquareZeroComparison f hI x' := rfl

/-- The first component of `infAutSquareZeroPullbackEquiv` is pushforward along the
first projection of `A' ×_k k[I]`. -/
theorem infAutSquareZeroPullbackEquiv_fst (x' : p.Fiber A')

    (γ : autIdFiber (fiberInclusion.obj x')
      (infAutSquareZeroPullbackFstUnder f hI x' ≫ infAutIdToBase f x')) :
    (infAutSquareZeroPullbackEquiv f hI x' γ).1.val =
      pushforwardAut p (infAutSquareZeroPullbackFstUnder f hI x')
        (ofObj p (fiberInclusion.obj x')) γ.val := rfl

/-- The second coordinate is restriction along the second square-zero pullback projection. -/
theorem infAutSquareZeroPullbackEquiv_snd (x' : p.Fiber A')

    (γ : autIdFiber (fiberInclusion.obj x')
      (infAutSquareZeroPullbackFstUnder f hI x' ≫ infAutIdToBase f x')) :
    (infAutSquareZeroPullbackEquiv f hI x' γ).2.val =
      pushforwardAut p (infAutSquareZeroPullbackSndUnder f hI x')
          (ofObj p (fiberInclusion.obj x')) γ.val := rfl

/-- The self-pullback and square-zero comparisons identify pairs of base identity-fibre automorphisms with an automorphism and its difference. -/
def infAutPairFiberEquiv (hf : Function.Surjective f.hom) (x' : p.Fiber A') :
    infAutIdFiberBase f x' × infAutIdFiberBase f x' ≃
      infAutIdFiberBase f x' × idAutSquareZero f hI x' :=
  (infAutSelfPullbackEquiv f hf x').trans
    ((infAutSelfPullbackIsoFiberEquiv f hI x').trans
      (infAutSquareZeroPullbackEquiv f hI x'))

/-- Pairs of relative infinitesimal automorphisms are identified with an automorphism and a square-zero difference. -/
def infAutPairEquiv (hf : Function.Surjective f.hom) {x' : p.Fiber A'} {x : p.Fiber A}
    (φ : fiberInclusion.obj x' ⟶ fiberInclusion.obj x) [p.IsHomLift f φ] :
    infinitesimalAut p f φ × infinitesimalAut p f φ ≃
      infinitesimalAut p f φ × idAutSquareZero f hI x' :=
  ((infAutToIdFiber f φ).prodCongr (infAutToIdFiber f φ)).trans
    ((infAutPairFiberEquiv f hI hf x').trans
      ((infAutToIdFiber f φ).symm.prodCongr (Equiv.refl _)))

/-- Φ commutes with first projections. -/
theorem infAutPairEquiv_fst (hf : Function.Surjective f.hom) {x' : p.Fiber A'} {x : p.Fiber A}
    (φ : fiberInclusion.obj x' ⟶ fiberInclusion.obj x) [p.IsHomLift f φ]
    (α β : infinitesimalAut p f φ) :
    (infAutPairEquiv f hI hf φ (α, β)).1 = α := sorry

/-- The inverse of Φ commutes with first projections. -/
theorem infAutPairEquiv_symm_fst (hf : Function.Surjective f.hom) {x' : p.Fiber A'} {x : p.Fiber A}
    (φ : fiberInclusion.obj x' ⟶ fiberInclusion.obj x) [p.IsHomLift f φ]
    (α : infinitesimalAut p f φ) (θ : idAutSquareZero f hI x') :
    ((infAutPairEquiv f hI hf φ).symm (α, θ)).1 = α := sorry

/-- The acting group `Inf_{x0}(F) ⊗[k] I`. -/
abbrev infAutTensor (x0 : p.Fiber (residue Λ k)) :=
  infinitesimalAutomorphismsAt p x0
      (pushforwardObj p (residueToDualNumber Λ k) x0) (infAutChosenHom p x0) ⊗[k]
    kerModule f hI

/-- `infAutTensor` is the tensor product of `Inf_{x0}(F)` with `kerModule f hI`. -/
theorem infAutTensor_def (x0 : p.Fiber (residue Λ k)) :
    infAutTensor f hI x0 =
      infinitesimalAutomorphismsAt p x0
          (pushforwardObj p (residueToDualNumber Λ k) x0) (infAutChosenHom p x0) ⊗[k]
        kerModule f hI := rfl

/-- Composite identification `T_id Aut(x') ≃ₗ[k] Inf_{x0}(F)`. -/
def infAutIdTangentInfLinearEquiv {x' : p.Fiber A'} {x : p.Fiber A}
    (φ : fiberInclusion.obj x' ⟶ fiberInclusion.obj x) [p.IsHomLift f φ]
    {x0 : p.Fiber (residue Λ k)}
    (ψ : fiberInclusion.obj x ⟶ fiberInclusion.obj x0)
    [p.IsHomLift (toResidue A) ψ] [p.IsStronglyCocartesian (toResidue A) ψ] :
    idTangentSpace p (fiberInclusion.obj x') ≃ₗ[k]
      infinitesimalAutomorphismsAt p x0
        (pushforwardObj p (residueToDualNumber Λ k) x0) (infAutChosenHom p x0) :=
  (@idTangentSpaceLinearEquivOfPushforward _ _ _ _ _ _ _ _ _ p inferInstance
    (fiberInclusion.obj x') x0 (φ ≫ ψ)
    (by exact infAut_comp_isStronglyCocartesian f φ ψ)).trans
      (infinitesimalAutomorphismsAtLinearEquiv p x0
        (pushforwardObj p (residueToDualNumber Λ k) x0) (infAutChosenHom p x0)).symm

/-- The infinitesimal-automorphism tensor space identifies with the square-zero identity fibre. -/
def infAutTensorToSquareZero {x' : p.Fiber A'} {x : p.Fiber A}
    (φ : fiberInclusion.obj x' ⟶ fiberInclusion.obj x) [p.IsHomLift f φ]
    {x0 : p.Fiber (residue Λ k)}
    (ψ : fiberInclusion.obj x ⟶ fiberInclusion.obj x0)
    [p.IsHomLift (toResidue A) ψ] [p.IsStronglyCocartesian (toResidue A) ψ] :
    infAutTensor f hI x0 ≃ idAutSquareZero f hI x' :=
  (TensorProduct.congr (infAutIdTangentInfLinearEquiv f φ ψ)
        (LinearEquiv.refl k (kerModule f hI))).symm.toEquiv.trans
    (idAutSquareZeroTensor f hI x').symm.toEquiv

/-- A square-zero identity-fibre automorphism acts through the inverse pair comparison. -/
def infAutVAddSquareZero (hf : Function.Surjective f.hom) {x' : p.Fiber A'} {x : p.Fiber A}
    (φ : fiberInclusion.obj x' ⟶ fiberInclusion.obj x) [p.IsHomLift f φ]
    (θ : idAutSquareZero f hI x') (α : infinitesimalAut p f φ) :
    infinitesimalAut p f φ :=
  ((infAutPairEquiv f hI hf φ).symm (α, θ)).2

/-- The second coordinate of the pair comparison is the square-zero difference. -/
def infAutVSubSquareZero (hf : Function.Surjective f.hom) {x' : p.Fiber A'} {x : p.Fiber A}
    (φ : fiberInclusion.obj x' ⟶ fiberInclusion.obj x) [p.IsHomLift f φ]
    (α' α : infinitesimalAut p f φ) : idAutSquareZero f hI x' :=
  (infAutPairEquiv f hI hf φ (α, α')).2

/-- Action of `Inf_{x0}(F) ⊗[k] I` on `Inf(x'/x)`, transported from
`infAutVAddSquareZero`. -/
def infAutVAdd (hf : Function.Surjective f.hom) {x' : p.Fiber A'} {x : p.Fiber A}
    (φ : fiberInclusion.obj x' ⟶ fiberInclusion.obj x) [p.IsHomLift f φ]
    {x0 : p.Fiber (residue Λ k)}
    (ψ : fiberInclusion.obj x ⟶ fiberInclusion.obj x0)
    [p.IsHomLift (toResidue A) ψ] [p.IsStronglyCocartesian (toResidue A) ψ]
    (θ : infAutTensor f hI x0) (α : infinitesimalAut p f φ) :
    infinitesimalAut p f φ :=
  infAutVAddSquareZero f hI hf φ (infAutTensorToSquareZero f hI φ ψ θ) α

/-- Difference of two infinitesimal automorphisms, as an element of
`Inf_{x0}(F) ⊗[k] I`. -/
def infAutVSub (hf : Function.Surjective f.hom) {x' : p.Fiber A'} {x : p.Fiber A}
    (φ : fiberInclusion.obj x' ⟶ fiberInclusion.obj x) [p.IsHomLift f φ]
    {x0 : p.Fiber (residue Λ k)}
    (ψ : fiberInclusion.obj x ⟶ fiberInclusion.obj x0)
    [p.IsHomLift (toResidue A) ψ] [p.IsStronglyCocartesian (toResidue A) ψ]
    (α' α : infinitesimalAut p f φ) : infAutTensor f hI x0 :=
  (infAutTensorToSquareZero f hI φ ψ).symm (infAutVSubSquareZero f hI hf φ α' α)

/-- Tensor-space addition is construction-level addition after applying
`infAutTensorToSquareZero`. -/
theorem infAutVAdd_spec (hf : Function.Surjective f.hom) {x' : p.Fiber A'} {x : p.Fiber A}
    (φ : fiberInclusion.obj x' ⟶ fiberInclusion.obj x) [p.IsHomLift f φ]
    {x0 : p.Fiber (residue Λ k)}
    (ψ : fiberInclusion.obj x ⟶ fiberInclusion.obj x0)
    [p.IsHomLift (toResidue A) ψ] [p.IsStronglyCocartesian (toResidue A) ψ]
    (θ : infAutTensor f hI x0) (α : infinitesimalAut p f φ) :
    infAutVAdd f hI hf φ ψ θ α =
      infAutVAddSquareZero f hI hf φ (infAutTensorToSquareZero f hI φ ψ θ) α :=
  rfl

/-- Tensor-space subtraction is construction-level subtraction, transported by
`infAutTensorToSquareZero`. -/
theorem infAutVSub_spec (hf : Function.Surjective f.hom) {x' : p.Fiber A'} {x : p.Fiber A}
    (φ : fiberInclusion.obj x' ⟶ fiberInclusion.obj x) [p.IsHomLift f φ]
    {x0 : p.Fiber (residue Λ k)}
    (ψ : fiberInclusion.obj x ⟶ fiberInclusion.obj x0)
    [p.IsHomLift (toResidue A) ψ] [p.IsStronglyCocartesian (toResidue A) ψ]
    (α' α : infinitesimalAut p f φ) :
    infAutVSub f hI hf φ ψ α' α =
      (infAutTensorToSquareZero f hI φ ψ).symm
        (infAutVSubSquareZero f hI hf φ α' α) := rfl

/-- The additive action of `Inf_{x0}(F) ⊗[k] I` on `Inf(x'/x)`. -/
@[reducible]
def infAutAddAction (hf : Function.Surjective f.hom) {x' : p.Fiber A'} {x : p.Fiber A}
    (φ : fiberInclusion.obj x' ⟶ fiberInclusion.obj x) [p.IsHomLift f φ]
    {x0 : p.Fiber (residue Λ k)}
    (ψ : fiberInclusion.obj x ⟶ fiberInclusion.obj x0)
    [p.IsHomLift (toResidue A) ψ] [p.IsStronglyCocartesian (toResidue A) ψ] :
    AddAction (infAutTensor f hI x0) (infinitesimalAut p f φ) := by
  let act := infAutVAdd f hI hf φ ψ
  have laws : (∀ (a b : infAutTensor f hI x0) (α : infinitesimalAut p f φ),
      act (a + b) α = act a (act b α)) ∧
      (∀ α : infinitesimalAut p f φ, act 0 α = α) := sorry
  exact {
    vadd := act, add_vadd := laws.1, zero_vadd := laws.2 }

/-- `infAutAddAction` acts by `infAutVAdd`. -/
theorem infAutAddAction_vadd (hf : Function.Surjective f.hom) {x' : p.Fiber A'} {x : p.Fiber A}
    (φ : fiberInclusion.obj x' ⟶ fiberInclusion.obj x) [p.IsHomLift f φ]
    {x0 : p.Fiber (residue Λ k)}
    (ψ : fiberInclusion.obj x ⟶ fiberInclusion.obj x0)
    [p.IsHomLift (toResidue A) ψ] [p.IsStronglyCocartesian (toResidue A) ψ]
    (θ : infAutTensor f hI x0) (α : infinitesimalAut p f φ) :
    (infAutAddAction f hI hf φ ψ).vadd θ α = infAutVAdd f hI hf φ ψ θ α :=
  rfl

/-- `Inf(x'/x)` is a torsor under `Inf_{x0}(F) ⊗[k] I`. No extra nonempty hypothesis
is required, because `Inf(x'/x)` is a group. -/
@[reducible]
def infAutAddTorsor (f : A' ⟶ A) (hf : Function.Surjective f.hom)
    (hI : maximalIdeal A'.carrier * RingHom.ker f.hom.toRingHom = ⊥) {x' : p.Fiber A'} {x : p.Fiber A}
    (φ : fiberInclusion.obj x' ⟶ fiberInclusion.obj x) [p.IsHomLift f φ]
    {x0 : p.Fiber (residue Λ k)}
    (ψ : fiberInclusion.obj x ⟶ fiberInclusion.obj x0)
    [p.IsHomLift (toResidue A) ψ] [p.IsStronglyCocartesian (toResidue A) ψ] :
    AddTorsor (infAutTensor f hI x0) (infinitesimalAut p f φ) := by
  let act := infAutVAdd f hI hf φ ψ
  let diff := infAutVSub f hI hf φ ψ
  have laws : (∀ α β : infinitesimalAut p f φ, act (diff α β) β = α) ∧
      (∀ (θ : infAutTensor f hI x0) (α : infinitesimalAut p f φ), diff (act θ α) α = θ) := sorry
  exact {
    infAutAddAction f hI hf φ ψ with
    vsub := diff, nonempty := ⟨1⟩,
    vsub_vadd' := laws.1, vadd_vsub' := laws.2 }

/-- `infAutAddTorsor` subtracts by `infAutVSub`. -/
theorem infAutAddTorsor_vsub (hf : Function.Surjective f.hom) {x' : p.Fiber A'} {x : p.Fiber A}
    (φ : fiberInclusion.obj x' ⟶ fiberInclusion.obj x) [p.IsHomLift f φ]
    {x0 : p.Fiber (residue Λ k)}
    (ψ : fiberInclusion.obj x ⟶ fiberInclusion.obj x0)
    [p.IsHomLift (toResidue A) ψ] [p.IsStronglyCocartesian (toResidue A) ψ]
    (α' α : infinitesimalAut p f φ) :
    (infAutAddTorsor f hf hI φ ψ).vsub α' α = infAutVSub f hI hf φ ψ α' α :=
  rfl

/-- The tensor action of `θ` sends `α` to `α'` if and only if the transported
difference recovers `θ`. -/
theorem infAutAddTorsor_spec (f : A' ⟶ A) (hf : Function.Surjective f.hom)
    (hI : maximalIdeal A'.carrier * RingHom.ker f.hom.toRingHom = ⊥)
    {x' : p.Fiber A'} {x : p.Fiber A}
    (φ : fiberInclusion.obj x' ⟶ fiberInclusion.obj x) [p.IsHomLift f φ]
    {x0 : p.Fiber (residue Λ k)}
    (ψ : fiberInclusion.obj x ⟶ fiberInclusion.obj x0)
    [p.IsHomLift (toResidue A) ψ] [p.IsStronglyCocartesian (toResidue A) ψ]
    (θ : infAutTensor f hI x0)
    (α α' : infinitesimalAut p f φ) :
    infAutVAdd f hI hf φ ψ θ α = α' ↔ infAutVSub f hI hf φ ψ α' α = θ := sorry

/-- The identity-tangent tensor space identifies linearly with the infinitesimal-automorphism tensor space. -/
def infAutTensorLinearEquiv (f : A' ⟶ A)
    (hI : maximalIdeal A'.carrier * RingHom.ker f.hom.toRingHom = ⊥)
    {x' : p.Fiber A'} {x : p.Fiber A}
    (φ : fiberInclusion.obj x' ⟶ fiberInclusion.obj x) [p.IsHomLift f φ]
    {x0 : p.Fiber (residue Λ k)}
    (ψ : fiberInclusion.obj x ⟶ fiberInclusion.obj x0)
    [p.IsHomLift (toResidue A) ψ] [p.IsStronglyCocartesian (toResidue A) ψ] :
    idTangentSpace p (fiberInclusion.obj x') ⊗[k] kerModule f hI ≃ₗ[k]
      infAutTensor f hI x0 :=
  TensorProduct.congr (infAutIdTangentInfLinearEquiv f φ ψ)
    (LinearEquiv.refl k (kerModule f hI))

/-- `infAutTensorLinearEquiv` is `TensorProduct.congr` of
`infAutIdTangentInfLinearEquiv` with the identity on `kerModule`. -/
theorem infAutTensorLinearEquiv_apply (f : A' ⟶ A)
    (hI : maximalIdeal A'.carrier * RingHom.ker f.hom.toRingHom = ⊥)
    {x' : p.Fiber A'} {x : p.Fiber A}
    (φ : fiberInclusion.obj x' ⟶ fiberInclusion.obj x) [p.IsHomLift f φ]
    {x0 : p.Fiber (residue Λ k)}
    (ψ : fiberInclusion.obj x ⟶ fiberInclusion.obj x0)
    [p.IsHomLift (toResidue A) ψ] [p.IsStronglyCocartesian (toResidue A) ψ]
    (θ : idTangentSpace p (fiberInclusion.obj x') ⊗[k] kerModule f hI) :
    infAutTensorLinearEquiv f hI φ ψ θ =
      TensorProduct.congr (infAutIdTangentInfLinearEquiv f φ ψ)
        (LinearEquiv.refl k (kerModule f hI)) θ := rfl

end CategoryTheory.Functor
